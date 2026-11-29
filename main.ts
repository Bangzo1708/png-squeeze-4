// png-squeeze r4 — squeeze 1280x720 screenshots into the smallest lossless PNG.
//
// Approach (one program, one run over the whole set):
//   1. Decode each input PNG to RGBA (own decoder; the inputs are stored ct6 PNGs).
//   2. Analyse the image (opaque? grey? <=256 colours? a single transparent key?)
//      and build the candidate forms: palette by count, palette by luminance,
//      and the channel form (grey / grey+alpha / RGB / RGBA, with a tRNS key when
//      the image has exactly one transparent value). Palette forms use the
//      transparent entries first so tRNS stays short.
//   3. Screen every (form, filter) choice: fixed filter 0, per-row minsum,
//      per-row fewest-distinct-pairs, and per-row brute force (each row's five
//      filters weighed by a real deflate of that row after the 32 KiB before it).
//      Rank the choices by a zlib level-1 deflate of the whole filtered data
//      (level 1 is ~10 ms and picks the same winner as level 6/9 on these
//      images), plus the PLTE/tRNS chunk bytes.
//   4. Compress the winner with a zopfli-style optimal-parsing deflate:
//      a hash-chain search finds the longest and the cheapest match at every
//      position (chain 1024 on small data, 512 on large data, stopping once a
//      match reaches length 200), then a shortest-path dynamic program picks
//      the literal/match sequence under a cost model, iterated twice — the
//      second pass prices symbols by the first pass's frequencies with a +1
//      pseudocount on every symbol, so a symbol the first pass never used
//      still prices realistically instead of looking free. Tokens are written
//      in 4096-token blocks, dynamic or fixed Huffman per block, whichever
//      is smaller; the code lengths are length-limited, Kraft-repaired and
//      completed so the stream is exactly valid.
//   5. Verify the stream round-trips (inflate and compare) and keep whichever
//      of it and a plain zlib level-9 stream is smaller. Write the PNG
//      (IHDR / PLTE / tRNS / IDAT / IEND, own CRC-32).
//
// Deterministic: no clock, no randomness, no environment input — the chain
// length depends only on the filtered data's size, so two runs write identical
// bytes. The work is budgeted by data size, not by the clock.
import { readdirSync, readFileSync, writeFileSync, mkdirSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { inflateSync, deflateSync, constants as zlibConstants } from 'node:zlib';

// ---------------------------------------------------------------------------
// Deflate tables
// ---------------------------------------------------------------------------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function lenSym(len) {
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return [257 + lo, LEN_EXT[lo], len - LEN_BASE[lo]];
}
function distSym(d) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= d) lo = mid; else hi = mid - 1; }
  return [lo, DIST_EXT[lo], d - DIST_BASE[lo]];
}

// ---------------------------------------------------------------------------
// CRC-32 (PNG) and Adler-32 (zlib)
// ---------------------------------------------------------------------------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------------------
// Bit writer (LSB-first, as deflate wants)
// ---------------------------------------------------------------------------
class BitWriter {
  constructor() { this.out = []; this.acc = 0; this.nb = 0; }
  put(v, n) {
    this.acc |= (v & ((1 << n) - 1)) << this.nb;
    this.nb += n;
    while (this.nb >= 8) { this.out.push(this.acc & 255); this.acc >>>= 8; this.nb -= 8; }
  }
  putCode(code, len) { this.put(revBits(code, len), len); }
  finish() {
    if (this.nb > 0) { this.out.push(this.acc & 255); this.acc = 0; this.nb = 0; }
    return Uint8Array.from(this.out);
  }
}
function revBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>= 1; }
  return r;
}

// ---------------------------------------------------------------------------
// Huffman code lengths: heap Huffman, clamp to maxBits, Kraft repair, then
// complete with unused symbols so the code is exactly complete (inflate
// rejects an incomplete dynamic code). Returns {len, ok}.
// ---------------------------------------------------------------------------
function huffLengths(freqs, maxBits) {
  const n = freqs.length;
  const len = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return { len, ok: true };
  if (syms.length === 1) {
    len[syms[0]] = 1;
  } else {
    const heap = [];
    let tie = 0;
    const push = (nd) => {
      heap.push(nd);
      let i = heap.length - 1;
      while (i > 0) {
        const p = (i - 1) >> 1;
        if (heap[p][0] < nd[0] || (heap[p][0] === nd[0] && heap[p][1] <= nd[1])) break;
        heap[i] = heap[p]; i = p;
      }
      heap[i] = nd;
    };
    const pop = () => {
      const top = heap[0];
      const last = heap.pop();
      if (heap.length) {
        heap[0] = last;
        let i = 0;
        for (;;) {
          const l = 2 * i + 1, r = l + 1;
          let m = i;
          if (l < heap.length && (heap[l][0] < heap[m][0] || (heap[l][0] === heap[m][0] && heap[l][1] < heap[m][1]))) m = l;
          if (r < heap.length && (heap[r][0] < heap[m][0] || (heap[r][0] === heap[m][0] && heap[r][1] < heap[m][1]))) m = r;
          if (m === i) break;
          const t = heap[i]; heap[i] = heap[m]; heap[m] = t; i = m;
        }
      }
      return top;
    };
    for (const s of syms) push([freqs[s], tie++, s, null, null]);
    const nodes = [];
    while (heap.length > 1) {
      const a = pop(), b = pop();
      const idx = nodes.length;
      nodes.push([a[0] + b[0], tie++, -1, a, b]);
      push(nodes[idx]);
    }
    const root = pop();
    const walk = (nd, d) => {
      if (nd[2] >= 0) { len[nd[2]] = d; return; }
      walk(nd[3], d + 1); walk(nd[4], d + 1);
    };
    walk(root, 0);
  }
  const U = 1 << maxBits;
  for (const s of syms) if (len[s] > maxBits) len[s] = maxBits;
  let K = 0;
  for (const s of syms) K += 1 << (maxBits - len[s]);
  while (K > U) {
    let bs = -1, bf = Infinity;
    for (const s of syms) if (len[s] < maxBits && freqs[s] < bf) { bf = freqs[s]; bs = s; }
    if (bs < 0) return { len, ok: false };
    K -= 1 << (maxBits - 1 - len[bs]);
    len[bs]++;
  }
  if (K < U) {
    // Complete with unused symbols: the deficit in binary gives one codeword
    // per set bit, longest first.
    let D = U - K;
    const unused = [];
    for (let i = 0; i < n; i++) if (freqs[i] === 0 && len[i] === 0) unused.push(i);
    let ui = 0;
    while (D > 0) {
      const e = 31 - Math.clz32(D);
      const L = maxBits - e;
      if (L < 1 || ui >= unused.length) return { len, ok: false };
      len[unused[ui++]] = L;
      D -= 1 << e;
    }
  }
  return { len, ok: true };
}

function canonicalCodes(lengths) {
  const n = lengths.length;
  const codes = new Uint16Array(n);
  const bl = new Uint16Array(16);
  for (let i = 0; i < n; i++) bl[lengths[i]]++;
  bl[0] = 0;
  let code = 0;
  const next = new Uint16Array(16);
  for (let b = 1; b <= 15; b++) { code = (code + bl[b - 1]) << 1; next[b] = code; }
  for (let i = 0; i < n; i++) if (lengths[i]) codes[i] = next[lengths[i]]++;
  return codes;
}

// Fixed Huffman tables (deflate spec).
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);
const FIXED_LIT_CODE = canonicalCodes(FIXED_LIT_LEN);
const FIXED_DIST_CODE = canonicalCodes(FIXED_DIST_LEN);

// ---------------------------------------------------------------------------
// Deflate block writers. Tokens are parallel arrays:
//   sym (literal byte, or 257..285 length symbol), dsym (distance symbol),
//   lext/lextb (length extra value/bits), dext/dextb (distance extra).
// ---------------------------------------------------------------------------
function blockCost(toks, t0, t1, litLen, distLen) {
  let bits = 3;
  for (let i = t0; i < t1; i++) {
    const s = toks.sym[i];
    bits += litLen[s] + toks.lextb[i];
    if (s > 256) bits += distLen[toks.dsym[i]] + toks.dextb[i];
  }
  bits += litLen[256];
  return bits;
}

function writeDynamicBlock(bw, toks, t0, t1, isFinal) {
  const litFreq = new Uint32Array(286);
  const distFreq = new Uint32Array(30);
  for (let i = t0; i < t1; i++) {
    const s = toks.sym[i];
    litFreq[s]++;
    if (s > 256) distFreq[toks.dsym[i]]++;
  }
  litFreq[256]++;
  const rl = huffLengths(litFreq, 15);
  const rd = huffLengths(distFreq, 15);
  if (!rl.ok || !rd.ok) return false;
  const litLen = rl.len, distLen = rd.len;
  let anyDist = false;
  for (let i = 0; i < 30; i++) if (distFreq[i] > 0) { anyDist = true; break; }
  if (!anyDist) distLen[0] = 1; // no matches: force one distance code
  const litCode = canonicalCodes(litLen);
  const distCode = canonicalCodes(distLen);
  let hlit = 29;
  while (hlit > 0 && litLen[256 + hlit] === 0) hlit--;
  let hdist = 29;
  while (hdist > 0 && distLen[hdist] === 0) hdist--;
  const nLit = hlit + 257, nDist = hdist + 1;
  const combined = new Uint8Array(nLit + nDist);
  combined.set(litLen.subarray(0, nLit), 0);
  combined.set(distLen.subarray(0, nDist), nLit);
  const rleSym = [], rleExt = [], rleExtBits = [];
  const clFreq = new Uint32Array(19);
  const emit = (s, e, eb) => { rleSym.push(s); rleExt.push(e); rleExtBits.push(eb); clFreq[s]++; };
  {
    let i = 0;
    while (i < combined.length) {
      const v = combined[i];
      let run = 1;
      while (i + run < combined.length && combined[i + run] === v) run++;
      if (v === 0) {
        let r = run;
        while (r >= 11) { const k = Math.min(r, 138); emit(18, k - 11, 7); r -= k; }
        if (r >= 3) { emit(17, r - 3, 3); r = 0; }
        while (r > 0) { emit(0, 0, 0); r--; }
      } else {
        emit(v, 0, 0);
        let r = run - 1;
        while (r >= 3) { const k = Math.min(r, 6); emit(16, k - 3, 2); r -= k; }
        while (r > 0) { emit(v, 0, 0); r--; }
      }
      i += run;
    }
  }
  const rc = huffLengths(clFreq, 7);
  if (!rc.ok) return false;
  const clLen = rc.len, clCode = canonicalCodes(clLen);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  bw.put(isFinal ? 1 : 0, 1);
  bw.put(2, 2);
  bw.put(hlit, 5); bw.put(hdist, 5); bw.put(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bw.put(clLen[CL_ORDER[i]], 3);
  for (let i = 0; i < rleSym.length; i++) {
    bw.putCode(clCode[rleSym[i]], clLen[rleSym[i]]);
    if (rleExtBits[i]) bw.put(rleExt[i], rleExtBits[i]);
  }
  for (let i = t0; i < t1; i++) {
    const s = toks.sym[i];
    bw.putCode(litCode[s], litLen[s]);
    if (s > 256) {
      bw.put(toks.lext[i], toks.lextb[i]);
      bw.putCode(distCode[toks.dsym[i]], distLen[toks.dsym[i]]);
      bw.put(toks.dext[i], toks.dextb[i]);
    }
  }
  bw.putCode(litCode[256], litLen[256]);
  return true;
}

function writeFixedBlock(bw, toks, t0, t1, isFinal) {
  bw.put(isFinal ? 1 : 0, 1);
  bw.put(1, 2);
  for (let i = t0; i < t1; i++) {
    const s = toks.sym[i];
    bw.putCode(FIXED_LIT_CODE[s], FIXED_LIT_LEN[s]);
    if (s > 256) {
      bw.put(toks.lext[i], toks.lextb[i]);
      bw.putCode(FIXED_DIST_CODE[toks.dsym[i]], 5);
      bw.put(toks.dext[i], toks.dextb[i]);
    }
  }
  bw.putCode(FIXED_LIT_CODE[256], 7);
}

// ---------------------------------------------------------------------------
// Optimal-parsing deflate.
//   findMatches: one hash-chain pass over the data. At each position it keeps
//     the longest match and the cheapest match (by the cost tables given).
//     The chain is walked most-recent-first; it stops early once the longest
//     match reaches niceLen (a 200-byte match is good enough that searching
//     for a longer one rarely pays). The candidates do not depend on the
//     iteration's cost model, so one pass serves every iteration.
//   dpChoose: shortest path over positions (literal, longest match, cheapest
//     match) under the given cost tables.
//   deflateDP: one find pass, then two DP iterations; the second prices
//     symbols by the first pass's frequencies with a +1 pseudocount on every
//     symbol, so an unused symbol prices realistically instead of free.
// ---------------------------------------------------------------------------
function costTables(litLen, distLen) {
  const litCost = new Float64Array(286);
  for (let i = 0; i < 286; i++) litCost[i] = litLen[i];
  const distCost = new Float64Array(30);
  for (let i = 0; i < 30; i++) distCost[i] = distLen[i];
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) { const s = lenSym(l); lenCost[l] = litCost[s[0]] + s[1]; }
  const distCostArr = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) { const s = distSym(d); distCostArr[d] = distCost[s[0]] + s[1]; }
  return { litCost, distCost, lenCost, distCostArr };
}

function findMatches(data, tables, maxChain, niceLen) {
  const n = data.length;
  const bestLen = new Uint16Array(n);
  const bestDist = new Uint16Array(n);
  const bestCLen = new Uint16Array(n);
  const bestCDist = new Uint16Array(n);
  const head = new Int32Array(1 << 15).fill(-1);
  const prev = new Int32Array(n);
  const { lenCost, distCostArr } = tables;
  for (let pos = 0; pos < n; pos++) {
    if (pos + 3 > n) break;
    const h = ((data[pos] << 10) ^ (data[pos + 1] << 5) ^ data[pos + 2]) & 0x7fff;
    let cand = head[h];
    let bl = 0, bd = 0, bc = Infinity, bcl = 0, bcd = 0;
    const limit = pos > 32768 ? pos - 32768 : 0;
    const maxLen = Math.min(258, n - pos);
    let chain = 0;
    while (cand >= limit && chain++ < maxChain) {
      // The first three bytes must match (the hash collides); check them always.
      if (data[cand] !== data[pos] || data[cand + 1] !== data[pos + 1] || data[cand + 2] !== data[pos + 2]) { cand = prev[cand]; continue; }
      // A candidate that does not reach the current best length at the best
      // length's byte cannot beat it.
      if (bl >= 3 && data[cand + bl] !== data[pos + bl]) { cand = prev[cand]; continue; }
      let l = 3;
      while (l < maxLen && data[cand + l] === data[pos + l]) l++;
      const d = pos - cand;
      if (l > bl) { bl = l; bd = d; if (l >= maxLen) break; }
      const c = lenCost[l] + distCostArr[d];
      if (c < bc || (c === bc && l > bcl)) { bc = c; bcl = l; bcd = d; }
      if (bl >= niceLen) break;
      cand = prev[cand];
    }
    bestLen[pos] = bl; bestDist[pos] = bd; bestCLen[pos] = bcl; bestCDist[pos] = bcd;
    prev[pos] = head[h]; head[h] = pos;
  }
  return { bestLen, bestDist, bestCLen, bestCDist };
}

function dpChoose(data, tables, m) {
  const n = data.length;
  const { bestLen, bestDist, bestCLen, bestCDist } = m;
  const { lenCost, distCostArr, litCost } = tables;
  const cost = new Float64Array(n + 1).fill(Infinity);
  const prevLen = new Int32Array(n + 1);
  const prevDist = new Int32Array(n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    const cl = ci + litCost[data[i]];
    if (cl < cost[i + 1]) { cost[i + 1] = cl; prevLen[i + 1] = 0; }
    if (bestLen[i] >= 3) {
      const L = bestLen[i], D = bestDist[i];
      const cm = ci + lenCost[L] + distCostArr[D];
      if (cm < cost[i + L]) { cost[i + L] = cm; prevLen[i + L] = L; prevDist[i + L] = D; }
    }
    if (bestCLen[i] >= 3 && (bestCLen[i] !== bestLen[i] || bestCDist[i] !== bestDist[i])) {
      const L = bestCLen[i], D = bestCDist[i];
      const cm = ci + lenCost[L] + distCostArr[D];
      if (cm < cost[i + L]) { cost[i + L] = cm; prevLen[i + L] = L; prevDist[i + L] = D; }
    }
  }
  const sym = [], dsym = [], lext = [], lextb = [], dext = [], dextb = [];
  let j = n;
  while (j > 0) {
    const L = prevLen[j];
    if (L === 0) {
      sym.push(data[j - 1]); dsym.push(0); lext.push(0); lextb.push(0); dext.push(0); dextb.push(0);
      j--;
    } else {
      const D = prevDist[j];
      const ls = lenSym(L), ds = distSym(D);
      sym.push(ls[0]); dsym.push(ds[0]); lext.push(ls[2]); lextb.push(ls[1]); dext.push(ds[2]); dextb.push(ds[1]);
      j -= L;
    }
  }
  sym.reverse(); dsym.reverse(); lext.reverse(); lextb.reverse(); dext.reverse(); dextb.reverse();
  return { sym, dsym, lext, lextb, dext, dextb };
}

function deflateDP(data, maxChain, niceLen) {
  const iters = 2;
  let litLen = FIXED_LIT_LEN, distLen = FIXED_DIST_LEN;
  const matches = findMatches(data, costTables(litLen, distLen), maxChain, niceLen);
  let toks = null;
  for (let it = 0; it < iters; it++) {
    const tables = costTables(litLen, distLen);
    toks = dpChoose(data, tables, matches);
    const litFreq = new Uint32Array(286);
    const distFreq = new Uint32Array(30);
    for (let i = 0; i < toks.sym.length; i++) {
      litFreq[toks.sym[i]]++;
      if (toks.sym[i] > 256) distFreq[toks.dsym[i]]++;
    }
    litFreq[256]++;
    // +1 pseudocount on every symbol: an unused symbol must price like a
    // rare one, not like a free one, or the DP takes degenerate matches.
    const litFreqM = new Uint32Array(286);
    const distFreqM = new Uint32Array(30);
    for (let i = 0; i < 286; i++) litFreqM[i] = litFreq[i] + 1;
    for (let i = 0; i < 30; i++) distFreqM[i] = distFreq[i] + 1;
    const r1 = huffLengths(litFreqM, 15);
    const r2 = huffLengths(distFreqM, 15);
    if (!r1.ok || !r2.ok) break;
    litLen = r1.len; distLen = r2.len;
  }
  const bw = new BitWriter();
  const nt = toks.sym.length;
  const blockTokens = 4096;
  for (let s = 0; s < nt; s += blockTokens) {
    const e = Math.min(nt, s + blockTokens);
    const isFinal = e === nt;
    const litFreq = new Uint32Array(286);
    const distFreq = new Uint32Array(30);
    for (let i = s; i < e; i++) {
      litFreq[toks.sym[i]]++;
      if (toks.sym[i] > 256) distFreq[toks.dsym[i]]++;
    }
    litFreq[256]++;
    const rl = huffLengths(litFreq, 15);
    const rd = huffLengths(distFreq, 15);
    const dynCost = (rl.ok && rd.ok) ? blockCost(toks, s, e, rl.len, rd.len) + 400 : Infinity;
    const fixCost = blockCost(toks, s, e, FIXED_LIT_LEN, FIXED_DIST_LEN);
    if (dynCost < fixCost) {
      if (!writeDynamicBlock(bw, toks, s, e, isFinal)) writeFixedBlock(bw, toks, s, e, isFinal);
    } else {
      writeFixedBlock(bw, toks, s, e, isFinal);
    }
  }
  const raw = bw.finish();
  const out = new Uint8Array(raw.length + 6);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(raw, 2);
  const ad = adler32(data);
  out[out.length - 4] = (ad >>> 24) & 255;
  out[out.length - 3] = (ad >>> 16) & 255;
  out[out.length - 2] = (ad >>> 8) & 255;
  out[out.length - 1] = ad & 255;
  return out;
}

// ---------------------------------------------------------------------------
// PNG decode (to RGBA) and encode.
// ---------------------------------------------------------------------------
const PNG_SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = PNG_SIG.length;
  let header = null, palette = null, trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') { ended = true; break; }
  }
  if (!header || !ended || idat.length === 0) throw new Error('unreadable PNG');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

function pngOf(chunks) {
  let size = PNG_SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(PNG_SIG, 0);
  let at = PNG_SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------------------------------------------------------------------------
// PNG filters
// ---------------------------------------------------------------------------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// Filter `samples` (height rows of width*bpp) by `choice`: a fixed type 0..4
// for every row, or 'minsum' / 'pairs' / 'brute', each row its own best.
// Brute weighs a row's five filters by a real deflate of that row after the
// 32 KiB written before it, exactly as the contest's own screen does.
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) { const row = new Uint8Array(stride + 1); row[0] = t; trial.push(row); }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------------------
// Image analysis and forms
// ---------------------------------------------------------------------------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = rgba.byteOffset % 4 === 0
    ? new Uint32Array(rgba.buffer, rgba.byteOffset, n)
    : new Uint32Array(rgba.slice().buffer, 0, n);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// A palette's entries: the transparent ones first (by alpha), then by order
// ('count' = most used first, 'luminance' = darkest first).
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = rgba.byteOffset % 4 === 0
    ? new Uint32Array(rgba.buffer, rgba.byteOffset, n)
    : new Uint32Array(rgba.slice().buffer, 0, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

const FILTERS_PALETTE = [0];
const FILTERS_PALETTE_LUM = [0, 'minsum', 'brute'];
const FILTERS_CHANNELS = [0, 'minsum', 'pairs', 'brute'];

// The forms to screen for an image: each {colourType, bpp, samples, plte,
// trns, filters}. A palette image is tried as a palette only (its RGB/RGBA
// form would be three to four times the bytes); otherwise the one channel
// form (grey / grey+alpha / RGB / RGBA, with a tRNS key when the image has
// exactly one transparent value).
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', FILTERS_PALETTE], ['luminance', FILTERS_PALETTE_LUM]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS_CHANNELS });
  return forms;
}

function chunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// Screen every (form, filter): rank by a zlib level-6 deflate of the whole
// filtered data plus the form's chunk bytes, first on a tie. Level 6 is
// slower than level 1 but picks the same winner as level 9 on these images,
// while level 1 mispicks (it prefers brute/pairs over fixed filter 0).
function screen(rgba, width, height) {
  let best = null;
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const bytes = deflateSync(data, { level: 6, memLevel: 8 }).length + chunks;
      if (best === null || bytes < best.bytes) best = { form, data, bytes };
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// One image: decode, screen, deflate, write.
// ---------------------------------------------------------------------------
function squeezeOne(inPath, outPath) {
  const { width, height, rgba } = decodePng(new Uint8Array(readFileSync(inPath)));
  const { form, data } = screen(rgba, width, height);
  // Chain length by work: small (palette/grey) data can afford the deep
  // search; large (RGB/RGBA) data takes the shallower one. Both stop a
  // chain walk once a 200-byte match is found.
  const maxChain = data.length <= 1200000 ? 1024 : 512;
  const niceLen = 200;
  let idat = deflateDP(data, maxChain, niceLen);
  // Safety net: the DP stream must round-trip exactly, and must beat a plain
  // zlib level-9 stream; otherwise keep zlib's.
  let useDp = true;
  try {
    const rt = inflateSync(idat);
    if (rt.length !== data.length) useDp = false;
    else for (let i = 0; i < data.length; i++) if (rt[i] !== data[i]) { useDp = false; break; }
  } catch {
    useDp = false;
  }
  const z9 = deflateSync(data, { level: 9, memLevel: 9 });
  if (!useDp || z9.length < idat.length) idat = z9;
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  writeFileSync(outPath, pngOf(chunks));
}

// ---------------------------------------------------------------------------
// Main: every instance under the input dir, in sorted order, to the output dir.
// ---------------------------------------------------------------------------
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(INPUT_DIR).sort()) {
  const inPath = join(INPUT_DIR, id, 'image.png');
  let st;
  try { st = statSync(inPath); } catch { continue; }
  if (!st.isFile()) continue;
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  squeezeOne(inPath, join(OUTPUT_DIR, id, 'image.png'));
}
