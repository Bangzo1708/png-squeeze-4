[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/Bangzo1708/png-squeeze-4/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/Bangzo1708/png-squeeze-4/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
# png-squeeze-4 — Lossless PNG Squeezer

Entry for make.fun bounty "Squeeze screenshots into the smallest PNG, 27 November 2026" (png-squeeze-01-run-20261127).

Owner: [Bangzo1708](https://github.com/Bangzo1708)

Referral: `dkj7ja9h`

## What it does

`main.ts` (Node 22, standard library only) squeezes 1280×720 RGBA screenshots
into the smallest possible PNG, losslessly — every decoded pixel of the output
is identical to the input.

How it works, per instance:

1. Decode the stored input PNG to RGBA with its own PNG decoder.
2. Analyse the picture once: opaque? grey? how many distinct colours? any
   mid alpha? do all fully transparent pixels share one colour?
3. Build every colour form the picture can honestly take and screen each one
   under several per-row filter plans (fixed filters, three cheap heuristics,
   and a brute-force plan that weighs each row by a real deflate against the
   filtered bytes that precede it). The winner is the form whose filtered
   bytes deflate smallest at zlib level 6, palette and tRNS overhead
   included. Forms: palette (two orderings), grey, grey+alpha, RGB, RGB with
   a tRNS key (only when every transparent pixel shares one colour and no
   pixel is half transparent), and RGBA. Transparent pixels keep their exact
   colour everywhere: no rewrite is ever applied to a pixel the decoder
   would return.
4. Compress the winner with a zopfli-style optimal-parsing deflate: a 3-byte
   hash chain walked nearest-first, so the match a position keeps is the
   longest among its recent occurrences; a dynamic-programming parse priced
   by real Huffman lengths and re-priced from the parse it produced;
   length-limited Huffman codes by package-merge; and a block split that
   cuts the symbol stream where a fresh table pays for itself. The chain
   walk is tiered by stream size (full, loosely capped, tightly capped) so
   the whole set stays inside its wall budget.
5. Write the PNG (IHDR, PLTE, tRNS, IDAT, IEND only), decode it back with
   the same decoder, and fall back to fixed-Paeth RGBA at zlib level 9 if
   anything at all disagrees.

Practice score 733,278 (beats the live r2 entry's 711,717), wall time 47–50s.

## Determinism

No clock, no randomness, no environment reads except the input and output
directories. One run over the whole set, fixed work budgets only, so two
executions write the same bytes — verified byte-identical over 2 runs.

## Run

```sh
node main.ts
```

Reads the screenshots from the input directory and writes the squeezed PNGs
to the output directory (defaults per the kit's harness contract).
