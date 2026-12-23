# The Lean statements of `SkipsLean/PositionDepth/` compared with the note and the paper (23 December 2026)

The comparison was made on the files before publication. The findings 1 to 9 were followed before
publication, except the remark on two kinds of MLP blocks in finding 8, which the paper's scope excludes.
The scratch files named below are not part of the library.

Read whole: the two notes, Defs, UpperBoundZero, Theorem, Rotary, Bias, and the definitions they rest on. In the other
eight files: headers and the statements of the public theorems. Their private comments were searched by pattern, not read.
Files here: T.lean (small networks), T2.lean and T4.lean (degenerate cases, unused hypotheses), Ax.lean, axioms.txt,
rank_check.py/.out, two_tokens.py/.out, window.py/.out.

## Overall: no Lean statement found false, vacuous, or weaker than the note.
The most serious finding is about the paper's Scope paragraph, not about Lean.

## Findings, most serious first
1. PAPER, Scope (draft). It asks for rotary embeddings only "sequences of at least three tokens", and
   the mask condition there is only "some token attends to itself and to another token". Read literally with
   thm:skipless this is FALSE. Counterexample: sliding window of width one (t sees t and t-1), T = 3 or 4, one head,
   d_h = d. Every token sees itself. Rank below the stated value by 2 for d = 4 and by 9 for d = 6, in all three
   normalizations; the causal mask gives the stated value (window.out). The condition "one token attends to the two
   tokens before it" is only in app:further ("Masks, position biases and rotary embeddings"). It has to be in the Scope sentence. Lean has it (h1, h2, ht1, ht2).
2. NOTE, end of Section 4: "With one difference of positions only, G need not commute with R and the count fails" is too
   strong. The score of a token for itself (K = I) also restricts G. Numerically, on two tokens, the count d_h^2 + d_h
   HOLDS for (d,H,d_h) = (2,1,2), (3,2,2), (4,2,2), (5,2,4), (6,2,4) and fails for (4,1,4) by 2, (4,2,4) by 4, (6,1,6)
   by 9 (two_tokens.out). The excess per head fits max(0, k(k-1)/2 - d_h), k = 2d_h - d (heuristic count, not proved).
   "can fail" is right. (Run (8,2,4) without normalization is not readable in double precision.) The paper's "one
   difference does not [force K to commute]" is right for one difference alone, but the difference 0 is there too.
3. Lean, the 12 `..._residual_..._eq_add` theorems (Theorem, Rotary, Bias) ask `0 < m l` / `0 < card (dh l)` for EVERY
   block, also for MLP blocks, where the head width is a dummy. The note does not have this. It costs nothing (choose
   width 1 or m = 1 there; attention blocks have positive width anyway), but no docstring and no row says it.
4. CountAttention.lean: "the note's (3)", "(4)", "(5)", "(6)" (lines 86, 176, 352, 491, 936, 1090, 1151, 1825) are the
   numbers of the note of 22 December. The note of 23 December has only (1) and (2), and the header names no note.
   Also "equation (7)" at line 121: neither note has a number (7).
5. AttentionStep.lean, header: "Its part of first order in the weight of `s` gives ..." The proof uses the orders 1, 2
   and 3 (lines 83, 144, 177, 191; `c = 0` from order 3, `kappa = 0` from order 2), as the note does.
6. README.md, table row `PositionDepth/`: "both cases" is stale: it is three (no normalization, eps > 0, eps = 0).
7. ai_notes/axioms-check-latest.out does not have the 72 declarations of this folder (checks/Axioms.lean has them all).
8. STATEMENTS.md, new section: "Not stated" could add networks that mix kinds of MLP blocks (e.g. GELU with SwiGLU), and
   the reading of a rotary mask in which no token sees the two before it. Row Theorem 1 (i), "any positions": the token t
   and two tokens it sees must be at p, p-1, p-2.
9. Small: docstring of `pairHeadsStep_of_free` does not name the hypothesis `Regular A theta`; that of
   `pairHeadsLHS_eq_zero_of_pairWeights` does not name `eps > 0`/pre-RMSNorm and analytic blocks. Header of
   GenericWeights: "The rotations ... and the kernel 1 are such kernels" needs d_h > 0. Unused instance arguments:
   `DecidableEq H` in `pairHeadsLHS_eq_zero_of_pairWeights` and `freeFamily_pairWeights`, `Nonempty T` in
   `pairHeadsStep_of_free`. No other public theorem has an unused hypothesis.
No machine path, no person, no conversation, no sorry in the 13 files or the new section. No line over 100 characters.

## Task 1: statements against docstrings, note, STATEMENTS.md: AGREE
- Values: fd + (L+1) g + sum H (c + d_h^2) [+ sum d_hidden, gated] = P, with g = d^2, d(d-1)/2, d(d-1)/2 + 1.
  Rotary: 2m + (2m)^2 = d_h + d_h^2 per head. Bias: 2 d_h^2. Gain: L d^2 and L d(d-1)/2, for no normalization and eps > 0.
- Quantifiers: every Haar measure, almost every parameter, any L, any order, widths and heads may differ by block.
- Hypotheses: d >= 2, d_in, d_out >= d, d_h <= d <= H d_h, d_hidden >= d, every token sees itself: those of the note.
  MLP blocks of one kind per network, as in the note and in the paper's Scope.
- `KernelAt` has one condition that the note does not list for the lower bound: matrices that commute with R commute with K
  at every visible pair. The upper bound needs it; rotary embeddings and the kernel 1 satisfy it. The docstring says it.
- eps = 0: `funDim` is that of Lean's total network; the batch theorems give the value on batches where no hidden state
  has a zero row, as their docstrings say.
- Definitions: `rotaryPow`, `standardAngle` (10000^(-2j/(2m)), j = 0..m-1), `commutant`, `rotKernel` are as described.
- STATEMENTS.md, new section: all 72 public declarations are listed, each with the right file; none listed is absent.

## Task 2: vacuity: NONE VACUOUS (T.lean compiles, no sorry, standard axioms)
(a) rotary, `Fin 3`, `Fin.val`, causal, attention (d_h = 2) then GELU, d = 2, P = 32 (proved): fd = P - 18, P - 9, P - 12
    in the three cases; the batch theorem at eps = 0; gains 8 and 2. Any bias b.
(b) bias on `Fin 2`, SwiGLU then attention: fd = P - 22, P - 13, P - 16; the batch theorem; gains 8 and 2.
(c) `KernelAt` for both (`kA`, `kB`).
Each is turned into "there is a parameter with ...", so an empty measure or hypothesis would show.

## Task 3: degenerate cases: NONE FALSE
- L = 0: applied in T2.lean, gives fd + d^2 = d_in d + d d_out. True.
- Empty block, or attention with heads of width 0: excluded by `AttentionOrMlp` (T2.lean). Width 0 as the dummy width of
  an MLP block: allowed without skips, contributes 0.
- Tokens that see nothing: excluded by `hrefl` in the final theorems. The upper bounds of UpperBoundZero allow them.
- Several tokens at one position: allowed (T2.lean); the kernel there is 1, not 0. s1 = s2 forces R = 1 (T2.lean).
- Own rank computation: 42 networks inside the hypotheses, with and without skips, 3 seeds each, among them L = 0, equal
  positions, positions with a gap, a mask in which one token sees others: all have the stated rank (rank_check.out).
  For eps = 0 with skips the comparison is with the value P - g - s, which Lean has only as an upper bound.

## Task 4: coverage of the planned sentences: COVERED, if the scope says "some token attends to the two tokens before it"
| part | Lean |
|---|---|
| bias alone, no normalization / eps > 0 / eps = 0 | `ae_funDim_attentionBias{Mlp,Gated}_skipless`, `_rmsNorm`, `_rmsNorm_zero` |
| rotary, with or without bias, the same three | `ae_funDim_attentionRotary{Mlp,Gated}_skipless`, `_rmsNorm`, `_rmsNorm_zero` |
| eps = 0 where the network is defined | `exists_ae_exists_batch_attention{Rotary,Bias}{Mlp,Gated}_skipless_rmsNorm_zero` |
| exact gain, no normalization and eps > 0 | `..._residual_eq_add`, `..._residual_rmsNorm_eq_add` |
- tanh and GELU are in the Mlp theorems, SwiGLU and GeGLU in the Gated ones; attention alone is a case of either.
- "in any order" does not cover two kinds of MLP blocks in one network; the paper's Scope excludes that.
- Bias alone needs a token that sees another one; the Scope has it.
- The gain for eps = 0 is not claimed for attention in the paper and not stated in Lean.

## Axioms
Every theorem of Rotary.lean and Bias.lean: [propext, Classical.choice, Quot.sound]. Exact output: axioms.txt.
