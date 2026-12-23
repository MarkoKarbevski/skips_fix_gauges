# The Lean statements of `SkipsLean/ResidualZero/` compared with the note and the paper (23 December 2026)

The comparison was made on the files before publication. The findings were followed before publication
(of finding 8, the wording), and the gain of at least `L (d(d-1)/2 + 1)` that the comparison derives was added as `AtLeast.lean`. The
scratch files named below are not part of the library, and the line numbers are those of the drafts.

VERDICT: the 11 Lean files say what the note says and are proved (no sorry, only the 3 standard axioms); the proof in the note and in C.4 is right. No error in a theorem. To fix: one overstated sentence in STATEMENTS.md, one condition missing in C.4 (batch without zero rows), and unstated steps.

FINDINGS (most serious first)
D: the draft of the extended abstract. N: the note "The gain of the skips under pre-RMSNorm with eps = 0, with attention and at any depth". S: `lean/STATEMENTS.md`.

1. S:1514-1515 "residual networks of attention blocks and of `tanh`, GELU, SwiGLU or GeGLU blocks, in any number and of any widths, attain their upper bound", and the row of Proposition 5 "for heads of any widths". False for heads wider than d; the Lean has `hdh : card (dh l) <= card d`.
   Numbers, d = 2, d_h = 4, one attention + one GELU block, P = 48: formula 14, rank 22; with rotary angles formula 26, rank 29.
   Fix: "heads of width at most d". The same sentence does not say that all MLP blocks are of one kind (one sigma in Lean).
   The header of Theorem.lean:9 also has "of any widths", but gives the bound on the heads lower down.

2. D:755 "For eps = 0 the outputs on a batch are defined and analytic on the set of weights at which no hidden state of an input of the batch has a zero row. This set is open and connected, and its complement has measure zero, because ...". False if an input of the batch has a zero row: then h_0 = xE has that zero row at all weights and the set is empty. Add "a batch of inputs without a zero row" (the limit J_0 gives such a batch). N has the condition (section 5), Lean too (`hX`).

3. N:96 "If a row of h_l = h_{l-1} + f_l(.)W_write is zero and that row of h_{l-1} is not, ..." The induction has no start. Add: row t of h_0 is x_t E with x_t != 0, and E -> x_t E is onto R^d. (Lean: `removal_zero_rz1`.)

4. N:46 "Scale the columns of the Jacobian that belong to the writes, so that they stay of the same size as those of the reads, and combine the directions of E with those of the writes and reads". At the writes tau W the read columns are O(tau), the write columns O(1). Dividing the read columns by tau is enough: J(eta_E, rho/tau, omega, eta_D) -> J_0 eta, no combination is needed. D:"With its columns rescaled by powers of tau" is right.

5. Step from free variables to one large lambda. D:741 "psi has at most as many dimensions as the condition allows when independent variables stand in their place"; N:66 "the space of directions that satisfy the condition has at most the dimension that it has with free variables". Right, but it bounds a dimension only. D:747 "In every case psi leaves the output of the hidden units unchanged at every n" and N:72 "along psi in S the hidden units do not change the function at all" need equality of the spaces. Missing sentence: "The symmetries (and M = cI) satisfy the condition at every lambda, so the two spaces are equal."

6. D:753 "The terms in omega^2 give kappa = 0." Right for ALL rows, but the reason is missing: kappa (u'-u)C_i in Ru for all rows; as C_i != 0 and d >= 2, (u'-u)C_i is not in Ru on an open dense set of pairs of the sphere; kappa is continuous. N:84 has the generic part ("Delta C_i not in Ra for generic a,b, so kappa = 0"); add "and by continuity for all a, b", which the next step (odd part in b) uses.

7. D:745-747 "for all v and all y_j": v is on the sphere. "so \dot c_j = 0" needs a_j != 0 (said only for gated units).
   rho = 0: right. With we_j = 0, w != 0 (d >= 2): (w \dot e_j)a_j = rho w; rho != 0 would make a_j parallel to w, so a_j e_j = 0. "The terms in y_j^2 ... multiple of v" is right too.

8. D:714 (C.3) "a number mu at each input": with several tokens it is one number per row. The end "mu = c" uses that B(n) is not parallel to n at generic n (true for almost all weights, not said).
   D:739 "for eps = 0 the output of the block need not stay fixed" reads against C.3, where the map of the block is unchanged on the sphere. Say that this is a property of the limit J_0.

9. N:31 "(Theorem 5 of the extended abstract)": Theorem 5 is for eps > 0. The value with +1 is in Appendix B, "RMSNorm with eps = 0".

10. D:792 (C.5, gain): the file list for eps = 0 has Theorem, Attention, Mlp, not Rotary.lean and Bias.lean, although the scope has both.

The sentence on codimension d >= 2 is right: closed submanifolds of codimension >= 2 are removed one after the other, each inside the set where the earlier rows are nonzero.

VERDICTS PER STATEMENT
Defs (wideDir, wideDir_add, wideDir_smul, sphereDirs, NonzeroOn)            correct, as documented
Domain (4 facts)                                                          correct; "connected" is IsPreconnected, nonempty by the measure statement
Rank (3)                                                                  correct; hypotheses met in the uses
Units (2)                                                                 correct, as Proposition 4; no units: true
Heads (1)                                                                 correct, as Proposition 5; more general (any kernel); d_h = 0, no heads, s1 = s2 fine
Blocks (4)                                                                correct
Theorem (6)                                                               correct: value, value on one batch in the domain, exact gain. Quantifier "one batch, then almost all weights" as in the note
Mlp (6)                                                                   correct; one token, empty layers, L = 0 included
Rotary (6)                                                                correct; d_h + d_h^2 per head; m = 0 fine
Bias (6), Attention (8)                                                   correct; 2 d_h^2 per head
Degenerate cases (d = 2, L = 0, no heads, width 0, empty layers, one token without attention, tokens that see nothing, d_in > d): none makes a statement false. A token that sees nothing gets the output 0 in Lean.
funDim in Lean is a supremum over all batches, also those with undefined points (N_0(0) = 0). The batch theorems show that the residual value is reached inside the domain, so this does no harm.

LEAN EXAMPLES (Ex.lean, AtLeast.lean; both compile without errors, every hypothesis discharged)
- 2 causal tokens, d = 2, attention (1 head, width 2) + GELU (3 units), d_out = 3: fd = 28 of 38; gain 4; some weights and a batch in the domain with rank 28.
- 3 causal tokens, rotary, SwiGLU: fd = 26 of 36; gain 4.
- one token, tanh with widths 1 and 0, d_in = 3: fd = 12 of 14; GeGLU gain 2; L = 0: fd = 6 of 8.
- the draft's "at least L(d(d-1)/2+1)" when only token t sees itself, for gated blocks: follows in a few lines from Theorem.lean and PositionDepth/UpperBoundZero.lean; it is not a named theorem.

NUMERICS (ranks.py, extra.py, hp.py; outputs ranks0-5.txt with s_r and s_{r+1} for every network, extra.txt)
- Residual: 88 networks x 6 seeds, d in {2,3,4}, 1 to 3 blocks, 4 activations, parallel blocks, causal / only-last / other tokens blind to themselves, bias, rotary: 528 of 528 at the claimed rank; smallest s_r/s_{r+1} is 1.8e9.
- Skipless: 240 networks, 237 at the claimed rank in double precision. In the other 3, s_r was near rounding (4.6e-13, 5e-14, 2e-15); with the same weights at 60 digits all 3 have the claimed rank (pivots 1e-13 to 1e-25 against below 1e-37). Gain by difference: 4 (d = 2), 8 (d = 3), L = 2, as claimed.
- Mask condition violated (attention + GELU):
  every token sees only itself, or exactly one other: rank too low (18 instead of 22 for d = 2; 40 instead of 48 for d = 3).
  a token sees two others but not itself: claimed rank reached, so the condition is sufficient, not necessary.
  rotary, only one token before: claimed rank for d_h = 2, but 83 instead of 85 for d = d_h = 4. So the condition on two tokens before is needed in general.

TASK 5, SCOPE OF THE DRAFT: carried by Lean. All blocks, one kind of MLP, d_hid >= d, H d_h = d, any mask with a token that sees itself and another (rotary: the two before), bias, any order, d_in, d_out >= d >= 2. The exact gain asks that every token sees itself, as D:520 says through "every case of equality".

NOT CHECKED
- the proofs inside the Lean files line by line (only that they compile without sorry), and the earlier theorems that they use (skipless values, small-writes limit): statements only.
- the cited notes of 21 and 22 December 2026 and the note on rotary embeddings.
- the claim "147 of 147" of the note (my own networks instead).
- D: ReLU, ReLU^2, ReGLU and learned skips for eps = 0.
- 60-digit runs for more than the 3 cases above.
