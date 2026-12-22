# Reader report: skipless networks without normalization and for ε = 0 (`EqualRows/`)

This report compares the statements of `SkipsLean/EqualRows/` with the note and with a draft of the
extended abstract. It was written while five proofs were still in work (two in `Step.lean`, three in
`DataMlp.lean` and `DataGated.lean`). They were completed afterwards, and the changes named under
"The paper draft" and in part 3 were made before publication (S3 excepted). The theorems for networks of
SwiGLU or GeGLU blocks alone (item R2) were added after this report and are covered by the second report.

**Verdict.** The statements are right. No Lean statement is wrong or vacuous, and every proof step of the
note is true (four places are incomplete or garbled). The paper needs three small corrections.

`freeCount_attention`, `freeCount_swiglu`, `freeFamily_gauss` and `exists_ae_exists_batch_of_goodAt_zero`
use only the three standard axioms.

## 1. Final theorems (EqualRows/Theorem.lean)

| Item | Verdict |
|---|---|
| Network: `Arch.attentionMlp` / `Arch.attentionGated`, χ = id or rmsNorm 0, stream matrices 0 (no skips), 1 (identity skips) | matches |
| Order of blocks (`AttentionOrMlp`: each block is attention without hidden units, or MLP without heads; one σ for all) | matches the scope "all MLP blocks are of one kind"; attention only and MLP only are included |
| Mask: `∀ t, sees t t`, and `sees t₂ t₁` with `t₁ ≠ t₂` | matches |
| Widths: d_h ≤ d ≤ H d_h, q ≥ d, d_in, d_out ≥ d ≥ 2, all different from block to block | Lean more general (paper: H d_h = d, the same H everywhere) |
| Value: `fd + ((L+1) g + 2 ∑ H d_h² [+ ∑ q]) = P`, g = d² or d(d-1)/2 + 1 | matches; d(d-1) is even, d ≥ 2, the equation is additive, so nothing is truncated |
| Almost every parameter (any Haar measure on `Params`) | matches |
| Four gains: `fd(1) = fd(0) + L d²` | match; extra hypothesis 0 < d_h also for blocks without heads, harmless |
| MLP-only networks | Lean weaker in one case: these theorems need two tokens. For ε > 0 and without normalization the files of Depth/ cover one token. For ε = 0, Depth/TanhZero.lean and Depth/GeluZero.lean cover one token, but SwiGLU and GeGLU have no such statement |

ε = 0, meaning of `funDim`. Lean's network is total (N_0(0) = 0), so `funDim` takes the maximum over more batches than the paper.
- Paper's fd ≤ value: a batch allowed in the paper is a batch of Lean with the same Jacobian, and `funDim` ≤ value.
- Paper's fd ≥ value: this needs a batch on which no hidden state has a zero row. `ae_funDim_..._rmsNorm_zero` alone does not give it. `exists_ae_exists_batch_of_goodAt_zero` does (batches arbitrarily close to an input at which no hidden state has a zero row, which is an open condition).
- `EqualRows/Theorem.lean` has `exists_ae_exists_batch_attention_{tanh,gelu,swiglu,geglu}_skipless_rmsNorm_zero`, for the final networks, with `hidden ... (X i) j t ≠ 0` for all i, j, t and the exact rank. This closes the difference. Nothing else is needed; a corollary with `funDimOn` would only be nicer to cite.

## 2. Definitions: all match the note, none vacuous

- chi0, rowsEq, tangent0 (= n Z - (⟨nZ,n⟩/d) n), Rad0, symDim, NonzeroFrom, flatLHS, FlatAt: match.
- GoodAt: matches. (b) asks ker ⊆ Rad; the other inclusion is automatic where no row vanishes. Mathlib's derivative 0 at a bad point cannot satisfy (b).
- FreeFamily: more complete than the note, it also asks w_λ(h) ∈ W for large λ.
- FreeCount: matches the count after the repair. U is open, dense in O, and invariant under positive factors of the rows. The F needed in the step exists: on a ray where the equation has no solution take F = 0.
- BlockData: `out_open` is now up to positive factors in case (0), exact in case (n). `injective` and `count` for some λ > 0 is what `exists_finrank_iInf_ker_le` takes. The hypotheses can be met: the count and the free families are proved without `sorry`.
- offWeights, dotAttention, coordValues, dotTanh, scaledUnits, dotGelu, outGated, dotGated: match; I redid the derivatives by hand.
- freeCount_swiglu, freeCount_geglu: `2 ≤ e.rank` is the note's "not all parallel".
- KeepsEqualRows: matches "independent numbers vanish"; proved for the final networks.
- Docstrings: the note has equations (1) to (6). Step.lean says "inequality (4)", it is (2). CountAttention.lean says "(5) to (8) and (10)", it is (3) to (6). "(16)" in Good.lean is the dimension paper's number; the note's is (1).

## 3. The note: every step true, four places to repair

Checked by hand: the end, last hidden state, the three lemmas, the row formula, (star), rho_i = 0, c constant, one head, L1 to L3, the four MLP cases.
Numbers: 36 networks (random weights, one seed each): 26 skipless with L ≤ 2, both cases, all kinds of block; 10 residual with L = 1, ε = 0. All 36 have the predicted rank, with a clear gap.

1. Definition of a free family: it evaluates ψ_a at w_λ(χ(h)) without asking that this point lies in W. Add: "and w_λ(χ(h)) ∈ W for all h ∈ B and all large λ".
2. (L2) is garbled. Replace its first sentence by: "If ∑_j u_j ȧ_j modulo R·∑_j u_j a_j depends only on ∑_j u_j a_j, for u in an open set, then ȧ = aZ'".
3. Goodness (b), MLP blocks, case (0): invertibility of R diag(·) a is not enough, as a row orthogonal to n could be sent to a multiple of out. It is true for suitable entries: for tanh, large y supported on d units with independent read columns and write rows. In 12 numerical cases (d = 2, 3) the needed matrix was invertible.
4. The same place, gated blocks: the derivative is not R diag(·) a with a fixed R. Column j is s_j x_j c_j + z_j y_j e_j (s_j the derivative of the gate), and for SwiGLU s_j depends on y_j. For y → 0 and λ → ∞ it is dominated by the c_j, so the claim holds. Lean asks for the right statement (`BlockData.injective`).

## 4. The paper draft

| Place | Verdict |
|---|---|
| Theorem 5 | true, supported (inside the scope, which fixes one kind of MLP block and a token that attends to another) |
| Corollary 6 | true, supported |
| Discussion, "One case is not proved here" | content true; "One case" is too broad |
| Konda sentence | must change |
| Table 2, caption, star | true, supported |
| ε = 0 paragraph of Appendix B | true; Lean support incomplete for gated MLP-only networks with one token; one sentence is out of date |
| Masks paragraph, earlier-work paragraph | true |
| Proposition on the reduction inside the blocks, (iv) | true for the new cases; its proof uses only Theorem 5 |
| Sketch in C.5 | true except "a given input with equal tokens" (false for the zero input) |
| C.4, "continued to complex angles" | fine, no dangling reference |
| Lean file lists | incomplete |
| "Every proof is complete" (appendix on the formalization) | true once the proofs in work are complete |

### Required

R1. Discussion. "without normalization, an embedding and a readout" can be read as with an embedding and a readout. The equality there is also a different one: unmasked attention, one square value matrix in the place of W_V W_O, no E and D, so L - 1 changes of basis (their equation (40): d² + ∑ r_i(2d - r_i)). Replace the sentence by:

    For unmasked attention blocks with one head and one square value matrix, without normalization and without an embedding or a readout, \citet[Proposition~4.2]{konda2026identifiability} proves the corresponding equality before us, with the $L-1$ changes of basis between the blocks.

R2. ε = 0, one token, SwiGLU and GeGLU. Preferred: two Lean theorems for `Arch.gated` with `[Nonempty T]` and no mask (the data of the MLP blocks already allow it). Otherwise, in the ε = 0 paragraph:

    At depth, skipless networks attain their bound for $\varepsilon = 0$ in every case of equality of \cref{thm:skipless} (\cref{app:prf-skipless}). (In Lean, networks of SwiGLU or GeGLU blocks alone are treated on sequences of at least two tokens.)

In both cases put the two removed files back into the list of that paragraph:

    \texttt{EqualRows/Theorem.lean} for skipless networks at any depth, and \texttt{Depth/TanhZero.lean} and \texttt{Depth/GeluZero.lean} for $\tanh$ and GELU networks, also on one token;

R3. C.5, last sentence of the new text. Replace "and for $\varepsilon = 0$ because the weights ... full measure." by:

    and for $\varepsilon = 0$ because, near a fixed input whose tokens are equal and nonzero, the outputs are analytic in the weights and the input as long as no hidden state of this input has a zero row, and the weights with this property form a connected open set of full measure.

### Recommended

S1. Say the mask condition where it is missing.
- Contributions: "Proved for skipless networks with the same layers, when every token attends to itself and the attention has no position bias and no rotary embedding."
- End of Section 2: "... and of attention blocks in which every token attends to itself, without position biases and rotary embeddings, we prove ..."
- Discussion: "among them skipless transformers in which every token attends to itself and whose attention scores have no position bias and no rotary embedding."

S2. Discussion: "One case of \cref{thm:skipless} is not proved here." (Equality for ε = 0 in residual networks and with learned skips at depth is not proved either.)

S3. ε = 0 paragraph, "For one tanh, GELU, SwiGLU, GeGLU or attention block, the skip raises the functional dimension by at least d(d-1)/2 + 1": true but out of date. The skipless value is now known, the residual one is at most P - d(d-1)/2 - 1 - layer symmetries, and the gain is at least d(d-1)/2 + 1, so it is exact:

    For one $\tanh$, GELU, SwiGLU or GeGLU block, the skip raises the functional dimension by exactly $\dm(\dm-1)/2 + 1$. So it does for one attention block under the conditions of \cref{thm:skipless}, and by at least this number for the other attention blocks.

This follows from three Lean theorems (skipless value, residual upper bound, one-block gain), not from one. The residual ranks for L = 1 agree (10 of 10).

S4. C.5, title: "Attention blocks under pre-RMSNorm with $\varepsilon > 0$.", as the next title has ε = 0.

S5. C.5: "MLP blocks are treated alike, with a large factor $\lambda$ on their reads, and the factor $1/\lambda$ on their writes where the activation is not bounded."

S6. C.5, Lean list: add \lf{EqualRows/Separation.lean} (small terms), \lf{EqualRows/DataAttention.lean}, \lf{EqualRows/DataMlp.lean}, \lf{EqualRows/DataGated.lean} (the weights of the blocks) and \lf{EqualRows/Rank.lean} (from one choice of weights to almost all).

S7. The docstring numbers of part 2 and the four repairs of part 3.

## Not checked
The proofs that were in work, the ranks "150 of 150" of the note (only my 36), and the compiled PDF of the paper.
