# Independent verification of `SkipsLean/EqualRows/` (skipless transformers at depth, without normalization and for ε = 0)

Date: 22 December 2026. Lean 4.36.0, Mathlib v4.36.0. The 13 files of the
folder are those published with this report.

Nothing in the library was changed for this check. The scratch files named below (`Axioms.lean`,
`Instance.lean`, `Good.lean`, `Chain.lean`, `Meaning.lean`, `rank_check.py`, `rank_check_extra.py`) are
not part of the library. The remarks on the paper, on the note and on `STATEMENTS.md` were followed
before publication. The hypotheses that the proofs do not use (check 4) were left and are listed in
`STATEMENTS.md`. The version of the paper that this report quotes is a draft.

| Check | Verdict |
|---|---|
| 1. Soundness | PASS |
| 2. Meaning of the final statements | PASS WITH REMARK |
| 3. Vacuity | PASS |
| 4. The proof chain | PASS WITH REMARK |
| 5. The note | PASS WITH REMARK (no false step found; six steps need a sentence or a hypothesis) |
| 6. Independent numerical check | PASS (528 of 528 networks; 33 of them only in multiprecision) |

Remarks that need an action are collected at the end.

---

## 1. Soundness — PASS

**Forbidden words.** In the 13 files of `SkipsLean/EqualRows/` (13 996 lines) a search with word
boundaries finds

- `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`: 0;
- `instance`, `notation`, `macro`, `syntax`, `elab`, `attribute`, `@[...]`, `#eval`, `run_cmd`: 0;
- `set_option`: 1, `set_option maxHeartbeats 1000000 in` before one lemma of `Separation.lean`
  (a time limit, no effect on soundness);
- `open Classical in`: 6 (five private definitions of `FreeWeights.lean`, one of `Rank.lean`);
- `include hχ hf`: 2, in two sections of private helpers of `Step.lean`; the public theorems of that
  file take `hχ` and `hf` as explicit hypotheses.

In the whole library (all files that the final theorems import): no `sorry`, `axiom`, `unsafe`,
`opaque`, `notation`, `macro`, `syntax`; one `attribute [instance] Arch.fr Arch.fw` (the `Fintype`
fields of `Arch`); 24 instances, all of them the vector-space, norm and Borel structure of the
parameters and of the biases; 21 times `set_option backward.isDefEq.respectTransparency false in`
outside this folder (an elaboration option).

**Axioms.** `#print axioms`, run here (`Axioms.lean`), prints
`[propext, Classical.choice, Quot.sound]` for each of the following 45 declarations, and nothing else:

- the 8 skipless theorems `ae_funDim_attention_{tanh,gelu,swiglu,geglu}_skipless` and
  `…_skipless_rmsNorm_zero`;
- the 2 theorems for gated blocks alone, `ae_funDim_{swiglu,geglu}_skipless_rmsNorm_zero`;
- the 6 theorems `exists_ae_exists_batch_…` (four with attention, two for gated blocks alone);
- the 4 gains `ae_funDim_attention_{tanh,gelu,swiglu,geglu}_residual_eq_add`;
- `keepsEqualRows_attentionMlp`, `keepsEqualRows_attentionGated`;
- `goodAt_last`, `GoodAt.exists_setBlock`, `exists_goodAt_zero`,
  `FreeFamily.exists_finrank_iInf_ker_le`;
- `freeCount_attention`, `freeCount_tanh`, `freeCount_gelu`, `freeCount_swiglu`, `freeCount_geglu`;
- `freeFamily_attnWeights`, `freeFamily_tanh`, `freeFamily_sigmoid`, `freeFamily_gauss`;
- `nonempty_blockData_attention`, `…_tanh`, `…_gelu`, `…_swiglu`, `…_geglu`;
- `ae_finrank_le_funDim_of_goodAt`, `ae_finrank_le_funDim_of_goodAt_zero`,
  `exists_ae_exists_batch_of_goodAt_zero`;
- `eventually_eq_zero_of_sum_zpow_mul_exp`, `eventually_eq_zero_of_sum_zpow_mul_gauss`.

(`EqualRows/Theorem.lean` has 20 public final theorems besides the two `keepsEqualRows_…`; all are in
the list. Two of the four theorems for gated blocks alone are also among the six `exists_ae_exists_batch_…`.)

**Compiled library and sources.** `lake build SkipsLean --no-build` ends with
`All targets up-to-date (9066 jobs)`; the root module imports all 13 files. In addition each of the 13
files was elaborated again from its source with `lake env lean -DautoImplicit=false <file>` (no output
file is written): exit code 0 for all, no error, no `declaration uses sorry`.

The only messages are linter warnings about hypotheses that the proofs do not use (see check 4).

---

## 2. Meaning of the final statements — PASS WITH REMARK

### Definitions, unfolded to Mathlib

Checked by reading the sources and by `rfl`/`simp` examples (`Meaning.lean`, all accepted).

- `Arch T d L` (`Network/Defs.lean`): widths `r ℓ`, `w ℓ`, a map `f ℓ` per block and one map `χ`.
  `Params A dIn dOut`: `E : Matrix dIn d ℝ`, `read ℓ`, `write ℓ`, `D : Matrix d dOut ℝ`; no biases.
- `hidden A M θ x`: `h_0 = x E`, `h_{ℓ+1} = h_ℓ M_ℓ + f_ℓ(χ(h_ℓ) R_ℓ) V_ℓ`; `eval = χ(h_L) D`.
  The stream matrices: `(0 : Fin L → Matrix d d ℝ)` is the zero matrix at every block (no skip), and
  `(1 : Fin L → Matrix d d ℝ) ℓ` is the identity matrix (`Matrix.one`, not the matrix of ones), so
  `funDim A 0` is the skipless and `funDim A 1` the residual network. This is equation (1) of the
  paper's Appendix A.
- `Arch.attention` (`Network/Attention.lean`): read `[W_Q | W_K | W_V]` per head, scores
  `⟨q_t, k_s⟩ / √d_h`, `attnWeights sees`: softmax over the tokens `s` with `sees t s`, weight `0`
  elsewhere; write `W_O`. No bias on the scores, no rotary embedding. `sees t s` reads "token `t`
  attends to token `s`".
- `Arch.mlp σ χ hid`: `f M = M.map σ`. `Arch.gated σ χ hid`: read `[W_g | W_v]`,
  `f = σ(gate) · value`. `Arch.sum`: reads side by side, writes stacked, the output is the sum;
  `Arch.attentionMlp = (Arch.attention).sum (Arch.mlp)`, `Arch.attentionGated` likewise.
- `AttentionOrMlp d H dh hid` (`DepthMixed/Theorem.lean`): `|dh ℓ| ≤ d` for all `ℓ`, and for every
  block either `hid ℓ` is empty and `d ≤ |H ℓ|·|dh ℓ|` (an attention block), or `H ℓ` is empty and
  `d ≤ |hid ℓ|` (an MLP block). So every block is of one kind, in any order, with widths that may
  differ from block to block.
- `silu z = z / (1 + exp(−z))`; `gelu z = z · Φ(z)`, `Φ(z) = 1/2 + ∫_0^z φ`,
  `φ(t) = exp(−t²/2)/√(2π)`; SwiGLU is `Arch.gated silu`, GeGLU `Arch.gated gelu`.
- `rmsNorm ε h`: every row `v` goes to `(√(v·v/d + ε))⁻¹ • v`. For `ε = 0` this is `√d v/‖v‖` for
  `v ≠ 0`, and `0` for `v = 0` (division by zero is zero in Lean).
- `jacobianRank A S X θ = finrank (range (fderiv ℝ (evalBatch A S X) θ))` for a finite batch
  `X : Fin n → Matrix T dIn ℝ`, and `funDim A S θ = sSup` of these ranks over all `n` and `X`. The
  ranks are at most `P`, so the supremum is a maximum (`jacobianRank_le_funDim`). This is the paper's
  Definition "Functional dimension". `P` is `Module.finrank ℝ (Params …)`, which is
  `d_in d + ∑ d r_ℓ + ∑ w_ℓ d + d d_out` (`finrank_params`).
- `μ` is any measure with `[μ.IsAddHaarMeasure]` on the parameters, which carry their Borel σ-algebra
  (`Generic/Params.lean`); "`∀ᵐ θ ∂μ`" is "outside a set of Lebesgue measure zero".

### The statements

All final statements are written as `fd + (symmetries) = P`, so no truncated subtraction occurs, and
`d (d − 1) / 2` is an exact division.

- Case (n): `funDim (Arch.attentionMlp sees σ id H dh hid) 0 θ + ((L+1) d² + 2 ∑ H_ℓ d_{h,ℓ}²) = P`
  for almost every `θ`, `σ ∈ {tanh, gelu}`; with `Arch.attentionGated`, `σ ∈ {silu, gelu}`, the term
  `∑ |hid ℓ|` is added.
- Case (0): the same with `χ = rmsNorm 0` and `d(d−1)/2 + 1` in the place of `d²`.
- Hypotheses of all of them: `2 ≤ d`, `d ≤ d_in`, `d ≤ d_out`, `AttentionOrMlp`, `∀ t, sees t t`,
  and two tokens `t₁ ≠ t₂` with `sees t₂ t₁`.
- Gated blocks alone for ε = 0: `Arch.gated`, `[Nonempty T]`, `d ≤ |hid ℓ|`, no hypothesis on a mask.
- Gains: `funDim … 1 θ = funDim … 0 θ + L d²` for almost every `θ`, case (n), with one more hypothesis
  `0 < |dh ℓ|` for all `ℓ`.

**Against the note's Theorem 1.** The same statement, with the same hypotheses (`d_h ≤ d ≤ H d_h`,
`q ≥ d`, every token attends to itself, some token attends to another one, `d_in, d_out ≥ d ≥ 2`, no
biases, MLP blocks of one kind).

**Against the paper's Theorem 5 and Corollary 6.**

- The values agree: `g = d²` without normalization; for ε = 0 the paper's Appendix B ("RMSNorm with
  ε = 0") has `d(d−1)/2 + 1` in the place of `d(d−1)/2`, as Lean. (Theorem 5 itself is for ε > 0,
  which is the folder `DepthMixed/`.)
- No Lean hypothesis is stronger than the paper's. The paper's scope asks more: the same number `H`
  of heads in all attention blocks and `H d_h = d`; Lean has `d_h ≤ d ≤ H d_h` per block.
- No Lean hypothesis is missing from the paper. "Every token attends to itself" is in Theorem 5;
  "some token attends to another one", at least two tokens, `d_hidden ≥ d`, `d_in, d_out ≥ d ≥ 2`, no
  biases and "all MLP blocks of one kind" are in the scope paragraph of Appendix A.
- Two hypotheses of Lean concern only the encoding and exclude no network: for an MLP block the type
  `dh ℓ` is a dummy (the block has no head), and `AttentionOrMlp.width_head` and, in the four gains,
  `0 < |dh ℓ|` ask `1 ≤ |dh ℓ| ≤ d` for it. Any network of the paper is obtained with `dh ℓ` a
  one-element type at its MLP blocks.
- Corollary 6 without normalization ("exactly `L d²` in the cases of equality") is the four theorems
  `…_residual_eq_add`. For ε = 0 neither the paper nor Lean claims the exact gain for these networks
  (the paper claims it for GELU blocks alone, from another folder).

### The bridge for ε = 0 — correct, and it gives the paper's statement in both directions

The paper defines the network for ε = 0 only at inputs for which no hidden state has a zero row and
takes the functional dimension over these inputs; call it `fd_paper(θ)`. Lean's `rmsNorm 0` is total,
and `funDim` is over all batches.

- `fd_paper(θ) ≤ funDim(θ)` at every `θ`: at an admissible batch, all hidden states stay without zero
  rows for parameters near `θ`, the Lean network coincides there with the paper's network and is
  analytic, so `jacobianRank` is the paper's rank, and `jacobianRank ≤ funDim`.
- `≤`: at almost every `θ`, `funDim(θ) + r = P` by `ae_funDim_…_rmsNorm_zero` (its upper half is the
  bound for Lean's total network), hence `fd_paper(θ) ≤ P − r`.
- `≥`: `exists_ae_exists_batch_…` gives a row `ξ ≠ 0` such that for almost every `θ` and every
  neighbourhood `N` of the input with all tokens `ξ` there is a finite batch `X` in `N` with
  `hidden … θ (X i) j t ≠ 0` for all inputs `i`, all `j : Fin (L+1)` (every hidden state, the last one
  included) and all tokens `t`, and `jacobianRank … X θ + r = P`. So `fd_paper(θ) ≥ P − r`.

The null sets do not depend on the batch or on `N` (the quantifier `∀ N` is inside `∀ᵐ θ`), so
`fd_paper(θ) = P − r` for almost every `θ`. The six bridge theorems have exactly the hypotheses of the
corresponding `funDim` theorems. In their proof (`exists_batch_eqt`) the rank equality on the batch
is obtained from the lower bound of `Rank.lean` and from `jacobianRank ≤ funDim ≤ P − r`, as it should.

### Remarks on the paper's text (statements, not style)

1. **Section 2, last sentence.** "For networks of tanh, GELU, SwiGLU or GeGLU blocks and of attention
   blocks without position biases and rotary embeddings, we prove that beyond this only the
   symmetries inside the blocks can be removed (Theorem 5)." The equality of Theorem 5, and Lean, also
   need that every token attends to itself; the scope of Appendix A only asks that some token attends
   to itself and to another one. The sentence should carry the condition.
2. **Appendix B, "RMSNorm with ε = 0", Lean pointer.** "`EqualRows/Theorem.lean` for skipless networks
   at any depth": the theorems of this file with tanh or GELU blocks need two tokens. Networks of tanh
   blocks or of GELU blocks alone on sequences of one token are `Depth/TanhZero.lean` and
   `Depth/GeluZero.lean` (both exist and state the value for any nonempty `T`); they should be named
   there, as "every case of equality" includes them.
3. **Appendix C.5, last two paragraphs**, three inexact phrases:
   - "under any mask": the map `1v ↦ 1 v ∑ C_i` needs that every token attends to some token;
   - "A minor of the Jacobian on a batch is a polynomial in λ": for GELU, SwiGLU and GeGLU blocks the
     write is divided by λ, so it is a polynomial in λ and 1/λ; and what the proof uses is a minor of
     the linear system of the identity at finitely many hidden states before the block;
   - "MLP blocks are treated alike, with a large factor λ on their reads": for SwiGLU and GeGLU the
     factor is on the gate columns only, and for GELU, SwiGLU and GeGLU the write is divided by λ.

---

## 3. Vacuity — PASS

All of the following is checked in Lean (`Instance.lean`, `Good.lean`; every declaration there has only
the three standard axioms).

**The hypotheses are satisfiable together.**

- Instance 1: `T = Fin 2`, `d = d_in = d_out = Fin 2`, `L = 1`, one head of width 2, no hidden unit,
  no mask (`sees = fun _ _ => True`). All hypotheses of `ae_funDim_attention_tanh_skipless`,
  `…_skipless_rmsNorm_zero`, `exists_ae_exists_batch_attention_tanh_skipless_rmsNorm_zero` and
  `ae_funDim_attention_tanh_residual_eq_add` are discharged. With `finrank_params` the number of
  parameters is proved to be 24, and the theorems give, for almost every `θ`,
  `funDim = 8` without normalization and `funDim = 12` for ε = 0 (`I1.fd8`, `I1.fd12`).
- Instance 2: `T = Fin 3` with the causal mask (`sees t s := s ≤ t`), `d = Fin 2`, `d_in = Fin 3`,
  `L = 2`: an attention block with two heads of width 1, then a SwiGLU block with three hidden units.
  The four theorems for SwiGLU (case (n), case (0), the batch form, the gain) apply.
- Instance 3: two GeGLU blocks alone, one token, ε = 0: both theorems apply.

**The measure.** `μ := MeasureTheory.Measure.addHaar` on the parameters has
`IsAddHaarMeasure` by instance, and `μ Set.univ ≠ 0`. So "almost every" is not empty.

**`BlockData` is inhabited.** `nonempty_blockData_attention` applied to instance 1 gives
`Nonempty (BlockData (A z) 0 z (g + 8) O)` for both cases and every neighbourhood `O` of every `1 v'`,
`v' ≠ 0` (`blockData`). The fields `out_eq` and `dot_eq` of `BlockData` speak about `A.f k` itself and
about its derivative for all large `λ` and all `h` in an open set that contains `1 v`, so a value of
this structure cannot be built from degenerate data.

**`GoodAt` is neither vacuous nor trivial.** On instance 1 (case (n), `P = 24`):

- `good_16`: some `θ`, `v` have `GoodAt A' false θ 0 v 16`;
- `not_good_15`: no `θ`, `v` have `GoodAt A' false θ 0 v 15` (a good parameter with 15 would give
  `fd ≥ 9` almost everywhere, against the upper bound `fd ≤ 8`).

**`FreeCount` is neither trivially false nor trivially true.** It is proved for the five kinds of
block; and `blockData_sharp` shows that on instance 1 the attention block has no `BlockData` with
`g + 7` in the place of `g + 2 H d_h² = g + 8`. As the other fields do not mention the number, the
count cannot be lowered. In general: every number in the chain is tight, because the lower bound that
the chain produces meets an upper bound proved elsewhere.

**`FreeFamily` is not trivially true:** a constant family is not free (`not_free_const`).

---

## 4. The proof chain — PASS WITH REMARK

**The final theorems go through the intermediate statements.** A walk through the proof terms
(`Chain.lean`: all constants of the library that a declaration uses, directly or not, private helpers
included) gives:

| Final theorem | uses |
|---|---|
| `ae_funDim_attention_tanh_skipless` | `goodAt_last`, `GoodAt.exists_setBlock`, `exists_goodAt_zero`, `FreeFamily.exists_finrank_iInf_ker_le`, `ae_finrank_le_funDim_of_goodAt`, `nonempty_blockData_attention`, `nonempty_blockData_tanh`, `freeCount_attention`, `freeCount_tanh`, `freeFamily_attnWeights`, `freeFamily_tanh`, `eventually_eq_zero_of_sum_zpow_mul_exp`, and the upper bound `ae_funDim_add_le_skipless_attentionMlp` |
| `…_gelu_skipless`, `…_geglu_skipless` | the same with the GELU or GeGLU data and count, `freeFamily_gauss`, `eventually_eq_zero_of_sum_zpow_mul_gauss` |
| `…_swiglu_skipless` | the same with `nonempty_blockData_swiglu`, `freeCount_swiglu`, `freeFamily_sigmoid` |
| the four `…_skipless_rmsNorm_zero` | the same, with `ae_finrank_le_funDim_of_goodAt_zero` and `keepsEqualRows_…` in the place of `ae_finrank_le_funDim_of_goodAt` |
| gated blocks alone | `goodAt_last`, `GoodAt.exists_setBlock`, `exists_goodAt_zero`, the gated data and count; not the attention data |
| the six `exists_ae_exists_batch_…` | the chain, `exists_ae_exists_batch_of_goodAt_zero`, and the upper bound for ε = 0 |
| the four gains | the skipless theorem of the same kind and `ae_funDim_attention{Mlp,Gated}_residual_eq_add_of_skipless` |

Each `nonempty_blockData_…` uses its `freeCount_…`, its `freeFamily_…` and the separation lemma of its
kind; `GoodAt.exists_setBlock` uses `FreeFamily.exists_finrank_iInf_ker_le`.

**The arithmetic of `exists_goodAt_zero`** was read: the induction from the last hidden state keeps
`n + j·g + ∑_{ℓ < j} s_ℓ = (L+1) g + ∑ s_ℓ`, starts with `n = g` at `j = L` (from `goodAt_last`, with
a readout of rank `d`), and adds `g + s_k` at block `k`.

**Statements against their docstrings.** No statement is weaker than its docstring says. Where a
Lean statement differs from the note, it is in a direction that the proof can afford:

- `GoodAt.deriv` asks that the kernel of `𝐃𝓑_{>k}(h)` is contained in `Rad(h)` (the note: equal),
  frequently near `1 v`. As `fderiv` is `0` where a map is not differentiable, this field cannot hold
  at a point where the network after `h_k` fails to be differentiable.
- `BlockData.count` asks the count for one `λ > 0`; the five `freeCount_…` prove it for every `λ > 0`.
- `BlockData.out_open` asks that the outputs with free variables contain an open set (up to positive
  factors of the rows for ε = 0), not a neighbourhood of `1 v'`.
- `freeFamily_gauss` has a hypothesis that the note does not state: no rational combination of the
  matrices `c_j c_j^⊤` other than `0` is a multiple of the identity. It is needed (see check 5, R2).
- `freeFamily_tanh`, `freeFamily_sigmoid`, `freeFamily_gauss` ask `n c_j ≥ δ > 0` on `B` (the note:
  `v c_j ≠ 0`), and the read columns linearly independent over `ℚ`.

**Remarks.**

- Unused hypotheses, reported by the linter: `hd` in `GoodAt.exists_setBlock`; `hrefl`, `hv`, `hBc` in
  `freeCount_attention`; `hBc` in `freeCount_tanh`, `freeCount_gelu`, `freeCount_swiglu`,
  `freeCount_geglu`; the instance `[DecidableEq d]` in `freeFamily_tanh` and `freeFamily_sigmoid`,
  `[Fintype T]` in `freeCount_tanh`. They make these statements ask more than they need; the final
  theorems are not affected.
- The paragraph "Where Lean differs from the note" of `STATEMENTS.md` names three differences. The
  hypothesis of `freeFamily_gauss` on the matrices `c_j c_j^⊤` is a fourth (it is covered by "the
  weights of the MLP blocks are explicit", but it is a hypothesis of a public statement).

---

## 5. The note — PASS WITH REMARK

Every step was checked by hand. **No step was found false.** The computations were redone and agree:
the derivative `ñ = nZ − c(n) n`; the last hidden state; equation (3) for row `t` of `ẇ − out Z'`;
the comparison of coefficients in `τ` that gives (5) (with `μ(τ) = −c(a) − κτ`); the value at
`b = −a`; the four scalar equations for `a = √d e_p`, `b = √d e_q` and both cases `d_h < d`,
`d_h = d`; the case of one head (the even part in `b`); the conclusion (6); the dimension
`g + 2 d_h²` per head; the three formulas for `ẇ` (tanh, GELU, SwiGLU), in particular
`σ'(λz) = y + λ z y (1 − y)` and its form in `u_j = z_j y_j x_j`; (L1) to (L3); the Mills ratio
`Φ̄ = φ m`, the bound `|m| ≤ √(π/2)` on `Re z ≥ 0` and `m(−z) = √(2π) e^{z²/2} − m(z)`; the
invertibility of `S − 2C_i` (`3^i` is not a sum of other distinct powers of 3).

The following steps are true but need a sentence or a hypothesis.

**R1. Proposition "The end", "so `x η_E = 0`, because `d ≥ 2`".** Goodness (b) as stated gives only
points `h` arbitrarily close to `1 v`; if they all had rows parallel to `v`, one would only get that
the rows of `x η_E` are multiples of `v`. *Repair:* say that the set of `h` with
`ker 𝐃_h𝓑_{>k}(h) = Rad(h)` is open (the rank is lower semicontinuous, and `Rad(h)`, of constant
dimension, always lies in the kernel), so it contains two `h` with non-parallel rows `t`, for every
`t`. (In case (n) one `h` suffices.)

**R2. Lemma "The families are free", (ii).** The proof is one sentence, and the linear independence
over `ℚ` is not argued. What it needs of the read columns:
- tanh, SwiGLU: the `c_j` are linearly independent over `ℚ` (a rational relation between the numbers
  `|n_t c_j|` is, token by token, a linear form `n ↦ n ∑ κ_j s_j c_j` that is constant on an open part
  of the sphere, or zero on an open set of rows);
- GELU, GeGLU: a relation between the squares is, token by token, a quadratic form
  `n (∑ κ_j c_j c_j^⊤) n^⊤` that is constant on the sphere. In case (0) a constant need not be zero:
  it is zero only if no rational combination of the `c_j c_j^⊤` other than `0` is a multiple of `I`.
  In case (n) the `c_j c_j^⊤` have to be linearly independent over `ℚ`.

Both hold outside a null set, so the lemma is true as stated. But the proof of the step *chooses* the
read columns (`v c_j > 0`, spanning `ℝ^d`): it should say that they are also chosen outside this null
set, which is possible because the other conditions are open. The same for (i): the queries and keys
are generic in the sense that the `M_i`, `M_i^⊤` are linearly independent over `ℚ` (over `ℝ` they
cannot be when `2H > d²`).

**R3. Proof of the step, attention, "first for a dense set".** The set `U` on which
`ker 𝐃𝓑(h') = Rad(h')` is dense and open in the ball, but a preimage of a dense set need not be
dense. *Repair:* the complement of `U` lies in the zero set of an analytic function `γ` on the ball
(the minors), which in case (0) is invariant under positive factors of the rows; the outputs contain
an open set up to such factors, so `γ ∘ out` is an analytic function on the connected set `B × W`
that is not identically zero, and its zero set is nowhere dense. The same sentence is needed where the
MLP paragraphs compare "two `n` with the same `y`" (or the same `u`).

**R4. "Goodness (a) and (b) at `k`", (b).**
- The determinant that is multiplied to `Δ` must also see the network after the block: goodness (b)
  at `k` needs points `h` where the derivative of the block maps only `Rad(h)` into `Rad(out)` *and*
  where `out(h)` lies in the set `U` of R3. *Repair:* take a minor of the composed derivative
  `𝐃𝓑(out) ∘ 𝐃(block ∘ χ)(h)`, written with `w`; it is nonzero at some `(λ₀, h, w)` because both
  conditions hold on dense open sets of `(h, w)` (by R3 for the second). And for the chosen `λ` say
  that the set of good `h` is the complement of a zero set of an analytic function on the connected
  ball `B`, hence dense in `B`, hence arbitrarily close to `1 v`.
- "If some `d` hidden units have linearly independent read columns and write rows" is a further
  condition on the chosen weights of a tanh or GELU block (by Cauchy–Binet it is exactly what makes
  `det(R diag(δ) a)` a nonzero polynomial in `δ`); it should be in the list of choices.
- "`out M^{-1}` is not orthogonal to `n`, which holds for suitable free variables" and, for gated
  blocks, "the same holds for suitable free variables and `λ`" are stated without proof. They are
  true for generic choices (for `q = d` and invertible `R`, `a`:
  `⟨out M^{-1}, n⟩ = ∑_j (y_j/δ_j) (R^{-1} n^⊤)_j`), and Lean proves them for its explicit weights
  (`DataMlp.lean`, `DataGated.lean`).

**R5. (L1), third relation, the hint "let all `u_l` but two be `0`".** For
`∑_j (1 − u_j²) β_j a_j ∈ ℝ ∑_j u_j a_j` the terms of the other `l` do not vanish at `u_l = 0`.
*Repair:* first let `u → 0` along rays: `∑_j β_j a_j` is parallel to every `∑_j u_j a_j`, so it is
`0` as `d ≥ 2`; then the hint applies to `∑_j u_j² β_j a_j`.

**R6. SwiGLU and GeGLU, "At generic `n ⊥ e_j` …".** The identity
`(ẋ_j/x_j)(n) − (ẋ_j/x_j)(n') = (ẋ_l/x_l)(n) − (ẋ_l/x_l)(n')` is first known for `n, n'` near `v`,
where `x_j ≠ 0`. *Repair:* cleared of denominators it is a polynomial identity on the product of two
spheres, so it holds wherever the `x` do not vanish, and then `n` may approach a point of `e_j^⊥`.

Smaller points: "for every mask" in the setup means every mask in which each token attends to some
token; the proofs of the two separation lemmas are sketches (the tails of the power series need the
uniform bound that absolute convergence gives; the Phragmén–Lindelöf step is the standard statement
that a function of polynomial growth on the right half-plane that decays faster than every
exponential on the positive axis vanishes); in "The end", case (0), the zero sets are those of maps
defined on the open sets where the earlier hidden states do not vanish, removed one after the other,
and for a gated block the set where the row before the write vanishes is a finite union of such sets.

All of R1 to R6 are handled in the Lean proofs (the open good set and the composed derivative in
`Step.lean`, the explicit read columns with powers of a transcendental number in `DataMlp.lean`, the
hypothesis of `freeFamily_gauss`).

---

## 6. Independent numerical check — PASS

Script `rank_check.py` (numpy, scipy for `erf`, mpmath; run with `python3 -I rank_check.py`), written
for this check, with output `rank_check_output.txt`; second pass `rank_check_extra.py`.

**Method.** The network is implemented from the paper's equation (1) with stream matrices `0`. The
Jacobian in all parameters on a batch of random inputs is computed by the complex-step method (step
`10⁻³⁰`; exact to rounding for analytic maps; RMSNorm with ε = 0 is continued as
`v / √(∑ v_i²/d)`), its columns are normalized, and the singular values `s_1 ≥ s_2 ≥ …` are computed.
With `r` the value of the formula, a network *agrees in double precision* if the largest gap is after
`s_r`, `s_r/s_1 > 10⁻⁹`, `s_{r+1}/s_1 < 10⁻¹³`, and the rank is the same on three times as many
inputs. Otherwise the same Jacobian is recomputed with 150 digits (mpmath, complex step `10⁻¹⁰⁰`,
eigenvalues of the Gram matrix; noise floor about `10⁻⁷⁵`).

**Networks.** Three seeds, 176 networks each, 528 in all: weights and inputs standard normal;
`d ∈ {2, 3}`; `d_in, d_out ∈ {d, d+1}`; no mask or the causal mask; `T ∈ {2, 3}`;
heads `(H, d_h)` among `(1,2), (2,1), (2,2), (3,1)` for `d = 2` and `(1,3), (2,2), (3,1), (2,3)` for
`d = 3`; `q ∈ {d, d+1}` hidden units; the block sequences A, AA, AAA, and for each kind M of MLP block
AM, MA, AMA, MAM; and SwiGLU or GeGLU blocks alone for ε = 0 with one token, `L = 1, 2, 3`. By depth:
48 networks with `L = 1`, 240 with `L = 2`, 240 with `L = 3`. `P` ranges from 20 to 201.

**Number of inputs.** `n` with `n T d_out ≥ 3P` (16 to 128 inputs); for all networks decided in
double precision the rank on `3n` inputs is the same. For ε = 0 the smallest norm of a row of a hidden
state over all batches is `1.2·10⁻⁴`, so every input is one at which the network is defined.

**Result: 528 of 528 networks have the rank of the formula.**

| Case | Blocks | agree |
|---|---|---|
| no normalization | attention | 36 of 36 |
| no normalization | attention and tanh | 48 of 48 |
| no normalization | attention and GELU | 48 of 48 |
| no normalization | attention and SwiGLU | 48 of 48 |
| no normalization | attention and GeGLU | 48 of 48 |
| ε = 0 | attention | 36 of 36 |
| ε = 0 | attention and tanh | 48 of 48 |
| ε = 0 | attention and GELU | 48 of 48 |
| ε = 0 | attention and SwiGLU | 48 of 48 |
| ε = 0 | attention and GeGLU | 48 of 48 |
| ε = 0, one token | SwiGLU or GeGLU alone | 72 of 72 |

**The gap.**

- 495 networks are decided in double precision: `s_r/s_1 ≥ 1.2·10⁻⁹`, `s_{r+1}/s_1 ≤ 3.3·10⁻¹⁴`; the
  median of `s_r/s_{r+1}` is `5·10¹¹`, the smallest `3.5·10⁴`. All 228 networks without normalization
  are among them. The six networks with a gap below `10⁷` (all ε = 0, `d = 2`) were recomputed with
  300 digits: `s_r/s_1` is unchanged and `s_{r+1}/s_1 ≤ 10⁻¹¹⁶`.
- 33 networks, all for ε = 0 and 32 of them with `d = 2`, are not decided in double precision: there
  `s_r/s_1` lies between `1.8·10⁻⁵⁵` and `8.8·10⁻¹⁰`. With 150 digits all 33 agree:
  `s_{r+1}/s_1 ≤ 3.5·10⁻⁶⁵`, and `s_r/s_{r+1} ≥ 10¹⁵`. The six with the smallest `s_r/s_1` were
  recomputed with 300 digits: `s_r/s_1` is unchanged (`1.82·10⁻⁵⁵` for three SwiGLU blocks with
  `d = q = 2` and one token) and `s_{r+1}/s_1 ≤ 3·10⁻¹¹⁹`, so the gap is real.

**Conditioning.**

- *Without normalization the scale matters.* In a first run with unscaled standard normal weights the
  hidden states of one network with three blocks overflowed (a gated block squares the scale of its
  input, and attention saturates). The script therefore rescales the embedding and the write of every
  block so that every hidden state of the batch has root mean square 1; this is another random
  network of the same architecture. With it all gaps without normalization are above `10⁷`.
- *For ε = 0 and `d = 2` double precision is not enough in general.* A normalized row lies on a
  circle, so the outputs depend on each token through one angle, and the columns of the Jacobian are
  told apart only at high order: the singular values that are not zero reach down to `10⁻⁵⁵` of the
  largest. A rank read off in double precision with a fixed tolerance can come out too small for such
  networks.

**Negative controls** (`rank_check_extra.py`): outside the hypotheses the same script finds ranks
below the formula in 8 of 8 networks, in both cases: a mask in which no token attends to another one
(rank 18 against 39, 4 against 16, 28 against 54, 6 against 22), heads of total width `H d_h < d`
(20 against 23, 29 against 38), fewer than `d` hidden units (27 against 33, 39 against 48). So the
script can tell the formula from a wrong value.

---

## Remarks that need an action

1. **Paper, Section 2, last sentence:** add "in which every token attends to itself" (or "in the cases
   of equality of Theorem 5"); as written it claims the equality for every mask of the scope.
2. **Paper, Appendix B, ε = 0, Lean pointer:** name `Depth/TanhZero.lean` and `Depth/GeluZero.lean`
   for networks of tanh or GELU blocks alone; the theorems of `EqualRows/Theorem.lean` with these
   blocks need two tokens.
3. **Paper, Appendix C.5:** "under any mask" → every token attends to some token; "polynomial in λ" →
   in λ and 1/λ for GELU, SwiGLU, GeGLU; "a large factor λ on their reads" → on the gate columns for
   gated blocks, with the write divided by λ for GELU, SwiGLU and GeGLU.
4. **Note:** add the sentences of R1, R3, R5, R6; state in R2 what "outside a null set" means for the
   read columns (in case (0), for GELU and GeGLU: no rational combination of the `c_j c_j^⊤` is a
   multiple of `I`) and that the chosen read columns avoid it; in R4 use a minor of the composed
   derivative and add "some `d` hidden units have independent read columns and write rows" to the
   choices.
5. **`STATEMENTS.md`:** add the hypothesis of `freeFamily_gauss` to "Where Lean differs from the note".
6. **Numerical checks for ε = 0 with `d = 2`** (in the note's section "Checks", and wherever the paper
   reports ranks): say how the rank was read; in double precision 33 of 300 networks here are not
   decided, and need multiprecision.
7. **Optional, Lean:** remove the unused hypotheses listed in check 4.
