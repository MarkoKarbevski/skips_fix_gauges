# Reader audit 2: Lean statements written or changed after the first report

Read-only comparison by a reader who did not write the statements. Note:
the note "GELU networks: the two cases left open" (21 December 2026) (all of it; section numbers checked in
the built PDF beside it with `pdftotext`). Lean: `lean/SkipsLean/`,
files as they stood on disk at the times given below. Nothing was built or run; no file other than
this report was written. Conventions as in `lean-statement-audit-gelu-two-cases-2026-12-21.md` (Lean's `funDim` at `ε = 0` is that
of the total network; the note's own sense needs a batch inside `𝒪_X`).

Section and lemma numbers of the note, from the PDF: Lemma 2.1, 2.2; Lemma 3.1 (small writes),
3.2 (sphere), 3.3 (domain); subsections 2.1 to 2.5; Section 3 has ONE subsection, numbered
**3.1** ("Proof of Theorem B and Corollary C").

## Item 1. `Residual/DepthGeluRMSZeroBatch.lean` (read 15:47; file time 15:40)

### `exists_batch_ae_jacobianRank_gelu_residual_rmsNorm_zero`

(a) Note, Theorem B: "Let `d_in, d_out ≥ d_model ≥ 2`, and consider residual pre-RMSNorm networks
with `ε = 0` and without biases whose `L ≥ 1` blocks are GELU blocks of any widths. At generic
parameters the functional dimension is `P − d_model(d_model − 1)/2 − 1`." And its proof
(Section 3.1): "the Jacobian at `θ_τ` … has the rank `P − d_model(d_model − 1)/2 − 1` on a finite
batch `X` of nonzero inputs, with `θ_τ ∈ 𝒪_X`. A minor of this size is real-analytic on the
connected set `𝒪_X` and not zero at `θ_τ`, so with Lemma 3.3 the rank on `X` is at least this value
at almost every parameter. Where `E` has rank `d_model` it is at most this value on every batch."

(b) **FAITHFUL** (the lower bound of Theorem B in the note's own sense, with equality on the
batch). The statement is, symbol for symbol, the one proposed in point 1 of the first report:
`∃ n X, (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ, θ ∈ hiddenNonzeroRes gelu hid X (Fin.last L) ∧
jacobianRank (Arch.mlp gelu (rmsNorm 0) hid) 1 X θ + (card d * (card d − 1) / 2 + 1) = finrank Params`.
Why this is the note's sense: `𝒪_X` is open, and on it Lean's total network is the note's network,
so the `fderiv` in `jacobianRank` at `θ ∈ 𝒪_X` is the note's Jacobian. With
`ae_funDim_gelu_residual_rmsNorm_zero` (the note's functional dimension is at most Lean's `funDim`,
for the same reason) the two statements together are Theorem B as the note means it.

(c) Hypotheses not in the note: `[Nonempty T]` (at least one token; needed, and met by one token).
`L = 0` is allowed (the note: `L ≥ 1`); true there. Any widths, no `hhid`: as the note. `hdIn`,
`hdOut`, `hd` are the note's. All can be met.

Generic: `∀ᵐ θ ∂μ` for every `μ` with `[μ.IsAddHaarMeasure]`. The batch is chosen after `μ` in the
statement, but the proof takes it from `exists_batch_jacobianRank_gelu_residual_rmsNorm_zero`, which
does not see `μ` (and additive Haar measures on this space have the same null sets). Count:
`rank + (d(d−1)/2 + 1) = P`, no truncated subtraction, `d(d−1)` even.

The proof is on disk without `sorry` and uses the upper bound `ae_funDim_add_le_residual_rmsNorm_zero`
and `jacobianRank_le_funDim` for the equality (not compiled by me).

(d) Header and docstring.
- The quotation ("A minor of this size … on every batch.") agrees with the note word for word.
- **Wrong section number:** the header says "Section 3.4", and the proof comment at line 45 says
  "of Section 3.4". In the PDF this subsection is **3.1** (lemmas and subsections have separate
  counters). The same "Section 3.4" stands in the header of `Residual/DepthGeluRMSZero.lean`
  (line 17).
- "With the upper bound this is Theorem B in the note's own sense": correct. Docstring: accurate
  ("at least one token", "any widths", the rank `P − (d(d−1)/2 + 1)`).

## Item 2. `Residual/SmallWritesRMSZeroMlp.lean` (read 15:47 with two `sorry`, read again 15:51; file time 15:49)

Between my two readings the two `sorry` were replaced by proofs and private helpers were added
(`psiLin_l31`, `finrank_range_psiLin_le_l31`, `fderiv_map_apply_l31`, `blockSum_row_l31`,
`mem_range_psiLin_l31`). The header, the two definitions and the four statements are the same in
both readings, character for character. Statements only are judged; the proofs were not compiled.

### `Params.stackRead`, `Params.stackWrite`

(a) Note, Section 3: "Let `W = [W^1 | ⋯ | W^L]` and let `V` stack `V^1, …, V^L`, so that
`g(n) = σ(nW)V = ∑_ℓ σ(nW^ℓ)V^ℓ` is one wide block that holds all `Q = q_1 + ⋯ + q_L` hidden units."

(b) **FAITHFUL.** The hidden units of the wide block are `Σ ℓ, hid ℓ` (`Q = ∑ q_ℓ`).
`stackRead k (ℓ, j) = (θ.read ℓ) k j`: column `(ℓ, j)` of `W` is column `j` of `W^ℓ`.
`stackWrite (ℓ, j) k = (θ.write ℓ) j k`: row `(ℓ, j)` of `V` is row `j` of `V^ℓ`. With `Arch.mlp`
(`r = w = hid`, `f_ℓ M = M.map σ`) this gives `σ(nW)V = ∑_ℓ σ(nW^ℓ)V^ℓ`. They are taken at `θ`, not
at `θ_τ`, as in the note. They are the same matrices that the proof of Theorem B feeds to Lemma 3.2
(`Residual/DepthGeluRMSZero.lean`, lines 785 to 788, written out there).

(c), (d) Defined for any `σ`, `χ` (harmless). Docstrings accurate.

### The hypothesis `hV` (all four theorems)

`hV : ∀ ψW ψV, (∀ n, n ⬝ᵥ n = card d → ∃ m : ℝ, blockDirRow σ σ' θ.stackRead θ.stackWrite ψW ψV n = m • n) → ψW = 0 ∧ ψV = 0`.

Note: "For a direction `ψ = (ψ_W, ψ_V)` of its weights let
`𝐃_θ g(n) ψ = σ(nW) ψ_V + (σ'(nW) ⊙ nψ_W) V`, and let `𝒱(W, V)` be the space of the directions `ψ`
with `𝐃_θ g(n) ψ ∈ ℝ n` for every `n ∈ 𝕊`", with `𝕊 = {n : ‖n‖² = d_model}`.

**Exactly `𝒱(W, V) = {0}`.**
- `blockDirRow σ σ' W V ψW ψV n = (σ(n·c_j))_j ᵥ* ψV + (σ'(n·c_j) · (n·(ψW)_j))_j ᵥ* V`, with `c_j`
  and `(ψW)_j` the columns `j` (`Wᵀ j`, `ψWᵀ j`). This is the note's display, term by term.
- `σ'` is tied to `σ` by `hσ' : ∀ z, HasDerivAt σ (σ' z) z`; in the GELU forms `σ' = geluDeriv`,
  the derivative of `gelu` (`hasDerivAt_gelu`).
- `n ⬝ᵥ n = card d` is `n ∈ 𝕊`; `∃ m : ℝ, … = m • n` is `∈ ℝ n`; `ψW : d × Q`, `ψV : Q × d` are all
  directions of the weights of the wide block. The implication for all `ψ` is `𝒱 ⊆ {0}`.
- One row `n`, as in the note (which has one token).
- It is literally the conclusion of Lemma 3.2 (`eq_zero_of_blockDirRow_gelu_parallel`) at
  `W = θ.stackRead`, `V = θ.stackWrite`, so Lemma 3.2 can be passed to Lemma 3.1 without a bridge.

### "for all small `τ ≠ 0`"

`∀ᶠ τ in 𝓝[≠] (0 : ℝ), …`: there is a neighbourhood of `0` on which the claim holds at every
`τ ≠ 0`. Correct. In the two batch forms the batch `X` is chosen before `τ` (`∃ n X, … ∧ ∀ᶠ τ, …`):
one batch for all small `τ`, as in the note's proof ("Some finite batch `X` …", "for small `τ` the
network is defined on `X`"). `θ_τ` is `θ.smallWrites τ` (`E`, reads, `D` of `θ`; writes `τ • V^ℓ`):
the note's `θ_τ`.

### `d_in, d_out ≥ d_model`

Not hypotheses in Lean, and implied: `θ.E : Matrix dIn d ℝ` has rank at most `card dIn`, so
`hE : θ.E.rank = card d` gives `card d ≤ card dIn`; `θ.D : Matrix d dOut ℝ` has rank at most
`card dOut`, so `hD` gives `card d ≤ card dOut`. The note states them redundantly.

### `exists_batch_eventually_jacobianRank_smallWrites_gelu_rmsNorm_zero` (GELU, batch form)

(a) Lemma 3.1: "Let `d_model ≥ 2`, `d_in, d_out ≥ d_model`, let `E` and `D` have rank `d_model`, and
let the blocks have any weights `W^ℓ, V^ℓ`. For a number `τ` let `θ_τ` be the parameters with the
writes `τ V^ℓ` in the place of `V^ℓ`. If `𝒱(W, V) = {0}`, then for all small `τ ≠ 0` the residual
network has functional dimension `P − d_model(d_model − 1)/2 − 1` at `θ_τ`." And from its proof:
"Some finite batch `X` has `ker J_0` equal to the space of flat directions. If `𝒱(W, V) = {0}`, then
`rank J_0 = P − d_model(d_model − 1)/2 − 1`, and for small `τ ≠ 0`,
`rank J_τ = rank J_τS_τ ≥ rank J_0`. Conversely, on every batch `rank J_τ ≤ P − d_model(d_model − 1)/2 − 1`".

(b) **FAITHFUL**, in the note's own sense, DIFFERENT IN FORM from the lemma's sentence: it gives
one batch `X` of inputs without a zero row with `θ_τ ∈ 𝒪_X` and rank on `X` equal to the value, for
all small `τ ≠ 0`. This is the lemma's lower bound (note's `fd(θ_τ) ≥` the value), with the batch
uniform in `τ`, which the note's proof gives. The note's `fd(θ_τ) ≤` the value is not in this
statement by itself: it follows from the `funDim` form below (a batch in the domain has the same
Jacobian in Lean's total network, so the note's functional dimension is at most `funDim`). The two
forms together are Lemma 3.1.

(c) Hypotheses not in the note: `[Nonempty T]` (needed; one token meets it). No `hdIn`, `hdOut`
(implied). `L = 0` and empty blocks allowed (then `hV` holds trivially; the statement is true).
The hypotheses can be met for every `d ≥ 2`, every `d_in, d_out ≥ d` and all widths: `E = [I; 0]`,
`D = [I | 0]`, read columns `a_{ℓj} e_1` with distinct positive `a_{ℓj}` over all blocks, writes with
all rows `(1, …, 1)`; `hV` by Lemma 3.2 (this is `thetaB_tb` of `DepthGeluRMSZero.lean`). Not vacuous.

(d) Docstring accurate.

### `eventually_funDim_smallWrites_gelu_rmsNorm_zero` (GELU, `funDim` form)

(a) The same sentence of Lemma 3.1.

(b) **FAITHFUL for Lean's total network**: `∀ᶠ τ in 𝓝[≠] 0, funDim (θ_τ) + (d(d−1)/2 + 1) = P`.
Read against the note's own sense it is the upper bound; the lower bound in that sense is the batch
form.

(c) As above. (d) Docstring accurate; it says "`funDim`".

### `exists_batch_eventually_jacobianRank_smallWrites_mlp_rmsNorm_zero`, `eventually_funDim_smallWrites_mlp_rmsNorm_zero` (any `σ`)

(a) Lemma 3.1 and the remark after the proof of Theorem B: "Lemma 3.1 uses only the form
`h ↦ h + g(N_0(h))` of the blocks: for other MLP blocks with `ε = 0` it reduces the residual count
at any depth to `𝒱 = {0}`, or to `𝒱` equal to the symmetries inside the blocks."

(b) **STRONGER** (more general) than the lemma, which the note states for GELU (`σ` is GELU in the
note): `σ` is any real-analytic function, `σ'` its derivative; the GELU forms are the instances
`σ = gelu`, `σ' = geluDeriv` (and are proved as such). This is the first half of the remark
("reduces … to `𝒱 = {0}`"). The second half ("or to `𝒱` equal to the symmetries inside the
blocks") is not stated: with `hV` the count is the one of Lemma 3.1 only. True as stated: the note's
proof of Lemma 3.1 uses of `σ` only that it is continuously differentiable.

(c) Hypotheses not in the note: `hσ` (real-analytic; the note's proof needs less, the library's
rank lemma asks analytic blocks) and `hσ'` (no restriction: every analytic `σ` has `σ' = deriv σ`);
`[Nonempty T]`. For some `σ` the hypothesis `hV` cannot be met when there is a hidden unit (for
`σ = 0`, or `σ` linear, where the scaling `c_j ↦ s c_j`, `a_j ↦ a_j/s` gives a nonzero `ψ` in `𝒱`);
that is the content of the hypothesis, not vacuity: for `σ = gelu` it is met (above).

(d) Docstrings accurate.

### Header of the file

Compared word by word with the note (LaTeX to unicode):
- First quotation ("Let `W = [W^1 | ⋯ | W^L]` … for every `n ∈ 𝕊`."): agrees with the note,
  with the display formula set inline.
- Lemma 3.1 quotation, with its title "(Small writes, `ε = 0`)": agrees word for word.
- "Lemma 3.1 uses only the form `h ↦ h + g(N_0(h))` of the blocks": agrees (the note's sentence
  goes on after a colon; the quotation stops before it).
- Named declarations and files exist with these names:
  `eq_zero_of_blockDirRow_gelu_parallel` (`OneBlock/GeluSphereParallel.lean`),
  `exists_co_of_smallWritesLimitNorm_rmsNorm_zero` (`Residual/SmallWritesRMSZero.lean`),
  `exists_batch_eventually_smallWrites_rmsNorm_zero` (`Residual/DepthGeluRMSZero.lean`),
  `funDim_add_le_residual_rmsNorm_zero` (`Dimension/UpperBoundResidualRMSNormZero.lean`).
- "(with the upper bound on every batch, this is the lemma in the note's sense)": correct.
- "Not stated: the converse of Steps 1 and 2 and the dimension `d(d−1)/2 + 1 + dim 𝒱(W, V)` of the
  space of flat directions": correct.
- Header accurate; nothing to change. One could add that the docstrings leave "at least one token"
  unsaid (it is in the statements as `[Nonempty T]`).

Counts (all four): `… + (card d * (card d − 1) / 2 + 1) = finrank …` in `ℕ`; parses as
`(d·(d−1))/2 + 1`, exact. None of the four is an "at generic parameters" statement: they are at the
one point `θ_τ`, for all small `τ ≠ 0`.

## Item 3. `Residual/DepthGeluRMSZero.lean` (read 15:48; file time 15:45; no `sorry` on disk)

### `exists_batch_eventually_smallWrites_rmsNorm_zero` (now public)

Statement: for any architecture `A` with `A.χ = rmsNorm 0` and real-analytic block maps, any `θ` and
any subspace `V` that contains every `η` with `smallWritesLimitNorm A θ η x = 0` at all `x` with no
zero row of `x E`: `∃ n X, (∀ i t, (X i * θ.E) t ≠ 0) ∧ ∀ᶠ τ in 𝓝[≠] 0,
(∀ i k t, hidden A 1 (θ.smallWrites τ) (X i) k t ≠ 0) ∧ finrank Params ≤ jacobianRank A 1 X (θ.smallWrites τ) + finrank V`.

(a) Note, proof of Lemma 3.1: "Let `X` be a finite batch of inputs with `xE ≠ 0` … At `θ_τ` every
`h_ℓ = xE + O(τ)`, so for small `τ` the network is defined on `X`." and "The rank. Some finite batch
`X` has `ker J_0` equal to the space of flat directions. … for small `τ ≠ 0`,
`rank J_τ = rank J_τS_τ ≥ rank J_0`."

(b) **FAITHFUL** to "The rank" kept on one batch (lower bound), and it is the batch form asked for
in point 2 of the first report. More general than the note in two ways: any architecture with
analytic blocks (the note: MLP blocks), and any subspace `V` that contains the flat directions in
the place of the flat space itself (`P − dim V ≤ rank`; with `V` the flat space this is
`rank J_0 ≤ rank J_τ`). `smallWritesLimitNorm` is the note's `J_0`:
`𝐃N_0(xE)(x η_E + ∑_ℓ [𝐃f_ℓ(nW^ℓ)(nη_{W^ℓ}) V^ℓ + f_ℓ(nW^ℓ) η_{V^ℓ}]) D + N_0(xE) η_D`, `n = N_0(xE)`.
"Flat" is "at every input with no zero row of `xE`", the note's "at every input with `xE ≠ 0`".
The batch has no zero row of `x E` (the note's condition; it implies no zero row of `x`). Hidden
states: all `k = 0, …, L`, all rows. `𝓝[≠] 0` and the order `∃ X` before `∀ᶠ τ` are right. True by
the note's argument (the kernel of `J_0` on `X` lies in `V`; the rank is lower semicontinuous;
the hidden states are continuous in `τ`). The upper bound is not part of this statement.

(c) Hypotheses not in the note: none that restrict (`hf` analytic blocks, true for GELU). No rank
hypothesis on `E`, `D`, no `d ≥ 2`, no `[Nonempty T]`: none is needed for this half. `n = 0` is
possible when `V` is everything (harmless).

(d) Docstring: accurate ("rank at least `P − dim V`", "no zero row of `x E`", "for all small
`τ ≠ 0`"). Two remarks on the surroundings, not errors of the statement:
- the file header's "Stated here: a parameter and a batch with this rank … and the theorem …" does
  not name this now public lemma; and the header of `Residual/SmallWritesRMSZero.lean` ("The rank"
  bullet) names only the `funDim` form. A pointer in one of the two would help a reader find it.
- `eventually_funDim_smallWrites_ge_rmsNorm_zero` (in `SmallWritesRMSZero.lean`) is now a corollary
  of this lemma by `jacobianRank_le_funDim`; the two carry the same proof twice. A matter of
  upkeep, not of meaning.

### Docstring of `exists_batch_jacobianRank_gelu_residual_rmsNorm_zero`

Now: "there are a finite batch `X` of inputs without a zero row and a parameter `θ ∈ 𝒪_X` … at which
the Jacobian on `X` has at least the rank `P − (d (d − 1)/2 + 1)` (with the upper bound, exactly
this rank)."

**Reads correctly.** The statement is `P ≤ jacobianRank X θ + (d(d−1)/2 + 1)` with
`θ ∈ hiddenNonzeroRes … (Fin.last L)` and `∀ i t, X i t ≠ 0`: "at least". The bracket is true of
any `θ ∈ 𝒪_X` (where `E` has rank `d` by `funDim_add_le_residual_rmsNorm_zero`; elsewhere in `𝒪_X`
because the rank cannot drop near `θ` and almost every nearby parameter has `E` of rank `d`), but
the statement itself does not record the equality; the bracket says so ("with the upper bound").
Statement unchanged from the first report: WEAKER in form than the note's sentence ("has the
rank"), enough for Theorem B.

Header of the file: quotations of Theorem B and of the proof agree with the note word for word.
"(Section 3.4 of the note)" should be "Section 3.1" (see item 1).

## Item 4. Header and docstring changes made from the first report (read 15:49; file times 15:40)

### `Depth/FrozenMlp.lean`, header quotation of `g°_k`

Now: "Let `𝓑°_{>k}` be the network after `h_k` with all gates frozen, at the active sets of `θ‡`
also when the weights move: `𝓑°_{>L}(h) = h D` and `𝓑°_{>k−1}(h) = 𝓑°_{>k}(g°_k(h))`, where
`g°_k(n) = ∑_{j ≤ d_model} (n c_j) a_j` with the columns and rows of the current weights. It is a
linear map of `h` and a polynomial in the weights."

**Reads correctly.** The sum is now `∑_{j ≤ d_model}`, as in the note (`\sum_{j\le\dm}(nc_j)a_j`);
the whole quotation agrees with the note word for word. Only difference: the note's sentence goes on
after "weights" with a semicolon ("; at `θ‡`, `𝓑°_{>k}(h) = λ^{L−k} hD`"), and the quotation closes
with a full stop there. "Section 2.1" is right (PDF: 2.1 "The parameters `θ‡`"). The second
quotation ("On the frozen ray from `h_k = t ξ` the input of block `ℓ > k` is `t λ^{ℓ−k−1} ξ`")
agrees with the note.

### `Residual/DomainZeroResidual.lean`, docstring of `isConnected_hiddenNonzeroRes`

Now: "**Lemma 3.3, "`𝒪_X` is […] connected"**, for `d ≥ 2` and a batch of inputs without a zero
row (openness: `isOpen_hiddenNonzeroRes`)."

**Reads correctly.** The statement is `IsConnected (hiddenNonzeroRes σ hid X (Fin.last L))` under
`hd`, `hX`: connectedness only; the omission is marked and openness is referred to its theorem. The
note: "Then `𝒪_X` is open and connected".

### `Residual/SmallWritesRMSZero.lean`, header

New sentence: "Not stated here: the converse of Steps 1 and 2 (that these directions are flat for
`J_0`) and the upper bound; with the upper bound of `Dimension/UpperBoundResidualRMSNormZero.lean`
the two parts give the equality of the lemma."

**Reads correctly**, and it is true: neither the converse ("Conversely every
`η = (E(Y + cI), ψ, −YD)` … is flat") nor "on every batch `rank J_τ ≤ …`" is in this file, and the
two parts with the upper bound (where `E` has rank `d`, `𝒱 = {0}`) give `funDim(θ_τ) = P − d(d−1)/2 − 1`.
Suggestion only: the equality is now stated, for MLP blocks, in
`Residual/SmallWritesRMSZeroMlp.lean`, and "The rank" on one batch in
`Residual/DepthGeluRMSZero.lean`; the header could name them. The other quotations of this header
("This is where `ε = 0` differs from `ε > 0`, which gives `𝐃_θ g(n) ψ = 0`", Lemma 3.1) agree with
the note.

## The two general checks

- **Generic.** Of the statements compared here only
  `exists_batch_ae_jacobianRank_gelu_residual_rmsNorm_zero` is "at generic parameters". It is
  `∀ᵐ θ ∂μ` for every `μ` with `[μ.IsAddHaarMeasure]`. The statements of Lemma 3.1 are at one point
  `θ_τ`, "for all small `τ ≠ 0`" = `∀ᶠ τ in 𝓝[≠] (0 : ℝ)`, as in the note. None is an existence
  statement in the place of a generic one, and none is on an open set only. (`ae_funDim_gelu_residual_rmsNorm_zero`,
  unchanged, was checked in the first report.)
- **Counts in `ℕ`.** `Fintype.card d * (Fintype.card d - 1) / 2 + 1` parses as `((d·(d−1))/2) + 1`;
  `d(d−1)` is even and `d ≥ 2`, so it is `d(d−1)/2 + 1` exactly. Equalities are written
  `rank + count = P` or `funDim + count = P`; the two lower bounds are written `P ≤ rank + count`
  and `P ≤ rank + finrank V`. No truncated subtraction anywhere.

## Points for the coordinator

1. **Wrong section number in two headers.** "Section 3.4" of the note does not exist: the proof of
   Theorem B is subsection **3.1** in the PDF. Places: `Residual/DepthGeluRMSZeroBatch.lean` header
   (line 6) and proof comment (line 45); `Residual/DepthGeluRMSZero.lean` header (line 17). (The
   first report did not catch the one in `DepthGeluRMSZero.lean`.) "Section 2.1" and "Section 2.4"
   in the other headers are right.
2. **No statement is false or vacuous; no hypothesis is unmeetable.** `hV` is exactly
   `𝒱(W, V) = {0}` for the wide block and is literally the conclusion of Lemma 3.2 at
   `θ.stackRead`, `θ.stackWrite`.
3. **Lemma 3.1 in the note's sense is the two forms together**: the batch form gives the lower bound
   in the note's sense (and the rank on `X`), the `funDim` form the upper bound. The header says
   this. The converse of Steps 1 and 2 and the dimension of the flat space remain unstated (the
   header says so).
4. **The general-`σ` forms are more general than the note's lemma** (any real-analytic `σ`); they
   cover the first half of the note's remark, not "or to `𝒱` equal to the symmetries inside the
   blocks".
5. Small, optional: name the now public `exists_batch_eventually_smallWrites_rmsNorm_zero` in the
   header of its file (or in the "The rank" bullet of `SmallWritesRMSZero.lean`); the `funDim` rank
   lemma there is now a corollary of it and repeats its proof; in `FrozenMlp.lean` the quotation
   ends with a full stop where the note has a semicolon.
6. `SmallWritesRMSZeroMlp.lean` changed while I read (proofs filled, statements unchanged). I did
   not compile anything: "no `sorry` on disk" is a text search, not a build.

## Summary table

| # | Statement | Verdict | One line |
|---|---|---|---|
| 1 | `exists_batch_ae_jacobianRank_gelu_residual_rmsNorm_zero` (Theorem B, batch in `𝒪_X`) | FAITHFUL | equals the first reader's proposal; `∀ᵐ`, every additive Haar measure; with the `funDim` theorem it is Theorem B in the note's sense |
| 1 | header of `DepthGeluRMSZeroBatch.lean` | accurate but for the number | quotation word for word; "Section 3.4" should be "Section 3.1" (also line 45) |
| 2 | `Params.stackRead`, `Params.stackWrite` | FAITHFUL | `W = [W^1 \| ⋯ \| W^L]`, `V` stacked, units `Σ ℓ, hid ℓ`, at `θ` |
| 2 | hypothesis `hV` | FAITHFUL | exactly `𝒱(W, V) = {0}`; `blockDirRow` is the note's `𝐃_θ g(n)ψ`; same form as Lemma 3.2's conclusion |
| 2 | `exists_batch_eventually_jacobianRank_smallWrites_gelu_rmsNorm_zero` | FAITHFUL (different in form) | one batch in `𝒪_X` for all small `τ ≠ 0`, rank equal to the value: the lemma's lower bound in the note's sense |
| 2 | `eventually_funDim_smallWrites_gelu_rmsNorm_zero` | FAITHFUL for the total network | `∀ᶠ τ in 𝓝[≠] 0`, `funDim + count = P`; the upper bound in the note's sense |
| 2 | `exists_batch_eventually_jacobianRank_smallWrites_mlp_rmsNorm_zero` | STRONGER (more general) | any real-analytic `σ` with derivative `σ'`; the note's remark, first half |
| 2 | `eventually_funDim_smallWrites_mlp_rmsNorm_zero` | STRONGER (more general) | same, for Lean's `funDim` |
| 2 | header of `SmallWritesRMSZeroMlp.lean` | accurate | three quotations word for word; named declarations exist; `d_in, d_out ≥ d` implied by the ranks |
| 3 | `exists_batch_eventually_smallWrites_rmsNorm_zero` | FAITHFUL (wider scope) | "The rank" on one batch, lower bound; any analytic architecture, any `V` containing the flat directions; docstring accurate |
| 3 | docstring of `exists_batch_jacobianRank_gelu_residual_rmsNorm_zero` | now correct | "at least the rank"; statement unchanged (WEAKER in form, enough for Theorem B) |
| 3 | header of `DepthGeluRMSZero.lean` | accurate but for the number | "Section 3.4" should be "Section 3.1"; does not name the now public rank lemma |
| 4 | `Depth/FrozenMlp.lean` header | now correct | `∑_{j ≤ d_model}`; quotation ends with a full stop where the note has a semicolon |
| 4 | `Residual/DomainZeroResidual.lean`, docstring of `isConnected_hiddenNonzeroRes` | now correct | "`𝒪_X` is […] connected", openness referred to its theorem |
| 4 | `Residual/SmallWritesRMSZero.lean` header | now correct | says the converse and the upper bound are not stated there; could point to the two new places |

Not done: no build, no `lake`, no axiom check (the absence of `sorry` is from reading the files, not from compiling); proofs were read only where named above (the proof of item 1, the two short proofs of the general-`σ` forms, the use of Lemma 3.2 in `DepthGeluRMSZero.lean`); the long proof of `exists_batch_eventually_smallWrites_rmsNorm_zero` was not checked line by line; quotations of the dimension paper and of the skips paper that the note does not repeat were not checked; `STATEMENTS.md` and README rows for these statements were not compared.

Late note (15:54 UTC): `Residual/DepthGeluRMSZero.lean` was saved again at 15:51:50, after my reading (one line shorter, 911 lines). I re-read its header and its three public statements with their docstrings at 15:54: unchanged from what is compared above (line numbers given above for that file may be off by one after the change). `SmallWritesRMSZeroMlp.lean` (15:49:37) and `DepthGeluRMSZeroBatch.lean` (15:40:51) were not saved again.
