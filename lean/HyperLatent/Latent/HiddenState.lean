import HyperLatent.Latent.Directions
import HyperLatent.Networks.Families
import SkipsLean.Dimension.FunDimFamily

/-!
# Hidden states without a skip that latent attention reads

Paper, Section 3 ("The layer reads few directions") and Appendix F ("Hidden states that MLA reads").
"Let a hidden state without a skip be written by a matrix `W_write` with `m` rows and, without
normalization, read by an MLA layer. The layer reads it through `W_read = [W_DKV | W_DQ | W_KR]`,
which has `r = d_c + d_c' + d_R` columns. The function depends on the two matrices only through
`W_write W_read`. […] So at least `m d + d r - m r = d² + (m - d)(d - r)` parameters are redundant,
where the change of basis alone gives `d²` […]."

* `funDimOf_add_le_of_product`: the general statement, for a write and a read that enter the
  outputs only through their product.
* `readStateFam`: any network around such a hidden state: `pre` stands for everything before the
  write, and `post` for everything after the numbers that the MLA layer writes.
* `funDimOf_readStateFam_add_le`: the bound.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

omit [Fintype dIn] in
/-- **Parameters that enter through a map `π` into a space `B`.** If the outputs are
`Q (π p) x` with `π` and `Q` differentiable, the functional dimension is at most `dim B`: by the
chain rule the range of the Jacobian on a batch is inside the range of that of `Q` at `π p`. -/
private theorem funDimOf_le_finrank_hs {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (Q : B → Matrix T dIn ℝ → Matrix T dOut ℝ) (hQ : ∀ x, Differentiable ℝ fun b => Q b x)
    {π : P → B} (hπ : Differentiable ℝ π) (p : P) :
    Skips.funDimOf (fun q x => Q (π q) x) p ≤ Module.finrank ℝ B := by
  unfold Skips.funDimOf
  refine csSup_le' ?_
  rintro r ⟨n, X, rfl⟩
  -- the chain rule on the batch `X`
  have hG : DifferentiableAt ℝ (fun b : B => fun i : Fin n => Q b (X i)) (π p) :=
    differentiableAt_pi.2 fun i => hQ (X i) (π p)
  have h : fderiv ℝ (fun q : P => fun i : Fin n => Q (π q) (X i)) p
      = (fderiv ℝ (fun b : B => fun i : Fin n => Q b (X i)) (π p)).comp (fderiv ℝ π p) :=
    fderiv_comp p hG (hπ p)
  rw [h]
  -- the range of the composition is inside the range of the Jacobian of `Q`
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    (LinearMap.finrank_range_le _)

/-- The product of two differentiable matrix-valued maps is differentiable. -/
private theorem differentiable_mul_hs {P a b c : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype a] [Fintype b] [Fintype c] {f : P → Matrix a b ℝ} {g : P → Matrix b c ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ fun q => f q * g q := by
  refine differentiable_pi.2 fun i => differentiable_pi.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun k _ =>
    (differentiable_pi.1 (differentiable_pi.1 hf i) k).fun_mul
      (differentiable_pi.1 (differentiable_pi.1 hg k) j)

set_option linter.unusedSectionVars false in
/-- **A write and a read that enter only through their product.** If the outputs depend on the
`m × d` matrix `W` and on the `d × r` matrix `R` only through `W R`, the functional dimension is at
most the number of parameters minus `m d + d r - m r`, at every point. -/
theorem funDimOf_add_le_of_product {Z m r : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [Fintype m] [Fintype r]
    (G : Z × Matrix m r ℝ → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hG : ∀ x, Differentiable ℝ fun q => G q x) (p : Z × Matrix m d ℝ × Matrix d r ℝ) :
    Skips.funDimOf (fun (q : Z × Matrix m d ℝ × Matrix d r ℝ) x => G (q.1, q.2.1 * q.2.2) x) p
        + (Fintype.card m * Fintype.card d + Fintype.card d * Fintype.card r)
      ≤ Module.finrank ℝ (Z × Matrix m d ℝ × Matrix d r ℝ)
        + Fintype.card m * Fintype.card r := by
  -- the parameters enter through `(z, W, R) ↦ (z, W R)`
  have hπ : Differentiable ℝ
      fun q : Z × Matrix m d ℝ × Matrix d r ℝ => (q.1, q.2.1 * q.2.2) :=
    differentiable_fst.prodMk (differentiable_mul_hs differentiable_snd.fst differentiable_snd.snd)
  have h := funDimOf_le_finrank_hs G hG hπ p
  -- count the parameters
  have h1 : Module.finrank ℝ (Z × Matrix m r ℝ)
      = Module.finrank ℝ Z + Fintype.card m * Fintype.card r := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one]
  have h2 : Module.finrank ℝ (Z × Matrix m d ℝ × Matrix d r ℝ) = Module.finrank ℝ Z
      + (Fintype.card m * Fintype.card d + Fintype.card d * Fintype.card r) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix, Module.finrank_matrix,
      Module.finrank_self, mul_one, mul_one]
  have h3 := h.trans_eq h1
  rw [h2]
  omega

variable {Z m H dh dc dq dR : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [Fintype m] [Fintype H] [Fintype dh] [Fintype dc] [Fintype dq]
  [Fintype dR]

/-- The matrices of an MLA layer that read a latent: `W_UQ,i`, `W_UK,i`, `W_UV,i` and `W_QR,i`. -/
abbrev MlaUp (H dh dc dq dR : Type) : Type :=
  (H → Matrix dq dh ℝ) × (H → Matrix dc dh ℝ) × (H → Matrix dc dh ℝ) × (H → Matrix dq dR ℝ)

/-- **A network with a hidden state `h = pre(z, x) W` that an MLA layer reads without a skip and
without a normalization.** The parameters are `z`, the weights of the rest of the network, the
matrices of the MLA layer that read a latent, the write `W` with `m` rows, and the matrices
`W_DKV`, `W_DQ` and `W_KR`, which read `h`. The maps `pre` (all that comes before the write) and
`post` (all that comes after the numbers that the MLA layer writes, its matrices `W_O,i` included)
are arbitrary. -/
noncomputable def readStateFam (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization)
    (pre : Z → Matrix T dIn ℝ → Matrix T m ℝ)
    (post : Z → Matrix T dIn ℝ → Matrix T (H × dh) ℝ → Matrix T dOut ℝ)
    (q : (Z × MlaUp H dh dc dq dR) × Matrix m d ℝ × (Matrix d dc ℝ × Matrix d dq ℝ × Matrix d dR ℝ))
    (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  post q.1.1 x (mlaMap sees K ν ν'
    ((q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.1.2) : MlaIn d H dh dc dq dR) (pre q.1.1 x * q.2.1))

/-- The numbers that an MLA layer writes, as a function of the matrices `U` that read a latent and
of the three products `c.1 = v W_DKV`, `c.2.1 = v W_DQ` and `c.2.2 = v W_KR`. -/
private noncomputable def mlaOf_hs (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization) (U : MlaUp H dh dc dq dR)
    (c : Matrix T dc ℝ × Matrix T dq ℝ × Matrix T dR ℝ) : Matrix T (H × dh) ℝ :=
  Matrix.of fun t p => ∑ s, Skips.attnWeights sees (Matrix.of fun t s =>
      (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
        ((ν'.map c.2.1 * U.1 p.1) t ⬝ᵥ (ν.map c.1 * U.2.1 p.1) s
          + (ν'.map c.2.1 * U.2.2.2 p.1) t ⬝ᵥ (K t s *ᵥ c.2.2 s))) t s
    * (ν.map c.1 * U.2.2.1 p.1) s p.2

omit [Fintype H] in
/-- The layer sees `v = A W` only through `A (W W_DKV)`, `A (W W_DQ)` and `A (W W_KR)`. -/
private theorem mlaMap_mul_hs (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization) (U : MlaUp H dh dc dq dR)
    (A : Matrix T m ℝ) (W : Matrix m d ℝ) (P : Matrix d dc ℝ) (S : Matrix d dq ℝ)
    (Y : Matrix d dR ℝ) :
    mlaMap sees K ν ν' ((P, S, Y, U) : MlaIn d H dh dc dq dR) (A * W)
      = mlaOf_hs sees K ν ν' U (A * (W * P), A * (W * S), A * (W * Y)) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rfl

/-- **The numbers that the layer writes are analytic** in the matrices that read a latent and in
the three products together. -/
private theorem analyticOnNhd_mlaOf_hs (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos) :
    AnalyticOnNhd ℝ (fun p : MlaUp H dh dc dq dR × (Matrix T dc ℝ × Matrix T dq ℝ × Matrix T dR ℝ)
      => mlaOf_hs sees K ν ν' p.1 p.2) Set.univ := by
  -- the matrices that read a latent
  have hU := analyticOnNhd_fst (𝕜 := ℝ) (E := MlaUp H dh dc dq dR)
    (F := Matrix T dc ℝ × Matrix T dq ℝ × Matrix T dR ℝ) (t := Set.univ)
  have hU2 := analyticOnNhd_snd_mlh hU
  have hU3 := analyticOnNhd_snd_mlh hU2
  have hUQ := analyticOnNhd_pi_iff.1 (analyticOnNhd_fst_mlh hU)
  have hUK := analyticOnNhd_pi_iff.1 (analyticOnNhd_fst_mlh hU2)
  have hUV := analyticOnNhd_pi_iff.1 (analyticOnNhd_fst_mlh hU3)
  have hQR := analyticOnNhd_pi_iff.1 (analyticOnNhd_snd_mlh hU3)
  -- the two latents and the rotary keys
  have hc := analyticOnNhd_snd (𝕜 := ℝ) (E := MlaUp H dh dc dq dR)
    (F := Matrix T dc ℝ × Matrix T dq ℝ × Matrix T dR ℝ) (t := Set.univ)
  have hc2 := analyticOnNhd_snd_mlh hc
  have hC := (Normalization.analyticOnNhd_map (T := T) hν).comp (analyticOnNhd_fst_mlh hc)
    (Set.mapsTo_univ _ _)
  have hC' := (Normalization.analyticOnNhd_map (T := T) hν').comp (analyticOnNhd_fst_mlh hc2)
    (Set.mapsTo_univ _ _)
  have hY := analyticOnNhd_pi_iff.1 (analyticOnNhd_snd_mlh hc2)
  refine AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun p => ?_
  refine Finset.analyticOnNhd_fun_sum _ fun s _ => AnalyticOnNhd.mul ?_
    (analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 (analyticOnNhd_mul_mlh hC (hUV p.1)) s) p.2)
  -- the scores, then the softmax
  have hZ : AnalyticOnNhd ℝ (fun q : MlaUp H dh dc dq dR
        × (Matrix T dc ℝ × Matrix T dq ℝ × Matrix T dR ℝ) => (Matrix.of fun t s =>
      (Real.sqrt (Fintype.card dh + Fintype.card dR))⁻¹ *
        ((ν'.map q.2.2.1 * q.1.1 p.1) t ⬝ᵥ (ν.map q.2.1 * q.1.2.1 p.1) s
          + (ν'.map q.2.2.1 * q.1.2.2.2 p.1) t ⬝ᵥ (K t s *ᵥ q.2.2.2 s)) : Matrix T T ℝ))
      Set.univ := AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun s =>
    analyticOnNhd_const.mul ((analyticOnNhd_dotProduct_mlh
      (analyticOnNhd_pi_iff.1 (analyticOnNhd_mul_mlh hC' (hUQ p.1)) t)
      (analyticOnNhd_pi_iff.1 (analyticOnNhd_mul_mlh hC (hUK p.1)) s)).add
      (analyticOnNhd_dotProduct_mlh
        (analyticOnNhd_pi_iff.1 (analyticOnNhd_mul_mlh hC' (hQR p.1)) t)
        (analyticOnNhd_mulVec_mlh analyticOnNhd_const (hY s))))
  have hA := (Skips.analyticOnNhd_attnWeights sees).comp hZ (Set.mapsTo_univ _ _)
  exact analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 hA t) s

/-- **`m d + d r - m r = d² + (m - d)(d - r)`** for `r ≤ d ≤ m`, without subtraction on the left. -/
private theorem count_hs {m d r : ℕ} (hr : r ≤ d) (hm : d ≤ m) :
    d ^ 2 + (m - d) * (d - r) + m * r = m * d + d * r := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring

/-- The dimension of three matrices with `a` rows and `dc`, `dq` and `dR` columns. -/
private theorem finrank_three_hs (a dc dq dR : Type) [Fintype a] [Fintype dc] [Fintype dq]
    [Fintype dR] : Module.finrank ℝ (Matrix a dc ℝ × Matrix a dq ℝ × Matrix a dR ℝ)
      = Fintype.card a * (Fintype.card dc + Fintype.card dq + Fintype.card dR) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix, Module.finrank_matrix,
    Module.finrank_matrix, Module.finrank_self]
  ring

set_option linter.unusedSectionVars false in
/-- **At least `d² + (m - d)(d - r)` parameters are redundant** at a hidden state without a skip
that is written by a matrix with `m ≥ d` rows and read, without normalization, by an MLA layer with
`r = d_c + d_c' + d_R ≤ d`. This holds at every point, for every network around the state. -/
theorem funDimOf_readStateFam_add_le (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) {ν ν' : Normalization} (hν : ν.Pos) (hν' : ν'.Pos)
    (pre : Z → Matrix T dIn ℝ → Matrix T m ℝ)
    (post : Z → Matrix T dIn ℝ → Matrix T (H × dh) ℝ → Matrix T dOut ℝ)
    (hpre : ∀ x, Differentiable ℝ fun z => pre z x)
    (hpost : ∀ x, Differentiable ℝ fun p : Z × Matrix T (H × dh) ℝ => post p.1 x p.2)
    (hr : Fintype.card dc + Fintype.card dq + Fintype.card dR ≤ Fintype.card d)
    (hm : Fintype.card d ≤ Fintype.card m)
    (p : (Z × MlaUp H dh dc dq dR) × Matrix m d ℝ
      × (Matrix d dc ℝ × Matrix d dq ℝ × Matrix d dR ℝ)) :
    Skips.funDimOf (readStateFam (dIn := dIn) sees K ν ν' pre post) p
        + (Fintype.card d ^ 2 + (Fintype.card m - Fintype.card d)
          * (Fintype.card d - (Fintype.card dc + Fintype.card dq + Fintype.card dR)))
      ≤ Module.finrank ℝ ((Z × MlaUp H dh dc dq dR) × Matrix m d ℝ
          × (Matrix d dc ℝ × Matrix d dq ℝ × Matrix d dR ℝ)) := by
  -- the outputs as a function of the other weights and of `W W_DKV`, `W W_DQ` and `W W_KR`
  let Q : (Z × MlaUp H dh dc dq dR) × (Matrix m dc ℝ × Matrix m dq ℝ × Matrix m dR ℝ) →
      Matrix T dIn ℝ → Matrix T dOut ℝ := fun b x => post b.1.1 x (mlaOf_hs sees K ν ν' b.1.2
    (pre b.1.1 x * b.2.1, pre b.1.1 x * b.2.2.1, pre b.1.1 x * b.2.2.2))
  have hQ : ∀ x, Differentiable ℝ fun b => Q b x := by
    intro x
    have hA : Differentiable ℝ fun b : (Z × MlaUp H dh dc dq dR)
        × (Matrix m dc ℝ × Matrix m dq ℝ × Matrix m dR ℝ) => pre b.1.1 x :=
      (hpre x).comp differentiable_fst.fst
    have h1 : Differentiable ℝ fun b : (Z × MlaUp H dh dc dq dR)
        × (Matrix m dc ℝ × Matrix m dq ℝ × Matrix m dR ℝ) => b.2.1 := differentiable_snd.fst
    have h2 : Differentiable ℝ fun b : (Z × MlaUp H dh dc dq dR)
        × (Matrix m dc ℝ × Matrix m dq ℝ × Matrix m dR ℝ) => b.2.2.1 := differentiable_snd.snd.fst
    have h3 : Differentiable ℝ fun b : (Z × MlaUp H dh dc dq dR)
        × (Matrix m dc ℝ × Matrix m dq ℝ × Matrix m dR ℝ) => b.2.2.2 := differentiable_snd.snd.snd
    have hc := (differentiable_mul_hs hA h1).prodMk
      ((differentiable_mul_hs hA h2).prodMk (differentiable_mul_hs hA h3))
    have hM := (analyticOnNhd_mlaOf_hs (T := T) (H := H) (dh := dh) (dc := dc) (dq := dq)
      (dR := dR) sees K hν hν').differentiableOn
    have hM1 := (differentiableOn_univ.1 hM).comp (differentiable_fst.snd.prodMk hc)
    exact (hpost x).comp (differentiable_fst.fst.prodMk hM1)
  -- these products are differentiable in the parameters
  have hW : Differentiable ℝ fun q : (Z × MlaUp H dh dc dq dR) × Matrix m d ℝ
      × (Matrix d dc ℝ × Matrix d dq ℝ × Matrix d dR ℝ) => q.2.1 := differentiable_snd.fst
  have hP : Differentiable ℝ fun q : (Z × MlaUp H dh dc dq dR) × Matrix m d ℝ
      × (Matrix d dc ℝ × Matrix d dq ℝ × Matrix d dR ℝ) => q.2.2.1 :=
    differentiable_snd.snd.fst
  have hS : Differentiable ℝ fun q : (Z × MlaUp H dh dc dq dR) × Matrix m d ℝ
      × (Matrix d dc ℝ × Matrix d dq ℝ × Matrix d dR ℝ) => q.2.2.2.1 :=
    differentiable_snd.snd.snd.fst
  have hY : Differentiable ℝ fun q : (Z × MlaUp H dh dc dq dR) × Matrix m d ℝ
      × (Matrix d dc ℝ × Matrix d dq ℝ × Matrix d dR ℝ) => q.2.2.2.2 :=
    differentiable_snd.snd.snd.snd
  have hπ := differentiable_fst.prodMk ((differentiable_mul_hs hW hP).prodMk
    ((differentiable_mul_hs hW hS).prodMk (differentiable_mul_hs hW hY)))
  have hF : readStateFam (d := d) (dIn := dIn) sees K ν ν' pre post = fun q x =>
      Q (q.1, q.2.1 * q.2.2.1, q.2.1 * q.2.2.2.1, q.2.1 * q.2.2.2.2) x := by
    funext q x
    exact congrArg (post q.1.1 x) (mlaMap_mul_hs (d := d) sees K ν ν' q.1.2 (pre q.1.1 x) q.2.1
      q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  have h := funDimOf_le_finrank_hs Q hQ hπ p
  rw [← hF] at h
  -- count the parameters
  have h1 : Module.finrank ℝ ((Z × MlaUp H dh dc dq dR)
      × (Matrix m dc ℝ × Matrix m dq ℝ × Matrix m dR ℝ))
      = Module.finrank ℝ (Z × MlaUp H dh dc dq dR) + Fintype.card m
        * (Fintype.card dc + Fintype.card dq + Fintype.card dR) := by
    rw [Module.finrank_prod (M := Z × MlaUp H dh dc dq dR), finrank_three_hs]
  have h2 : Module.finrank ℝ ((Z × MlaUp H dh dc dq dR) × Matrix m d ℝ
      × (Matrix d dc ℝ × Matrix d dq ℝ × Matrix d dR ℝ))
      = Module.finrank ℝ (Z × MlaUp H dh dc dq dR) + (Fintype.card m * Fintype.card d
        + Fintype.card d * (Fintype.card dc + Fintype.card dq + Fintype.card dR)) := by
    rw [Module.finrank_prod (M := Z × MlaUp H dh dc dq dR),
      Module.finrank_prod (M := Matrix m d ℝ), finrank_three_hs, Module.finrank_matrix,
      Module.finrank_self, mul_one]
  have h3 := h.trans_eq h1
  have h4 := count_hs hr hm
  rw [h2, ← h4]
  omega

end HyperLatent
