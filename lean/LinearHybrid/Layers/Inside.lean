import LinearHybrid.HybridLayer
import LinearHybrid.Layers.Moves
import LinearHybrid.Layers.ReducedSoftmax
import LinearHybrid.Networks.Maps

/-!
# The maps inside the layers, all together

Paper, Appendix C, "Local identifiability": "The maps of this paper near the identity already give a
submanifold of this dimension. So no other weights near `θ` have the same function."

* `HybridLayer.Inside q q'`: the weights `q'` of a layer are the image of the weights `q` under the
  maps of Proposition 2 and Appendix A, all kinds of maps of the layer together. The maps one by one
  are in `Layers/Moves.lean`.
* `HybridLayer.changeReads`: all matrices and columns that act on the input, multiplied by a matrix
  from the left, as in equation (2).
* `HybridLayer.maps`: these maps keep the function of the layer, and at almost all weights those
  inside the layer give a surface whose dimension is that of the layer symmetries.
-/

namespace LinearHybrid

open Matrix Filter Topology HyperLatent
open scoped Matrix.Norms.Elementwise

/-! ### The maps on the parts of the weights -/

/-- The rows of a write divided by the numbers `g`. -/
noncomputable def divRows {J K : Type*} (g : J → ℝ) (W : Matrix J K ℝ) : Matrix J K ℝ :=
  Matrix.of fun j k => W j k / g j

/-- The columns of `W↓`, which are the last columns of `W`, multiplied by `Y` from the right. -/
def mulFactor {ι C H F : Type*} [Fintype F] (Y : Matrix F F ℝ) (W : Matrix ι (C ⊕ H ⊕ F) ℝ) :
    Matrix ι (C ⊕ H ⊕ F) ℝ :=
  Matrix.of fun i => Sum.elim (fun ch => W i (.inl ch)) (Sum.elim (fun h => W i (.inr (.inl h)))
    fun x => ∑ y, W i (.inr (.inr y)) * Y y x)

/-- The two factors of a product `W↓ W↑`, multiplied by `Y` from the right and by `Y'` from the
left.
-/
def mulFactors {ι F J : Type*} [Fintype F] (Y Y' : Matrix F F ℝ) (W : Matrix ι F ℝ × Matrix F J ℝ) :
    Matrix ι F ℝ × Matrix F J ℝ := (W.1 * Y, Y' * W.2)

namespace HybridLayer

/-! ### The definitions -/

/-- **The weights `q'` are the image of the weights `q` under the maps inside the layer.**

* The channels of a convolution are multiplied by the numbers `a`, and their taps are divided by
  them. The output gains, or in Mamba-3 without output normalization and in gated softmax attention
  the columns of `W_V`, are multiplied by `g`, and the rows of the write that belong to them are
  divided by `g`.
* The two factors of a product of rank `r` are multiplied by `Y` and `Y' = Y⁻¹`. In Kimi K3 the
  number `a` of a head is multiplied by `μ`, and its biases and columns of `W↑` are divided by `μ`.
* In Mamba-3, the map (iv) with the diagonal matrix `M = Diag(m)` and the number `c` (`λ` in the
  paper), which divides `W_V` by `c`. Without output normalization the columns of `W_V` are then
  multiplied by `g`, so by `g/c` in all. In gated softmax attention `m` rescales the gains.
* Softmax attention without an output gate has changes of basis `P` of the queries and keys, which
  commute with the rotation, and `P'` of the values, in every head. In a SwiGLU or GeGLU layer the
  second column of a hidden unit is multiplied by `g` and its row of the write is divided by it. -/
def Inside (T d : ℕ) : (κ : HybridLayer) → (κ.spec T d).Wt → (κ.spec T d).Wt → Prop
  | gatedDeltaNet H G _ dk dv _ _ _ _ _ => fun q q' =>
      ∃ (a : Chan (Fin G) (Fin H) (Fin dk) (Fin dv) → ℝ) (g : Fin dv → ℝ),
        (∀ ch, a ch ≠ 0) ∧ (∀ j, g j ≠ 0)
        ∧ q' = (((scaleCols a q.1.1.1,
              ((divTaps a q.1.1.2.1.1, q.1.1.2.1.2), fun j => g j * q.1.1.2.2 j)), q.1.2),
            divRows (fun hj : Fin H × Fin dv => g hj.2) q.2)
  | kimiLinear H _ dh r _ _ _ => fun q q' =>
      ∃ (a : Chan (Fin H) (Fin H) (Fin dh) (Fin dh) → ℝ) (g : Fin dh → ℝ)
        (Y Y' Z Z' : Matrix (Fin r) (Fin r) ℝ),
        (∀ ch, a ch ≠ 0) ∧ (∀ j, g j ≠ 0) ∧ Y * Y' = 1 ∧ Z * Z' = 1
        ∧ q' = (((mulFactor Y (scaleCols a q.1.1.1),
              ((divTaps a q.1.1.2.1.1,
                (q.1.1.2.1.2.1, q.1.1.2.1.2.2.1,
                  (Y' * q.1.1.2.1.2.2.2 : Matrix (Fin r) (Fin H × Fin dh) ℝ))),
                fun j => g j * q.1.1.2.2 j)),
              mulFactors Z Z' q.1.2),
            divRows (fun hj : Fin H × Fin dh => g hj.2) q.2)
  | kimiK3 H _ dh r _ _ _ => fun q q' =>
      ∃ (a : Chan (Fin H) (Fin H) (Fin dh) (Fin dh) → ℝ) (g : Fin dh → ℝ)
        (Y Y' : Matrix (Fin r) (Fin r) ℝ) (μ : Fin H → ℝ),
        (∀ ch, a ch ≠ 0) ∧ (∀ j, g j ≠ 0) ∧ Y * Y' = 1 ∧ (∀ h, μ h ≠ 0)
        ∧ q' = (((mulFactor Y (scaleCols a q.1.1.1),
              ((divTaps a q.1.1.2.1.1,
                (fun h => μ h * q.1.1.2.1.2.1 h, fun hj => q.1.1.2.1.2.2.1 hj / μ hj.1,
                  Matrix.of fun i hj => (Y' * q.1.1.2.1.2.2.2 : Matrix (Fin r) (Fin H × Fin dh) ℝ)
                    i hj / μ hj.1)),
                fun j => g j * q.1.1.2.2 j)), q.1.2),
            divRows (fun hj : Fin H × Fin dh => g hj.2) q.2)
  | mamba2 H G _ dk dv _ _ => fun q q' =>
      ∃ (a : Chan (Fin G) (Fin H) (Fin dk) (Fin dv) → ℝ) (g : Fin H × Fin dv → ℝ),
        (∀ ch, a ch ≠ 0) ∧ (∀ hj, g hj ≠ 0)
        ∧ q' = ((((scaleCols a q.1.1.1.1, (divTaps a q.1.1.1.2.1, q.1.1.1.2.2)), q.1.1.2),
            fun hj => g hj * q.1.2 hj), divRows g q.2)
  | mamba3 H p u dv _ _ => fun q q' =>
      ∃ (m : RotChan (Fin p) (Fin u) → ℝ) (c : ℝ) (g : Fin H × Fin dv → ℝ),
        (∀ l, m l ≠ 0) ∧ (∀ i, m (.inl (i, 0)) = m (.inl (i, 1))) ∧ c ≠ 0 ∧ (∀ hj, g hj ≠ 0)
        ∧ q' = (((scaleV (fun h j => g (h, j) * c⁻¹) q.1.1.1, scaleE m c q.1.1.2), q.1.2),
            divRows g q.2)
  | mamba3Norm H p u dv _ _ _ => fun q q' =>
      ∃ (m : RotChan (Fin p) (Fin u) → ℝ) (c : ℝ) (g : Fin H × Fin dv → ℝ),
        (∀ l, m l ≠ 0) ∧ (∀ i, m (.inl (i, 0)) = m (.inl (i, 1))) ∧ c ≠ 0 ∧ (∀ hj, g hj ≠ 0)
        ∧ q' = (((scaleV (fun _ _ => c⁻¹) q.1.1.1,
              (scaleE m c q.1.1.2.1, fun hj => g hj * q.1.1.2.2 hj)), q.1.2), divRows g q.2)
  | gatedSoftmax H G p u dv grp _ _ _ => fun q q' =>
      ∃ (m : RotChan (Fin p) (Fin u) → ℝ) (g : Fin G → Fin dv → ℝ),
        (∀ l, m l ≠ 0) ∧ (∀ i, m (.inl (i, 0)) = m (.inl (i, 1))) ∧ (∀ i j, g i j ≠ 0)
        ∧ q' = (((scaleValues g q.1.1.1,
              (fun l => q.1.1.2.1 l / m l, fun l => m l * q.1.1.2.2 l)), q.1.2),
            divRows (fun hj : Fin H × Fin dv => g (grp hj.1) hj.2) q.2)
  | softmax H p u ϑ => fun q q' =>
      ∃ P P' : Fin H → Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ,
        (∀ i, IsUnit (P i).det ∧ P i * rot ϑ = rot ϑ * P i ∧ IsUnit (P' i).det)
        ∧ q' = ((fun i => q.1.1 i * P i, fun i => q.1.2.1 i * ((P i)⁻¹)ᵀ,
            fun i => q.1.2.2 i * P' i),
          Matrix.of fun x k => ∑ l, (P' x.1)⁻¹ x.2 l * q.2 (x.1, l) k)
  | tanh _ => fun q q' => q' = q
  | gelu _ => fun q q' => q' = q
  | swiglu m => fun q q' => ∃ g : Fin m → ℝ, (∀ j, g j ≠ 0) ∧
      q' = ((q.1.1, (Matrix.of fun i j => g j * q.1.2 i j : Matrix (Fin d) (Fin m) ℝ)),
        divRows g q.2)
  | geglu m => fun q q' => ∃ g : Fin m → ℝ, (∀ j, g j ≠ 0) ∧
      q' = ((q.1.1, (Matrix.of fun i j => g j * q.1.2 i j : Matrix (Fin d) (Fin m) ℝ)),
        divRows g q.2)

/-- **All matrices and columns that act on the input, multiplied by `A` from the left,** as in the
change of basis (2), where `A = G⁻¹`. -/
def changeReads (T d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (κ : HybridLayer) → (κ.spec T d).In → (κ.spec T d).In
  | gatedDeltaNet .. => fun R => ((A * R.1.1, R.1.2), (A * R.2.1, R.2.2))
  | kimiLinear .. => fun R => ((A * R.1.1, R.1.2), (A * R.2.1, R.2.2))
  | kimiK3 .. => fun R => ((A * R.1.1, R.1.2), (A * R.2.1, R.2.2))
  | mamba2 .. => fun R => (((A * R.1.1.1, R.1.1.2), (A * R.1.2.1, R.1.2.2)), R.2)
  | mamba3 .. => fun R => ((A * R.1.1, R.1.2), (A * R.2.1, R.2.2))
  | mamba3Norm .. => fun R => ((A * R.1.1, R.1.2), (A * R.2.1, R.2.2))
  | gatedSoftmax .. => fun R => ((A * R.1.1, R.1.2), (A * R.2.1, R.2.2))
  | softmax .. => fun R => (fun i => A * R.1 i, fun i => A * R.2.1 i, fun i => A * R.2.2 i)
  | tanh m => fun R : Matrix (Fin d) (Fin m) ℝ => (A * R : Matrix (Fin d) (Fin m) ℝ)
  | gelu m => fun R : Matrix (Fin d) (Fin m) ℝ => (A * R : Matrix (Fin d) (Fin m) ℝ)
  | swiglu _ => fun R => (A * R.1, A * R.2)
  | geglu _ => fun R => (A * R.1, A * R.2)

/-! ### Helpers for the function of a layer -/

section Congruence

variable {T J D : Type} [Fintype T] [Fintype J] [Fintype D]

omit [Fintype T] [Fintype J] in
/-- A factor `A` of the reads of a memory is a factor of its input. -/
private theorem val_mul_left (K : Core T J) (A : Matrix D D ℝ) (θ : K.Wt D) (v : Matrix T D ℝ) :
    K.val (A * θ.1, θ.2) v = K.val θ (v * A) :=
  congrArg (fun Z => K.p Z θ.2) (Matrix.mul_assoc v A θ.1).symm

omit [Fintype T] [Fintype J] in
/-- A factor `A` of the reads of the output gates is a factor of the input. -/
private theorem col_mul_left (G : Gate J) (A : Matrix D D ℝ) (φ : G.Wt D) (v : Matrix T D ℝ) :
    v * G.col (A * φ.1, φ.2) = v * A * G.col φ := by
  show v * (A * φ.1 * G.up φ.2) = v * A * (φ.1 * G.up φ.2)
  rw [Matrix.mul_assoc A, Matrix.mul_assoc v]

omit [Fintype T] in
/-- The same for a layer with output gates. -/
private theorem gated_f_mul_left (K : Core T J) (G : Gate J) (a : Act) (A : Matrix D D ℝ)
    (R : (gated (d := D) K G a).In) (v : Matrix T D ℝ) :
    (gated K G a).f ((A * R.1.1, R.1.2), (A * R.2.1, R.2.2)) v = (gated K G a).f R (v * A) := by
  ext t j
  exact congrArg₂ (fun (X Y : Matrix T J ℝ) => a.fn (X t j) * Y t j) (col_mul_left G A R.2 v)
    (val_mul_left K A R.1 v)

omit [Fintype T] in
/-- The same for a layer with a normalization after the output gates. -/
private theorem gatedNorm_f_mul_left {B : Type} [DecidableEq B] (K : Core T J) (G : Gate J)
    (a : Act) (grp : J → B) (ε : B → ℝ) (A : Matrix D D ℝ)
    (R : (gatedNorm (d := D) K G a grp ε).In) (v : Matrix T D ℝ) :
    (gatedNorm K G a grp ε).f (((A * R.1.1.1, R.1.1.2), (A * R.1.2.1, R.1.2.2)), R.2) v
      = (gatedNorm K G a grp ε).f R (v * A) := by
  ext t j
  exact congrArg₂ (fun (X Y : Matrix T J ℝ) => R.2 j *
    rmsGroups grp ε (fun l => a.fn (X t l) * Y t l) j) (col_mul_left G A R.1.2 v)
      (val_mul_left K A R.1.1 v)

omit [Fintype T] in
/-- A layer with output gates only sees the numbers of its memory and the columns of its gates. -/
private theorem gated_out_congr {K : Core T J} {G : Gate J} {a : Act} {θ θ' : K.Wt D}
    {φ φ' : G.Wt D} {v : Matrix T D ℝ} (h1 : K.val θ' v = K.val θ v) (h2 : G.col φ' = G.col φ)
    (W : Matrix J D ℝ) : (gated K G a).out ((θ', φ'), W) v = (gated K G a).out ((θ, φ), W) v := by
  refine congrArg (fun F : Matrix T J ℝ => F * W) (Matrix.ext fun t j => ?_)
  exact congrArg₂ (fun (X : Matrix D J ℝ) (Y : Matrix T J ℝ) => a.fn ((v * X) t j) * Y t j) h2 h1

omit [Fintype T] in
/-- The same for a layer with a normalization after the output gates. -/
private theorem gatedNorm_out_congr {B : Type} [DecidableEq B] {K : Core T J} {G : Gate J} {a : Act}
    {grp : J → B} {ε : B → ℝ} {θ θ' : K.Wt D} {v : Matrix T D ℝ} (h1 : K.val θ' v = K.val θ v)
    (φ : G.Wt D) (γ : J → ℝ) (W : Matrix J D ℝ) :
    (gatedNorm K G a grp ε).out (((θ', φ), γ), W) v
      = (gatedNorm K G a grp ε).out (((θ, φ), γ), W) v := by
  refine congrArg (fun F : Matrix T J ℝ => F * W) (Matrix.ext fun t j => ?_)
  exact congrArg (fun (Y : Matrix T J ℝ) => γ j *
    rmsGroups grp ε (fun l => a.fn ((v * G.col φ) t l) * Y t l) j) h1

omit [Fintype T] in
/-- An output normalization with gains only sees the numbers of the memory. -/
private theorem normed_val_congr {B Γ : Type} [DecidableEq B] [Fintype Γ] {K : Core T J}
    {grp : J → B} {ε : B → ℝ} {gi : J → Γ} {W W' : Matrix D K.C ℝ} {e e' : K.E}
    {v : Matrix T D ℝ} (h : K.val (W', e') v = K.val (W, e) v) (γ : Γ → ℝ) :
    (K.normed grp ε gi).val (W', (e', γ)) v = (K.normed grp ε gi).val (W, (e, γ)) v :=
  Matrix.ext fun t j => congrArg (fun Y : Matrix T J ℝ => γ (gi j) * rmsGroups grp ε (Y t) j) h

omit [Fintype T] in
/-- **The maps of a layer with output gates after an output normalization:** the gains are
multiplied by `g` and the rows of the write divided by `g`, and the numbers of the memory and the
columns of the gates stay as they are. -/
private theorem normed_out_eq {B Γ : Type} [DecidableEq B] [Fintype Γ] {K : Core T J} {G : Gate J}
    {a : Act} {grp : J → B} {ε : B → ℝ} {gi : J → Γ} {g : Γ → ℝ} (hg : ∀ i, g i ≠ 0)
    {v : Matrix T D ℝ} (q : (gated (d := D) (K.normed grp ε gi) G a).Wt) {W' : Matrix D K.C ℝ}
    {e' : K.E} {φ' : G.Wt D} (h1 : K.val (W', e') v = K.val (q.1.1.1, q.1.1.2.1) v)
    (h2 : G.col φ' = G.col q.1.2) :
    (gated (K.normed grp ε gi) G a).out (((W', (e', fun i => g i * q.1.1.2.2 i)), φ'),
        divRows (fun j => g (gi j)) q.2) v = (gated (K.normed grp ε gi) G a).out q v :=
  (gated_scaleGains K G a grp ε gi hg (((W', (e', q.1.1.2.2)), φ'), q.2) v).trans
    (gated_out_congr (normed_val_congr h1 _) h2 _)

omit [Fintype T] in
/-- The same for a layer with a normalization after the output gates. -/
private theorem gatedNorm_out_eq {B : Type} [DecidableEq B] {K : Core T J} {G : Gate J} {a : Act}
    {grp : J → B} {ε : B → ℝ} {g : J → ℝ} (hg : ∀ i, g i ≠ 0) {v : Matrix T D ℝ}
    (q : (gatedNorm (d := D) K G a grp ε).Wt) {θ' : K.Wt D} (h1 : K.val θ' v = K.val q.1.1.1 v) :
    (gatedNorm K G a grp ε).out (((θ', q.1.1.2), fun j => g j * q.1.2 j), divRows g q.2) v
      = (gatedNorm K G a grp ε).out q v :=
  (gatedNorm_scaleGains K G a grp ε hg (((θ', q.1.1.2), q.1.2), q.2) v).trans
    (gatedNorm_out_congr h1 _ _ _)

end Congruence

/-- **A memory of Gated DeltaNet or Kimi Delta Attention:** the maps (i) of the channels and the
maps (iii) of the forget gates together. -/
private theorem deltaCore_moves {n c : ℕ} {G H K V D : Type} [Fintype G] [Fintype H] [Fintype K]
    [Fintype V] [Fintype D] [DecidableEq K] [DecidableEq V] {grp : H → G} {εq εk : G → ℝ}
    {F : Forget H K} {b : Chan G H K V → ℝ} (hb : ∀ ch, b ch ≠ 0) (Y : Matrix F.C F.C ℝ)
    (W : Matrix D (Chan G H K V ⊕ H ⊕ F.C) ℝ) (κ : Matrix (Fin c) (Chan G H K V) ℝ) {e e' : F.E}
    (hF : ∀ x, F.val ((Matrix.of fun i a => W i (.inr (.inr a)) : Matrix D F.C ℝ) * Y, e') x
      = F.val (Matrix.of fun i a => W i (.inr (.inr a)), e) x) (v : Matrix (Fin n) D ℝ) :
    (deltaCore n c V grp εq εk F).val (mulFactor Y (scaleCols b W), (divTaps b κ, e')) v
      = (deltaCore n c V grp εq εk F).val (W, (κ, e)) v :=
  (deltaCore_congr_forget (F := F) (W := scaleCols b W) (W' := mulFactor Y (scaleCols b W))
    (divTaps b κ) (fun _ _ => rfl) (fun _ _ => rfl) hF v).trans
      (deltaCore_scaleChannels (F := F) hb (W, (κ, e)) v)

/-- Two maps on the columns of `W_V` are one map. -/
private theorem scaleV_scaleV {ι H R U V : Type} (b b' : H → V → ℝ)
    (W : Matrix ι (Mamba3Col H R U V) ℝ) :
    scaleV b (scaleV b' W) = scaleV (fun h j => b h j * b' h j) W := by
  ext i c
  cases c
  case v h j => exact (mul_assoc _ _ _).symm
  all_goals rfl

/-- **Softmax attention without an output gate:** the changes of basis in the heads keep the
layer. -/
private theorem softmax_out_eq {T d H p u : ℕ} (ϑ : Fin p → ℝ)
    (q : (softmaxLayer T (Fin d) (Fin H) (Fin p) (Fin u) ϑ).Wt)
    {P P' : Fin H → Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ}
    (h : ∀ i, IsUnit (P i).det ∧ P i * rot ϑ = rot ϑ * P i ∧ IsUnit (P' i).det)
    (v : Matrix (Fin T) (Fin d) ℝ) :
    (softmaxLayer T (Fin d) (Fin H) (Fin p) (Fin u) ϑ).out
        ((fun i => q.1.1 i * P i, fun i => q.1.2.1 i * ((P i)⁻¹)ᵀ, fun i => q.1.2.2 i * P' i),
          Matrix.of fun x k => ∑ l, (P' x.1)⁻¹ x.2 l * q.2 (x.1, l) k) v
      = (softmaxLayer T (Fin d) (Fin H) (Fin p) (Fin u) ϑ).out q v := by
  ext t j
  let f := (softmaxLayer T (Fin d) (Fin H) (Fin p) (Fin u) ϑ).f q.1 v
  let X (i : Fin H) : Matrix (Fin T) (RotChan (Fin p) (Fin u)) ℝ := Matrix.of fun t k => f t (i, k)
  let Y (i : Fin H) : Matrix (RotChan (Fin p) (Fin u)) (Fin d) ℝ :=
    Matrix.of fun k j => q.2 (i, k) j
  -- the sum over the heads
  have h1 : ∀ i, (X i * P' i * ((P' i)⁻¹ * Y i)) t j = (X i * Y i) t j := fun i => by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (h i).2.2]
  have h2 : ∑ i, (X i * P' i * ((P' i)⁻¹ * Y i)) t j = ∑ i, (X i * Y i) t j :=
    Finset.sum_congr rfl fun i _ => h1 i
  refine Eq.trans ?_ (h2.trans ?_)
  · refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_)
    exact congrArg (· * ((P' i)⁻¹ * Y i) k j) (softmaxLayer_f_changeBasis ϑ q.1.1 q.1.2.1 q.1.2.2
      (fun i => ⟨(h i).1, (h i).2.1⟩) P' v t i k)
  · exact (Fintype.sum_prod_type fun x => f t x * q.2 x j).symm

/-- **SwiGLU and GeGLU:** the second column of a hidden unit is multiplied by `g`, and its row of
the write is divided by `g`. -/
private theorem gatedLayer_out_eq {T D K : Type} [Fintype D] [Fintype K] (σ : ℝ → ℝ) {g : K → ℝ}
    (hg : ∀ j, g j ≠ 0) (q : (gatedLayer T D σ K).Wt) (v : Matrix T D ℝ) :
    (gatedLayer T D σ K).out ((q.1.1, (Matrix.of fun i j => g j * q.1.2 i j : Matrix D K ℝ)),
      divRows g q.2) v = (gatedLayer T D σ K).out q v := by
  refine mul_scaled hg (fun t j => ?_) q.2
  have h1 : (v * (Matrix.of fun i j => g j * q.1.2 i j : Matrix D K ℝ)) t j
      = g j * (v * q.1.2) t j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  exact (congrArg (σ ((v * q.1.1) t j) * ·) h1).trans (mul_left_comm _ _ _)

/-- A factor `A` of the reads of softmax attention is a factor of its input. -/
private theorem softmax_f_mul_left {T d H p u : ℕ} (ϑ : Fin p → ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (R : (softmaxLayer T (Fin d) (Fin H) (Fin p) (Fin u) ϑ).In) (v : Matrix (Fin T) (Fin d) ℝ) :
    (softmaxLayer T (Fin d) (Fin H) (Fin p) (Fin u) ϑ).f
        (fun i => A * R.1 i, fun i => A * R.2.1 i, fun i => A * R.2.2 i) v
      = (softmaxLayer T (Fin d) (Fin H) (Fin p) (Fin u) ϑ).f R (v * A) := by
  have h1 : ∀ i, v * (A * R.1 i) = v * A * R.1 i := fun i => (Matrix.mul_assoc _ _ _).symm
  have h2 : ∀ i, v * (A * R.2.1 i) = v * A * R.2.1 i := fun i => (Matrix.mul_assoc _ _ _).symm
  have h3 : ∀ i, v * (A * R.2.2 i) = v * A * R.2.2 i := fun i => (Matrix.mul_assoc _ _ _).symm
  simp only [softmaxLayer, attentionLayer, attentionMap, h1, h2, h3]

/-! ### The function of every kind of layer -/

/-- The maps inside Gated DeltaNet keep the layer. -/
private theorem out_eq_gatedDeltaNet {T d H G c dk dv : ℕ} {grp : Fin H → Fin G} {a : Act}
    {εq εk : Fin G → ℝ}
    {ε : Fin H → ℝ}
    {q q' : ((HybridLayer.gatedDeltaNet H G c dk dv grp a εq εk ε).spec T d).Wt}
    (h : (HybridLayer.gatedDeltaNet H G c dk dv grp a εq εk ε).Inside T d q q')
    (v : Matrix (Fin T) (Fin d) ℝ) :
    ((HybridLayer.gatedDeltaNet H G c dk dv grp a εq εk ε).spec T d).out q' v
      = ((HybridLayer.gatedDeltaNet H G c dk dv grp a εq εk ε).spec T d).out q v := by
  obtain ⟨b, g, hb, hg, rfl⟩ := h
  exact normed_out_eq hg q (deltaCore_scaleChannels hb (q.1.1.1, q.1.1.2.1) v) rfl

/-- The maps inside Kimi Linear keep the layer. -/
private theorem out_eq_kimiLinear {T d H c dh r : ℕ} {εq εk ε : Fin H → ℝ}
    {q q' : ((HybridLayer.kimiLinear H c dh r εq εk ε).spec T d).Wt}
    (h : (HybridLayer.kimiLinear H c dh r εq εk ε).Inside T d q q') (v : Matrix (Fin T) (Fin d) ℝ) :
    ((HybridLayer.kimiLinear H c dh r εq εk ε).spec T d).out q' v
      = ((HybridLayer.kimiLinear H c dh r εq εk ε).spec T d).out q v := by
  obtain ⟨b, g, Y, Y', Z, Z', hb, hg, hY, hZ, rfl⟩ := h
  exact normed_out_eq hg q (deltaCore_moves (F := Forget.perChannel r (Fin H) (Fin dh)) hb Y
    q.1.1.1 q.1.1.2.1.1 (Forget.perChannel_changeFactors hY _ _ _ _) v)
      (Gate.lowRank_changeFactors hZ q.1.2.1 q.1.2.2)

/-- The maps inside Kimi K3 keep the layer. -/
private theorem out_eq_kimiK3 {T d H c dh r : ℕ} {εq εk ε : Fin H → ℝ}
    {q q' : ((HybridLayer.kimiK3 H c dh r εq εk ε).spec T d).Wt}
    (h : (HybridLayer.kimiK3 H c dh r εq εk ε).Inside T d q q') (v : Matrix (Fin T) (Fin d) ℝ) :
    ((HybridLayer.kimiK3 H c dh r εq εk ε).spec T d).out q' v
      = ((HybridLayer.kimiK3 H c dh r εq εk ε).spec T d).out q v := by
  obtain ⟨b, g, Y, Y', μ, hb, hg, hY, hμ, rfl⟩ := h
  exact normed_out_eq hg q (deltaCore_moves (F := Forget.bounded r (Fin H) (Fin dh)) hb Y
    q.1.1.1 q.1.1.2.1.1 (fun x => (Forget.bounded_scale hμ _ _ _ _ x).trans
      (Forget.bounded_changeFactors hY _ _ _ _ x)) v) rfl

/-- The maps inside Mamba-2 keep the layer. -/
private theorem out_eq_mamba2 {T d H G c dk dv : ℕ} {grp : Fin H → Fin G} {ε : Fin G → ℝ}
    {q q' : ((HybridLayer.mamba2 H G c dk dv grp ε).spec T d).Wt}
    (h : (HybridLayer.mamba2 H G c dk dv grp ε).Inside T d q q') (v : Matrix (Fin T) (Fin d) ℝ) :
    ((HybridLayer.mamba2 H G c dk dv grp ε).spec T d).out q' v
      = ((HybridLayer.mamba2 H G c dk dv grp ε).spec T d).out q v := by
  obtain ⟨b, g, hb, hg, rfl⟩ := h
  exact gatedNorm_out_eq hg q (mamba2Core_scaleChannels hb q.1.1.1 v)

/-- The maps inside Mamba-3 without output normalization keep the layer. -/
private theorem out_eq_mamba3 {T d H p u dv : ℕ} {εq εk : ℝ}
    {q q' : ((HybridLayer.mamba3 H p u dv εq εk).spec T d).Wt}
    (h : (HybridLayer.mamba3 H p u dv εq εk).Inside T d q q') (v : Matrix (Fin T) (Fin d) ℝ) :
    ((HybridLayer.mamba3 H p u dv εq εk).spec T d).out q' v
      = ((HybridLayer.mamba3 H p u dv εq εk).spec T d).out q v := by
  obtain ⟨m, c, g, hm, hm', hc, hg, rfl⟩ := h
  have h1 : scaleV (fun h j => g (h, j) * c⁻¹) q.1.1.1
      = scaleV (fun h j => g (h, j)) (scaleV (fun _ _ => c⁻¹) q.1.1.1) :=
    (scaleV_scaleV _ _ _).symm
  rw [h1]
  refine (mamba3_scaleValues _ _ (fun h j => hg (h, j))
    (((scaleV (fun _ _ => c⁻¹) q.1.1.1, scaleE m c q.1.1.2), q.1.2), q.2) v).trans ?_
  exact gated_out_congr (mamba3Core_scaleGains hm hm' hc q.1.1 v) rfl _

/-- The maps inside Mamba-3 with output normalization keep the layer. -/
private theorem out_eq_mamba3Norm {T d H p u dv : ℕ} {εq εk : ℝ} {ε : Fin H → ℝ}
    {q q' : ((HybridLayer.mamba3Norm H p u dv εq εk ε).spec T d).Wt}
    (h : (HybridLayer.mamba3Norm H p u dv εq εk ε).Inside T d q q') (v : Matrix (Fin T) (Fin d) ℝ) :
    ((HybridLayer.mamba3Norm H p u dv εq εk ε).spec T d).out q' v
      = ((HybridLayer.mamba3Norm H p u dv εq εk ε).spec T d).out q v := by
  obtain ⟨m, c, g, hm, hm', hc, hg, rfl⟩ := h
  exact normed_out_eq hg q (mamba3Core_scaleGains hm hm' hc (q.1.1.1, q.1.1.2.1) v) rfl

/-- The maps inside softmax attention with an output gate keep the layer. -/
private theorem out_eq_gatedSoftmax {T d H G p u dv : ℕ} {grp : Fin H → Fin G} {ϑ : Fin p → ℝ}
    {εq : Fin H → ℝ}
    {εk : Fin G → ℝ}
    {q q' : ((HybridLayer.gatedSoftmax H G p u dv grp ϑ εq εk).spec T d).Wt}
    (h : (HybridLayer.gatedSoftmax H G p u dv grp ϑ εq εk).Inside T d q q')
    (v : Matrix (Fin T) (Fin d) ℝ) :
    ((HybridLayer.gatedSoftmax H G p u dv grp ϑ εq εk).spec T d).out q' v
      = ((HybridLayer.gatedSoftmax H G p u dv grp ϑ εq εk).spec T d).out q v := by
  obtain ⟨m, g, hm, hm', hg, rfl⟩ := h
  refine (gatedSoftmax_scaleValues _ _ hg (((q.1.1.1, (fun l => q.1.1.2.1 l / m l,
    fun l => m l * q.1.1.2.2 l)), q.1.2), q.2) v).trans ?_
  exact gated_out_congr (softmaxCore_scaleGains hm hm' q.1.1 v) rfl _

/-! ### Analytic maps -/

section AnalyticMaps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

/-- A product of analytic matrices is analytic. -/
private theorem analyticAt_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : X → Matrix m n ℝ} {g : X → Matrix n p ℝ} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun y => f y * g y) x :=
  Skips.analyticOnNhd_matrix_mul (s := {x}) (fun _ hy => hy ▸ hf) (fun _ hy => hy ▸ hg) x rfl

/-- The change of basis of weights with two kinds of reads, each with other parameters. -/
private theorem analyticAt_twoReads {D m n E F : Type} [Fintype D] [Fintype m] [Fintype n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : Matrix D D ℝ × (Matrix D m ℝ × E) × (Matrix D n ℝ × F)) :
    AnalyticAt ℝ (fun p : Matrix D D ℝ × (Matrix D m ℝ × E) × (Matrix D n ℝ × F) =>
      ((p.1 * p.2.1.1, p.2.1.2), (p.1 * p.2.2.1, p.2.2.2))) x := by
  have h1 := analyticAt_fst (𝕜 := ℝ) (p := x)
  have h2 := analyticAt_snd (𝕜 := ℝ) (p := x)
  have h3 := analyticAt_fst.comp h2
  have h4 := analyticAt_snd.comp h2
  exact ((analyticAt_mul h1 (analyticAt_fst.comp h3)).prod (analyticAt_snd.comp h3)).prod
    ((analyticAt_mul h1 (analyticAt_fst.comp h4)).prod (analyticAt_snd.comp h4))

end AnalyticMaps

/-! ### Helpers for the surfaces: analytic families of the maps -/

section Families

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

/-- Numbers `1 + l` are analytic if the numbers `l` are. -/
private theorem an_one_add {ι : Type*} [Fintype ι] {l : X → ι → ℝ} (h : AnalyticAt ℝ l x) :
    AnalyticAt ℝ (fun y i => 1 + l y i) x :=
  analyticAt_pi_iff.2 fun i => analyticAt_const.fun_add (analyticAt_pi_iff.1 h i)

/-- Fixed numbers multiplied by analytic ones. -/
private theorem an_gains {ι κ : Type*} [Fintype ι] [Fintype κ] {g : X → ι → ℝ}
    (h : AnalyticAt ℝ g x) (s : κ → ι) (γ : κ → ℝ) : AnalyticAt ℝ (fun y j => g y (s j) * γ j) x :=
  analyticAt_pi_iff.2 fun j => (analyticAt_pi_iff.1 h (s j)).fun_mul analyticAt_const

/-- Fixed numbers divided by analytic ones. -/
private theorem an_divs {ι κ : Type*} [Fintype ι] [Fintype κ] {g : X → ι → ℝ}
    (h : AnalyticAt ℝ g x) (h0 : ∀ i, g x i ≠ 0) (s : κ → ι) (γ : κ → ℝ) :
    AnalyticAt ℝ (fun y j => γ j / g y (s j)) x :=
  analyticAt_pi_iff.2 fun j => analyticAt_const.fun_div (analyticAt_pi_iff.1 h (s j)) (h0 _)

/-- Some of the analytic numbers, in any order. -/
private theorem an_comp {ι κ : Type*} [Fintype ι] [Fintype κ] {g : X → ι → ℝ}
    (h : AnalyticAt ℝ g x) (s : κ → ι) : AnalyticAt ℝ (fun y j => g y (s j)) x :=
  analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (s j)

/-- The maps (i) on the columns. -/
private theorem an_scaleCols {ι C K : Type*} [Fintype ι] [Fintype C] [Fintype K] {a : X → C → ℝ}
    (h : AnalyticAt ℝ a x) (W : Matrix ι (C ⊕ K) ℝ) :
    AnalyticAt ℝ (fun y => scaleCols (a y) W) x := by
  refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun c => ?_
  rcases c with ch | k
  · exact (analyticAt_pi_iff.1 h ch).fun_mul analyticAt_const
  · exact analyticAt_const

/-- The maps (i) on the taps. -/
private theorem an_divTaps {c : ℕ} {C : Type*} [Fintype C] {a : X → C → ℝ} (h : AnalyticAt ℝ a x)
    (h0 : ∀ ch, a x ch ≠ 0) (κ : Matrix (Fin c) C ℝ) : AnalyticAt ℝ (fun y => divTaps (a y) κ) x :=
  analyticAt_pi_iff.2 fun _ => an_divs h h0 id _

/-- The rows of the write divided by analytic numbers. -/
private theorem an_divRows {J K : Type*} [Fintype J] [Fintype K] {g : X → J → ℝ}
    (h : AnalyticAt ℝ g x) (h0 : ∀ j, g x j ≠ 0) (W : Matrix J K ℝ) :
    AnalyticAt ℝ (fun y => divRows (g y) W) x :=
  analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun _ =>
    analyticAt_const.fun_div (analyticAt_pi_iff.1 h j) (h0 j)

/-- The maps (iii) on `W↓`. -/
private theorem an_mulFactor {ι C H F : Type*} [Fintype ι] [Fintype C] [Fintype H] [Fintype F]
    {Y : X → Matrix F F ℝ} {W : X → Matrix ι (C ⊕ H ⊕ F) ℝ} (hY : AnalyticAt ℝ Y x)
    (hW : AnalyticAt ℝ W x) : AnalyticAt ℝ (fun y => mulFactor (Y y) (W y)) x := by
  have h1 : ∀ i c, AnalyticAt ℝ (fun y => W y i c) x := fun i c =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hW i) c
  refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun c => ?_
  rcases c with ch | h | f
  · exact h1 _ _
  · exact h1 _ _
  · exact Finset.analyticAt_fun_sum _ fun k _ => (h1 _ _).fun_mul
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hY k) f)

/-- The columns of `W_V` in Mamba-3 multiplied by analytic numbers. -/
private theorem an_scaleV {ι H R U V : Type} [Fintype ι] [Fintype H] [Fintype R] [Fintype U]
    [Fintype V] {b : X → H → V → ℝ} (h : ∀ i j, AnalyticAt ℝ (fun y => b y i j) x)
    (W : Matrix ι (Mamba3Col H R U V) ℝ) : AnalyticAt ℝ (fun y => scaleV (b y) W) x := by
  refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun c => ?_
  cases c
  case v h' j => exact (h h' j).fun_mul analyticAt_const
  all_goals exact analyticAt_const

/-- The columns of `W_V` in gated softmax attention multiplied by analytic numbers. -/
private theorem an_scaleValues {ι G H K V : Type} [Fintype ι] [Fintype G] [Fintype H] [Fintype K]
    [Fintype V] {b : X → G → V → ℝ} (h : ∀ i j, AnalyticAt ℝ (fun y => b y i j) x)
    (W : Matrix ι (SoftmaxCol G H K V) ℝ) : AnalyticAt ℝ (fun y => scaleValues (b y) W) x := by
  refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun c => ?_
  cases c
  case v h' j => exact (h h' j).fun_mul analyticAt_const
  all_goals exact analyticAt_const

/-- The maps (iv) on the gains, biases and numbers of Mamba-3. -/
private theorem an_scaleE {H R U : Type} [Fintype H] [Fintype R] [Fintype U]
    {a : X → RotChan R U → ℝ} {c : X → ℝ} (h : AnalyticAt ℝ a x) (h0 : ∀ l, a x l ≠ 0)
    (hc : AnalyticAt ℝ c x) (e : Mamba3Params H R U) :
    AnalyticAt ℝ (fun y => scaleE (a y) (c y) e) x := by
  have h1 : ∀ l, AnalyticAt ℝ (fun y => a y l) x := fun l => analyticAt_pi_iff.1 h l
  have h2 : ∀ l, AnalyticAt ℝ (fun y => c y * (a y l)⁻¹) x := fun l =>
    hc.fun_mul ((h1 l).fun_inv (h0 l))
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ (AnalyticAt.prod ?_ (AnalyticAt.prod ?_
    (AnalyticAt.prod analyticAt_const ?_))))
  · exact analyticAt_pi_iff.2 fun l => (h2 l).fun_mul analyticAt_const
  · exact analyticAt_pi_iff.2 fun l => (h1 l).fun_mul analyticAt_const
  · exact analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun l => (h2 l).fun_mul analyticAt_const
  · exact analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun l => (h1 l).fun_mul analyticAt_const
  · exact analyticAt_pi_iff.2 fun _ => hc.fun_mul analyticAt_const

/-- The determinant of a matrix of analytic functions is analytic. -/
private theorem an_det {m : Type*} [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ}
    (hg : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x) : AnalyticAt ℝ (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hg _ _)

/-- The inverse of an analytic matrix is analytic where the matrix is invertible: its entries are
`det(A)⁻¹` times determinants. -/
private theorem an_inv {m : Type*} [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ}
    (hg : AnalyticAt ℝ g x) (hx : IsUnit (g x).det) : AnalyticAt ℝ (fun y => (g y)⁻¹) x := by
  have hent : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x := fun a b =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hg a) b
  refine analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv,
    smul_eq_mul]
  refine ((an_det hent).inv hx.ne_zero).mul (an_det fun i j => ?_)
  -- the matrix of the adjugate entry: row `b` replaced by a unit row
  rcases eq_or_ne i b with rfl | h
  · simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne h]
    exact hent i j

/-- Near a point where analytic numbers are not zero they stay different from zero. -/
private theorem ev_ne {ι : Type*} [Fintype ι] {g : X → ι → ℝ} (h : AnalyticAt ℝ g x)
    (h0 : ∀ i, g x i ≠ 0) : ∀ᶠ y in 𝓝 x, ∀ i, g y i ≠ 0 :=
  eventually_all.2 fun i => (analyticAt_pi_iff.1 h i).continuousAt.eventually_ne (h0 i)

/-- Near a point where an analytic matrix is invertible it stays invertible. -/
private theorem ev_isUnit {m : Type*} [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ}
    (hg : AnalyticAt ℝ g x) (hx : IsUnit (g x).det) : ∀ᶠ y in 𝓝 x, IsUnit (g y).det :=
  ((an_det fun a b => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hg a) b).continuousAt.eventually_ne
    hx.ne_zero).mono fun _ h => isUnit_iff_ne_zero.2 h

/-- Near a point where an analytic number is not zero it stays different from zero. -/
private theorem ev_ne_one {g : X → ℝ} (h : AnalyticAt ℝ g x) (h0 : g x ≠ 0) :
    ∀ᶠ y in 𝓝 x, g y ≠ 0 := h.continuousAt.eventually_ne h0

end Families

/-! ### Helpers for the surfaces: the maps with all numbers equal to `1` -/

section Ones

/-- The factors `1 + m` at `m = 0`. -/
private theorem one_add_zero_ne {ι : Type*} (l : ι → ℝ) (h : ∀ i, l i = 0) (i : ι) :
    1 + l i ≠ 0 := by
  rw [h, add_zero]
  exact one_ne_zero

/-- The factor `1 + m` of a number is read off by a quotient. -/
private theorem read_scaled {w : ℝ} (hw : w ≠ 0) (m : ℝ) : (1 + m) * w / w = w / w + m := by
  field_simp

/-- Columns multiplied by `1`. -/
private theorem scaleCols_ones {ι C X : Type*} {a : C → ℝ} (h : ∀ ch, a ch = 1)
    (W : Matrix ι (C ⊕ X) ℝ) : scaleCols a W = W := by
  ext i c
  rcases c with ch | c
  · exact (congrArg (· * _) (h ch)).trans (one_mul _)
  · rfl

/-- Taps divided by `1`. -/
private theorem divTaps_ones {c : ℕ} {C : Type*} {a : C → ℝ} (h : ∀ ch, a ch = 1)
    (κ : Matrix (Fin c) C ℝ) : divTaps a κ = κ :=
  Matrix.ext fun _ ch => (congrArg (_ / ·) (h ch)).trans (div_one _)

/-- Rows divided by `1`. -/
private theorem divRows_ones {J K : Type*} {g : J → ℝ} (h : ∀ j, g j = 1) (W : Matrix J K ℝ) :
    divRows g W = W := Matrix.ext fun j _ => (congrArg (_ / ·) (h j)).trans (div_one _)

/-- Numbers multiplied by `1`. -/
private theorem gains_ones {J : Type*} {g : J → ℝ} (h : ∀ j, g j = 1) (γ : J → ℝ) :
    (fun j => g j * γ j) = γ := funext fun j => (congrArg (· * _) (h j)).trans (one_mul _)

/-- Numbers divided by `1`. -/
private theorem divs_ones {J : Type*} {g : J → ℝ} (h : ∀ j, g j = 1) (γ : J → ℝ) :
    (fun j => γ j / g j) = γ := funext fun j => (congrArg (_ / ·) (h j)).trans (div_one _)

/-- The matrix `W↓` multiplied by the identity. -/
private theorem mulFactor_ones {ι C H F : Type*} [Fintype F] [DecidableEq F] {Y : Matrix F F ℝ}
    (h : Y = 1) (W : Matrix ι (C ⊕ H ⊕ F) ℝ) : mulFactor Y W = W := by
  subst h
  ext i c
  rcases c with ch | h | f
  · rfl
  · rfl
  · exact congrFun (congrFun (Matrix.mul_one (Matrix.of fun i a => W i (.inr (.inr a)))) i) f

/-- A matrix multiplied by the inverse of the identity. -/
private theorem inv_mul_ones {F J : Type*} [Fintype F] [DecidableEq F] {Y : Matrix F F ℝ}
    (h : Y = 1) (W : Matrix F J ℝ) : Y⁻¹ * W = W := by rw [h, inv_one, Matrix.one_mul]

/-- The factor `1 + X` of a matrix with the left inverse `B` is read off by a product with `B`. -/
private theorem read_matrix {ι F : Type*} [Fintype ι] [Fintype F] [DecidableEq F]
    {B : Matrix F ι ℝ} {W : Matrix ι F ℝ} (h : B * W = 1) (X : Matrix F F ℝ) :
    B * (W * (1 + X)) = B * W + X := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- A product with a fixed matrix is linear in the other factor. -/
private theorem mul_smul_of_eq {ι κ F : Type*} [Fintype ι] (B : Matrix F ι ℝ) (c : ℝ)
    {W W' : Matrix ι κ ℝ} (h : W' = c • W) : B * W' = c • (B * W) := by rw [h, Matrix.mul_smul]

/-- The columns of `W_V` in Mamba-3 multiplied by `1`. -/
private theorem scaleV_ones {ι H R U V : Type} {b : H → V → ℝ} (h : ∀ i j, b i j = 1)
    (W : Matrix ι (Mamba3Col H R U V) ℝ) : scaleV b W = W := by
  ext i c
  cases c
  case v h' j => exact (congrArg (· * _) (h h' j)).trans (one_mul _)
  all_goals rfl

/-- The columns of `W_V` in gated softmax attention multiplied by `1`. -/
private theorem scaleValues_ones {ι G H K V : Type} {b : G → V → ℝ} (h : ∀ i j, b i j = 1)
    (W : Matrix ι (SoftmaxCol G H K V) ℝ) : scaleValues b W = W := by
  ext i c
  cases c
  case v h' j => exact (congrArg (· * _) (h h' j)).trans (one_mul _)
  all_goals rfl

/-- The map (iv) with all numbers equal to `1`. -/
private theorem scaleE_ones {H R U : Type} {a : RotChan R U → ℝ} {c : ℝ} (h : ∀ l, a l = 1)
    (hc : c = 1) (e : Mamba3Params H R U) : scaleE a c e = e := by
  have h1 : ∀ l (y : ℝ), c * (a l)⁻¹ * y = y := fun l y => by
    rw [h, hc, inv_one, one_mul, one_mul]
  have h2 : ∀ l (y : ℝ), a l * y = y := fun l y => by rw [h, one_mul]
  exact Prod.ext (funext fun l => h1 l _) (Prod.ext (funext fun l => h2 l _)
    (Prod.ext (funext fun _ => funext fun l => h1 l _) (Prod.ext
      (funext fun _ => funext fun l => h2 l _) (Prod.ext rfl
        (funext fun _ => (congrArg (· * _) hc).trans (one_mul _))))))

end Ones

/-! ### Helpers for the surfaces: generic conditions -/

section Generic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A generic property of the first part of a point. -/
private theorem gen_fst {P : E → Prop} (h : Generically P) :
    Generically fun x : E × F => P x.1 :=
  h.comp_linearMap (ContinuousLinearMap.fst ℝ E F) Prod.fst_surjective

/-- A generic property of the second part of a point. -/
private theorem gen_snd {P : F → Prop} (h : Generically P) :
    Generically fun x : E × F => P x.2 :=
  h.comp_linearMap (ContinuousLinearMap.snd ℝ E F) Prod.snd_surjective

/-- Generic numbers are not zero. -/
private theorem gen_ne {ι : Type*} [Fintype ι] : Generically fun γ : ι → ℝ => ∀ i, γ i ≠ 0 :=
  have h : Generically fun x : ℝ => x ≠ 0 :=
    ⟨fun x => x, analyticOnNhd_id, ⟨1, one_ne_zero⟩, fun _ hx => hx⟩
  Generically.all fun a => h.comp_linearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a) (Function.surjective_eval a)

/-- The entries of a row of a generic matrix are not zero. -/
private theorem gen_row {ι κ : Type*} [Fintype ι] [Fintype κ] (i : ι) :
    Generically fun W : Matrix ι κ ℝ => ∀ k, W i k ≠ 0 :=
  gen_ne.comp_linearMap (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => κ → ℝ) i)
    (Function.surjective_eval i)

/-- The entries of a row of a generic matrix at some columns are not zero. -/
private theorem gen_rowCols {ι κ κ' : Type*} [Fintype ι] [Fintype κ] (f : κ' → κ) (i : ι) :
    Generically fun W : Matrix ι κ ℝ => ∀ k, W i (f k) ≠ 0 :=
  (gen_row i).mono fun _ h k => h (f k)

/-- A generic property of some columns of a matrix. -/
private theorem gen_cols {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] {f : κ' → κ}
    (hf : Function.Injective f) {P : Matrix ι κ' ℝ → Prop} (h : Generically P) :
    Generically fun W : Matrix ι κ ℝ => P (Matrix.of fun i k => W i (f k)) := by
  let l : Matrix ι κ ℝ →ₗ[ℝ] Matrix ι κ' ℝ :=
    { toFun := fun W => Matrix.of fun i k => W i (f k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine h.comp_linearMap (LinearMap.toContinuousLinearMap l) fun W => ?_
  refine ⟨Matrix.of fun i => Function.extend f (W i) 0, Matrix.ext fun i k => ?_⟩
  exact hf.extend_apply (W i) 0 k

/-- **A generic matrix with at least as many rows as columns has a left inverse.** -/
private theorem gen_leftInverse {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (h : Fintype.card κ ≤ Fintype.card ι) :
    Generically fun W : Matrix ι κ ℝ => ∃ B : Matrix κ ι ℝ, B * W = 1 := by
  refine (generically_rank_eq_card h).mono fun W hW => ?_
  -- the rows of the left inverse, one for every unit row
  choose B hB using fun k => Matrix.vecMul_surjective_iff_rank_eq_card.2 hW (Pi.single k 1)
  refine ⟨Matrix.of B, Matrix.ext fun k l => (congrFun (hB k) l).trans ?_⟩
  rw [Matrix.one_apply, Pi.single_apply]
  exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl

/-- The same generic property of all parts of a point. -/
private theorem gen_all {ι : Type*} [Fintype ι] {P : ι → E → Prop} (h : ∀ i, Generically (P i)) :
    Generically fun x : ι → E => ∀ i, P i (x i) :=
  Generically.all fun i => (h i).comp_linearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) i) (Function.surjective_eval i)

end Generic

/-! ### Helpers for the surfaces: one number for every rotated pair -/

/-- The pair of a channel, or the channel itself if it is not rotated. -/
private def pairOf {R U : Type} : RotChan R U → R ⊕ U := Sum.map Prod.fst id

/-- One channel for every rotated pair, and every other channel. -/
private def chanOf {R U : Type} : R ⊕ U → RotChan R U := Sum.map (fun m => (m, 0)) id

/-- The channel that stands for a pair belongs to this pair. -/
private theorem pairOf_chanOf {R U : Type} (k : R ⊕ U) : pairOf (chanOf k : RotChan R U) = k := by
  cases k <;> rfl

/-! ### The surfaces of every kind of layer -/

section Surfaces

variable {T d : ℕ}

/-- The weights of Kimi Linear, written out: `((W, ((κ, (a, b, W↑)), γ)), (W↓', W↑'), W_O)`. -/
private abbrev KimiLinearWt (d H c dh r : ℕ) : Type :=
  ((Matrix (Fin d) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh) ⊕ Fin H ⊕ Fin r) ℝ ×
    ((Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ ×
      ((Fin H → ℝ) × (Fin H × Fin dh → ℝ) × Matrix (Fin r) (Fin H × Fin dh) ℝ)) × (Fin dh → ℝ))) ×
        (Matrix (Fin d) (Fin r) ℝ × Matrix (Fin r) (Fin H × Fin dh) ℝ)) ×
          Matrix (Fin H × Fin dh) (Fin d) ℝ

/-- The weights of Kimi K3, written out: `((W, ((κ, (a, b, W↑)), γ)), (W_G, _), W_O)`. -/
private abbrev KimiK3Wt (d H c dh r : ℕ) : Type :=
  ((Matrix (Fin d) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh) ⊕ Fin H ⊕ Fin r) ℝ ×
    ((Matrix (Fin c) (Chan (Fin H) (Fin H) (Fin dh) (Fin dh)) ℝ ×
      ((Fin H → ℝ) × (Fin H × Fin dh → ℝ) × Matrix (Fin r) (Fin H × Fin dh) ℝ)) × (Fin dh → ℝ))) ×
        (Matrix (Fin d) (Fin H × Fin dh) ℝ × (Fin 0 → ℝ))) × Matrix (Fin H × Fin dh) (Fin d) ℝ

/-- The weights of Mamba-2, written out: `(((W, (κ, biases, b, a, δ)), (W_G, _)), γ, W_O)`. -/
private abbrev Mamba2Wt (d H G c dk dv : ℕ) : Type :=
  (((Matrix (Fin d) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) ⊕ Fin H) ℝ ×
    Mamba2Params c (Fin G) (Fin H) (Fin dk) (Fin dv)) ×
      (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) × (Fin H × Fin dv → ℝ)) ×
        Matrix (Fin H × Fin dv) (Fin d) ℝ

/-- The weights of Mamba-3 without output normalization, written out:
`((W, (γ^Q, γ^K, b^Q, b^K, b, δ)), (W_G, _), W_O)`. -/
private abbrev Mamba3Wt (d H p u dv : ℕ) : Type :=
  ((Matrix (Fin d) (Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv)) ℝ ×
    Mamba3Params (Fin H) (Fin p) (Fin u)) × (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) ×
      Matrix (Fin H × Fin dv) (Fin d) ℝ

/-- The weights of Mamba-3 with output normalization, written out:
`((W, ((γ^Q, γ^K, b^Q, b^K, b, δ), γ)), (W_G, _), W_O)`. -/
private abbrev Mamba3NormWt (d H p u dv : ℕ) : Type :=
  ((Matrix (Fin d) (Mamba3Col (Fin H) (Fin p) (Fin u) (Fin dv)) ℝ ×
    (Mamba3Params (Fin H) (Fin p) (Fin u) × (Fin H × Fin dv → ℝ))) ×
      (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) × Matrix (Fin H × Fin dv) (Fin d) ℝ

/-- The weights of softmax attention with an output gate, written out:
`((W, (γ^Q, γ^K)), (W_G, _), W_O)`. -/
private abbrev GatedSoftmaxWt (d H G p u dv : ℕ) : Type :=
  ((Matrix (Fin d) (SoftmaxCol (Fin G) (Fin H) (RotChan (Fin p) (Fin u)) (Fin dv)) ℝ ×
    ((RotChan (Fin p) (Fin u) → ℝ) × (RotChan (Fin p) (Fin u) → ℝ))) ×
      (Matrix (Fin d) (Fin H × Fin dv) ℝ × (Fin 0 → ℝ))) × Matrix (Fin H × Fin dv) (Fin d) ℝ

/-- The weights of softmax attention without an output gate, written out:
`((W_Q, W_K, W_V), W_O)`. -/
private abbrev SoftmaxWt (d H p u : ℕ) : Type :=
  ((Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ) ×
    (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ) ×
      (Fin H → Matrix (Fin d) (RotChan (Fin p) (Fin u)) ℝ)) ×
        Matrix (Fin H × RotChan (Fin p) (Fin u)) (Fin d) ℝ

/-- The surface of Gated DeltaNet: channels and gains. -/
private theorem surface_gatedDeltaNet {H G c dk dv : ℕ} {grp : Fin H → Fin G} {a : Act}
    {εq εk : Fin G → ℝ} {ε : Fin H → ℝ} (hd : 0 < d) :
    Generically fun q : ((gatedDeltaNet H G c dk dv grp a εq εk ε).spec T d).Wt =>
      Surface ((gatedDeltaNet H G c dk dv grp a εq εk ε).Inside T d q)
        (gatedDeltaNet H G c dk dv grp a εq εk ε).sym q := by
  let i₀ : Fin d := ⟨0, hd⟩
  -- the entries by which the numbers are read off are not zero
  have hG : Generically fun q : ((Matrix (Fin d) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv)
      ⊕ Fin H ⊕ Fin H) ℝ × ((Matrix (Fin c) (Chan (Fin G) (Fin H) (Fin dk) (Fin dv)) ℝ ×
        ((Fin H → ℝ) × (Fin H → ℝ))) × (Fin dv → ℝ))) × (Matrix (Fin d) (Fin H × Fin dv) ℝ ×
          (Fin 0 → ℝ))) × Matrix (Fin H × Fin dv) (Fin d) ℝ =>
      (∀ ch, q.1.1.1 i₀ (.inl ch) ≠ 0) ∧ ∀ j, q.1.1.2.2 j ≠ 0 :=
    (gen_fst (gen_fst (gen_fst (gen_rowCols Sum.inl i₀)))).and
      (gen_fst (gen_fst (gen_snd (gen_snd gen_ne))))
  refine Generically.mono hG fun q hq => ?_
  obtain ⟨h1, h2⟩ := hq
  let M : Type := (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) → ℝ) × (Fin dv → ℝ)
  have a1 : AnalyticAt ℝ (fun (m : M) ch => 1 + m.1 ch) 0 := an_one_add analyticAt_fst
  have a2 : AnalyticAt ℝ (fun (m : M) j => 1 + m.2 j) 0 := an_one_add analyticAt_snd
  have n1 : ∀ ch, 1 + (0 : M).1 ch ≠ 0 := one_add_zero_ne _ fun _ => rfl
  have n2 : ∀ j, 1 + (0 : M).2 j ≠ 0 := one_add_zero_ne _ fun _ => rfl
  -- the linear map that reads off the parameters
  let ψ : ((gatedDeltaNet H G c dk dv grp a εq εk ε).spec T d).Wt →ₗ[ℝ] M :=
    { toFun := fun q' => (fun ch => q'.1.1.1 i₀ (.inl ch) / q.1.1.1 i₀ (.inl ch),
        fun j => q'.1.1.2.2 j / q.1.1.2.2 j)
      map_add' := fun _ _ => Prod.ext (funext fun _ => add_div _ _ _)
        (funext fun _ => add_div _ _ _)
      map_smul' := fun _ _ => Prod.ext (funext fun _ => mul_div_assoc _ _ _)
        (funext fun _ => mul_div_assoc _ _ _) }
  -- in this order: the dimension, `φ` is analytic, `φ 0 = q`, `ψ` reads off the parameters, and
  -- the points `φ m` are images of `q`
  refine Surface.of_leftInverse (M := M) ?_ (φ := fun m => (((scaleCols (fun ch => 1 + m.1 ch)
    q.1.1.1, ((divTaps (fun ch => 1 + m.1 ch) q.1.1.2.1.1, q.1.1.2.1.2),
      fun j => (1 + m.2 j) * q.1.1.2.2 j)), q.1.2),
        divRows (fun hj : Fin H × Fin dv => 1 + m.2 hj.2) q.2)) ?_ ?_ ψ ?_ ?_
  · simp only [M, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, card_chan,
      Fintype.card_fin, sym, channels]
  · exact (((an_scaleCols a1 _).prod (((an_divTaps a1 n1 _).prod analyticAt_const).prod
      (an_gains a2 id _))).prod analyticAt_const).prod (an_divRows (an_comp a2 _) (fun _ => n2 _) _)
  · exact Prod.ext (Prod.ext (Prod.ext (scaleCols_ones (fun _ => add_zero _) _) (Prod.ext
      (Prod.ext (divTaps_ones (fun _ => add_zero _) _) rfl) (gains_ones (fun _ => add_zero _) _)))
        rfl) (divRows_ones (fun _ => add_zero _) _)
  · exact .of_forall fun m => Prod.ext (funext fun ch => read_scaled (h1 ch) _)
      (funext fun j => read_scaled (h2 j) _)
  · filter_upwards [ev_ne a1 n1, ev_ne a2 n2] with m e1 e2
    exact ⟨_, _, e1, e2, rfl⟩

/-- The surface at weights of Kimi Linear: channels, gains and the two products of rank `r`. -/
private theorem surface_kimiLinear_at {H c dh r : ℕ} {εq εk ε : Fin H → ℝ} (i₀ : Fin d)
    (q : KimiLinearWt d H c dh r) {B : Matrix (Fin r) (Fin d) ℝ} {B₂ : Matrix (Fin r) (Fin d) ℝ}
    (h1 : ∀ ch, q.1.1.1 i₀ (.inl ch) ≠ 0) (h2 : ∀ j, q.1.1.2.2 j ≠ 0)
    (hB : B * (Matrix.of fun i x => q.1.1.1 i (.inr (.inr x)) : Matrix (Fin d) (Fin r) ℝ) = 1)
    (hB₂ : B₂ * q.1.2.1 = 1) :
    Surface (E := KimiLinearWt d H c dh r) (fun q' => (kimiLinear H c dh r εq εk ε).Inside T d q q')
      (kimiLinear H c dh r εq εk ε).sym q := by
  let M : Type := ((Chan (Fin H) (Fin H) (Fin dh) (Fin dh) → ℝ) × (Fin dh → ℝ)) ×
    (Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ)
  have a1 : AnalyticAt ℝ (fun (m : M) ch => 1 + m.1.1 ch) 0 :=
    an_one_add (analyticAt_fst.comp analyticAt_fst)
  have a2 : AnalyticAt ℝ (fun (m : M) j => 1 + m.1.2 j) 0 :=
    an_one_add (analyticAt_snd.comp analyticAt_fst)
  have a3 : AnalyticAt ℝ (fun m : M => 1 + m.2.1) 0 :=
    analyticAt_const.fun_add (analyticAt_fst.comp analyticAt_snd)
  have a4 : AnalyticAt ℝ (fun m : M => 1 + m.2.2) 0 :=
    analyticAt_const.fun_add (analyticAt_snd.comp analyticAt_snd)
  have n1 : ∀ ch, 1 + (0 : M).1.1 ch ≠ 0 := one_add_zero_ne _ fun _ => rfl
  have n2 : ∀ j, 1 + (0 : M).1.2 j ≠ 0 := one_add_zero_ne _ fun _ => rfl
  have o3 : 1 + (0 : M).2.1 = 1 := add_zero _
  have o4 : 1 + (0 : M).2.2 = 1 := add_zero _
  have u3 : IsUnit (1 + (0 : M).2.1).det := by rw [o3, Matrix.det_one]; exact isUnit_one
  have u4 : IsUnit (1 + (0 : M).2.2).det := by rw [o4, Matrix.det_one]; exact isUnit_one
  -- the linear map that reads off the parameters
  let ψ : KimiLinearWt d H c dh r →ₗ[ℝ] M :=
    { toFun := fun q' => ((fun ch => q'.1.1.1 i₀ (.inl ch) / q.1.1.1 i₀ (.inl ch),
          fun j => q'.1.1.2.2 j / q.1.1.2.2 j),
        (B * (Matrix.of fun i x => q'.1.1.1 i (.inr (.inr x)) : Matrix (Fin d) (Fin r) ℝ),
          B₂ * q'.1.2.1))
      map_add' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => add_div _ _ _)
        (funext fun _ => add_div _ _ _)) (Prod.ext (Matrix.mul_add B _ _) (Matrix.mul_add B₂ _ _))
      map_smul' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => mul_div_assoc _ _ _)
        (funext fun _ => mul_div_assoc _ _ _)) (Prod.ext (mul_smul_of_eq B _ rfl)
          (mul_smul_of_eq B₂ _ rfl)) }
  -- in this order: the dimension, `φ` is analytic, `φ 0 = q`, `ψ` reads off the parameters, and
  -- the points `φ m` are images of `q`
  refine Surface.of_leftInverse (M := M) ?_ (φ := fun m => (((mulFactor (1 + m.2.1)
    (scaleCols (fun ch => 1 + m.1.1 ch) q.1.1.1), ((divTaps (fun ch => 1 + m.1.1 ch) q.1.1.2.1.1,
      (q.1.1.2.1.2.1, q.1.1.2.1.2.2.1,
        ((1 + m.2.1)⁻¹ * q.1.1.2.1.2.2.2 : Matrix (Fin r) (Fin H × Fin dh) ℝ))),
          fun j => (1 + m.1.2 j) * q.1.1.2.2 j)), mulFactors (1 + m.2.2) (1 + m.2.2)⁻¹ q.1.2),
            divRows (fun hj : Fin H × Fin dh => 1 + m.1.2 hj.2) q.2)) ?_ ?_ ψ ?_ ?_
  · simp only [M, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_matrix,
      Module.finrank_self, card_chan, Fintype.card_fin, sym, channels]
    ring
  · exact (((an_mulFactor a3 (an_scaleCols a1 _)).prod (((an_divTaps a1 n1 _).prod
      (analyticAt_const.prod (analyticAt_const.prod (analyticAt_mul (an_inv a3 u3)
        analyticAt_const)))).prod (an_gains a2 id _))).prod ((analyticAt_mul analyticAt_const
          a4).prod (analyticAt_mul (an_inv a4 u4) analyticAt_const))).prod
            (an_divRows (an_comp a2 _) (fun _ => n2 _) _)
  · exact Prod.ext (Prod.ext (Prod.ext ((mulFactor_ones o3 _).trans
      (scaleCols_ones (fun _ => add_zero _) _)) (Prod.ext (Prod.ext
        (divTaps_ones (fun _ => add_zero _) _) (Prod.ext rfl (Prod.ext rfl (inv_mul_ones o3 _))))
          (gains_ones (fun _ => add_zero _) _))) (Prod.ext ((congrArg (q.1.2.1 * ·) o4).trans
            (Matrix.mul_one _)) (inv_mul_ones o4 _))) (divRows_ones (fun _ => add_zero _) _)
  · exact .of_forall fun m => Prod.ext (Prod.ext (funext fun ch => read_scaled (h1 ch) _)
      (funext fun j => read_scaled (h2 j) _)) (Prod.ext (read_matrix hB _) (read_matrix hB₂ _))
  · filter_upwards [ev_ne a1 n1, ev_ne a2 n2, ev_isUnit a3 u3, ev_isUnit a4 u4] with m e1 e2 e3 e4
    exact ⟨_, _, _, _, _, _, e1, e2, Matrix.mul_nonsing_inv _ e3, Matrix.mul_nonsing_inv _ e4, rfl⟩

/-- The surface of Kimi Linear: channels, gains and the two products of rank `r`. -/
private theorem surface_kimiLinear {H c dh r : ℕ} {εq εk ε : Fin H → ℝ} (hd : 0 < d)
    (hr : r ≤ d) : Generically fun q : ((kimiLinear H c dh r εq εk ε).spec T d).Wt =>
      Surface ((kimiLinear H c dh r εq εk ε).Inside T d q) (kimiLinear H c dh r εq εk ε).sym q := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hr' : Fintype.card (Fin r) ≤ Fintype.card (Fin d) := by
    rwa [Fintype.card_fin, Fintype.card_fin]
  -- the entries by which the numbers are read off are not zero, and `W↓` has a left inverse
  have hG : Generically fun q : KimiLinearWt d H c dh r =>
      ((∀ ch, q.1.1.1 i₀ (.inl ch) ≠ 0) ∧ ∀ j, q.1.1.2.2 j ≠ 0) ∧
        (∃ B : Matrix (Fin r) (Fin d) ℝ, B * (Matrix.of fun i x => q.1.1.1 i (.inr (.inr x)) :
          Matrix (Fin d) (Fin r) ℝ) = 1) ∧ ∃ B : Matrix (Fin r) (Fin d) ℝ, B * q.1.2.1 = 1 :=
    ((gen_fst (gen_fst (gen_fst (gen_rowCols Sum.inl i₀)))).and
      (gen_fst (gen_fst (gen_snd (gen_snd gen_ne))))).and
        ((gen_fst (gen_fst (gen_fst (gen_cols (f := fun x : Fin r => Sum.inr (Sum.inr x))
          (Sum.inr_injective.comp Sum.inr_injective) (gen_leftInverse hr'))))).and
            (gen_fst (gen_snd (gen_fst (gen_leftInverse hr')))))
  refine Generically.mono hG fun q hq => ?_
  obtain ⟨⟨h1, h2⟩, ⟨B, hB⟩, B₂, hB₂⟩ := hq
  exact surface_kimiLinear_at (T := T) (εq := εq) (εk := εk) (ε := ε) i₀ q h1 h2 hB hB₂

/-- The surface at weights of Kimi K3: channels, gains, the product of rank `r`, and the numbers
`a`. -/
private theorem surface_kimiK3_at {H c dh r : ℕ} {εq εk ε : Fin H → ℝ} (i₀ : Fin d)
    (q : KimiK3Wt d H c dh r) {B : Matrix (Fin r) (Fin d) ℝ}
    (h1 : ∀ ch, q.1.1.1 i₀ (.inl ch) ≠ 0) (h2 : ∀ j, q.1.1.2.2 j ≠ 0)
    (hB : B * (Matrix.of fun i x => q.1.1.1 i (.inr (.inr x)) : Matrix (Fin d) (Fin r) ℝ) = 1)
    (h3 : ∀ h, q.1.1.2.1.2.1 h ≠ 0) :
    Surface (E := KimiK3Wt d H c dh r) (fun q' => (kimiK3 H c dh r εq εk ε).Inside T d q q')
      (kimiK3 H c dh r εq εk ε).sym q := by
  let M : Type := ((Chan (Fin H) (Fin H) (Fin dh) (Fin dh) → ℝ) × (Fin dh → ℝ)) ×
    (Matrix (Fin r) (Fin r) ℝ × (Fin H → ℝ))
  have a1 : AnalyticAt ℝ (fun (m : M) ch => 1 + m.1.1 ch) 0 :=
    an_one_add (analyticAt_fst.comp analyticAt_fst)
  have a2 : AnalyticAt ℝ (fun (m : M) j => 1 + m.1.2 j) 0 :=
    an_one_add (analyticAt_snd.comp analyticAt_fst)
  have a3 : AnalyticAt ℝ (fun m : M => 1 + m.2.1) 0 :=
    analyticAt_const.fun_add (analyticAt_fst.comp analyticAt_snd)
  have a4 : AnalyticAt ℝ (fun (m : M) h => 1 + m.2.2 h) 0 :=
    an_one_add (analyticAt_snd.comp analyticAt_snd)
  have n1 : ∀ ch, 1 + (0 : M).1.1 ch ≠ 0 := one_add_zero_ne _ fun _ => rfl
  have n2 : ∀ j, 1 + (0 : M).1.2 j ≠ 0 := one_add_zero_ne _ fun _ => rfl
  have n4 : ∀ h, 1 + (0 : M).2.2 h ≠ 0 := one_add_zero_ne _ fun _ => rfl
  have o3 : 1 + (0 : M).2.1 = 1 := add_zero _
  have u3 : IsUnit (1 + (0 : M).2.1).det := by rw [o3, Matrix.det_one]; exact isUnit_one
  -- the linear map that reads off the parameters
  let ψ : KimiK3Wt d H c dh r →ₗ[ℝ] M :=
    { toFun := fun q' => ((fun ch => q'.1.1.1 i₀ (.inl ch) / q.1.1.1 i₀ (.inl ch),
          fun j => q'.1.1.2.2 j / q.1.1.2.2 j),
        (B * (Matrix.of fun i x => q'.1.1.1 i (.inr (.inr x)) : Matrix (Fin d) (Fin r) ℝ),
          fun h => q'.1.1.2.1.2.1 h / q.1.1.2.1.2.1 h))
      map_add' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => add_div _ _ _)
        (funext fun _ => add_div _ _ _)) (Prod.ext (Matrix.mul_add B _ _)
          (funext fun _ => add_div _ _ _))
      map_smul' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => mul_div_assoc _ _ _)
        (funext fun _ => mul_div_assoc _ _ _)) (Prod.ext (mul_smul_of_eq B _ rfl)
          (funext fun _ => mul_div_assoc _ _ _)) }
  -- in this order: the dimension, `φ` is analytic, `φ 0 = q`, `ψ` reads off the parameters, and
  -- the points `φ m` are images of `q`
  refine Surface.of_leftInverse (M := M) ?_ (φ := fun m => (((mulFactor (1 + m.2.1)
    (scaleCols (fun ch => 1 + m.1.1 ch) q.1.1.1), ((divTaps (fun ch => 1 + m.1.1 ch) q.1.1.2.1.1,
      (fun h => (1 + m.2.2 h) * q.1.1.2.1.2.1 h, fun hj => q.1.1.2.1.2.2.1 hj / (1 + m.2.2 hj.1),
        Matrix.of fun i hj => ((1 + m.2.1)⁻¹ * q.1.1.2.1.2.2.2 : Matrix (Fin r) (Fin H × Fin dh) ℝ)
          i hj / (1 + m.2.2 hj.1))), fun j => (1 + m.1.2 j) * q.1.1.2.2 j)), q.1.2),
            divRows (fun hj : Fin H × Fin dh => 1 + m.1.2 hj.2) q.2)) ?_ ?_ ψ ?_ ?_
  · simp only [M, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_matrix,
      Module.finrank_self, card_chan, Fintype.card_fin, sym, channels]
    ring
  · -- the columns of `W↑`
    have a5 : AnalyticAt ℝ (fun m : M => (Matrix.of fun i hj => ((1 + m.2.1)⁻¹ * q.1.1.2.1.2.2.2 :
        Matrix (Fin r) (Fin H × Fin dh) ℝ) i hj / (1 + m.2.2 hj.1) :
          Matrix (Fin r) (Fin H × Fin dh) ℝ)) 0 :=
      analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun hj =>
        (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_mul (an_inv a3 u3)
          analyticAt_const) i) hj).fun_div (analyticAt_pi_iff.1 a4 hj.1) (n4 hj.1)
    exact (((an_mulFactor a3 (an_scaleCols a1 _)).prod (((an_divTaps a1 n1 _).prod
      ((an_gains a4 id _).prod ((an_divs a4 n4 _ _).prod a5))).prod (an_gains a2 id _))).prod
        analyticAt_const).prod (an_divRows (an_comp a2 _) (fun _ => n2 _) _)
  · have h5 : (Matrix.of fun i hj => ((1 + (0 : M).2.1)⁻¹ * q.1.1.2.1.2.2.2 :
        Matrix (Fin r) (Fin H × Fin dh) ℝ) i hj / (1 + (0 : M).2.2 hj.1) :
          Matrix (Fin r) (Fin H × Fin dh) ℝ) = q.1.1.2.1.2.2.2 :=
      Matrix.ext fun i hj => ((congrArg (_ / ·) (add_zero (1 : ℝ))).trans (div_one _)).trans
        (congrFun (congrFun (inv_mul_ones o3 _) i) hj)
    exact Prod.ext (Prod.ext (Prod.ext ((mulFactor_ones o3 _).trans
      (scaleCols_ones (fun _ => add_zero _) _)) (Prod.ext (Prod.ext
        (divTaps_ones (fun _ => add_zero _) _) (Prod.ext (gains_ones (fun _ => add_zero _) _)
          (Prod.ext (divs_ones (fun _ => add_zero _) _) h5)))
            (gains_ones (fun _ => add_zero _) _))) rfl) (divRows_ones (fun _ => add_zero _) _)
  · exact .of_forall fun m => Prod.ext (Prod.ext (funext fun ch => read_scaled (h1 ch) _)
      (funext fun j => read_scaled (h2 j) _)) (Prod.ext (read_matrix hB _)
        (funext fun h => read_scaled (h3 h) _))
  · filter_upwards [ev_ne a1 n1, ev_ne a2 n2, ev_isUnit a3 u3, ev_ne a4 n4] with m e1 e2 e3 e4
    exact ⟨_, _, _, _, _, e1, e2, Matrix.mul_nonsing_inv _ e3, e4, rfl⟩


/-- The surface of Kimi K3: channels, gains, the product of rank `r` and the numbers `a`. -/
private theorem surface_kimiK3 {H c dh r : ℕ} {εq εk ε : Fin H → ℝ} (hd : 0 < d)
    (hr : r ≤ d) : Generically fun q : ((kimiK3 H c dh r εq εk ε).spec T d).Wt =>
      Surface ((kimiK3 H c dh r εq εk ε).Inside T d q) (kimiK3 H c dh r εq εk ε).sym q := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hr' : Fintype.card (Fin r) ≤ Fintype.card (Fin d) := by
    rwa [Fintype.card_fin, Fintype.card_fin]
  -- the entries by which the numbers are read off are not zero, and `W↓` has a left inverse
  have hG : Generically fun q : KimiK3Wt d H c dh r =>
      ((∀ ch, q.1.1.1 i₀ (.inl ch) ≠ 0) ∧ ∀ j, q.1.1.2.2 j ≠ 0) ∧
        (∃ B : Matrix (Fin r) (Fin d) ℝ, B * (Matrix.of fun i x => q.1.1.1 i (.inr (.inr x)) :
          Matrix (Fin d) (Fin r) ℝ) = 1) ∧ ∀ h, q.1.1.2.1.2.1 h ≠ 0 :=
    ((gen_fst (gen_fst (gen_fst (gen_rowCols Sum.inl i₀)))).and
      (gen_fst (gen_fst (gen_snd (gen_snd gen_ne))))).and
        ((gen_fst (gen_fst (gen_fst (gen_cols (f := fun x : Fin r => Sum.inr (Sum.inr x))
          (Sum.inr_injective.comp Sum.inr_injective) (gen_leftInverse hr'))))).and
            (gen_fst (gen_fst (gen_snd (gen_fst (gen_snd (gen_fst gen_ne)))))))
  refine Generically.mono hG fun q hq => ?_
  obtain ⟨⟨h1, h2⟩, ⟨B, hB⟩, h3⟩ := hq
  exact surface_kimiK3_at (T := T) (εq := εq) (εk := εk) (ε := ε) i₀ q h1 h2 hB h3
/-- The surface of Mamba-2: channels and gains. -/
private theorem surface_mamba2 {H G c dk dv : ℕ} {grp : Fin H → Fin G} {ε : Fin G → ℝ}
    (hd : 0 < d) : Generically fun q : ((mamba2 H G c dk dv grp ε).spec T d).Wt =>
      Surface ((mamba2 H G c dk dv grp ε).Inside T d q) (mamba2 H G c dk dv grp ε).sym q := by
  let i₀ : Fin d := ⟨0, hd⟩
  -- the entries by which the numbers are read off are not zero
  have hG : Generically fun q : Mamba2Wt d H G c dk dv =>
      (∀ ch, q.1.1.1.1 i₀ (.inl ch) ≠ 0) ∧ ∀ j, q.1.2 j ≠ 0 :=
    (gen_fst (gen_fst (gen_fst (gen_fst (gen_rowCols Sum.inl i₀))))).and
      (gen_fst (gen_snd gen_ne))
  refine Generically.mono hG fun (q : Mamba2Wt d H G c dk dv) hq => ?_
  obtain ⟨h1, h2⟩ := hq
  let M : Type := (Chan (Fin G) (Fin H) (Fin dk) (Fin dv) → ℝ) × (Fin H × Fin dv → ℝ)
  have a1 : AnalyticAt ℝ (fun (m : M) ch => 1 + m.1 ch) 0 := an_one_add analyticAt_fst
  have a2 : AnalyticAt ℝ (fun (m : M) j => 1 + m.2 j) 0 := an_one_add analyticAt_snd
  have n1 : ∀ ch, 1 + (0 : M).1 ch ≠ 0 := one_add_zero_ne _ fun _ => rfl
  have n2 : ∀ j, 1 + (0 : M).2 j ≠ 0 := one_add_zero_ne _ fun _ => rfl
  -- the linear map that reads off the parameters
  let ψ : Mamba2Wt d H G c dk dv →ₗ[ℝ] M :=
    { toFun := fun q' => (fun ch => q'.1.1.1.1 i₀ (.inl ch) / q.1.1.1.1 i₀ (.inl ch),
        fun j => q'.1.2 j / q.1.2 j)
      map_add' := fun _ _ => Prod.ext (funext fun _ => add_div _ _ _)
        (funext fun _ => add_div _ _ _)
      map_smul' := fun _ _ => Prod.ext (funext fun _ => mul_div_assoc _ _ _)
        (funext fun _ => mul_div_assoc _ _ _) }
  -- in this order: the dimension, `φ` is analytic, `φ 0 = q`, `ψ` reads off the parameters, and
  -- the points `φ m` are images of `q`
  refine Surface.of_leftInverse (E := Mamba2Wt d H G c dk dv) (M := M) ?_
    (φ := fun m => ((((scaleCols (fun ch => 1 + m.1 ch) q.1.1.1.1,
      (divTaps (fun ch => 1 + m.1 ch) q.1.1.1.2.1, q.1.1.1.2.2)), q.1.1.2),
        fun j => (1 + m.2 j) * q.1.2 j), divRows (fun j => 1 + m.2 j) q.2)) ?_ ?_ ψ ?_ ?_
  · simp only [M, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, card_chan,
      Fintype.card_fin, Fintype.card_prod, sym, channels]
  · exact ((((an_scaleCols a1 _).prod ((an_divTaps a1 n1 _).prod analyticAt_const)).prod
      analyticAt_const).prod (an_gains a2 id _)).prod (an_divRows a2 n2 _)
  · exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (scaleCols_ones (fun _ => add_zero _) _) (Prod.ext
      (divTaps_ones (fun _ => add_zero _) _) rfl)) rfl) (gains_ones (fun _ => add_zero _) _))
        (divRows_ones (fun _ => add_zero _) _)
  · exact .of_forall fun m => Prod.ext (funext fun ch => read_scaled (h1 ch) _)
      (funext fun j => read_scaled (h2 j) _)
  · filter_upwards [ev_ne a1 n1, ev_ne a2 n2] with m e1 e2
    exact ⟨_, _, e1, e2, rfl⟩

/-- The surface of Mamba-3 without output normalization: the map (iv) and the columns of `W_V`. -/
private theorem surface_mamba3 {H p u dv : ℕ} {εq εk : ℝ} (hd : 0 < d) (hH : 0 < H) :
    Generically fun q : ((mamba3 H p u dv εq εk).spec T d).Wt =>
      Surface ((mamba3 H p u dv εq εk).Inside T d q) (mamba3 H p u dv εq εk).sym q := by
  let i₀ : Fin d := ⟨0, hd⟩
  let h₀ : Fin H := ⟨0, hH⟩
  -- the entries by which the numbers are read off are not zero
  have hG : Generically fun q : Mamba3Wt d H p u dv => ((∀ l, q.1.1.2.2.1 l ≠ 0) ∧
      ∀ h, q.1.1.2.2.2.2.2.2 h ≠ 0) ∧ ∀ hj : Fin H × Fin dv, q.1.1.1 i₀ (.v hj.1 hj.2) ≠ 0 :=
    ((gen_fst (gen_fst (gen_snd (gen_snd (gen_fst gen_ne))))).and (gen_fst (gen_fst (gen_snd
      (gen_snd (gen_snd (gen_snd (gen_snd (gen_snd gen_ne))))))))).and
        (gen_fst (gen_fst (gen_fst
          (gen_rowCols (fun hj : Fin H × Fin dv => Mamba3Col.v hj.1 hj.2) i₀))))
  refine Generically.mono hG fun (q : Mamba3Wt d H p u dv) hq => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  let M : Type := ((Fin p ⊕ Fin u → ℝ) × ℝ) × (Fin H × Fin dv → ℝ)
  have a1 : AnalyticAt ℝ (fun (m : M) (l : RotChan (Fin p) (Fin u)) => 1 + m.1.1 (pairOf l)) 0 :=
    an_comp (an_one_add (analyticAt_fst.comp analyticAt_fst)) pairOf
  have a2 : AnalyticAt ℝ (fun m : M => 1 + m.1.2) 0 :=
    analyticAt_const.fun_add (analyticAt_snd.comp analyticAt_fst)
  have a3 : AnalyticAt ℝ (fun (m : M) hj => 1 + m.2 hj) 0 := an_one_add analyticAt_snd
  have a4 : AnalyticAt ℝ (fun (m : M) hj => (1 + m.1.2) * (1 + m.2 hj)) 0 :=
    analyticAt_pi_iff.2 fun hj => a2.fun_mul (analyticAt_pi_iff.1 a3 hj)
  have o2 : 1 + (0 : M).1.2 = 1 := add_zero _
  have o3 : ∀ hj, 1 + (0 : M).2 hj = 1 := fun _ => add_zero _
  have n1 : ∀ l : RotChan (Fin p) (Fin u), 1 + (0 : M).1.1 (pairOf l) ≠ 0 :=
    one_add_zero_ne _ fun _ => rfl
  have n2 : 1 + (0 : M).1.2 ≠ 0 := by rw [o2]; exact one_ne_zero
  have n4 : ∀ hj, (1 + (0 : M).1.2) * (1 + (0 : M).2 hj) ≠ 0 := fun hj => by
    rw [o2, o3, one_mul]; exact one_ne_zero
  -- the linear map that reads off the parameters
  let ψ : Mamba3Wt d H p u dv →ₗ[ℝ] M :=
    { toFun := fun q' => ((fun k => q'.1.1.2.2.1 (chanOf k) / q.1.1.2.2.1 (chanOf k),
          q'.1.1.2.2.2.2.2.2 h₀ / q.1.1.2.2.2.2.2.2 h₀),
        fun hj => q'.1.1.1 i₀ (.v hj.1 hj.2) / q.1.1.1 i₀ (.v hj.1 hj.2))
      map_add' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => add_div _ _ _) (add_div _ _ _))
        (funext fun _ => add_div _ _ _)
      map_smul' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => mul_div_assoc _ _ _)
        (mul_div_assoc _ _ _)) (funext fun _ => mul_div_assoc _ _ _) }
  -- in this order: the dimension, `φ` is analytic, `φ 0 = q`, `ψ` reads off the parameters, and
  -- the points `φ m` are images of `q`
  refine Surface.of_leftInverse (E := Mamba3Wt d H p u dv) (M := M) ?_
    (φ := fun m => (((scaleV (fun h j => (1 + m.1.2) * (1 + m.2 (h, j)) * (1 + m.1.2)⁻¹) q.1.1.1,
      scaleE (fun l => 1 + m.1.1 (pairOf l)) (1 + m.1.2) q.1.1.2), q.1.2),
        divRows (fun hj => (1 + m.1.2) * (1 + m.2 hj)) q.2)) ?_ ?_ ψ ?_ ?_
  · simp only [M, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_sum, sym]
    ring
  · exact (((an_scaleV (fun h j => (analyticAt_pi_iff.1 a4 (h, j)).fun_mul (a2.fun_inv n2)) _).prod
      (an_scaleE a1 n1 a2 _)).prod analyticAt_const).prod (an_divRows a4 n4 _)
  · refine Prod.ext (Prod.ext (Prod.ext (scaleV_ones (fun h j => ?_) _)
      (scaleE_ones (fun _ => add_zero _) o2 _)) rfl) (divRows_ones (fun hj => ?_) _)
    · rw [o2, o3, inv_one, one_mul, one_mul]
    · rw [o2, o3, one_mul]
  · filter_upwards [ev_ne_one a2 n2] with m e2
    refine Prod.ext (Prod.ext (funext fun k => ?_) (read_scaled (h2 h₀) _)) (funext fun hj => ?_)
    · refine (read_scaled (h1 (chanOf k)) _).trans ?_
      rw [pairOf_chanOf]
      rfl
    · have h4 : (1 + m.1.2) * (1 + m.2 hj) * (1 + m.1.2)⁻¹ = 1 + m.2 hj := by
        rw [mul_comm (1 + m.1.2), mul_assoc, mul_inv_cancel₀ e2, mul_one]
      exact (congrArg (fun y => y * q.1.1.1 i₀ (.v hj.1 hj.2) / q.1.1.1 i₀ (.v hj.1 hj.2)) h4).trans
        (read_scaled (h3 hj) _)
  · filter_upwards [ev_ne a1 n1, ev_ne_one a2 n2, ev_ne a4 n4] with m e1 e2 e4
    exact ⟨_, _, _, e1, fun _ => rfl, e2, e4, rfl⟩

/-- The surface of Mamba-3 with output normalization: the map (iv) and the gains. -/
private theorem surface_mamba3Norm {H p u dv : ℕ} {εq εk : ℝ} {ε : Fin H → ℝ} (hH : 0 < H) :
    Generically fun q : ((mamba3Norm H p u dv εq εk ε).spec T d).Wt =>
      Surface ((mamba3Norm H p u dv εq εk ε).Inside T d q) (mamba3Norm H p u dv εq εk ε).sym q := by
  let h₀ : Fin H := ⟨0, hH⟩
  -- the entries by which the numbers are read off are not zero
  have hG : Generically fun q : Mamba3NormWt d H p u dv => ((∀ l, q.1.1.2.1.2.1 l ≠ 0) ∧
      ∀ h, q.1.1.2.1.2.2.2.2.2 h ≠ 0) ∧ ∀ hj, q.1.1.2.2 hj ≠ 0 :=
    ((gen_fst (gen_fst (gen_snd (gen_fst (gen_snd (gen_fst gen_ne)))))).and (gen_fst (gen_fst
      (gen_snd (gen_fst (gen_snd (gen_snd (gen_snd (gen_snd (gen_snd gen_ne)))))))))).and
        (gen_fst (gen_fst (gen_snd (gen_snd gen_ne))))
  refine Generically.mono hG fun (q : Mamba3NormWt d H p u dv) hq => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  let M : Type := ((Fin p ⊕ Fin u → ℝ) × ℝ) × (Fin H × Fin dv → ℝ)
  have a1 : AnalyticAt ℝ (fun (m : M) (l : RotChan (Fin p) (Fin u)) => 1 + m.1.1 (pairOf l)) 0 :=
    an_comp (an_one_add (analyticAt_fst.comp analyticAt_fst)) pairOf
  have a2 : AnalyticAt ℝ (fun m : M => 1 + m.1.2) 0 :=
    analyticAt_const.fun_add (analyticAt_snd.comp analyticAt_fst)
  have a3 : AnalyticAt ℝ (fun (m : M) hj => 1 + m.2 hj) 0 := an_one_add analyticAt_snd
  have o2 : 1 + (0 : M).1.2 = 1 := add_zero _
  have n1 : ∀ l : RotChan (Fin p) (Fin u), 1 + (0 : M).1.1 (pairOf l) ≠ 0 :=
    one_add_zero_ne _ fun _ => rfl
  have n2 : 1 + (0 : M).1.2 ≠ 0 := by rw [o2]; exact one_ne_zero
  have n3 : ∀ hj, 1 + (0 : M).2 hj ≠ 0 := one_add_zero_ne _ fun _ => rfl
  -- the linear map that reads off the parameters
  let ψ : Mamba3NormWt d H p u dv →ₗ[ℝ] M :=
    { toFun := fun q' => ((fun k => q'.1.1.2.1.2.1 (chanOf k) / q.1.1.2.1.2.1 (chanOf k),
          q'.1.1.2.1.2.2.2.2.2 h₀ / q.1.1.2.1.2.2.2.2.2 h₀),
        fun hj => q'.1.1.2.2 hj / q.1.1.2.2 hj)
      map_add' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => add_div _ _ _) (add_div _ _ _))
        (funext fun _ => add_div _ _ _)
      map_smul' := fun _ _ => Prod.ext (Prod.ext (funext fun _ => mul_div_assoc _ _ _)
        (mul_div_assoc _ _ _)) (funext fun _ => mul_div_assoc _ _ _) }
  -- in this order: the dimension, `φ` is analytic, `φ 0 = q`, `ψ` reads off the parameters, and
  -- the points `φ m` are images of `q`
  refine Surface.of_leftInverse (E := Mamba3NormWt d H p u dv) (M := M) ?_
    (φ := fun m => (((scaleV (fun _ _ => (1 + m.1.2)⁻¹) q.1.1.1,
      (scaleE (fun l => 1 + m.1.1 (pairOf l)) (1 + m.1.2) q.1.1.2.1,
        fun hj => (1 + m.2 hj) * q.1.1.2.2 hj)), q.1.2), divRows (fun hj => 1 + m.2 hj) q.2))
          ?_ ?_ ψ ?_ ?_
  · simp only [M, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_sum, sym]
    ring
  · exact (((an_scaleV (fun _ _ => a2.fun_inv n2) _).prod
      ((an_scaleE a1 n1 a2 _).prod (an_gains a3 id _))).prod analyticAt_const).prod
        (an_divRows a3 n3 _)
  · refine Prod.ext (Prod.ext (Prod.ext (scaleV_ones (fun h j => ?_) _)
      (Prod.ext (scaleE_ones (fun _ => add_zero _) o2 _) (gains_ones (fun _ => add_zero _) _))) rfl)
        (divRows_ones (fun _ => add_zero _) _)
    rw [o2, inv_one]
  · refine .of_forall fun m => Prod.ext (Prod.ext (funext fun k => ?_) (read_scaled (h2 h₀) _))
      (funext fun hj => read_scaled (h3 hj) _)
    refine (read_scaled (h1 (chanOf k)) _).trans ?_
    rw [pairOf_chanOf]
    rfl
  · filter_upwards [ev_ne a1 n1, ev_ne_one a2 n2, ev_ne a3 n3] with m e1 e2 e3
    exact ⟨_, _, _, e1, fun _ => rfl, e2, e3, rfl⟩

/-- The surface of softmax attention with an output gate: the gains and the columns of `W_V`. -/
private theorem surface_gatedSoftmax {H G p u dv : ℕ} {grp : Fin H → Fin G} {ϑ : Fin p → ℝ}
    {εq : Fin H → ℝ} {εk : Fin G → ℝ} (hd : 0 < d) :
    Generically fun q : ((gatedSoftmax H G p u dv grp ϑ εq εk).spec T d).Wt =>
      Surface ((gatedSoftmax H G p u dv grp ϑ εq εk).Inside T d q)
        (gatedSoftmax H G p u dv grp ϑ εq εk).sym q := by
  let i₀ : Fin d := ⟨0, hd⟩
  -- the entries by which the numbers are read off are not zero
  have hG : Generically fun q : GatedSoftmaxWt d H G p u dv => (∀ l, q.1.1.2.2 l ≠ 0) ∧
      ∀ gj : Fin G × Fin dv, q.1.1.1 i₀ (.v gj.1 gj.2) ≠ 0 :=
    (gen_fst (gen_fst (gen_snd (gen_snd gen_ne)))).and
      (gen_fst (gen_fst (gen_fst
          (gen_rowCols (fun gj : Fin G × Fin dv => SoftmaxCol.v gj.1 gj.2) i₀))))
  refine Generically.mono hG fun (q : GatedSoftmaxWt d H G p u dv) hq => ?_
  obtain ⟨h1, h2⟩ := hq
  let M : Type := (Fin p ⊕ Fin u → ℝ) × (Fin G × Fin dv → ℝ)
  have a1 : AnalyticAt ℝ (fun (m : M) (l : RotChan (Fin p) (Fin u)) => 1 + m.1 (pairOf l)) 0 :=
    an_comp (an_one_add analyticAt_fst) pairOf
  have a2 : AnalyticAt ℝ (fun (m : M) gj => 1 + m.2 gj) 0 := an_one_add analyticAt_snd
  have n1 : ∀ l : RotChan (Fin p) (Fin u), 1 + (0 : M).1 (pairOf l) ≠ 0 :=
    one_add_zero_ne _ fun _ => rfl
  have n2 : ∀ gj, 1 + (0 : M).2 gj ≠ 0 := one_add_zero_ne _ fun _ => rfl
  -- the linear map that reads off the parameters
  let ψ : GatedSoftmaxWt d H G p u dv →ₗ[ℝ] M :=
    { toFun := fun q' => (fun k => q'.1.1.2.2 (chanOf k) / q.1.1.2.2 (chanOf k),
        fun gj => q'.1.1.1 i₀ (.v gj.1 gj.2) / q.1.1.1 i₀ (.v gj.1 gj.2))
      map_add' := fun _ _ => Prod.ext (funext fun _ => add_div _ _ _)
        (funext fun _ => add_div _ _ _)
      map_smul' := fun _ _ => Prod.ext (funext fun _ => mul_div_assoc _ _ _)
        (funext fun _ => mul_div_assoc _ _ _) }
  -- in this order: the dimension, `φ` is analytic, `φ 0 = q`, `ψ` reads off the parameters, and
  -- the points `φ m` are images of `q`
  refine Surface.of_leftInverse (E := GatedSoftmaxWt d H G p u dv) (M := M) ?_
    (φ := fun m => (((scaleValues (fun g j => 1 + m.2 (g, j)) q.1.1.1,
      (fun l => q.1.1.2.1 l / (1 + m.1 (pairOf l)), fun l => (1 + m.1 (pairOf l)) * q.1.1.2.2 l)),
        q.1.2), divRows (fun hj : Fin H × Fin dv => 1 + m.2 (grp hj.1, hj.2)) q.2)) ?_ ?_ ψ ?_ ?_
  · simp only [M, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_sum, sym]
    ring
  · exact (((an_scaleValues (fun g j => analyticAt_pi_iff.1 a2 (g, j)) _).prod
      ((an_divs a1 n1 id _).prod (an_gains a1 id _))).prod analyticAt_const).prod
        (an_divRows (an_comp a2 fun hj : Fin H × Fin dv => (grp hj.1, hj.2)) (fun _ => n2 _) _)
  · exact Prod.ext (Prod.ext (Prod.ext (scaleValues_ones (fun _ _ => add_zero _) _)
      (Prod.ext (divs_ones (fun _ => add_zero _) _) (gains_ones (fun _ => add_zero _) _))) rfl)
        (divRows_ones (fun _ => add_zero _) _)
  · refine .of_forall fun m => Prod.ext (funext fun k => ?_)
      (funext fun gj => read_scaled (h2 gj) _)
    refine (read_scaled (h1 (chanOf k)) _).trans ?_
    rw [pairOf_chanOf]
    rfl
  · filter_upwards [ev_ne a1 n1, ev_ne a2 n2] with m e1 e2
    exact ⟨_, fun g j => 1 + m.2 (g, j), e1, fun _ => rfl, fun g j => e2 (g, j), rfl⟩

/-- The surface of SwiGLU and GeGLU layers: one number for every hidden unit. -/
private theorem surface_gatedLayer {m : ℕ} (hd : 0 < d) :
    Generically fun q : (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) ×
        Matrix (Fin m) (Fin d) ℝ => Surface (fun q' => ∃ g : Fin m → ℝ, (∀ j, g j ≠ 0) ∧
      q' = ((q.1.1, (Matrix.of fun i j => g j * q.1.2 i j : Matrix (Fin d) (Fin m) ℝ)),
        divRows g q.2)) m q := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine (gen_fst (gen_snd (gen_row i₀))).mono fun q h1 => ?_
  have a1 : AnalyticAt ℝ (fun (m : Fin m → ℝ) j => 1 + m j) 0 := an_one_add analyticAt_id
  have n1 : ∀ j, 1 + (0 : Fin m → ℝ) j ≠ 0 := one_add_zero_ne _ fun _ => rfl
  -- the linear map that reads off the parameters
  let ψ : ((Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ) × Matrix (Fin m) (Fin d) ℝ) →ₗ[ℝ]
      (Fin m → ℝ) :=
    { toFun := fun q' j => q'.1.2 i₀ j / q.1.2 i₀ j
      map_add' := fun _ _ => funext fun _ => add_div _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_div_assoc _ _ _ }
  -- in this order: the dimension, `φ` is analytic, `φ 0 = q`, `ψ` reads off the parameters, and
  -- the points `φ m` are images of `q`
  refine Surface.of_leftInverse (M := Fin m → ℝ) ?_ (φ := fun g => ((q.1.1,
    (Matrix.of fun i j => (1 + g j) * q.1.2 i j : Matrix (Fin d) (Fin m) ℝ)),
      divRows (fun j => 1 + g j) q.2)) ?_ ?_ ψ ?_ ?_
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · exact (analyticAt_const.prod (analyticAt_pi_iff.2 fun i => an_gains a1 id _)).prod
      (an_divRows a1 n1 _)
  · exact Prod.ext (Prod.ext rfl (funext fun i => gains_ones (fun _ => add_zero _) _))
      (divRows_ones (fun _ => add_zero _) _)
  · exact .of_forall fun g => funext fun j => read_scaled (h1 j) _
  · filter_upwards [ev_ne a1 n1] with g e1
    exact ⟨_, e1, rfl⟩

/-- A point is a surface of dimension `0`. -/
private theorem surface_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : E) : Surface (fun q' => q' = q) 0 q :=
  Surface.of_leftInverse (M := Fin 0 → ℝ) (by simp) (φ := fun _ => q) analyticAt_const rfl 0
    (.of_forall fun _ => Subsingleton.elim _ _) (.of_forall fun _ => rfl)

/-- The surface of softmax attention without an output gate: in every head a matrix that commutes
with the rotation, and any matrix. -/
private theorem surface_softmax {H p u : ℕ} {ϑ : Fin p → ℝ} (hK : 2 * p + u ≤ d) (hϑ : Angles ϑ) :
    Generically fun q : ((softmax H p u ϑ).spec T d).Wt =>
      Surface ((softmax H p u ϑ).Inside T d q) (softmax H p u ϑ).sym q := by
  have hc : Fintype.card (RotChan (Fin p) (Fin u)) ≤ Fintype.card (Fin d) := by
    rw [card_rotChan]
    simpa only [Fintype.card_fin] using hK
  -- the matrices `W_Q` and `W_V` have left inverses
  have hG : Generically fun q : SoftmaxWt d H p u =>
      (∀ i, ∃ B : Matrix (RotChan (Fin p) (Fin u)) (Fin d) ℝ, B * q.1.1 i = 1) ∧
        ∀ i, ∃ B : Matrix (RotChan (Fin p) (Fin u)) (Fin d) ℝ, B * q.1.2.2 i = 1 :=
    (gen_fst (gen_fst (gen_all fun _ => gen_leftInverse hc))).and
      (gen_fst (gen_snd (gen_snd (gen_all fun _ => gen_leftInverse hc))))
  refine Generically.mono hG fun (q : SoftmaxWt d H p u) hq => ?_
  obtain ⟨h1, h2⟩ := hq
  choose B hB using h1
  choose B' hB' using h2
  -- the matrices that commute with the rotation, and a projection onto them
  let S : Submodule ℝ (Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ) :=
    Skips.commutant (rot ϑ)
  obtain ⟨π, hπ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hπ' : ∀ X : S, π X = X := fun X => DFunLike.congr_fun hπ X
  let M : Type := Fin H → S × Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ
  have a1 : ∀ i, AnalyticAt ℝ (fun m : M => 1 + ((m i).1 :
      Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ)) 0 := fun i =>
    analyticAt_const.fun_add ((S.subtypeL.comp ((ContinuousLinearMap.fst ℝ S _).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H => S × Matrix (RotChan (Fin p) (Fin u))
        (RotChan (Fin p) (Fin u)) ℝ) i))).analyticAt _)
  have a2 : ∀ i, AnalyticAt ℝ (fun m : M => 1 + (m i).2) 0 := fun i =>
    analyticAt_const.fun_add (((ContinuousLinearMap.snd ℝ S _).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin H => S × Matrix (RotChan (Fin p) (Fin u))
        (RotChan (Fin p) (Fin u)) ℝ) i)).analyticAt _)
  have o1 : ∀ i, 1 + (((0 : M) i).1 :
      Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ) = 1 := fun i => add_zero _
  have o2 : ∀ i, 1 + ((0 : M) i).2 = 1 := fun i => add_zero _
  have u1 : ∀ i, IsUnit (1 + (((0 : M) i).1 :
      Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ)).det := fun i => by
    rw [o1, Matrix.det_one]
    exact isUnit_one
  have u2 : ∀ i, IsUnit (1 + ((0 : M) i).2).det := fun i => by
    rw [o2, Matrix.det_one]
    exact isUnit_one
  -- the linear map that reads off the parameters
  let ψ : SoftmaxWt d H p u →ₗ[ℝ] M :=
    { toFun := fun q' i => (π (B i * q'.1.1 i), B' i * q'.1.2.2 i)
      map_add' := fun _ _ => funext fun i => Prod.ext
        ((congrArg π (Matrix.mul_add (B i) _ _)).trans (map_add π _ _)) (Matrix.mul_add (B' i) _ _)
      map_smul' := fun c _ => funext fun i => Prod.ext
        ((congrArg π (mul_smul_of_eq (B i) c rfl)).trans (map_smul π c _))
          (mul_smul_of_eq (B' i) c rfl) }
  -- in this order: the dimension, `φ` is analytic, `φ 0 = q`, `ψ` reads off the parameters, and
  -- the points `φ m` are images of `q`
  refine Surface.of_leftInverse (E := SoftmaxWt d H p u) (M := M) ?_
    (φ := fun m => ((fun i => q.1.1 i * (1 + ((m i).1 :
        Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ)),
      fun i => q.1.2.1 i * ((1 + ((m i).1 :
        Matrix (RotChan (Fin p) (Fin u)) (RotChan (Fin p) (Fin u)) ℝ))⁻¹)ᵀ,
      fun i => q.1.2.2 i * (1 + (m i).2)),
        Matrix.of fun x k => ∑ l, (1 + (m x.1).2)⁻¹ x.2 l * q.2 (x.1, l) k)) ?_ ?_ ψ ?_ ?_
  · have h3 : Module.finrank ℝ S = u ^ 2 + 2 * p := by
      simpa only [Fintype.card_fin] using finrank_commute_rot_fixed (R := Fin p) (U := Fin u) hϑ
    have h4 : Fintype.card (RotChan (Fin p) (Fin u)) = 2 * p + u := by
      simpa only [Fintype.card_fin] using card_rotChan (Fin p) (Fin u)
    simp only [M, Module.finrank_pi_fintype, Module.finrank_prod, h3, Module.finrank_matrix,
      Module.finrank_self, h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, sym,
      smul_eq_mul]
    ring
  · refine AnalyticAt.prod (AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)) ?_
    · exact analyticAt_pi_iff.2 fun i => analyticAt_mul analyticAt_const (a1 i)
    · refine analyticAt_pi_iff.2 fun i => analyticAt_mul analyticAt_const ?_
      exact analyticAt_pi_iff.2 fun k => analyticAt_pi_iff.2 fun l =>
        analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (an_inv (a1 i) (u1 i)) l) k
    · exact analyticAt_pi_iff.2 fun i => analyticAt_mul analyticAt_const (a2 i)
    · refine analyticAt_pi_iff.2 fun x => analyticAt_pi_iff.2 fun k => ?_
      exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1
        (an_inv (a2 x.1) (u2 x.1)) x.2) l).fun_mul analyticAt_const
  · refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (funext fun i => ?_))) (Matrix.ext fun x k => ?_)
    · exact (congrArg (q.1.1 i * ·) (o1 i)).trans (Matrix.mul_one _)
    · dsimp only
      rw [o1, inv_one, Matrix.transpose_one, Matrix.mul_one]
    · exact (congrArg (q.1.2.2 i * ·) (o2 i)).trans (Matrix.mul_one _)
    · exact congrFun (congrFun (inv_mul_ones (o2 x.1) (Matrix.of fun l k => q.2 (x.1, l) k)) x.2) k
  · refine .of_forall fun m => funext fun i => Prod.ext ?_ (read_matrix (hB' i) _)
    refine (congrArg π (read_matrix (hB i) _)).trans ((map_add π _ _).trans ?_)
    exact congrArg (π (B i * q.1.1 i) + ·) (hπ' _)
  · filter_upwards [eventually_all.2 fun i => ev_isUnit (a1 i) (u1 i),
      eventually_all.2 fun i => ev_isUnit (a2 i) (u2 i)] with m e1 e2
    refine ⟨fun i => 1 + (m i).1, fun i => 1 + (m i).2, fun i => ⟨e1 i, ?_, e2 i⟩, rfl⟩
    have h3 := (Skips.mem_commutant _ _).1 (m i).1.2
    rw [Matrix.add_mul, Matrix.mul_add, h3, Matrix.one_mul, Matrix.mul_one]

end Surfaces

/-! ### The theorems -/

variable {T d : ℕ}

/-- **The maps inside a layer leave the layer unchanged.** -/
theorem Inside.out_eq {κ : HybridLayer} {q q' : (κ.spec T d).Wt} (h : κ.Inside T d q q')
    (v : Matrix (Fin T) (Fin d) ℝ) : (κ.spec T d).out q' v = (κ.spec T d).out q v := by
  cases κ with
  | gatedDeltaNet => exact out_eq_gatedDeltaNet h v
  | kimiLinear => exact out_eq_kimiLinear h v
  | kimiK3 => exact out_eq_kimiK3 h v
  | mamba2 => exact out_eq_mamba2 h v
  | mamba3 => exact out_eq_mamba3 h v
  | mamba3Norm => exact out_eq_mamba3Norm h v
  | gatedSoftmax => exact out_eq_gatedSoftmax h v
  | softmax H p u ϑ =>
    obtain ⟨P, P', hP, rfl⟩ := h
    exact softmax_out_eq ϑ q hP v
  | tanh m => exact congrArg (fun x => (spec T d (tanh m)).out x v) h
  | gelu m => exact congrArg (fun x => (spec T d (gelu m)).out x v) h
  | swiglu m =>
    obtain ⟨g, hg, rfl⟩ := h
    exact gatedLayer_out_eq _ hg q v
  | geglu m =>
    obtain ⟨g, hg, rfl⟩ := h
    exact gatedLayer_out_eq _ hg q v

/-- The layer sees `A` as a factor of its input. -/
theorem f_changeReads (κ : HybridLayer) (A : Matrix (Fin d) (Fin d) ℝ) (R : (κ.spec T d).In)
    (v : Matrix (Fin T) (Fin d) ℝ) :
    (κ.spec T d).f (κ.changeReads T d A R) v = (κ.spec T d).f R (v * A) := by
  cases κ with
  | gatedDeltaNet => exact gated_f_mul_left _ _ _ A R v
  | kimiLinear => exact gated_f_mul_left _ _ _ A R v
  | kimiK3 => exact gated_f_mul_left _ _ _ A R v
  | mamba2 => exact gatedNorm_f_mul_left _ _ _ _ _ A R v
  | mamba3 => exact gated_f_mul_left _ _ _ A R v
  | mamba3Norm => exact gated_f_mul_left _ _ _ A R v
  | gatedSoftmax => exact gated_f_mul_left _ _ _ A R v
  | softmax H p u ϑ => exact softmax_f_mul_left ϑ A R v
  | tanh m =>
    exact congrArg (fun Z : Matrix (Fin T) (Fin m) ℝ => Matrix.of fun t j => Real.tanh (Z t j))
      (Matrix.mul_assoc v A R).symm
  | gelu m =>
    exact congrArg (fun Z : Matrix (Fin T) (Fin m) ℝ => Matrix.of fun t j => Skips.gelu (Z t j))
      (Matrix.mul_assoc v A R).symm
  | swiglu m =>
    exact congrArg₂ (fun Z Z' : Matrix (Fin T) (Fin m) ℝ =>
      Matrix.of fun t j => Skips.silu (Z t j) * Z' t j) (Matrix.mul_assoc v A R.1).symm
        (Matrix.mul_assoc v A R.2).symm
  | geglu m =>
    exact congrArg₂ (fun Z Z' : Matrix (Fin T) (Fin m) ℝ =>
      Matrix.of fun t j => Skips.gelu (Z t j) * Z' t j) (Matrix.mul_assoc v A R.1).symm
        (Matrix.mul_assoc v A R.2).symm

theorem changeReads_one (κ : HybridLayer) (R : (κ.spec T d).In) : κ.changeReads T d 1 R = R := by
  have h1 : ∀ {m : Type} (W : Matrix (Fin d) m ℝ), (1 : Matrix (Fin d) (Fin d) ℝ) * W = W :=
    fun W => Matrix.one_mul W
  cases κ with
  | mamba2 => exact Prod.ext (Prod.ext (Prod.ext (h1 _) rfl) (Prod.ext (h1 _) rfl)) rfl
  | softmax => exact Prod.ext (funext fun i => h1 _) (Prod.ext (funext fun i => h1 _)
      (funext fun i => h1 _))
  | tanh => exact h1 _
  | gelu => exact h1 _
  | swiglu => exact Prod.ext (h1 _) (h1 _)
  | geglu => exact Prod.ext (h1 _) (h1 _)
  | _ => exact Prod.ext (Prod.ext (h1 _) rfl) (Prod.ext (h1 _) rfl)

theorem analytic_changeReads (κ : HybridLayer) : AnalyticOnNhd ℝ
    (fun p : Matrix (Fin d) (Fin d) ℝ × (κ.spec T d).In => κ.changeReads T d p.1 p.2) Set.univ := by
  intro x _
  have h1 := analyticAt_fst (𝕜 := ℝ) (p := x)
  have h2 := analyticAt_snd (𝕜 := ℝ) (p := x)
  cases κ with
  | mamba2 =>
    exact ((analyticAt_twoReads _).comp (h1.prod (analyticAt_fst.comp h2))).prod
      (analyticAt_snd.comp h2)
  | softmax H p u ϑ =>
    have h3 := analyticAt_snd.comp h2
    refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
    · exact analyticAt_pi_iff.2 fun i => analyticAt_mul h1
        (analyticAt_pi_iff.1 (analyticAt_fst.comp h2) i)
    · exact analyticAt_pi_iff.2 fun i => analyticAt_mul h1
        (analyticAt_pi_iff.1 (analyticAt_fst.comp h3) i)
    · exact analyticAt_pi_iff.2 fun i => analyticAt_mul h1
        (analyticAt_pi_iff.1 (analyticAt_snd.comp h3) i)
  | tanh => exact analyticAt_mul h1 h2
  | gelu => exact analyticAt_mul h1 h2
  | swiglu =>
    exact (analyticAt_mul h1 (analyticAt_fst.comp h2)).prod
      (analyticAt_mul h1 (analyticAt_snd.comp h2))
  | geglu =>
    exact (analyticAt_mul h1 (analyticAt_fst.comp h2)).prod
      (analyticAt_mul h1 (analyticAt_snd.comp h2))
  | _ => exact analyticAt_twoReads _

/-- **At almost all weights the maps inside a layer give a surface** whose dimension is that of the
layer symmetries. -/
theorem generically_surface (κ : HybridLayer) (hd : 0 < d) (h : κ.InScope T d) :
    Generically fun q : (κ.spec T d).Wt => Surface (κ.Inside T d q) κ.sym q := by
  cases κ with
  | gatedDeltaNet => exact surface_gatedDeltaNet hd
  | kimiLinear => exact surface_kimiLinear hd h.2.2.2.2.1
  | kimiK3 => exact surface_kimiK3 hd h.2.2.2.2.1
  | mamba2 => exact surface_mamba2 hd
  | mamba3 => exact surface_mamba3 hd h.1
  | mamba3Norm => exact surface_mamba3Norm h.1
  | gatedSoftmax => exact surface_gatedSoftmax hd
  | softmax => exact surface_softmax h.2.1 h.2.2.2
  | tanh => exact .of_forall surface_point
  | gelu => exact .of_forall surface_point
  | swiglu => exact surface_gatedLayer hd
  | geglu => exact surface_gatedLayer hd

/-- A factor of the reads and the maps (iii) on `W↓`. -/
private theorem mul_mulFactor {ι D C H F : Type*} [Fintype D] [Fintype F] (Y : Matrix F F ℝ)
    (A : Matrix ι D ℝ) (W : Matrix D (C ⊕ H ⊕ F) ℝ) : A * mulFactor Y W = mulFactor Y (A * W) := by
  ext i c
  rcases c with ch | h | f
  · rfl
  · rfl
  · exact congrFun (congrFun
      (Matrix.mul_assoc A (Matrix.of fun i a => W i (.inr (.inr a))) Y).symm i) f

/-- A factor of the reads and numbers that multiply the columns. -/
private theorem mul_scaledColumns {ι D K : Type*} [Fintype D] (g : K → ℝ) (A : Matrix ι D ℝ)
    (W : Matrix D K ℝ) : A * (Matrix.of fun i j => g j * W i j : Matrix D K ℝ)
      = Matrix.of fun i j => g j * (A * W) i j := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

/-- Two factors of the reads. -/
theorem changeReads_mul (κ : HybridLayer) (A B : Matrix (Fin d) (Fin d) ℝ) (R : (κ.spec T d).In) :
    κ.changeReads T d A (κ.changeReads T d B R) = κ.changeReads T d (A * B) R := by
  have h1 : ∀ {m : Type} (W : Matrix (Fin d) m ℝ), A * (B * W) = A * B * W :=
    fun W => (Matrix.mul_assoc A B W).symm
  cases κ with
  | mamba2 => exact Prod.ext (Prod.ext (Prod.ext (h1 _) rfl) (Prod.ext (h1 _) rfl)) rfl
  | softmax => exact Prod.ext (funext fun i => h1 _) (Prod.ext (funext fun i => h1 _)
      (funext fun i => h1 _))
  | tanh => exact h1 _
  | gelu => exact h1 _
  | swiglu => exact Prod.ext (h1 _) (h1 _)
  | geglu => exact Prod.ext (h1 _) (h1 _)
  | _ => exact Prod.ext (Prod.ext (h1 _) rfl) (Prod.ext (h1 _) rfl)

/-- **The maps inside a layer commute with a factor of the reads,** because they act on the columns
of the matrices that read. -/
theorem Inside.changeReads {κ : HybridLayer} {q q' : (κ.spec T d).Wt} (h : κ.Inside T d q q')
    (A : Matrix (Fin d) (Fin d) ℝ) :
    κ.Inside T d (κ.changeReads T d A q.1, q.2) (κ.changeReads T d A q'.1, q'.2) := by
  cases κ with
  | gatedDeltaNet H G c dk dv grp a εq εk ε =>
    obtain ⟨b, g, hb, hg, rfl⟩ := h
    exact ⟨b, g, hb, hg, Prod.ext (Prod.ext (Prod.ext (mul_scaleCols b A q.1.1.1) rfl) rfl) rfl⟩
  | kimiLinear H c dh r εq εk ε =>
    obtain ⟨b, g, Y, Y', Z, Z', hb, hg, hY, hZ, rfl⟩ := h
    exact ⟨b, g, Y, Y', Z, Z', hb, hg, hY, hZ, Prod.ext (Prod.ext (Prod.ext
      ((mul_mulFactor Y A (scaleCols b q.1.1.1)).trans (congrArg _ (mul_scaleCols b A q.1.1.1)))
        rfl) (Prod.ext (Matrix.mul_assoc A q.1.2.1 Z).symm rfl)) rfl⟩
  | kimiK3 H c dh r εq εk ε =>
    obtain ⟨b, g, Y, Y', μ, hb, hg, hY, hμ, rfl⟩ := h
    exact ⟨b, g, Y, Y', μ, hb, hg, hY, hμ, Prod.ext (Prod.ext (Prod.ext
      ((mul_mulFactor Y A (scaleCols b q.1.1.1)).trans (congrArg _ (mul_scaleCols b A q.1.1.1)))
        rfl) rfl) rfl⟩
  | mamba2 H G c dk dv grp ε =>
    obtain ⟨b, g, hb, hg, rfl⟩ := h
    exact ⟨b, g, hb, hg, Prod.ext (Prod.ext (Prod.ext (Prod.ext (mul_scaleCols b A q.1.1.1.1) rfl)
      rfl) rfl) rfl⟩
  | mamba3 H p u dv εq εk =>
    obtain ⟨m, c, g, hm, hm', hc, hg, rfl⟩ := h
    exact ⟨m, c, g, hm, hm', hc, hg, Prod.ext (Prod.ext (Prod.ext
      (mul_scaleV A _ q.1.1.1) rfl) rfl) rfl⟩
  | mamba3Norm H p u dv εq εk ε =>
    obtain ⟨m, c, g, hm, hm', hc, hg, rfl⟩ := h
    exact ⟨m, c, g, hm, hm', hc, hg, Prod.ext (Prod.ext (Prod.ext
      (mul_scaleV A _ q.1.1.1) rfl) rfl) rfl⟩
  | gatedSoftmax H G p u dv grp ϑ εq εk =>
    obtain ⟨m, g, hm, hm', hg, rfl⟩ := h
    exact ⟨m, g, hm, hm', hg, Prod.ext (Prod.ext (Prod.ext
      (mul_scaleValues g A q.1.1.1) rfl) rfl) rfl⟩
  | softmax H p u ϑ =>
    obtain ⟨P, P', hP, rfl⟩ := h
    exact ⟨P, P', hP, Prod.ext (Prod.ext (funext fun i => (Matrix.mul_assoc A _ _).symm)
      (Prod.ext (funext fun i => (Matrix.mul_assoc A _ _).symm)
        (funext fun i => (Matrix.mul_assoc A _ _).symm))) rfl⟩
  | tanh m =>
    obtain rfl : q' = q := h
    rfl
  | gelu m =>
    obtain rfl : q' = q := h
    rfl
  | swiglu m =>
    obtain ⟨g, hg, rfl⟩ := h
    exact ⟨g, hg, Prod.ext (Prod.ext rfl (mul_scaledColumns g A q.1.2)) rfl⟩
  | geglu m =>
    obtain ⟨g, hg, rfl⟩ := h
    exact ⟨g, hg, Prod.ext (Prod.ext rfl (mul_scaledColumns g A q.1.2)) rfl⟩

/-- **The maps of a layer** that keep its function. -/
noncomputable def maps (κ : HybridLayer) (hd : 0 < d) (h : κ.InScope T d) :
    LayerMaps (κ.spec T d) κ.sym where
  inside := κ.Inside T d
  changeReads := fun A => κ.changeReads T d A
  out_eq := fun h v => h.out_eq v
  f_changeReads := κ.f_changeReads
  changeReads_one := κ.changeReads_one
  changeReads_mul := κ.changeReads_mul
  inside_changeReads := fun h A => h.changeReads A
  analytic_changeReads := κ.analytic_changeReads
  surface := κ.generically_surface hd h

end HybridLayer

end LinearHybrid
