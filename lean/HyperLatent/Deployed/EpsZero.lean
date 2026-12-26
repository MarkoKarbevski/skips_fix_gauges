import HyperLatent.Deployed.Named
import HyperLatent.Deployed.Upper
import HyperLatent.EpsZero

/-!
# mHC as deployed with `ε = 0`: the upper bounds

Paper, Appendix F, "RMSNorm with `ε = 0`", for the networks of Theorem 14. As in the network of
Theorem 5 (`HyperLatent/EpsZero.lean`), the first layer reads `N(ā_1 xE) = N(xE)`, so `φ^pre` and
`β^pre` of this layer are redundant, which adds `n (d + 1)` to `R'`.

* `ae_funDimOf_mhc_steps_zero_le`: finitely many Sinkhorn steps and the sum of the streams at the
  end.
* `ae_funDimOf_mhcEnd_zero_le`: gates at the end, with the doubly stochastic matrix (`s = none`) or
  finitely many steps (`s = some K`).

The proof gives independent directions along which the function does not change at all, as in
`HyperLatent/EpsZero.lean`. Here all hidden states stay the same, or all streams are multiplied by
one matrix (`mhcHidden_basis_dez`, `mhcHidden_scale_dez`, `mhcHidden_sameZero_dez`), so one count
(`funDimOf_net_dez`) serves both networks. Gates at the end add one direction: their scale is
absorbed into their matrix.
-/

namespace HyperLatent

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-! ### The hidden states: the change of basis and the scale -/

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **All streams multiplied by a matrix `G`:** if the layers and the normalizations together pass
`G` on to their outputs, and the connections at `h G` in the new network are those at `h` in the old
one, then every stream of every hidden state gets the factor `G`. -/
private theorem streamHidden_mul_dez {Lyr Lyr' : Fin L → Matrix T d ℝ → Matrix T d ℝ}
    {χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ}
    {conn conn' : Fin L → (Fin n → Matrix T d ℝ) → Connections T n} {G : Matrix d d ℝ}
    (hL : ∀ ℓ v, Lyr' ℓ (χ ℓ.castSucc (v * G)) = Lyr ℓ (χ ℓ.castSucc v) * G)
    (hC : ∀ ℓ h, conn' ℓ (fun i => h i * G) = conn ℓ h) (u : Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    streamHidden Lyr' χ conn' (u * G) ℓ = fun i => streamHidden Lyr χ conn u ℓ i * G := by
  -- the read state and the step are linear in the streams
  have hread : ∀ (c : Connections T n) (h : Fin n → Matrix T d ℝ),
      c.read (fun i => h i * G) = c.read h * G := fun c h => combine_mul_dn c.a h G
  have hstep : ∀ (c : Connections T n) (h : Fin n → Matrix T d ℝ) (o : Matrix T d ℝ),
      c.step (fun i => h i * G) (o * G) = fun i => c.step h o i * G := by
    intro c h o
    funext i
    ext t k
    simp only [Connections.step, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [Finset.sum_comm]
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ ℓ ih => rw [streamHidden_succ, streamHidden_succ, ih, hC, hread, hL, hstep]

omit [DecidableEq T] in
/-- **The hidden states in the new basis,** for an orthogonal `G`: all streams get the factor
`G`. -/
private theorem mhcHidden_basis_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerKind T) {G : Matrix d d ℝ} (hG : G ∈ Matrix.orthogonalGroup d ℝ)
    (m : (LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) (u : Matrix T d ℝ)
    (ℓ : Fin (L + 1)) :
    mhcHidden S (fun ℓ => (κ ℓ).spec d) (.rms 0) 0
        (fun ℓ => (κ ℓ).changeBasis G (m.1 ℓ), fun ℓ => (m.2 ℓ).changeBasis G) (u * G) ℓ
      = fun i => mhcHidden S (fun ℓ => (κ ℓ).spec d) (.rms 0) 0 m u ℓ i * G := by
  have hG' : (Normalization.rms 0).Passes G := hG
  refine streamHidden_mul_dez (fun ℓ v => ?_) (fun ℓ h => ?_) u ℓ
  · -- `𝓛'(N(v G)) = 𝓛'(N(v) G) = 𝓛(N(v)) G`
    exact (congrArg _ (Normalization.map_mul hG' v)).trans
      ((κ ℓ).out_changeBasis hG'.isUnit_det (m.1 ℓ) _)
  · -- the logits of the gates stay
    simp only [mhcConnWith, GateIn.changeBasis, gateState_mul_dn _ hG]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- With `ε = 0` the row `ĥ` does not see the scale of the streams. -/
private theorem gateState_smul_dez {c : ℝ} (hc : 0 < c) (h : Fin n → Matrix T d ℝ) :
    gateState 0 (fun i => c • h i) = gateState 0 h :=
  rmsNorm_zero_smul_ez hc (stackRows h)

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **The scale of the hidden states:** with `ε = 0` the layers and the gates do not see the scale
of the streams, so `E ↦ c E` and `W_write ↦ c W_write` multiply all streams by `c > 0`. -/
private theorem mhcHidden_scale_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) {c : ℝ} (hc : 0 < c) (m : LayerWts κ × (Fin L → GateIn n d))
    (u : Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    mhcHidden S κ (.rms 0) 0 (fun ℓ => ((m.1 ℓ).1, c • (m.1 ℓ).2), m.2) (c • u) ℓ
      = fun i => c • mhcHidden S κ (.rms 0) 0 m u ℓ i := by
  classical
  -- multiplication by `c` is multiplication by the matrix `c I`
  have hG : ∀ v : Matrix T d ℝ, v * (c • (1 : Matrix d d ℝ)) = c • v := fun v => by
    rw [Matrix.mul_smul, Matrix.mul_one]
  have key := streamHidden_mul_dez (G := c • (1 : Matrix d d ℝ))
    (Lyr := lyr κ m.1) (Lyr' := lyr κ fun ℓ => ((m.1 ℓ).1, c • (m.1 ℓ).2))
    (χ := (HiddenNorm.rms (L := L) 0).map)
    (conn := fun ℓ h => mhcConnWith S ((0 : Fin L → ℝ) ℓ) (m.2 ℓ) h)
    (conn' := fun ℓ h => mhcConnWith S ((0 : Fin L → ℝ) ℓ) (m.2 ℓ) h) (fun ℓ v => ?_)
    (fun ℓ h => ?_) u ℓ
  · simp only [hG] at key
    exact key
  · rw [hG, hG]
    exact (congrArg _ (rmsNorm_zero_smul_ez hc v)).trans (out_smul_write_ez (κ ℓ) c (m.1 ℓ) _)
  · simp only [hG, mhcConnWith, Pi.zero_apply, gateState_smul_dez hc]

/-! ### Connection parameters with the same hidden states -/

/-- **The connection parameters `g` and `g'` of the layer `ℓ` give the same hidden states with
`ε = 0`:** as for `SameGatesD`, but in the first layer nothing is asked of the read gate, since this
layer reads `N(ā_1 xE) = N(xE)`. -/
private def SameZero_dez (s : Option ℕ) (ℓ : Fin L) (g g' : GateIn n d) : Prop :=
  ((ℓ : ℕ) ≠ 0 → SameGate ((ℓ : ℕ) = 0) g.1 g'.1) ∧ SameGate ((ℓ : ℕ) = 0) g.2.1 g'.2.1
    ∧ ((ℓ : ℕ) = 0 ∨ SameMixingD s g.2.2 g'.2.2)

omit [Fintype d] [DecidableEq d] in
/-- A gate and itself. -/
private theorem sameGate_refl_dez (first : Prop)
    (γ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) : SameGate first γ γ :=
  ⟨rfl, fun _ _ _ => rfl, fun _ => rfl⟩

omit [Fintype d] [DecidableEq d] in
/-- The parameters themselves. -/
private theorem SameZero_dez.refl (s : Option ℕ) (ℓ : Fin L) (g : GateIn n d) :
    SameZero_dez s ℓ g g :=
  ⟨fun _ => sameGate_refl_dez _ _, sameGate_refl_dez _ _,
    Or.inr ⟨by rw [sub_self]; exact Submodule.zero_mem _, fun x => by
      simp only [sub_self]; exact Submodule.zero_mem _⟩⟩

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **The read gate of the first layer is invisible for `ε = 0`:** if all streams are `u`, then
`N(a h) = N(u)` for all parameters `γ` of this gate. -/
private theorem step_readGate_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (γ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) (g : GateIn n d)
    (F : Matrix T d ℝ → Matrix T d ℝ) (u : Matrix T d ℝ) :
    (mhcConnWith S 0 g fun _ : Fin n => u).step (fun _ => u)
        (F (Skips.rmsNorm 0 ((mhcConnWith S 0 g fun _ : Fin n => u).read fun _ => u)))
      = (mhcConnWith S 0 (γ, g.2) fun _ : Fin n => u).step (fun _ => u)
        (F (Skips.rmsNorm 0 ((mhcConnWith S 0 (γ, g.2) fun _ : Fin n => u).read fun _ => u))) := by
  have hread : ∀ γ : GateIn n d, Skips.rmsNorm 0
      ((mhcConnWith S 0 γ fun _ : Fin n => u).read fun _ => u) = Skips.rmsNorm 0 u := by
    intro γ
    have h := rmsNorm_read_ez (ε := 0) hn γ (h := fun _ => u) (u := u) fun _ => rfl
    simp only [Connections.read, mhcConn] at h
    simp only [Connections.read, mhcConnWith]
    exact h
  rw [hread, hread]
  -- the step contains only the mixing matrix and the write weights
  funext i
  simp only [Connections.step, mhcConnWith]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **All hidden states stay** for connection parameters with `SameZero_dez`. -/
private theorem mhcHidden_sameZero_dez {s : Option ℕ} (κ : Fin L → LayerSpec T d) (hn : 1 ≤ n)
    (w : LayerWts κ) {g g' : Fin L → GateIn n d} (hg : ∀ ℓ, SameZero_dez s ℓ (g ℓ) (g' ℓ))
    (u : Matrix T d ℝ) :
    mhcHidden (mixingMap s) κ (.rms 0) 0 (w, g') u
      = mhcHidden (mixingMap s) κ (.rms 0) 0 (w, g) u := by
  -- first all changes but that of the read gate of the first layer
  let g₁ : Fin L → GateIn n d := fun ℓ => if (ℓ : ℕ) = 0 then ((g ℓ).1, (g' ℓ).2) else g' ℓ
  have h1 : ∀ ℓ, SameGatesD s ℓ (g ℓ) (g₁ ℓ) := by
    intro ℓ
    obtain ⟨a, b, c⟩ := hg ℓ
    by_cases h0 : (ℓ : ℕ) = 0
    · simp only [g₁, ite_eq_left h0]
      exact ⟨sameGate_refl_dez _ _, b, c⟩
    · simp only [g₁, ite_eq_right h0]
      exact ⟨a h0, b, c⟩
  refine Eq.trans ?_ (mhcHidden_sameGatesD (.rms 0) 0 w h1 u)
  -- then this read gate, at equal streams
  refine funext fun ℓ => streamHidden_congr_dn (lyr κ w) (HiddenNorm.rms (L := L) 0).map
    (fun ℓ h => mhcConnWith (mixingMap s) ((0 : Fin L → ℝ) ℓ) (g₁ ℓ) h)
    (fun ℓ h => mhcConnWith (mixingMap s) ((0 : Fin L → ℝ) ℓ) (g' ℓ) h) u (fun ℓ h hh => ?_) ℓ
  by_cases h0 : (ℓ : ℕ) = 0
  · obtain ⟨u, rfl⟩ := hh h0
    have e : g₁ ℓ = ((g ℓ).1, (g' ℓ).2) := ite_eq_left h0
    rw [e]
    exact step_readGate_dez _ hn (g ℓ).1 (g' ℓ) (lyr κ w ℓ) u
  · have e : g₁ ℓ = g' ℓ := ite_eq_right h0
    rw [e]

/-! ### The redundant directions of the connection parameters -/

/-- The redundant logits of a layer: all of them in the first layer, and those that the mixing map
does not see in the others. -/
private def logitRed_dez (s : Option ℕ) (n : ℕ) (first : Prop) [Decidable first] :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  if first then ⊤ else unseenLogits n s

/-- **The redundant directions of the connection parameters** of the layer `ℓ` for `ε = 0`: those of
Theorem 14, and all directions of the read gate in the first layer. -/
private noncomputable def layerRed_dez (s : Option ℕ) (n : ℕ) (d : Type) (ℓ : Fin L) :
    Submodule ℝ (GateIn n d) :=
  (if (ℓ : ℕ) = 0 then ⊤ else gateRed_fd n d ((ℓ : ℕ) = 0)).prod
    ((gateRed_fd n d ((ℓ : ℕ) = 0)).prod
      ((rowsIn_fd (Fin n × d) (logitRed_dez s n ((ℓ : ℕ) = 0))).prod
        ((logitRed_dez s n ((ℓ : ℕ) = 0)).prod ⊤)))

omit [DecidableEq d] in
/-- **Their number:** `n (d + 1)` more than in Theorem 14 in the first layer. -/
private theorem finrank_layerRed_dez (s : Option ℕ) (hn : 1 ≤ n) (ℓ : Fin L) :
    Module.finrank ℝ (layerRed_dez s n d ℓ)
      = leftRedundant (redundantLogits n s) n (Fintype.card d) ℓ
        + if (ℓ : ℕ) = 0 then n * (Fintype.card d + 1) else 0 := by
  have h1 : Module.finrank ℝ (⊤ : Submodule ℝ (Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ))
      = n * Fintype.card d * n + (n + 1) := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix,
      Module.finrank_self, Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin, mul_one]
  have h2 : Module.finrank ℝ (logitRed_dez s n ((ℓ : ℕ) = 0))
      = if (ℓ : ℕ) = 0 then n ^ 2 else redundantLogits n s := by
    rw [logitRed_dez, finrank_ite_fd, finrank_unseenLogits, finrank_top, Module.finrank_matrix,
      Module.finrank_self, Fintype.card_fin, mul_one, pow_two]
  rw [layerRed_dez, finrank_submodule_prod_fd, finrank_submodule_prod_fd,
    finrank_submodule_prod_fd, finrank_submodule_prod_fd, finrank_rowsIn_fd, finrank_ite_fd,
    finrank_gateRed_fd hn, h1, h2, finrank_top, Module.finrank_self, Fintype.card_prod,
    Fintype.card_fin, leftRedundant]
  by_cases h0 : (ℓ : ℕ) = 0
  · simp only [ite_eq_left h0]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  · simp only [ite_eq_right h0]
    ring

omit [DecidableEq d] in
/-- **The number in all layers together:** `n (d + 1)` more than in Theorem 14. -/
private theorem sum_finrank_layerRed_dez (s : Option ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ∑ ℓ : Fin L, Module.finrank ℝ (layerRed_dez s n d ℓ)
      = connRedundant (redundantLogits n s) n (Fintype.card d) L + n * (Fintype.card d + 1) := by
  simp only [finrank_layerRed_dez s hn]
  rw [Finset.sum_add_distrib, sum_leftRedundant _ _ _ hL]
  congr 1
  -- only the first layer counts
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ite_true, ite_false,
    Finset.sum_const_zero, add_zero]

omit [DecidableEq d] in
/-- **The redundant directions of the mixing matrix give the same mixing matrices.** -/
private theorem sameMixingD_gateCurve_dez {s : Option ℕ}
    {γ ζ : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ}
    (hk : ∀ x, logitRow ζ.1 x ∈ unseenLogits n s) (hb : ζ.2.1 ∈ unseenLogits n s) (r : ℝ) :
    SameMixingD s γ (gateCurve_ez γ ζ r) := by
  refine ⟨?_, fun x => ?_⟩
  · show γ.2.1 + r • ζ.2.1 - γ.2.1 ∈ unseenLogits n s
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hb
  · -- the rows of `α' φ' - α φ` are those of `r α k`
    have e : (Matrix.of fun i m => (gateCurve_ez γ ζ r).2.2 * (gateCurve_ez γ ζ r).1 x (i, m)
        - γ.2.2 * γ.1 x (i, m) : Matrix (Fin n) (Fin n) ℝ) = (γ.2.2 * r) • logitRow ζ.1 x := by
      ext i m
      have h := congrFun (congrFun (smul_gateCurve_ez γ ζ r) x) (i, m)
      exact (congrArg (fun y => y - γ.2.2 * γ.1 x (i, m)) h).trans (add_sub_cancel_left _ _)
    rw [e]
    exact Submodule.smul_mem _ _ (hk x)

omit [DecidableEq d] in
/-- **The redundant directions of a layer are exact.** -/
private theorem gatesDir_mem_dez {s : Option ℕ} {ℓ : Fin L} (g : GateIn n d) {ζ : GateIn n d}
    (hζ : ζ ∈ layerRed_dez s n d ℓ) :
    gatesDir_ez g ζ ∈ still_ez (SameZero_dez s ℓ g) g := by
  obtain ⟨k1, k2, k3, k4, -⟩ := hζ
  refine mem_still_ez (fun r => (gateCurve_ez g.1 ζ.1 r, gateCurve_ez g.2.1 ζ.2.1 r,
    gateCurve_ez g.2.2 ζ.2.2 r)) ?_ ?_ fun r => ⟨fun h0 => ?_, sameGate_gateCurve_ez k2 r, ?_⟩
  · exact Prod.ext (gateCurve_zero_ez _ _) (Prod.ext (gateCurve_zero_ez _ _)
      (gateCurve_zero_ez _ _))
  · exact (hasDerivAt_gateCurve_ez _ _).prodMk ((hasDerivAt_gateCurve_ez _ _).prodMk
      (hasDerivAt_gateCurve_ez _ _))
  · rw [ite_eq_right h0] at k1
    exact sameGate_gateCurve_ez k1 r
  · by_cases h0 : (ℓ : ℕ) = 0
    · exact Or.inl h0
    · refine Or.inr (sameMixingD_gateCurve_dez (fun x => ?_) ?_ r)
      · have h := k3 x
        rwa [logitRed_dez, ite_eq_right h0] at h
      · have h := k4
        rwa [SetLike.mem_coe, logitRed_dez, ite_eq_right h0] at h

/-! ### The exact directions of the whole network -/

omit [DecidableEq T] in
/-- **The count of the exact directions at good weights** `θ`. The middle part `Mid` of the
parameters contains the weights and the connection parameters of the layers (`π` reads them and `ι`
places them), and more parameters, in which `z` places a space `C` of directions. Let the function
stay the same along the change of basis (`hcob`), the scale of the network (`hscale`), changes of
the weights of the layers with the same maps (`hlay`), changes of the connection parameters with
`SameZero_dez` (`hgate`) and the directions of `C` (`hend`). Then all these directions together are
independent. -/
private theorem funDimOf_net_dez [Nonempty d] {Mid C : Type} [NormedAddCommGroup Mid]
    [NormedSpace ℝ Mid] [FiniteDimensional ℝ Mid] [AddCommGroup C] [Module ℝ C]
    [FiniteDimensional ℝ C] (s : Option ℕ) (κ : Fin L → LayerSpec T d)
    {F : NetParams d dIn dOut Mid → Matrix T dIn ℝ → Matrix T dOut ℝ}
    {θ : NetParams d dIn dOut Mid} (π : Mid →ₗ[ℝ] LayerWts κ × (Fin L → GateIn n d))
    (ι : LayerWts κ × (Fin L → GateIn n d) →ₗ[ℝ] Mid) (z : C →ₗ[ℝ] Mid) (hι : ∀ m, π (ι m) = m)
    (hz : ∀ c, π (z c) = 0) (hz0 : ∀ c, z c = 0 → c = 0) (hE : θ.1.rank = Fintype.card d)
    (hα : ∀ ℓ, ((π θ.2.1).2 ℓ).1.2.2 ≠ 0 ∧ ((π θ.2.1).2 ℓ).2.1.2.2 ≠ 0
      ∧ ((π θ.2.1).2 ℓ).2.2.2.2 ≠ 0)
    (hcob : ∃ J : Skips.antisymmetric d →ₗ[ℝ] NetParams d dIn dOut Mid,
      ∀ Y, J Y ∈ still_ez (fun q => F q = F θ) θ ∧ (J Y).1 = θ.1 * (Y : Matrix d d ℝ))
    (hscale : ((θ.1, ι (fun ℓ => (0, ((π θ.2.1).1 ℓ).2), 0), 0) : NetParams d dIn dOut Mid)
      ∈ still_ez (fun q => F q = F θ) θ)
    (hlay : ∀ w', lyr κ w' = lyr κ (π θ.2.1).1 →
      F (θ.1, θ.2.1 + ι (w' - (π θ.2.1).1, 0), θ.2.2) = F θ)
    (hgate : ∀ g', (∀ ℓ, SameZero_dez s ℓ ((π θ.2.1).2 ℓ) (g' ℓ)) →
      F (θ.1, θ.2.1 + ι (0, g' - (π θ.2.1).2), θ.2.2) = F θ)
    (hend : ∀ c, ((0, z c, 0) : NetParams d dIn dOut Mid) ∈ still_ez (fun q => F q = F θ) θ) :
    Skips.funDimOf F θ + (Fintype.card d * (Fintype.card d - 1) / 2 + 1
        + ∑ ℓ, Module.finrank ℝ (stillOut_ez (κ ℓ) ((π θ.2.1).1 ℓ))
        + (∑ ℓ : Fin L, Module.finrank ℝ (layerRed_dez s n d ℓ) + Module.finrank ℝ C))
      ≤ Module.finrank ℝ (NetParams d dIn dOut Mid) := by
  obtain ⟨J₁, hJ₁⟩ := hcob
  let w := (π θ.2.1).1
  let g := (π θ.2.1).2
  -- the places of a direction of the middle part, of the layers and of the connection parameters
  let i : Mid →ₗ[ℝ] NetParams d dIn dOut Mid :=
    { toFun := fun m => (0, m, 0)
      map_add' := fun _ _ => Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun c _ => Prod.ext (smul_zero c).symm (Prod.ext rfl (smul_zero c).symm) }
  let j : LayerWts κ →ₗ[ℝ] NetParams d dIn dOut Mid := i ∘ₗ ι ∘ₗ LinearMap.inl ℝ _ _
  let k : (Fin L → GateIn n d) →ₗ[ℝ] NetParams d dIn dOut Mid := i ∘ₗ ι ∘ₗ LinearMap.inr ℝ _ _
  let V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt := fun ℓ => stillOut_ez (κ ℓ) (w ℓ)
  let j' : (∀ ℓ, V ℓ) →ₗ[ℝ] LayerWts κ :=
    LinearMap.pi fun ℓ => (V ℓ).subtype ∘ₗ LinearMap.proj ℓ
  let k' : (∀ ℓ : Fin L, layerRed_dez s n d ℓ) →ₗ[ℝ] (Fin L → GateIn n d) :=
    LinearMap.pi fun ℓ => gatesDir_ez (g ℓ) ∘ₗ (layerRed_dez s n d ℓ).subtype
      ∘ₗ LinearMap.proj ℓ
  let S : NetParams d dIn dOut Mid := (θ.1, ι (fun ℓ => (0, (w ℓ).2), 0), 0)
  let J : (Skips.antisymmetric d × ℝ × (∀ ℓ, V ℓ) × (∀ ℓ : Fin L, layerRed_dez s n d ℓ) × C)
      →ₗ[ℝ] NetParams d dIn dOut Mid :=
    J₁.coprod ((LinearMap.toSpanSingleton ℝ _ S).coprod ((j ∘ₗ j').coprod
      ((k ∘ₗ k').coprod (i ∘ₗ z))))
  have hJ : ∀ p, J p = J₁ p.1 + (p.2.1 • S + ((j fun ℓ => (p.2.2.1 ℓ : (κ ℓ).Wt))
      + ((k fun ℓ => gatesDir_ez (g ℓ) (p.2.2.2.1 ℓ : GateIn n d)) + i (z p.2.2.2.2)))) :=
    fun p => rfl
  have key := funDimOf_add_finrank_ez (F := F) (θ := θ) J (fun p hp => ?_) fun p => ?_
  · -- the count
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Skips.finrank_antisymmetric, Module.finrank_self, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype] at key
    refine le_of_eq_of_le ?_ key
    simp only [V, w, add_assoc]
  · -- the embedding shows the change of basis and the scale
    rw [hJ] at hp
    have e1 : (J₁ p.1).1 + (p.2.1 • θ.1 + (0 + (0 + 0))) = 0 := congrArg (fun q => q.1) hp
    rw [(hJ₁ p.1).2, add_zero, add_zero, add_zero] at e1
    obtain ⟨hY, hs⟩ := eq_zero_of_mul_add_smul_ez hE p.1.2 e1
    have hY' : p.1 = 0 := Subtype.ext hY
    rw [hY', hs, map_zero, zero_smul, zero_add, zero_add] at hp
    -- then the layers and the connection parameters, and `C` is left
    have e2 : ι ((fun ℓ => (p.2.2.1 ℓ : (κ ℓ).Wt)), 0)
        + (ι (0, fun ℓ => gatesDir_ez (g ℓ) (p.2.2.2.1 ℓ : GateIn n d)) + z p.2.2.2.2) = 0 :=
      congrArg (fun q => q.2.1) hp
    have e3 := congrArg π e2
    rw [map_add, map_add, hι, hι, hz, map_zero, add_zero] at e3
    have e4 : ∀ ℓ, (p.2.2.1 ℓ : (κ ℓ).Wt) = 0 := fun ℓ =>
      (add_zero _).symm.trans (congrArg (fun q => q.1 ℓ) e3)
    have e5 : ∀ ℓ, gatesDir_ez (g ℓ) (p.2.2.2.1 ℓ : GateIn n d) = 0 := fun ℓ =>
      (zero_add _).symm.trans (congrArg (fun q => q.2 ℓ) e3)
    have e6 : ((fun ℓ => (p.2.2.1 ℓ : (κ ℓ).Wt), 0) : LayerWts κ × (Fin L → GateIn n d)) = 0 :=
      Prod.ext (funext e4) rfl
    have e7 : ((0, fun ℓ => gatesDir_ez (g ℓ) (p.2.2.2.1 ℓ : GateIn n d)) :
        LayerWts κ × (Fin L → GateIn n d)) = 0 := Prod.ext rfl (funext e5)
    rw [e6, e7, map_zero, zero_add, zero_add] at e2
    refine Prod.ext hY' (Prod.ext hs (Prod.ext (funext fun ℓ => Subtype.ext (e4 ℓ))
      (Prod.ext (funext fun ℓ => Subtype.ext ?_) (hz0 _ e2))))
    obtain ⟨a1, a2, a3⟩ := hα ℓ
    exact Prod.ext (eq_zero_of_gateDir_ez a1 (congrArg (fun g => g.1) (e5 ℓ)))
      (Prod.ext (eq_zero_of_gateDir_ez a2 (congrArg (fun g => g.2.1) (e5 ℓ)))
        (eq_zero_of_gateDir_ez a3 (congrArg (fun g => g.2.2) (e5 ℓ))))
  · -- all of them are exact
    rw [hJ]
    have e : ∀ m, θ + i m = (θ.1, θ.2.1 + m, θ.2.2) := fun m =>
      Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))
    refine Submodule.add_mem _ (hJ₁ p.1).1 (Submodule.add_mem _ (Submodule.smul_mem _ _ hscale)
      (Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ (hend _))))
    · refine layers_mem_still_ez j (w := w) (fun w' hw' => ?_) fun ℓ => (p.2.2.1 ℓ).2
      exact (congrArg F (e _)).trans (hlay w' hw')
    · refine family_mem_still_ez k (a := g) (R := fun ℓ => SameZero_dez s ℓ (g ℓ))
        (fun ℓ => SameZero_dez.refl _ _ _) (fun g' hg' => ?_)
        fun ℓ => gatesDir_mem_dez _ (p.2.2.2.1 ℓ).2
      exact (congrArg F (e _)).trans (hgate g' hg')

/-! ### The changes of the weights and connection parameters of the layers -/

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The hidden states depend on the weights of the layers only through the maps of the layers. -/
private theorem mhcHidden_lyr_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {κ : Fin L → LayerSpec T d} {w w' : LayerWts κ} (h : lyr κ w' = lyr κ w)
    (g : Fin L → GateIn n d) (u : Matrix T d ℝ) :
    mhcHidden S κ (.rms 0) 0 (w', g) u = mhcHidden S κ (.rms 0) 0 (w, g) u := by
  unfold mhcHidden
  rw [h]

omit [DecidableEq T] in
/-- The change of basis of the layers with `exp Y` is differentiable at `Y = 0`. -/
private theorem differentiableAt_basis_dez (κ : Fin L → LayerKind T)
    (m : (LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) :
    DifferentiableAt ℝ (fun Y : Matrix d d ℝ =>
      ((fun ℓ => (κ ℓ).changeBasis (NormedSpace.exp Y) (m.1 ℓ),
        fun ℓ => (m.2 ℓ).changeBasis (NormedSpace.exp Y)) :
          (LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) 0 :=
  (differentiableAt_pi.2 fun _ => differentiableAt_changeBasis_ez _ _).prodMk
    (differentiableAt_pi.2 fun _ => differentiableAt_gates_ez _)

omit [DecidableEq T] in
/-- For `Y = 0` it changes nothing. -/
private theorem basis_zero_dez (κ : Fin L → LayerKind T)
    (m : (LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) :
    ((fun ℓ => (κ ℓ).changeBasis (NormedSpace.exp 0) (m.1 ℓ),
        fun ℓ => (m.2 ℓ).changeBasis (NormedSpace.exp 0)) :
          (LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) = m := by
  refine Prod.ext (funext fun ℓ => ?_) (funext fun ℓ => ?_)
  · show (κ ℓ).changeBasis (NormedSpace.exp 0) (m.1 ℓ) = m.1 ℓ
    rw [NormedSpace.exp_zero, changeBasis_one_ez]
  · show (m.2 ℓ).changeBasis (NormedSpace.exp 0) = m.2 ℓ
    rw [NormedSpace.exp_zero, gates_changeBasis_one_ez]

/-- The curve that multiplies the second components (the write matrices of the layers) by `e^r`. -/
private theorem hasDerivAt_scale_dez {W W' : Fin L → Type} {B : Type}
    [∀ ℓ, NormedAddCommGroup (W ℓ)] [∀ ℓ, NormedSpace ℝ (W ℓ)] [∀ ℓ, NormedAddCommGroup (W' ℓ)]
    [∀ ℓ, NormedSpace ℝ (W' ℓ)] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (m : (∀ ℓ, W ℓ × W' ℓ) × B) :
    HasDerivAt (fun r : ℝ => (((fun ℓ => ((m.1 ℓ).1, Real.exp (r * 1) • (m.1 ℓ).2)), m.2) :
      (∀ ℓ, W ℓ × W' ℓ) × B)) (fun ℓ => (0, (m.1 ℓ).2), 0) 0 :=
  (hasDerivAt_pi.2 fun ℓ => (hasDerivAt_const _ _).prodMk
    ((hasDerivAt_exp_smul_ez 1 (m.1 ℓ).2).congr_deriv (one_smul ℝ _))).prodMk (hasDerivAt_const _ _)

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **The direction of the scale of the network is exact** if the function stays the same along the
curve `(e^r E, N(r), D)`, where `N(r)` is the changed middle part. -/
private theorem scale_mem_dez {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    {R : NetParams d dIn dOut Mid → Prop} {θ : NetParams d dIn dOut Mid} {N : ℝ → Mid} {N' : Mid}
    (hN : HasDerivAt N N' 0) (hN0 : N 0 = θ.2.1)
    (hR : ∀ r, R (Real.exp (r * 1) • θ.1, N r, θ.2.2)) :
    ((θ.1, N', 0) : NetParams d dIn dOut Mid) ∈ still_ez R θ := by
  refine mem_still_ez (P := NetParams d dIn dOut Mid)
    (fun r : ℝ => (Real.exp (r * 1) • θ.1, N r, θ.2.2)) ?_ ?_ hR
  · rw [zero_mul, Real.exp_zero, one_smul, hN0]
    rfl
  · exact ((hasDerivAt_exp_smul_ez 1 θ.1).congr_deriv (one_smul ℝ _)).prodMk
      (hN.prodMk (hasDerivAt_const _ _))

omit [Fintype T] [DecidableEq T] [Fintype dOut] in
/-- The factor `G` of the last hidden state cancels in the readout. -/
private theorem readout_dez {G : Matrix d d ℝ} (hG : G ∈ Matrix.orthogonalGroup d ℝ)
    (v : Matrix T d ℝ) (D : Matrix d dOut ℝ) :
    Skips.rmsNorm 0 (v * G) * (G⁻¹ * D) = Skips.rmsNorm 0 v * D := by
  have hG' : (Normalization.rms 0).Passes G := hG
  refine (congrArg (· * (G⁻¹ * D)) (Normalization.map_mul hG' v)).trans ?_
  exact (Matrix.mul_assoc _ _ _).trans
    (congrArg _ (Matrix.mul_nonsing_inv_cancel_left G D hG'.isUnit_det))

/-! ### The sum of the streams at the end -/

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- The network with the sum of the streams at the end is the same function if the last hidden
states are the same. -/
private theorem mhcFamWith_congr_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ)
    {m m' : LayerWts κ × (Fin L → GateIn n d)}
    (h : ∀ u, mhcHidden S κ (.rms 0) 0 m' u = mhcHidden S κ (.rms 0) 0 m u) :
    mhcFamWith S κ (.rms 0) 0 ((E, m', D) : NetParams d dIn dOut _)
      = mhcFamWith S κ (.rms 0) 0 ((E, m, D) : NetParams d dIn dOut _) :=
  funext fun x => congrArg
    (fun H : Fin (L + 1) → Fin n → Matrix T d ℝ => Skips.rmsNorm 0 (∑ i, H (Fin.last L) i) * D)
    (h (x * E))

omit [DecidableEq T] [Fintype dOut] in
/-- **The change of basis** keeps the function of the network with the sum of the streams. -/
private theorem mhcFamWith_basis_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerKind T) {G : Matrix d d ℝ} (hG : G ∈ Matrix.orthogonalGroup d ℝ)
    (θ : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) :
    mhcFamWith S (fun ℓ => (κ ℓ).spec d) (.rms 0) 0 ((θ.1 * G,
        (fun ℓ => (κ ℓ).changeBasis G (θ.2.1.1 ℓ), fun ℓ => (θ.2.1.2 ℓ).changeBasis G),
          G⁻¹ * θ.2.2) : NetParams d dIn dOut _)
      = mhcFamWith S (fun ℓ => (κ ℓ).spec d) (.rms 0) 0 θ := by
  funext x
  have h1 := mhcHidden_basis_dez S κ hG θ.2.1 (x * θ.1) (Fin.last L)
  rw [Matrix.mul_assoc] at h1
  -- the sum of the streams gets the factor `G`, which cancels in the readout
  have h2 := congrArg (fun H : Fin n → Matrix T d ℝ => ∑ i, H i) h1
  exact (congrArg (fun v => Skips.rmsNorm 0 v * (G⁻¹ * θ.2.2))
    (h2.trans (Matrix.sum_mul _ _ _).symm)).trans (readout_dez hG _ _)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- **The scale** keeps the function of the network with the sum of the streams. -/
private theorem mhcFamWith_scale_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) {c : ℝ} (hc : 0 < c)
    (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) :
    mhcFamWith S κ (.rms 0) 0 ((c • θ.1, (fun ℓ => ((θ.2.1.1 ℓ).1, c • (θ.2.1.1 ℓ).2), θ.2.1.2),
        θ.2.2) : NetParams d dIn dOut _) = mhcFamWith S κ (.rms 0) 0 θ := by
  funext x
  have h1 := mhcHidden_scale_dez S κ hc θ.2.1 (x * θ.1) (Fin.last L)
  rw [← Matrix.mul_smul] at h1
  have h2 := congrArg (fun H : Fin n → Matrix T d ℝ => ∑ i, H i) h1
  exact congrArg (· * θ.2.2) ((congrArg (Skips.rmsNorm 0) (h2.trans Finset.smul_sum.symm)).trans
    (rmsNorm_zero_smul_ez hc _))

set_option linter.unusedSectionVars false in
/-- **mHC with `K + 1` Sinkhorn steps, the sum of the streams at the end and `ε = 0`:** `n (d + 1)`
more redundant connection parameters than in Theorem 14, `φ^pre` and `β^pre` of the first layer. -/
theorem ae_funDimOf_mhc_steps_zero_le (K : ℕ) (κ : Fin L → LayerKind T) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n)
    (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFamWith (mixingMap (some K)) (fun ℓ => (κ ℓ).atZero.spec d)
          (.rms 0) 0) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1
          + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales)
          + (connRedundant n n (Fintype.card d) L + n * (Fintype.card d + 1)))
      ≤ Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn n d))) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  let κ₀ : Fin L → LayerSpec T d := fun ℓ => (κ ℓ).atZero.spec d
  -- generic weights: `E` has independent columns, the layers have their exact directions, and the
  -- scales do not vanish
  let lg : ∀ _ : Fin L, NetParams d dIn dOut (LayerWts κ₀ × (Fin L → GateIn n d)) →ₗ[ℝ]
      GateIn n d := fun ℓ =>
    { toFun := fun θ => θ.2.1.2 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hlg : ∀ ℓ, Function.Surjective (lg ℓ) := fun ℓ g => ⟨(0, (0, fun _ => g), 0), rfl⟩
  filter_upwards [(generically_net_ez (dOut := dOut) hIn
    (fun ℓ => generically_finrank_stillOut_ez (κ ℓ) hd t (hκ ℓ))
      (LinearMap.fst ℝ (LayerWts κ₀) (Fin L → GateIn n d)) LinearMap.fst_surjective).ae μ,
    (Generically.all fun ℓ => generically_coord_fd (generically_scales_fd (n := n) (d := d))
      (lg ℓ) (hlg ℓ)).ae μ] with θ ⟨hE, hw⟩ hα
  -- the exact directions; there are no more parameters
  have key := funDimOf_net_dez (some K) κ₀ (F := mhcFamWith (mixingMap (some K)) κ₀ (.rms 0) 0)
    (θ := θ) (C := Fin 0 → ℝ) LinearMap.id LinearMap.id 0 (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => Subsingleton.elim _ _) hE hα
    (exists_cobDir_ez θ (differentiableAt_basis_dez (fun ℓ => (κ ℓ).atZero) θ.2.1)
      (basis_zero_dez (fun ℓ => (κ ℓ).atZero) θ.2.1) fun Y hY =>
        mhcFamWith_basis_dez _ (fun ℓ => (κ ℓ).atZero)
          (Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg hY) θ) ?_ (fun w' hw' => ?_)
    (fun g' hg' => ?_) fun _ => Submodule.zero_mem _
  · -- the count
    have h1 : ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales)
        ≤ ∑ ℓ, Module.finrank ℝ (stillOut_ez (κ₀ ℓ) (θ.2.1.1 ℓ)) :=
      Finset.sum_le_sum fun ℓ _ => hw ℓ
    rw [sum_finrank_layerRed_dez _ hn hL, Module.finrank_fin_fun, add_zero] at key
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left h1 _) _) _) key
  · -- the scale of the network
    refine scale_mem_dez (hasDerivAt_scale_dez θ.2.1) ?_ fun r =>
      mhcFamWith_scale_dez _ κ₀ (Real.exp_pos _) θ
    simp only [zero_mul, Real.exp_zero, one_smul]
    rfl
  · have e : θ.2.1 + ((w' - θ.2.1.1, 0) : LayerWts κ₀ × (Fin L → GateIn n d)) = (w', θ.2.1.2) :=
      Prod.ext (add_sub_cancel _ _) (add_zero _)
    refine (congrArg (fun m => mhcFamWith (mixingMap (some K)) κ₀ (.rms 0) 0
      ((θ.1, m, θ.2.2) : NetParams d dIn dOut _)) e).trans ?_
    exact mhcFamWith_congr_dez _ κ₀ θ.1 θ.2.2 fun u => mhcHidden_lyr_dez _ hw' θ.2.1.2 u
  · have e : θ.2.1 + ((0, g' - θ.2.1.2) : LayerWts κ₀ × (Fin L → GateIn n d)) = (θ.2.1.1, g') :=
      Prod.ext (add_zero _) (add_sub_cancel _ _)
    refine (congrArg (fun m => mhcFamWith (mixingMap (some K)) κ₀ (.rms 0) 0
      ((θ.1, m, θ.2.2) : NetParams d dIn dOut _)) e).trans ?_
    exact mhcFamWith_congr_dez _ κ₀ θ.1 θ.2.2 fun u => mhcHidden_sameZero_dez κ₀ hn θ.2.1.1 hg' u

/-! ### Gates at the end -/

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- The network with gates at the end is the same function if the last hidden states are the
same. -/
private theorem mhcEndFam_congr_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (e : EndIn n d)
    {m m' : LayerWts κ × (Fin L → GateIn n d)}
    (h : ∀ u, mhcHidden S κ (.rms 0) 0 m' u = mhcHidden S κ (.rms 0) 0 m u) :
    mhcEndFam S κ (.rms 0) 0 0 ((E, (m', e), D) : NetParams d dIn dOut _)
      = mhcEndFam S κ (.rms 0) 0 0 ((E, (m, e), D) : NetParams d dIn dOut _) :=
  funext fun x => congrArg (fun H : Fin (L + 1) → Fin n → Matrix T d ℝ =>
    Skips.rmsNorm 0 (combine (endGate 0 e (H (Fin.last L))) (H (Fin.last L))) * D) (h (x * E))

omit [DecidableEq T] [Fintype dOut] in
/-- **The change of basis** keeps the function of the network with gates at the end. -/
private theorem mhcEndFam_basis_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerKind T) {G : Matrix d d ℝ} (hG : G ∈ Matrix.orthogonalGroup d ℝ)
    (θ : NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)) :
    mhcEndFam S (fun ℓ => (κ ℓ).spec d) (.rms 0) 0 0 ((θ.1 * G,
        ((fun ℓ => (κ ℓ).changeBasis G (θ.2.1.1.1 ℓ), fun ℓ => (θ.2.1.1.2 ℓ).changeBasis G),
          θ.2.1.2.changeBasis G), G⁻¹ * θ.2.2) : NetParams d dIn dOut _)
      = mhcEndFam S (fun ℓ => (κ ℓ).spec d) (.rms 0) 0 0 θ := by
  funext x
  have h1 := mhcHidden_basis_dez S κ hG θ.2.1.1 (x * θ.1) (Fin.last L)
  rw [Matrix.mul_assoc] at h1
  -- the gates at the end stay
  have h2 : ∀ h : Fin n → Matrix T d ℝ,
      endGate 0 (θ.2.1.2.changeBasis G) (fun i => h i * G) = endGate 0 θ.2.1.2 h := fun h => by
    funext t i
    simp only [endGate, EndIn.changeBasis, gateState_mul_dn 0 hG]
  -- their combination of the streams gets the factor `G`, which cancels in the readout
  have h3 := congrArg (fun H : Fin n → Matrix T d ℝ =>
    combine (endGate 0 (θ.2.1.2.changeBasis G) H) H) h1
  exact (congrArg (fun v => Skips.rmsNorm 0 v * (G⁻¹ * θ.2.2))
    (h3.trans ((congrArg (fun c => combine c _) (h2 _)).trans (combine_mul_dn _ _ G)))).trans
      (readout_dez hG _ _)

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- **The scale** keeps the function of the network with gates at the end, which for `ε = 0` do not
see the scale of the streams. -/
private theorem mhcEndFam_scale_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) {c : ℝ} (hc : 0 < c)
    (θ : NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d)) :
    mhcEndFam S κ (.rms 0) 0 0 ((c • θ.1,
        ((fun ℓ => ((θ.2.1.1.1 ℓ).1, c • (θ.2.1.1.1 ℓ).2), θ.2.1.1.2), θ.2.1.2), θ.2.2) :
          NetParams d dIn dOut _) = mhcEndFam S κ (.rms 0) 0 0 θ := by
  funext x
  have h1 := mhcHidden_scale_dez S κ hc θ.2.1.1 (x * θ.1) (Fin.last L)
  rw [← Matrix.mul_smul] at h1
  have h2 : ∀ h : Fin n → Matrix T d ℝ, combine (endGate 0 θ.2.1.2 fun i => c • h i)
      (fun i => c • h i) = c • combine (endGate 0 θ.2.1.2 h) h := by
    intro h
    ext t k
    simp only [endGate, gateState_smul_dez hc, combine, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have h3 := congrArg (fun H : Fin n → Matrix T d ℝ => combine (endGate 0 θ.2.1.2 H) H) h1
  exact congrArg (· * θ.2.2) ((congrArg (Skips.rmsNorm 0) (h3.trans (h2 _))).trans
    (rmsNorm_zero_smul_ez hc _))

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- **The scale of the gates at the end can be absorbed into their matrix:** this keeps the
function. -/
private theorem mhcEndFam_gate_dez (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d)
    (θ : NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d)) (a r : ℝ) :
    mhcEndFam S κ (.rms 0) 0 0 ((θ.1, (θ.2.1.1, gateCurve_ez θ.2.1.2 (0, 0, a) r), θ.2.2) :
      NetParams d dIn dOut _) = mhcEndFam S κ (.rms 0) 0 0 θ := by
  have hs : SameGate False θ.2.1.2 (gateCurve_ez θ.2.1.2 (0, 0, a) r) :=
    sameGate_gateCurve_ez (mem_gateRed_fd.2 ⟨fun h => h.elim, fun _ => rfl, rfl⟩) r
  have h1 : ∀ h : Fin n → Matrix T d ℝ,
      endGate 0 (gateCurve_ez θ.2.1.2 (0, 0, a) r) h = endGate 0 θ.2.1.2 h := fun h =>
    funext fun t => funext fun i => congrArg Real.sigmoid
      (hs.apply_idm (gateState 0 h) (fun h0 => h0.elim) t i)
  exact funext fun x => congrArg (fun c => Skips.rmsNorm 0 (combine c _) * θ.2.2) (h1 _)

/-- The change of basis of the gates at the end with `exp Y` is differentiable at `Y = 0`. -/
private theorem differentiableAt_end_dez (e : EndIn n d) :
    DifferentiableAt ℝ (fun Y : Matrix d d ℝ => e.changeBasis (NormedSpace.exp Y)) 0 :=
  (differentiableAt_gates_ez ((e, 0, 0) : GateIn n d)).fst

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The middle part of the parameters with gates at the end has finite dimension. -/
private theorem finiteDimensional_mid_dez (κ : Fin L → LayerSpec T d) (n : ℕ) :
    FiniteDimensional ℝ ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) := by
  have h1 : FiniteDimensional ℝ (LayerWts κ × (Fin L → GateIn n d)) := inferInstance
  have h2 : FiniteDimensional ℝ (EndIn n d) := inferInstance
  exact Module.Finite.prod

set_option linter.unusedSectionVars false in
/-- **mHC with gates at the end and `ε = 0`:** `n (d + 1)` more redundant connection parameters than
in Theorem 14, `φ^pre` and `β^pre` of the first layer. -/
theorem ae_funDimOf_mhcEnd_zero_le (s : Option ℕ) (κ : Fin L → LayerKind T)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).atZero.spec d) (.rms 0) 0 0) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1
          + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales)
          + (connRedundant (redundantLogits n s) n (Fintype.card d) L + 1
            + n * (Fintype.card d + 1)))
      ≤ Module.finrank ℝ (NetParams d dIn dOut
          (((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn n d)) × EndIn n d)) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  let κ₀ : Fin L → LayerSpec T d := fun ℓ => (κ ℓ).atZero.spec d
  have hfin := finiteDimensional_mid_dez κ₀ n
  let P : Type := NetParams d dIn dOut ((LayerWts κ₀ × (Fin L → GateIn n d)) × EndIn n d)
  -- generic weights: `E` has independent columns, the layers have their exact directions, and the
  -- scales do not vanish, also that of the gates at the end
  let lg : ∀ _ : Fin L, P →ₗ[ℝ] GateIn n d := fun ℓ =>
    { toFun := fun θ => θ.2.1.1.2 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hlg : ∀ ℓ, Function.Surjective (lg ℓ) := fun ℓ g =>
    ⟨(0, ((0, fun _ => g), 0), 0), rfl⟩
  let le : P →ₗ[ℝ] ℝ :=
    { toFun := fun θ => θ.2.1.2.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hle : Function.Surjective le := fun a => ⟨(0, (0, (0, 0, a)), 0), rfl⟩
  have hne : Generically fun a : ℝ => a ≠ 0 :=
    ⟨fun a => a, analyticOnNhd_id, ⟨1, one_ne_zero⟩, fun _ h => h⟩
  -- the layers and their connection parameters in the middle part of the parameters
  let π : (LayerWts κ₀ × (Fin L → GateIn n d)) × EndIn n d →ₗ[ℝ]
      LayerWts κ₀ × (Fin L → GateIn n d) := LinearMap.fst ℝ _ _
  let ι : LayerWts κ₀ × (Fin L → GateIn n d) →ₗ[ℝ]
      (LayerWts κ₀ × (Fin L → GateIn n d)) × EndIn n d := LinearMap.inl ℝ _ _
  have hπ : Function.Surjective (LinearMap.fst ℝ (LayerWts κ₀) (Fin L → GateIn n d) ∘ₗ π) :=
    fun w => ⟨((w, 0), 0), rfl⟩
  filter_upwards [(generically_net_ez (dOut := dOut) hIn
    (fun ℓ => generically_finrank_stillOut_ez (κ ℓ) hd t (hκ ℓ))
      (LinearMap.fst ℝ (LayerWts κ₀) (Fin L → GateIn n d) ∘ₗ π)
      hπ).ae μ,
    (Generically.all fun ℓ => generically_coord_fd (generically_scales_fd (n := n) (d := d))
      (lg ℓ) (hlg ℓ)).ae μ, (generically_coord_fd hne le hle).ae μ] with θ ⟨hE, hw⟩ hα hαe
  -- one more direction: the scale of the gates at the end is absorbed into their matrix
  let z : ℝ →ₗ[ℝ] (LayerWts κ₀ × (Fin L → GateIn n d)) × EndIn n d :=
    LinearMap.inr ℝ _ _ ∘ₗ gateDir_ez θ.2.1.2 ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _
  have hz0 : ∀ a, z a = 0 → a = 0 := fun a ha =>
    congrArg (fun ζ => ζ.2.2) (eq_zero_of_gateDir_ez (ζ := (0, 0, a)) hαe
      (congrArg (fun m => m.2) ha))
  have key := funDimOf_net_dez s κ₀ (F := mhcEndFam (mixingMap s) κ₀ (.rms 0) 0 0)
    (θ := θ) π ι z (fun _ => rfl) (fun _ => rfl) hz0 hE hα
    (exists_cobDir_ez θ ((differentiableAt_basis_dez (fun ℓ => (κ ℓ).atZero) θ.2.1.1).prodMk
      (differentiableAt_end_dez θ.2.1.2))
      (Prod.ext (basis_zero_dez (fun ℓ => (κ ℓ).atZero) θ.2.1.1) (congrArg (fun g => g.1)
        ((congrArg (fun G => GateIn.changeBasis G ((θ.2.1.2, 0, 0) : GateIn n d))
          NormedSpace.exp_zero).trans (gates_changeBasis_one_ez _)))) fun Y hY =>
        mhcEndFam_basis_dez _ (fun ℓ => (κ ℓ).atZero)
          (Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg hY) θ) ?_ (fun w' hw' => ?_)
    (fun g' hg' => ?_) fun a => ?_
  · -- the count
    have h1 : ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales)
        ≤ ∑ ℓ, Module.finrank ℝ (stillOut_ez (κ₀ ℓ) (θ.2.1.1.1 ℓ)) :=
      Finset.sum_le_sum fun ℓ _ => hw ℓ
    rw [sum_finrank_layerRed_dez _ hn hL, Module.finrank_self,
      add_right_comm (connRedundant _ _ _ _)] at key
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left h1 _) _) _) key
  · -- the scale of the network
    refine scale_mem_dez ((hasDerivAt_scale_dez θ.2.1.1).prodMk (hasDerivAt_const _ θ.2.1.2)) ?_
      fun r => mhcEndFam_scale_dez _ κ₀ (Real.exp_pos _) θ
    simp only [zero_mul, Real.exp_zero, one_smul]
    rfl
  · have e : θ.2.1 + ι (w' - θ.2.1.1.1, 0) = ((w', θ.2.1.1.2), θ.2.1.2) :=
      Prod.ext (Prod.ext (add_sub_cancel _ _) (add_zero _)) (add_zero _)
    refine (congrArg (fun m => mhcEndFam (mixingMap s) κ₀ (.rms 0) 0 0
      ((θ.1, m, θ.2.2) : NetParams d dIn dOut _)) e).trans ?_
    exact mhcEndFam_congr_dez _ κ₀ θ.1 θ.2.2 _ fun u => mhcHidden_lyr_dez _ hw' θ.2.1.1.2 u
  · have e : θ.2.1 + ι (0, g' - θ.2.1.1.2) = ((θ.2.1.1.1, g'), θ.2.1.2) :=
      Prod.ext (Prod.ext (add_zero _) (add_sub_cancel _ _)) (add_zero _)
    refine (congrArg (fun m => mhcEndFam (mixingMap s) κ₀ (.rms 0) 0 0
      ((θ.1, m, θ.2.2) : NetParams d dIn dOut _)) e).trans ?_
    exact mhcEndFam_congr_dez _ κ₀ θ.1 θ.2.2 _ fun u =>
      mhcHidden_sameZero_dez κ₀ hn θ.2.1.1.1 hg' u
  · -- the scale of the gates at the end
    refine mem_still_ez (P := P)
      (fun r : ℝ => (θ.1, (θ.2.1.1, gateCurve_ez θ.2.1.2 (0, 0, a) r), θ.2.2)) ?_ ?_ fun r =>
        mhcEndFam_gate_dez _ κ₀ θ a r
    · rw [gateCurve_zero_ez]
      rfl
    · exact (hasDerivAt_const _ _).prodMk (((hasDerivAt_const _ _).prodMk
        (hasDerivAt_gateCurve_ez _ _)).prodMk (hasDerivAt_const _ _))

end HyperLatent
