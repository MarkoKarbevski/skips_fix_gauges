# Claims about the family 𝒩 (version 2)

Notation and definitions are those of `network_spec.md` (same folder). `θ` is the vector of all parameters and
`Params` its length. A *lane* of a net is one of its outputs: lane `j` of the pre gate net is the pair
(`B_pre[:,j]`, `b_pre[j]`), and likewise for the post gate net (`B_post`, `b_post`) and for the last-layer
coefficient net (`B_L`, `b_L`). Lane `k` of the final mix is (`B_F[:,k]`, `b_F[k]`, and `D_F[:,k,g]` for all `g`).
"A lane is multiplied by `c`" means that all these entries are multiplied by `c`.
Lanes of the pre gate net, in order: `α^1` (H lanes), `α^3` (H), `a^3` (H), `ξ^0, ξ^1, ξ^2, η^0, η^1`.
Lanes of the post gate net, in order: `a^{10}` (H), `ξ^4, ξ^5, ξ^7, η^4, η^5, η^9, κ`.
Lanes of the last-layer coefficient net: `μ_0, …, μ_13`. Lanes of the final mix: the sources `k = 0, …, 9`.
For a group `g` and a source `k` write `w_k^g = B_F[:,k] + D_F[:,k,g] ∈ R^m`, so that
`ν_k + δ[k,g] = 0.1·( gelu(x A_F)·w_k^g + b_F[k] )`.

## Claim 1 (maps that keep the function)

Each of the following maps of the parameters keeps `F_θ(z)` for every token sequence `z`, with the proviso (P)
below for the maps marked (P). Parameters that are not named do not change.

**(P)** In §4.2 the denominator is `max(|v_{t,i}|², 1e-8)`. A map marked (P) is claimed to keep `F_θ(z)` for those
`θ` and `z` for which `|v_{t,i}|² > 1e-8` for all `t, i` of the layer in question, before and after the map.

### (S1) Queries and keys
For an attention layer `ℓ` and a matrix `K` of size `q_ℓ × q_ℓ`: `WQ^ℓ_i ↦ WQ^ℓ_i K`, `WK^ℓ_i ↦ WK^ℓ_i K`, where
- not paired, `ℓ ∈ {1, 8}`: one `K` per head `i`, `K = blockdiag(rot(φ_1), …, rot(φ_{u/2}))` with any angles;
- not paired, `ℓ ∈ {3, 10}`: one `K` per head `i`, `K = blockdiag(rot(φ_1), …, rot(φ_{u/2}), K')` with any angles and
  any orthogonal `u × u` matrix `K'`;
- paired, `ℓ ∈ {0, 2, 5}`: one `K = blockdiag(rot(φ_1), …, rot(φ_{u/2}))` per pair `j`, applied to both heads `j` and `j + H/2`.

Dimension: `S1 = 3·(H/2)·(u/2) + 2·H·(u/2) + 2·H·(u/2 + u(u−1)/2)`.

### (S2) Values and outputs
- (a) `ℓ ∈ {0, 5}`: for each pair `j` and an invertible `w × w` matrix `K`:
  `WV^ℓ_i ↦ WV^ℓ_i K`, `WO^ℓ_i ↦ K^{-1} WO^ℓ_i` for both `i = j` and `i = j + H/2`. Dimension `w²` per pair.
- (b) (P) `ℓ = 3`: for each head `i`, a number `c > 0` and an orthogonal `w × w` matrix `O`:
  `WV^3_i ↦ c·WV^3_i O`, `WO^3_i ↦ c^{-1} O^T WO^3_i`. Dimension `w(w−1)/2 + 1` per head.
- (c) `ℓ = 2`: for each pair `j` and `λ > 0`, with `τ = (1 − λ)·b_F[5]/b_F[3]` (assume `b_F[3] ≠ 0`). For both
  `i = j` and `i = j + H/2`, with `g = 2i + 1`:
  the last `u` columns of `WV^2_i` are multiplied by `λ`; the last `u` rows of `WO^2_i` by `1/λ`;
  the channels of group `g` of `VE^2` (all rows) are multiplied by `λ`;
  `VE^1⟨g⟩ ↦ VE^1⟨g⟩ + τ·VE^2⟨g⟩` (all rows, with the old `VE^2`);
  `D_F[:,5,g]` is changed so that `w_5^g ↦ (w_5^g − τ·w_3^g)/λ`.
  Dimension 1 per pair.
- (d) (P for `ℓ = 1`) `ℓ ∈ {1, 2, 8}`, `c > 0`: `VE^ℓ ↦ c·VE^ℓ`; the last `c_g` rows of `Γ^ℓ` are multiplied by `1/c`;
  `WV^ℓ_i ↦ c·WV^ℓ_i` and `WO^ℓ_i ↦ c^{-1} WO^ℓ_i` for all `i`; the final-mix lane of the source `ve^ℓ`
  (`k = 3, 5, 7` for `ℓ = 1, 2, 8`) is multiplied by `1/c`. Dimension 1 per `ℓ`.
- (e) `ℓ = 10`, `c > 0`: `WV^{10}_i ↦ c·WV^{10}_i` and `WO^{10}_i ↦ c^{-1} WO^{10}_i` for all `i`; the lanes
  `μ_0, μ_1, μ_2, μ_6, μ_7` are multiplied by `c`. Dimension 1.

Dimension: `S2 = 2·(H/2)·w² + H·(w(w−1)/2 + 1) + H/2 + 3 + 1`.

### (S3) MLP units
For every MLP `j ∈ ℳ`, hidden unit `r` and `λ > 0`: column `r` of `C^j` is multiplied by `λ` and row `r` of `P^j`
by `λ^{-2}`. Dimension: `S3 = 11·h`.

### (S4) Final mix
- (a) For every source `k ∈ {0..9}` and `t ∈ R^m`: `B_F[:,k] ↦ B_F[:,k] + t` and `D_F[:,k,g] ↦ D_F[:,k,g] − t`
  for all groups `g`. Dimension `10·m`.
- (b) For every odd group `g`. Let `𝒯` be the list of the four tables `(VE^1⟨g⟩, VE^2⟨g⟩, VE^8⟨g⟩, VE^{10}⟨g⟩)`
  (each `V × u`), `𝒲 = (w_3^g, w_5^g, w_7^g, w_6^g)` and `b̄ = (b_F[3], b_F[5], b_F[7], b_F[6])`.
  Let `M` be an invertible `4 × 4` matrix whose second and fourth rows are the second and fourth rows of the identity
  and with `M^T b̄ = b̄`. The map replaces table number `a` by `Σ_c M[a,c]·𝒯_c` (so `VE^2⟨g⟩` and `VE^{10}⟨g⟩` do not
  change), and changes `D_F[:,k,g]` for `k ∈ {3,5,7,6}` so that `𝒲_a ↦ Σ_c (M^{-T})[a,c]·𝒲_c`.
  Dimension 4 per odd group (the `M` near the identity form a manifold of dimension 4 when `(b_F[3], b_F[7]) ≠ 0`).

Dimension: `S4 = 10·m + 4·H`.

### (S5) Gains
For `c > 0`:
1. `s0^ℓ ↦ c·s0^ℓ`, and `WQ^ℓ_i, WK^ℓ_i, WV^ℓ_i ↦ c^{-1}·(same)` for all `i`. One per `ℓ ∈ 𝒜`: 7.
2. `s1^ℓ ↦ c·s1^ℓ`, `WO^ℓ_i ↦ c^{-1} WO^ℓ_i` for all `i`. One per `ℓ ∈ 𝒜`: 7.
3. `pa^ℓ ↦ c·pa^ℓ`, `WO^ℓ_i ↦ c^{-1} WO^ℓ_i` for all `i`. One per `ℓ ∈ {0,1,2,3,5,8}`: 6.
4. lane `μ_9` is multiplied by `c`, `WO^{10}_i ↦ c^{-1} WO^{10}_i` for all `i`: 1.
5. `pm^ℓ ↦ c·pm^ℓ`, `P^ℓ ↦ c^{-1} P^ℓ` for `ℓ ∈ {0,…,6, 9}`; for `ℓ = 8` also `P^{8'} ↦ c^{-1} P^{8'}`: 9.
6. lane `μ_13` is multiplied by `c`, `P^{10} ↦ c^{-1} P^{10}`: 1.
7. For `ℓ = 3` and a head `i`: the lane of `a^3_i` in the pre gate net is multiplied by `c` and `WO^3_i` by `c^{-1}`.
   For `ℓ = 10` and a head `i`: the same with the lane of `a^{10}_i` in the post gate net and `WO^{10}_i`. `2H`.
8. `γ ↦ c·γ`, and `B_pre, b_pre, B_post, b_post ↦ c^{-1}·(same)`: 1.
9. `λk ↦ λk'` (any real), and the lane of `κ` is multiplied by `sig(λk)/sig(λk')`: 1.
10. `rm^7 ↦ c·rm^7`, `ra^7 ↦ c^{-1} ra^7`, and the lane of `ξ^7` is multiplied by `c^{-1}`: 1.
11. lane `μ_8` is multiplied by `c`; lanes `μ_3` and `μ_4` by `c^{-1}`;
    `B_L[:,5] ↦ c^{-1} B_L[:,5]` and `b_L[5] ↦ c^{-1} b_L[5] + 10·(c^{-1} − 1)`: 1.
12. `T_b, T_t ↦ c^{-1}·(same)`; the lanes of `η^0, η^1` (pre), of `η^4, η^5, η^9` (post) and `μ_11` are multiplied by `c`: 1.
13. `VE^{10} ↦ c^{-1} VE^{10}`; the lanes `μ_6`, `μ_7` and the final-mix lane `k = 6` are multiplied by `c`: 1.
14. `rm^3, pm^3 ↦ c·(same)`; `A_post ↦ c^{-1} A_post`; `ra^4 ↦ c^{-1} ra^4`; the lane of `κ` and the final-mix lane
    `k = 4` are multiplied by `c^{-1}`: 1.
15. `rm^6, pm^6 ↦ c·(same)`; `ra^7 ↦ c^{-1} ra^7`: 1.
16. `rm^8, pm^8 ↦ c·(same)`; `ra^9 ↦ c^{-1} ra^9`: 1.
17. `rm^9, pm^9 ↦ c·(same)`; `A_L ↦ c^{-1} A_L`; lane `μ_2` is multiplied by `c^{-1}`;
    `B_L[:,5] ↦ c^{-1} B_L[:,5]` and `b_L[5] ↦ c^{-1} b_L[5] + 10·(c^{-1} − 1)`; the final-mix lane `k = 2` is
    multiplied by `c^{-1}`: 1.
18. For `t ∈ R`: `b_L[3] ↦ b_L[3] + 10·t`, and `(B_L[:,10], b_L[10]) ↦ (B_L[:,10], b_L[10]) − t·(B_L[:,8], b_L[8])`: 1.

Dimension: `S5 = 42 + 2H`.

## Claim 2 (independence)

Let `𝒩 = S1 + S2 + S3 + S4 + S5`. Each family above is a family of maps `θ ↦ Φ_s(θ)` with a parameter `s` in a
manifold, and `Φ_{s_0} = id` at a base point `s_0`. Its *tangent directions at `θ`* are the vectors
`∂/∂s Φ_s(θ)` at `s = s_0`. Claim: for almost all `θ` (Lebesgue measure), the tangent directions at `θ` of all the
families of Claim 1 together span a subspace of `R^Params` of dimension exactly `𝒩`.

This is claimed for all sizes allowed in §1 of the specification with `c_g ≥ 1`, `h ≥ 1`, `m ≥ 1`, `m' ≥ 1`,
`V ≥ 2`, `N_b, N_t ≥ 1`. If more conditions on the sizes are needed, find them and say which.

Values of `𝒩` for the small instances of §5 of the specification:
S1 (H=2, w=4, u=2, h=9, m=3): `15 + 51 + 99 + 38 + 46 = 249`.
S2 (H=4, w=4, u=2, h=17, m=3): `30 + 98 + 187 + 46 + 50 = 411`.
S3 (H=2, w=8, u=4, h=17, m=4): `46 + 191 + 187 + 48 + 46 = 518`.
