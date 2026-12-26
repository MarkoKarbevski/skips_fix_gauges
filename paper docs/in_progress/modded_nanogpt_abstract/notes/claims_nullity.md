# Claims about the family 𝒩 (to prove or disprove)

Notation and definitions are those of `network_spec.md`. `θ` is the vector of all parameters, `Params` its length.
For a finite set `Z` of token sequences, `J_Z(θ)` is the Jacobian of `θ ↦ (F_θ(z))_{z ∈ Z}` (all outputs of all
sequences, stacked). The *nullity* is `Params − max_Z rank J_Z(θ)`.

## Claim 1 (maps that keep the function)

Each of the following maps of the parameters keeps `F_θ(z)` for every token sequence `z`. Parameters that are
not named do not change.

**(QK)** For an attention layer `ℓ` and a matrix `O` of size `q_ℓ × q_ℓ`:
`WQ^ℓ_i ↦ WQ^ℓ_i O`, `WK^ℓ_i ↦ WK^ℓ_i O`, where
- not paired, `ℓ ∈ {1, 8}`: one `O` per head `i`, `O = blockdiag(rot(φ_1), …, rot(φ_{u/2}))` with any angles;
- not paired, `ℓ ∈ {3, 10}`: one `O` per head `i`, `O = blockdiag(rot(φ_1), …, rot(φ_{u/2}), O')` with any angles and any orthogonal `u × u` matrix `O'`;
- paired, `ℓ ∈ {0, 2, 5}`: one `O = blockdiag(rot(φ_1), …, rot(φ_{u/2}))` per pair `j`, applied to both heads `j` and `j + H/2`.

Dimension: `QK = 3·(H/2)·(u/2) + 2·H·(u/2) + 2·H·(u/2 + u(u−1)/2)`.

**(VO)**
- `ℓ ∈ {0, 5}`: for each pair `j` and an invertible `w × w` matrix `K`:
  `WV^ℓ_i ↦ WV^ℓ_i K`, `WO^ℓ_i ↦ K^{-1} WO^ℓ_i` for both `i = j` and `i = j + H/2`.
- `ℓ = 3`: for each head `i`, a number `c > 0` and an orthogonal `w × w` matrix `O`:
  `WV^3_i ↦ c·WV^3_i O`, `WO^3_i ↦ c^{-1} O^T WO^3_i`.

Dimension: `VO = 2·(H/2)·w² + H·(w(w−1)/2 + 1)`.

**(MLP units)** For every MLP `j ∈ ℳ`, hidden unit `r` and `λ > 0`:
column `r` of `C^j` is multiplied by `λ` and row `r` of `P^j` by `λ^{-2}`. Dimension: `11·h`.

**(Final mix)** For every source `k ∈ {0..9}` and `t ∈ R^m`: `B_F[:,k] ↦ B_F[:,k] + t` and `D_F[:,k,g] ↦ D_F[:,k,g] − t`
for all groups `g`. Dimension: `10·m`.

**(Gains)** For `c > 0` (or `c ≠ 0` where it makes sense):
1. `s0^ℓ ↦ c·s0^ℓ`, and `WQ^ℓ_i, WK^ℓ_i, WV^ℓ_i ↦ c^{-1}·(same)` for all `i`. One per `ℓ ∈ 𝒜`: 7.
2. `s1^ℓ ↦ c·s1^ℓ`, `WO^ℓ_i ↦ c^{-1} WO^ℓ_i` for all `i`. One per `ℓ ∈ 𝒜`: 7.
3. `pa^ℓ ↦ c·pa^ℓ`, `WO^ℓ_i ↦ c^{-1} WO^ℓ_i` for all `i`. One per `ℓ ∈ {0,1,2,3,5,8}`: 6.
4. `(B_L[:,9], b_L[9]) ↦ c·(same)`, `WO^{10}_i ↦ c^{-1} WO^{10}_i` for all `i`: 1.
5. `pm^ℓ ↦ c·pm^ℓ`, `P^ℓ ↦ c^{-1} P^ℓ` for `ℓ ∈ {0,…,6, 9}`; for `ℓ = 8` also `P^{8'} ↦ c^{-1} P^{8'}`: 9.
6. `(B_L[:,13], b_L[13]) ↦ c·(same)`, `P^{10} ↦ c^{-1} P^{10}`: 1.
7. For `ℓ = 3` and a head `i`: the lane of `a^3_i` in the pre gate (its column of `B_pre` and its entry of `b_pre`)
   is multiplied by `c` and `WO^3_i` by `c^{-1}`. For `ℓ = 10` and a head `i`: the same with the lane of `a^{10}_i`
   in the post gate and `WO^{10}_i`. `2H`.
8. `γ ↦ c·γ`, and `B_pre, b_pre, B_post, b_post ↦ c^{-1}·(same)`: 1.
9. `λk ↦ λk'`, and the lane of `κ` in the post gate is multiplied by `sig(λk)/sig(λk')`: 1.
10. `rm^7 ↦ c·rm^7`, `ra^7 ↦ c^{-1} ra^7`, and the lane of `ξ^7` in the post gate is multiplied by `c^{-1}`: 1.
11. `(B_L[:,8], b_L[8]) ↦ c·(same)`; `(B_L[:,3], b_L[3])` and `(B_L[:,4], b_L[4])` are multiplied by `c^{-1}`;
    `B_L[:,5] ↦ c^{-1} B_L[:,5]` and `b_L[5] ↦ c^{-1} b_L[5] + 10·(c^{-1} − 1)`: 1.
12. `T_b, T_t ↦ c^{-1}·(same)`; the lanes of `η^0, η^1` in the pre gate, of `η^4, η^5, η^9` in the post gate,
    and `(B_L[:,11], b_L[11])` are multiplied by `c`: 1.
13. `VE^{10} ↦ c^{-1} VE^{10}`; `(B_L[:,6], b_L[6])`, `(B_L[:,7], b_L[7])`, `(B_F[:,6], b_F[6])` and `D_F[:,6,g]` for all `g`
    are multiplied by `c`: 1.

Dimension: `Gains = 37 + 2H`.

## Claim 2 (nothing else)

For almost all `θ` (Lebesgue), with hash maps and a sign pool as in §5 of the specification and the token
sequences of length `T = 6`, the nullity is exactly

`QK + VO + 11·h + 10·m + 37 + 2H`,

and the kernel of `J_Z(θ)`, for `Z` large enough, is spanned by the tangent directions at `θ` of the maps of Claim 1.

Predicted values: S1: `15 + 46 + 99 + 30 + 41 = 231`. S2: `30 + 92 + 187 + 30 + 45 = 384`. S3: `46 + 186 + 187 + 40 + 41 = 500`.

## Claim 3 (variants)

(a) With `gelu` in the place of `relu(·)²` in every `Mlp_j` (§4.3), the nullity is the number of Claim 2 minus `11·h`.

(b) With `ε = ε_q = 0` (the function is then defined where no normalized row vanishes): determine the nullity,
and describe the additional directions.
