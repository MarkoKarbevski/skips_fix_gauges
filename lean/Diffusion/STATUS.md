# Status of the formalization (26 December 2026)

Files in this folder have no `sorry`. What is not proved is not stated in a file, but listed here.

## Proved

| Paper | Lean | File |
|---|---|---|
| Theorem 1, scales | `isSignedPerm_of_scales`, for one matrix `isSignedPerm_of_scales_eq`, the converse `exists_scales_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |
| Theorem 1, gates | `isSignedPerm_of_gates`, `isSignedPerm_of_gates_eq`, `exists_gates_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |

## Plan

1. **Theorem 2 and Corollary 3.** At one timestep the scales and gates fold into the weights, and the
   network is one of `SkipsLean`. `SkipsLean` has its functional dimension at almost all weights, with
   and without skips (`ae_funDim_attentionPosMlp_skipless_rmsNorm`,
   `ae_funDim_attentionPosMlp_residual_rmsNorm`, and the same for gated layers). The changes of basis
   and the symmetries inside the layers are flat and have the right number, so at these weights they
   are all flat directions. The weights at a timestep are the image of the parameters under a
   submersion, so this holds at all timesteps for almost all parameters. What is left is linear
   algebra: equations (7) to (10) of the paper at two timesteps.
2. **Theorem 4.** Part (ii) from Lemma 9 (iv), parts (i) from Lemma 9 (i) to (iii).
3. **Proposition 7, Lemmas 8, 10 and 11, Proposition 12.**
4. **The counts** of Theorem 5 and Proposition 6, then the reductions of Proposition 6 as maps that
   keep the function, then Theorem 5.

## What we believe

- Theorem 2 can be proved for abstract layers. Of a layer the proof needs only: the linear space of its
  symmetries, given by pairs of matrices that multiply `W_read` from the right and `W_write` from the
  left, and that for almost all `W_read` and scales the equation at two timesteps has no other solution.
- Lemma 9 is a statement for almost all weights and analytic in them, so one choice of the weights is
  enough. With `z_j = 2^j cos(ω₁ t)` and `e_k = 2^k e` all poles are explicit, and Rouché's theorem is
  not needed.
- Lemma 9 (iv) has a proof without complex numbers: `ψ(sy)` differs from `max(sy, 0)` by
  `s|y| / (1 + exp(s|y|))`, and these functions of `s` are linearly independent for different `|y|`.

## Concerns

- Theorem 5 is the longest proof of the paper. It needs free attention weights for scores with
  normalized queries and keys, which `SkipsLean` does not have. The library `HyperLatent` has a form for
  any analytic scores that may serve.
- The scope of Theorem 2 in the paper includes layers with normalized queries and keys. For these the
  input from `SkipsLean` is missing, so the first version leaves them out.
