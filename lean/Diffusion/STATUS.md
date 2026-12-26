# Status of the formalization (26 December 2026)

Files in this folder have no `sorry`. What is not proved is not stated in a file, but listed here.

## Proved

| Paper | Lean | File |
|---|---|---|
| Theorem 1, scales | `isSignedPerm_of_scales`, for one matrix `isSignedPerm_of_scales_eq`, the converse `exists_scales_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |
| Theorem 1, gates | `isSignedPerm_of_gates`, `isSignedPerm_of_gates_eq`, `exists_gates_of_isSignedPerm` | `Basis/TwoTimesteps.lean` |
| the network (2), "at a single timestep (2) is a network (1)" | `modEval`, `modFam`, `modEval_eq` | `Modulated/Defs.lean` |
| Theorem 2, two or more timesteps, for any layers with the properties below | `ae_funDimOn_modFam_skipless`, `ae_funDimOn_modFam_residual` | `Modulated/Theorem.lean` |
| Theorem 2, one timestep, for any layers | `ae_funDimOn_modFam_one` | `Modulated/Theorem.lean` |
| its linear algebra: a matrix of rank `d` behind two scales; equation (11) | `rigid_of_rank`; `eq_zero_of_gates` | `Modulated/Compare.lean` |

The theorems for any layers ask three things of the architecture: the functional dimension of the
network without conditioning at almost all weights (F2), the linear spaces of the layer symmetries
(`LayerSyms`), and one choice of the matrix that reads and of two scales at which equation (8) has only
the trivial solution (`Rigid`).

## In work

Theorem 2 for the layers of the paper: attention, plain or with rotary embeddings, `tanh`, GELU, SwiGLU
and GeGLU layers. (F2) for them is in `SkipsLean`, with and without skips. What is left is `LayerSyms`
and `Rigid` for each kind.

## Plan

1. **Theorem 2 and Corollary 3** in the form of the paper.
2. **Theorem 4.** Part (ii) from Lemma 9 (iv), part (i) from Lemma 9 (i) to (iii).
3. **Proposition 7, Lemmas 8, 10 and 11, Proposition 12.**
4. **The counts** of Theorem 5 and Proposition 6, then the reductions of Proposition 6 as maps that
   keep the function, then Theorem 5.

## What we believe

- Lemma 9 is a statement for almost all weights and analytic in them, so one choice of the weights is
  enough. With `z_j = 2^j cos(ω₁ t)` and `e_k = 2^k e` all poles are explicit, and Rouché's theorem is
  not needed.
- Lemma 9 (iv) has a proof without complex numbers: `ψ(sy)` differs from `max(sy, 0)` by
  `s|y| / (1 + exp(s|y|))`, and these functions of `s` are linearly independent for different `|y|`.

## Concerns

- Theorem 5 is the longest proof of the paper. It needs free attention weights for scores with
  normalized queries and keys, which `SkipsLean` does not have. The library `HyperLatent` has a form for
  any analytic scores that may serve.
- The scope of Theorem 2 in the paper includes layers with normalized queries and keys. For these (F2) is
  not in `SkipsLean`, so the first version leaves them out. `HyperLatent` has (F2) for residual networks
  of any layers with two properties, one of them for any analytic scores, so with skips it should
  follow from there. Without skips the proof of Theorem 5 of the companion paper has to be redone.
