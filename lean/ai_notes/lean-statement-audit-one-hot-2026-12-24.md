# Reader report: softmax output and one-hot inputs, 24 December 2026

This report compares the statements of `SkipsLean/OneHot/` with the last appendix of the extended abstract
("Language models: softmax output and one-hot inputs"), in two readings. The reader did not write the
statements. The proofs were not read; the axiom check covers them.

## Result

No Lean statement contradicts the paper, and no hypothesis of the main theorems goes beyond the scope of the
paper.

| Item | Verdict |
|---|---|
| `funDimOneHot` | the rank of the Jacobian of all outputs on all `V^T` sequences, the definition of the paper |
| Proposition on the softmax output | equal; `OneHot/Softmax.lean` for any batch and any reference output, `OneHot/SoftmaxNetworks.lean` for the values and the bounds of the theorems on residual and on skipless networks |
| Theorem on one-hot inputs, the twelve values without a softmax | equal; Lean is more general in the later attention blocks (their number of heads, any kernel with `KernelAt`) |
| Its part for `ε = 0` without skips | equal; `JoinedToEqualWords` uses the connected component of an open set of a finite-dimensional space, which is the set that continuous paths reach |
| The upper bounds, also for small vocabularies | equal, for every vocabulary with at least `d` words |
| The twelve values with a softmax at the end | equal |
| `core_exact`, `core_sphere`, `core_sphere_residual` | the steps of the proof, the first and the third under weaker hypotheses |

## Remarks, all applied

First reading: the values and bounds with a softmax on real inputs were only a conditional statement
(`OneHot/SoftmaxNetworks.lean` was added), the upper bounds had a hypothesis that no proof used, and four steps
of the sketch in the paper lacked a condition or a reason. Second reading: the softmax values with identity
skips asked every token to see itself, where one token is enough, and two steps of the sketch lacked a reason.

## Numeric checks of the reader

Exact Jacobians on all sequences of two tokens, for one attention layer alone or with a tanh layer, `d = 2, 3`,
the three normalizations, with and without skips, 4 to 10 words: 80 of 84 runs gave the count of the theorem.
Three of the others were rounding errors and agreed in higher precision or in repeated runs. One was a true
exception with a small vocabulary (`d = 2`, two heads, `ε = 0`, identity skips, 4 words).
`one_hot_inputs_check_2026-12-24.py` has further checks.
