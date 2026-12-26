# LinearHybrid: linear attention in hybrid networks

A formalization, in Lean 4 with Mathlib, of "Linear Attention in Hybrid Language Models Has Almost No
Redundant Parameters" (`paper docs/in_progress/linear_attn_abstract`). **Work in progress:** see
[`STATUS.md`](STATUS.md) for what is proved, the plan, and the open points.

This is a library of its own beside `SkipsLean` and `HyperLatent`. Its files are `LinearHybrid.lean` and
the folder `LinearHybrid/`, its namespace is `LinearHybrid`, and it has its own entry in
`lakefile.toml`. It imports the other two libraries; neither of them imports it, and no file of theirs
was changed for it. Build it with `lake build LinearHybrid`.

## Files

- `Memory/Defs.lean`: the memory of a head, equation (2).
- `Memory/ChangeOfBasis.lean`: Proposition 1.
