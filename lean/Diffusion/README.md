# Diffusion: two timesteps fix the basis of a diffusion transformer

A formalization, in Lean 4 with Mathlib, of "Two Timesteps Fix the Basis of a Diffusion Transformer"
(`paper docs/in_progress/diffusion_abstract`). All its numbered statements are proved, except the
equality in Theorem 6 and Proposition 17, with the five lemmas that only their proofs use.
[`STATEMENTS.md`](STATEMENTS.md) puts them beside their Lean names and says where the two differ and
what is not formalized.

This is a library of its own, beside the one of the extended abstract. Its files are `Diffusion.lean`
and the folder `Diffusion/`, its namespace is `Diffusion`, and it has its own entry in
`lakefile.toml`. It imports `SkipsLean` and a few general files of `HyperLatent`; neither of them
imports it, and no file of theirs was changed for it.

## Where to start

- Theorem 1: `Basis/TwoTimesteps.lean`. Theorems 2 and 4, Corollary 3 and Proposition 16 with all widths
  written out: `Main.lean`. The networks are defined in `Gains/Defs.lean`.
- Theorem 5: the network is `Design/QwenImage21.lean`, the scope and the inputs are `Exact/Good.lean`
  (`InScope`, `Rich`), and the theorem is `Exact/Theorem.lean`.
- The reductions of Theorem 6: `Design/QwenImageReduction.lean` and `Design/WanReduction.lean`.
- The functional dimension is `funDimOn` in `General/FunDim.lean`.

## Building

In the folder `lean/`, with [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get      # downloads the compiled Mathlib
lake build Diffusion    # must finish with no `sorry` warning
```

`lake build` without a name builds `SkipsLean` only.
