# Diffusion: two timesteps fix the basis of a diffusion transformer

A formalization, in Lean 4 with Mathlib, of "Two Timesteps Fix the Basis of a Diffusion Transformer"
(`paper docs/in_progress/diffusion_abstract`). Work in progress: [`STATUS.md`](STATUS.md) says what is
proved, what we believe, and what is to do.

This is a library of its own, beside the one of the extended abstract. Its files are `Diffusion.lean`
and the folder `Diffusion/`, its namespace is `Diffusion`, and it has its own entry in
`lakefile.toml`. It imports `SkipsLean`; nothing in `SkipsLean` imports it, and no file of
`SkipsLean` was changed for it.

## Building

In the folder `lean/`, with [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get      # downloads the compiled Mathlib
lake build Diffusion    # must finish with no `sorry` warning
```

`lake build` without a name builds `SkipsLean` only.
