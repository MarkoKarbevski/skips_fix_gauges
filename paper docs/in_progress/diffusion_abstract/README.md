# Two Timesteps Fix the Basis of a Diffusion Transformer

A draft by Marko Karbevski. It carries the results of the extended abstract in `paper docs/extended_abstract/`
over to diffusion transformers, which run the same weights at many timesteps and rescale their hidden states by vectors computed
from the timestep. It treats the image models Qwen-Image-2.1 and Qwen-Image and the video models Wan 2.2.

| | One timestep, or no conditioning | Two or more timesteps |
|---|---|---|
| Change of basis, with skips | one orthogonal matrix for the whole network | signed permutations |
| Change of basis, without skips | one orthogonal matrix for every hidden state | signed permutations |
| What `L` skips unlock | `L d_model (d_model - 1) / 2` parameters | nothing |

- `diffusion_abstract.pdf`, `diffusion_abstract.tex`, `refs.bib`: the draft. The numbered statements are formalized in Lean (the library `lean/Diffusion`, Appendix F), except for the equality in Theorem 6 and for Proposition 17. Appendix G lists what we believe without a proof, our concerns, and what is to do.
- `figs/`: the figures. The computation graphs of the models (Figures 2 and 3) are `model_graphs` and `qwen_image_21_graph`, with their TikZ sources.
- `checks/`: the scripts behind every computed number, with their outputs and a README of their own.

To build: `latexmk -pdf diffusion_abstract.tex` in this folder.
