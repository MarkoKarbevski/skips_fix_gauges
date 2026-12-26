# Checks for "Two Timesteps Fix the Basis of a Diffusion Transformer"

Every number of the paper that comes from a computation is made by a script of this folder. The small networks need `jax`, `numpy`
and, for the figure, `matplotlib`. The released weights are read over HTTP from Hugging Face, one block at a time, with `numpy`,
`scipy` and `curl`.

| Script | What it does | Output, in `output/` | Time on two cores |
|---|---|---|---|
| `campaign.py` | the rank of the parameter Jacobian of small networks against the counts of the paper (Table 4) | `campaign.csv` | half an hour |
| `theorem5_scope.py` | the same for the design of Qwen-Image-2.1 at `d_model = 16`, the smallest width of Theorem 5, and at `d_model = 8` with one hypothesis dropped at a time | `theorem5_scope.txt`, `theorem5_beyond.txt` | six minutes |
| `figure1.py` | the singular values of Figure 1, and the figure | `figure1_singular_values.npz` and `../figs/spectra_timesteps.pdf` | twelve minutes |
| `counts.py` | parameters, redundant parameters and timestep pathway of the released models, from the shapes of their weights (Theorem 5, Proposition 6, Tables 2 and 3) | `counts.txt` | two minutes |
| `released_qwen21.py` | the reduction of Appendix C on the released Qwen-Image-2.1-Turbo, and the outputs before and after it | `released_qwen21.txt` | half an hour, 14 GB of downloads |
| `released_wan22_5b.py` | the same for Wan2.2-TI2V-5B | `released_wan22_5b.txt` | a quarter of an hour, 20 GB of downloads |
| `ratios.py` | the hypotheses of Theorem 1 and Proposition 7 at the timesteps of Qwen-Image-2.1-Turbo | `ratios.txt` | one minute |
| `proportional.py` | how far the trained scales and gates are from proportional, and the smallest error with which the trained matrices absorb a rotation (Appendix E) | `proportional.txt` | seven minutes, 2.7 GB of downloads |

`minidit.py` holds the small networks: one stream (Theorem 2, DiT, Qwen-Image-2.1), two streams with joint attention (Qwen-Image),
and self-attention with cross-attention to the text (Wan 2.2). Each has the function, the shapes of its parameters and its count.
`weights.py` reads shapes and tensors of released files.

The computation graphs, Figures 2 and 3, are drawn in TikZ: `../figs/model_graphs.tex` and `../figs/qwen_image_21_graph.tex`, with the
shared style in `../figs/graph_style.tex`. `pdflatex model_graphs.tex` in that folder builds the first one.

The rank is the number of singular values above `1e-13` of the largest, in double precision with exact derivatives, after the columns
of the Jacobian have been scaled to norm one. `campaign.csv` has the singular value at the count (`s_rank`) and the next one (`s_next`).
