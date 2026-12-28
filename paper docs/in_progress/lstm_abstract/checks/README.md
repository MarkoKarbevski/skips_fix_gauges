# Numerical checks

The scripts check the formulas of the paper on small networks. They are evidence, and the proofs do not use them.
They need Python 3 with NumPy, JAX and, for the figure, Matplotlib. Everything runs on a CPU in double precision.
Run them from this folder. The files in `output/` are the outputs that the paper reports.

| Script | What it does | Output |
|---|---|---|
| `layers.py` | defines the layers of Appendix A, the networks, and the numbers of redundant parameters that the paper predicts | |
| `count_redundant.py` | measures the functional dimension of 105 networks (the rank of the Jacobian) and compares it with the formulas: the table of Appendix F without its two rows on words | `output/count_redundant.txt` |
| `language_models.py` | the same for 88 networks that read words, without and with a softmax, a bias in the readout and tied weights | `output/language_models.txt` |
| `reductions.py` | applies the reductions of Appendix D and Proposition 4 to 72 networks, counts the entries that they fix and compares the outputs before and after | `output/reductions.txt` |
| `spectra.py` | the singular values of Figure 2, for 20 draws of each network | `output/spectra.txt`, `output/spectra.npz` |
| `figures.py` | draws Figure 2 into `../figs/`, after `spectra.py` has written `output/spectra.npz` | |
| `published_models.py` | evaluates the formulas and the counts of symmetries at the sizes of published networks: Table 2 | `output/published_models.txt` |
| `published_architectures.py` | the same as `count_redundant.py` for 8 small versions of GNMT, ELMo and the speech recognizer of Table 2 | `output/published_architectures.txt` |

`output/spectra.npz` is not in the repository; `spectra.py` writes it. Every script takes one to three minutes on two CPU cores.

Figure 1 is drawn in TikZ: `../figs/model_graph.tex`, with its style in `../figs/graph_style.tex`. `pdflatex model_graph.tex` in that
folder builds it.
