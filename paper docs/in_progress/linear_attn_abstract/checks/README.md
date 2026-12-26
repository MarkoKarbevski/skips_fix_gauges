# Numerical checks

The scripts check the formulas of the paper on small networks. They are evidence, and the proofs do not use them.
They need Python 3 with NumPy, JAX and, for the figures, Matplotlib. Everything runs on a CPU in double precision.
Run them from this folder. The files in `output/` are the outputs that the paper reports.

| Script | What it does | Output |
|---|---|---|
| `layers.py` | defines the layers of Appendix A, the number of symmetries inside each of them, and the networks | |
| `count_redundant.py` | measures the functional dimension of 134 networks (the rank of the Jacobian) and compares it with the formulas: the table of Appendix E | `output/count_redundant.txt` |
| `language_models.py` | measures the functional dimension of the same architectures when they read words, without and with a softmax at the end (three minutes) | `output/language_models.txt` |
| `reductions.py` | applies the reductions of Appendix C to 52 networks, counts the entries that they fix and compares the outputs before and after | `output/reductions.txt` |
| `spectra.py` | the singular values of Figure 1, for 20 draws of each network | `output/spectra.txt`, `output/spectra.npz` |
| `figures.py` | draws Figures 1 and 3 into `../figs/`, after `spectra.py` has written `output/spectra.npz` | |
| `trained_models.py` | evaluates the formulas at the sizes of published models: Table 2 and the numbers of Section 6 | `output/trained_models.txt` |

`output/spectra.npz` is not in the repository; `spectra.py` writes it in about fifteen minutes on two CPU cores.
`count_redundant.py` takes two to three minutes.

The computation graphs, Figures 2 and 4, are drawn in TikZ: `../figs/model_graph.tex` and `../figs/other_heads.tex`, with the shared
style in `../figs/graph_style.tex`. `pdflatex model_graph.tex` in that folder builds the first one.
