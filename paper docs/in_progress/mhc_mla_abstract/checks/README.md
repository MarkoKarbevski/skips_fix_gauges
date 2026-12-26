# Numerical checks

The scripts check the formulas of the paper on small networks and make every number of the paper that comes from a computation.
They are evidence, and the proofs do not use them. They need Python 3 with NumPy, JAX and, for the figure, Matplotlib. Everything
runs on a CPU in double precision. Run them from this folder, for example `python count_redundant.py > output/count_redundant.txt`.
The files in `output/` are the outputs that the paper reports.

| Script | What it does | Output, in `output/` | Time on two cores |
|---|---|---|---|
| `networks.py` | defines the layers, the networks, their exact Jacobians, and the counts of the paper | | |
| `normal_forms.py` | the reductions of Appendix E and the networks with fixed weights of Corollary 9 | | |
| `count_redundant.py` | measures the functional dimension of 150 networks (the rank of the Jacobian) and compares it with the counts: Table 3 | `count_redundant.csv`, `count_redundant.txt` | 13 minutes |
| `reductions.py` | applies the reductions to 96 networks, counts the entries that they fix and compares the outputs before and after; the same for Corollary 9 on 24 networks | `reductions.txt` | 2 minutes |
| `spectra.py` | the singular values of Figure 1, for 20 draws of each of the six networks | `spectra.npz`, `spectra.txt` | 4 minutes |
| `figures.py` | draws Figure 1 into `../figs/`, from `output/spectra.npz` | | |
| `trained_models.py` | evaluates the counts at the sizes of published models: Table 2 and the numbers of Sections 3 and 5 | `trained_models.txt` | |

The rank is the place of the largest gap between consecutive singular values, after the columns of the Jacobian have been scaled to
norm one. The rank on any batch is at most the functional dimension. `count_redundant.csv` has the singular value at the predicted
count (`s_r`) and the next one (`s_next`), both over the largest one.
