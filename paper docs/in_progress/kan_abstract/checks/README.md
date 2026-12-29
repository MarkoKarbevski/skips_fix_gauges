# Numerical checks

The scripts check the formulas of the paper on small networks. They are evidence, and the proofs do not use them.
They need Python 3 with NumPy, SciPy, PyTorch and, for the figures, Matplotlib. Everything runs on a CPU in double precision.
Run them from this folder. The files in `output/` are the outputs that the paper reports.

| Script | What it does | Output |
|---|---|---|
| `kan_layers.py` | defines the layers, the networks, and the numbers of redundant parameters that the paper predicts | |
| `count_redundant.py` | measures the rank of the Jacobian of 113 networks and compares it with the formulas: the table of Appendix E | `output/count_redundant.txt` |
| `rich.py` | finds which of 40 random networks of 16 shapes are rich in the sense of Appendix A, and measures one that is rich and one that is not | `output/rich.txt` |
| `reductions.py` | applies the formula of Section 6 to 38 networks, counts the entries that it fixes and compares the outputs before and after | `output/reductions.txt` |
| `spectra.py` | the numbers of Figure 2 | `output/spectra.txt`, `output/spectra.npz` |
| `figures.py` | draws Figures 1 and 2 into `../figs/`, after `spectra.py` has written `output/spectra.npz` | |
| `mnist.py` | trains the MNIST example of the public code efficient-kan and removes its redundant parameters | `output/mnist.txt` |
| `published_networks.py` | evaluates the formulas at the sizes of public KANs: Table 3 | `output/published_networks.txt` |

`output/spectra.npz` is not in the repository; `spectra.py` writes it. `mnist.py` takes the folder with the file `kan.py` of
[efficient-kan](https://github.com/Blealtan/efficient-kan), the folder with the four MNIST files, and a name for the file with the weights.
On two CPU cores `rich.py` takes about half an hour, and the other scripts take one to five minutes each.
