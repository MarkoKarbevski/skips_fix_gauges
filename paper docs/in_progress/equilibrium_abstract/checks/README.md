# Numerical checks

The scripts check the formulas of the paper on small networks. They are evidence, and the proofs do not use them.
They need Python 3 with NumPy, PyTorch and, for the figures, Matplotlib. Everything runs on a CPU in double precision.
Run them from this folder. The files in `output/` are the outputs that the paper reports.

| Script | What it does | Output |
|---|---|---|
| `equilibrium.py` | defines the networks, finds their equilibria, computes the exact Jacobian, and holds the numbers of redundant parameters that the paper predicts | |
| `count_redundant.py` | measures the rank of the Jacobian of 110 networks and compares it with the formulas: the table of Appendix E | `output/count_redundant.txt` |
| `reductions.py` | applies the formula of Section 6 to 39 networks, counts the entries that it fixes and compares the outputs before and after | `output/reductions.txt` |
| `spectra.py` | the numbers of Figure 2, and of the skips with a factor in Appendix D | `output/spectra.txt`, `output/spectra.npz` |
| `figures.py` | draws Figures 1 and 2 into `../figs/`, after `spectra.py` has written `output/spectra.npz` | |
| `mnist.py` | trains an equilibrium network with an identity skip on MNIST and removes its redundant parameters | `output/mnist.txt` |
| `monotone.py` | removes the redundant parameters of the released monotone equilibrium network for MNIST | `output/monotone.txt` |
| `monotone_conv.py` | measures 7 small convolutional monotone networks, built with the public code | `output/monotone_conv.txt` |
| `published_networks.py` | evaluates the formulas at the sizes of the public monotone networks: Table 2 | `output/published_networks.txt` |

`output/spectra.npz` is not in the repository; `spectra.py` writes it. `mnist.py` takes the folder with the four MNIST files and a name
for the file with the weights. `monotone.py` takes the file `mnist_fc_model_trained.pt` of
[monotone_op_net](https://github.com/locuslab/monotone_op_net) and the folder with the MNIST files. It reads the numbers of that file
without running any code from it. `monotone_conv.py` takes the folder with the file `mon.py` of the same repository.
On two CPU cores `monotone_conv.py` takes about a quarter of an hour, and the other scripts take one to five minutes each.
