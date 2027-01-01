# Numerical checks

The scripts check the counts of the paper and remove the redundant parameters with the formulas of its proofs. The proofs do not use them.
Everything runs on a CPU, in double precision except for the forecast and the training of the GCNs. Run the scripts from this folder. The files in `output/` are the outputs that the paper reports.

| Script | What it does | Output |
|---|---|---|
| `graph_networks.py` | builds small versions of ten networks as in their public codes, holds the counts, and computes the rank of the Jacobian: Table 10 | `graph_networks.txt` |
| `reductions.py` | the formulas of Appendix A, applied to the same networks with random weights: Table 10 | `reductions.txt` |
| `published.py` | the counts and the formulas at the published sizes, and the networks on one graph: Tables 2, 4 and 9, Figure 1 | `published.txt` |
| `graphcast.py` | GraphCast: the forward pass, the formula of Appendix B and its count | |
| `graphcast_small.py` | the rank, the count and the formula for four small GraphCast networks: Table 10 | `graphcast_small.txt` |
| `graphcast_released.py` | the formula on the three released models: Table 5 | `graphcast_released.txt` |
| `graphcast_weights.py` | the numbers without effect, compared with the initialization: Table 6 and Figure 2b | `graphcast_weights.txt` |
| `graphcast_forecast.py` | a real forecast with the public code, before and after: Table 7 | `graphcast_forecast.txt` |
| `economy_networks.py` | eight networks for fraud, stocks and supply chains: the layers, the formulas of Appendix C at the published sizes, and the rank of the Jacobian of small versions: Tables 3 and 10 | `economy_networks.txt` |
| `nexus_features.py` | how many of the 378 features of NEXUS are free | `nexus_features.txt` |
| `morpheus_released.py` | the released weights of Morpheus: which ones were never trained, and the same outputs without the redundant ones | `morpheus_released.txt` |
| `schnet_released.py` | the formula on 12 trained SchNet models, and energies of 400 molecules | `schnet_released.txt` |
| `citation.py`, `one_graph.py` | six graphs, the ranks of Theorem 3 and the rank of the Jacobian of the GCN: Table 8 and Figure 3b | `one_graph.txt`, `one_graph_pubmed.txt` |
| `train_gcn.py` | trained GCNs, their tables and the closest linear models | `train_gcn.txt` |
| `figures.py` | draws the three figures into `../figs/`, from the files in `output/` | |

## Environments

- All scripts except the next one: Python 3.13, `torch==2.16.0`, `numpy==2.5.3`, `scipy==1.18.1`, `matplotlib==3.11.2`.
- `graphcast_forecast.py`: Python 3.13, `jax==0.12.2`, `dm-haiku==0.0.17`, `jraph==0.0.6.dev0`, `chex==0.1.92`, `xarray==2026.12.0`, `trimesh==5.2.6`, `h5netcdf==1.9.0`, `rtree==1.4.1`, and the sources of [graphcast](https://github.com/google-deepmind/graphcast) (commit `fc3087e`) and [xarray_jax](https://github.com/google-deepmind/xarray_jax) (commit `16e47fa`).

## Files from other places

- **GraphCast.** The bucket [dm_graphcast](https://console.cloud.google.com/storage/browser/dm_graphcast), folder `graphcast/`. The scripts expect these names:

| Here | In the bucket |
|---|---|
| `full.npz` | `params/GraphCast - ERA5 1979-2017 - resolution 0.25 - pressure levels 37 - mesh 2to6 - precipitation input and output.npz` |
| `operational.npz` | `params/GraphCast_operational - ERA5-HRES 1979-2021 - resolution 0.25 - pressure levels 13 - mesh 2to6 - precipitation output only.npz` |
| `small.npz` | `params/GraphCast_small - ERA5 1979-2015 - resolution 1.0 - pressure levels 13 - mesh 2to5 - precipitation input and output.npz` |
| `era5_1deg_13.nc` | `dataset/source-era5_date-2022-01-01_res-1.0_levels-13_steps-01.nc` |
| three files of statistics | `stats/` |

- **SchNet.** [trained_schnet_models.zip](http://www.quantum-machine.org/datasets/trained_schnet_models.zip). The script reads the numbers without running code from the files.
- **Morpheus.** The files `model/model.pt`, `training.csv` and `validation.csv` in the folder `examples/gnn_fraud_detection_pipeline` of [Morpheus](https://github.com/nv-morpheus/Morpheus). The script reads the numbers without running code from the file.
- **QM9.** [gdb9.tar.gz](https://deepchemdata.s3-us-west-1.amazonaws.com/datasets/gdb9.tar.gz) in the form of DeepChem.
- **Cora, Citeseer, Pubmed.** The files `ind.*` of [planetoid](https://github.com/kimiyoung/planetoid).
- **Texas, Cornell, Wisconsin.** The folders `new_data/` of [geom-gcn](https://github.com/graphdml-uiuc-jlu/geom-gcn).

On two CPU cores no script takes more than about twelve minutes.
