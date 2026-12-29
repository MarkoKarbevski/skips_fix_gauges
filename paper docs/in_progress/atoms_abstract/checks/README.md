# Numerical checks

The scripts check the counts of the paper and remove the redundant parameters with the formulas of its proofs. The proofs do not use them.
Everything runs on a CPU in double precision. Run the scripts from this folder. The files in `output/` are the outputs that the paper reports.

| Script | What it does | Output |
|---|---|---|
| `mace_networks.py` | builds MACE networks from the public code, computes the Jacobian, and holds the counts for both designs | |
| `products.py` | counts the independent products with characters, in whole numbers, and compares them with the coefficients of the code: Table 2 | `products.txt` |
| `reduced_option.py` | the numbers of weights with the option `use_reduced_cg` of the public code | `reduced_option.txt` |
| `mace_count.py` | the rank of the Jacobian of 11 small MACE networks | `mace_count.txt` |
| `mace_reduce.py`, `mace_reduction_check.py` | the formula of Appendices B, C and E, applied to 19 networks with random weights | `mace_reduction.txt` |
| `mace_table.py` | the counts for the released MACE files, with the sizes read from the files | `mace_table.txt` |
| `mace_released.py` | the formula on the weights of 14 released MACE models | `mace_released.txt` |
| `mace_nonlinear.py`, `mace_nonlinear_reduce.py`, `mace_nonlinear_released.py` | the same three steps for MACE with gates and for the released MACE-MH-1 | `mace_nonlinear.txt`, `mace_nonlinear_reduction.txt`, `mace_nonlinear_released.txt` |
| `gated.py`, `gated_reduce.py` | the counts and the formula for NequIP and SevenNet: the rules of Appendix D | |
| `nequip_networks.py`, `nequip_count.py`, `nequip_reduction.py`, `nequip_table.py` | NequIP with the current public code | `nequip_count.txt`, `nequip_reduction.txt`, `nequip_table.txt` |
| `nequip_paper_networks.py`, `nequip_paper_count.py`, `nequip_paper_reduction.py`, `gnome_count.py` | the networks of the NequIP paper, and GNoME, with the first public code | `nequip_paper_count.txt`, `nequip_paper_reduction.txt`, `gnome_count.txt` |
| `sevennet_networks.py`, `sevennet_count.py`, `sevennet_reduction.py`, `sevennet_table.py`, `sevennet_released.py` | SevenNet, and the released SevenNet-0 | `sevennet_count.txt`, `sevennet_reduction.txt`, `sevennet_table.txt`, `sevennet_released.txt` |
| `allegro_networks.py`, `allegro_count.py`, `allegro_reduce.py` | Allegro | `allegro_count.txt`, `allegro_reduction.txt` |
| `elements.py` | the shares of Figure 3a | `elements_mace.txt`, `elements_nequip.txt` |
| `untouched.py` | the histograms of Figure 3b | `untouched.txt` |
| `public_models.py` | collects the counts of all public models: Table 4 | `public_models.txt` |
| `figures.py` | draws the three figures into `../figs/`, from the files in `output/` | |
| `structures.py`, `read_released.py` | the crystals and molecules; a reader for released files that runs no code from them | |

## Environments

- MACE: Python 3.13, `torch==2.6.0`, `e3nn==0.4.4`, `mace-torch==0.3.17`. For `reduced_option.py` also `cuequivariance` and `cuequivariance-torch`.
- NequIP, Allegro and SevenNet: `nequip==0.19.3`, `nequip-allegro==0.8.3`, `sevenn==0.13.0`.
- First NequIP code: the source of version 0.6.1 beside the MACE environment, with its folder in the environment variable `NEQUIP_OLD`.
- `products.py` uses the MACE environment, `public_models.py` needs only Python, and `figures.py` needs Matplotlib.

## Released files

`mace_released.py`, `mace_nonlinear_released.py`, `mace_table.py` and `untouched.py` take a folder with one subfolder for every file:

| Subfolder | File | Where |
|---|---|---|
| `mp0-small`, `mp0-medium`, `mp0-large` | `2023-12-10-mace-128-L0_energy_epoch-249.model`, `2023-12-03-mace-128-L1_epoch-199.model` (here renamed to `mace-mp-0-medium.model`), `2024-01-07-mace-128-L2_epoch-199.model` | release `mace_mp_0` of [mace-foundations](https://github.com/ACEsuit/mace-foundations) |
| `mp-2022-9` | `MACE_MPtrj_2022.9.model` | the same release |
| `mp0b-small`, `mp0b-medium` | `mace_agnesi_small.model`, `mace_agnesi_medium.model` | release `mace_mp_0b` |
| `mp0b2-large`, `mp0b3` | `mace-large-density-agnesi-stress.model`, `mace-mp-0b3-medium.model` | releases `mace_mp_0b2` and `mace_mp_0b3` |
| `mpa0`, `omat0-small`, `omat0-medium` | `mace-mpa-0-medium.model`, `mace-omat-0-small.model`, `mace-omat-0-medium.model` | releases `mace_mpa_0` and `mace_omat_0` |
| `mh1` | `mace-mh-1.model` | release `mace_mh_1` |
| `off23-small`, `off23`, `off23-large` | `MACE-OFF23_small.model`, `MACE-OFF23_medium.model`, `MACE-OFF23_large.model` | [mace-off](https://github.com/ACEsuit/mace-off) |

`sevennet_released.py` takes the file `checkpoint_sevennet_0.pth` of SevenNet-0 (11 July 2024), which comes with the package `sevenn`.
On two CPU cores no script takes more than about five minutes.
