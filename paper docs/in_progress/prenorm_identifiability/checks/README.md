# Numerical checks

The scripts check steps of the proofs of the paper on small networks. They are evidence, not part of the proofs.
All use ε = 0.1. They need Python 3 with NumPy, SciPy and mpmath. The files in `output/` are the outputs that the
paper reports.

| Script | What it checks | Output |
|---|---|---|
| `expansion_check.py` | the three coefficients of the expansion at large inputs, for the five kinds of block, in 40 digits | `output/expansion_check_output.txt` |
| `sphere_lemma_rank_check.py` | the linear independence of the lemma on the sphere, by ranks on random unit vectors | `output/sphere_lemma_rank_check_output.txt` |
| `sphere_lemma_complex_check.py` | the two complex steps of that lemma: the residue (SiLU, tanh) and the growth (GELU) | `output/sphere_lemma_complex_check_output.txt` |
| `first_order_search.py` | the lemma on the hidden units: fits of the first-order term alone | `output/first_order/` |
| `blocks_witness_check.py` | the example in the proof of the lemma on the blocks | `output/blocks_witness_check_output.txt` |
| `flip_check.py` | the flips without normalization, and the same weights with pre-RMSNorm | `output/flip_check_output.txt` |
| `same_function_search.py` | searches for other weights with the function of a random network | `output/searches/` |
| `make_search_table.py` | prints the rows of the table of searches from `output/searches/` | |

A search is started as `python3 same_function_search.py kind L d m din dout seconds seed`, with `kind` one of
`gelu`, `silu`, `tanh`, `swiglu`, `geglu`. The command lines of the runs, with their seeds, are in
`output/commands.txt`. A search depends on the speed of the machine through its time limit, so a repetition gives
other counts.
