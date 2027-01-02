# Symmetry strips: a transformer with and without skips

Spectra of the Jacobian of the parameter-to-output map for one small transformer: an embedding (6 by 4), a GELU MLP
(4 -> 16 -> 4), attention (2 heads of width 2), a GELU MLP, attention, and an unembedding (4 by 6); sequences of 3
tokens, no mask, no biases; 432 parameters, and 496 with learned skips. Six networks: without skips, with identity
skips and with learned skips, each without normalization and with pre-RMSNorm (eps = 1e-5). 20 draws; in each draw all
six networks share the weights and the 4000 input sequences, and the learned skips are drawn after them. Every weight
and input entry is normal with mean 0 and variance one over the fan-in (inputs: variance 1).

Ranks, the same in all 20 draws (read at the largest gap of the singular values) and equal to the number of
parameters minus the dimension of the symmetries:

| | without skips | identity skips | learned skips |
|---|---|---|---|
| no normalization | 320 | 384 | 384 |
| pre-RMSNorm | 370 | 394 | 434 |

## Files

- `mixed_spectra.py` -> `mixed_spectra.npz`: without skips and with identity skips (about 7 minutes on 2 cores).
- `learned_mixed_spectra.py` -> `learned_mixed_spectra.npz`: with learned skips (about 5 minutes).
- `draw_strips.py` -> `strips_mlp_attention_learned.pdf` and `.png`: the figure. Along the axis, one vertical strip per
  symmetry or gain, with its dimension; the script asserts every count. The strips are in two rows. Below: the networks
  without learned skips (432 parameters), where one global change of basis and the head symmetries follow the rank
  with identity skips; past these parameters the row is marked "N/A". Above: the network with learned skips (496 parameters). A strip that both rows have in the same
  place takes the whole height. The key gives each number with its formula,
  for example 24 = #Layers x d_model (d_model - 1)/2 under pre-RMSNorm. Here #Layers = 4 counts the two MLPs and the
  two attention layers, #Heads = 4 counts all attention heads, and d_head = 2 is the width of a head.
- `draw_strips_paper.py` -> `strips_transformer.pdf`: the same figure at the width of the text, as in the extended
  abstract (`paper docs/extended_abstract/figs/`).
- `post_image.py` -> `strips_mlp_attention_learned_with_caption.png`: the figure with one line under it.

```
python3 mixed_spectra.py mixed_spectra.npz
python3 learned_mixed_spectra.py learned_mixed_spectra.npz
python3 draw_strips.py mixed_spectra.npz learned_mixed_spectra.npz strips_mlp_attention_learned.pdf
python3 draw_strips_paper.py mixed_spectra.npz learned_mixed_spectra.npz strips_transformer.pdf
python3 post_image.py strips_mlp_attention_learned.png strips_mlp_attention_learned_with_caption.png \
  'Embedding $\rightarrow$ GELU MLP $\rightarrow$ attention $\rightarrow$ GELU MLP $\rightarrow$ attention $\rightarrow$ unembedding; $d_{\mathrm{model}} = 4$, 2 heads per attention, $d_{\mathrm{head}} = 2$. 432 parameters, 496 with learned skips.' 13.5
```

## With mixture-of-experts layers

The same picture for a transformer whose MLPs are mixtures of experts: an embedding (6 by 4), attention (2 heads of
width 2, causal mask), 4 SwiGLU experts with 4 hidden units each and a router, attention, experts, and a readout
(4 by 6); sequences of 3 tokens, no biases, 592 parameters. A token uses the two experts with the largest logits
(top-2, with the softmax of these two logits), or one (top-1, with the softmax of all logits), or all four.

Ranks with top-2 routing, the same in all 20 draws and equal to the number of parameters minus the dimension of the
symmetries; top-1 and all four experts give the same four numbers (5 draws each):

| | without skips | identity skips |
|---|---|---|
| no normalization | 440 | 504 |
| pre-RMSNorm | 490 | 514 |

The 1000 input sequences are chosen so that every expert is used in at least 125 of them. With 1000 random ones
(`plain`), an expert of the network without skips and normalization gets at most 14 tokens in 3 of 25 draws, and the rank is
then smaller.

- `moe_spectra.py` -> `moe_spectra.npz`, and the printed ranks in `moe_spectra.out` (about 15 minutes on 2 cores). The
  script also compares the Jacobian with the selections held fixed, as in backpropagation, with differences of the
  network that selects anew.
- `draw_moe_strips.py` -> `strips_moe.pdf` and `.png`: the figure for top-2.

```
python3 moe_spectra.py moe_spectra.npz > moe_spectra.out
python3 draw_moe_strips.py moe_spectra.npz strips_moe.pdf
```

The proofs are in `lean/MoE`.
