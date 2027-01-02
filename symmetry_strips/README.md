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
