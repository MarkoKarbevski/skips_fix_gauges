# Reading notes: modded-nanogpt master @ 4ea6b93 (2026-09-28), record #92 "ANVIL2" (PR #360), 0.665 min
Files read whole: README.md, records/track_1_short/2026-08-30_ANVIL2/README.md, train_gpt.py,
track_1_short/config.py, model/gpt.py, model/attention.py, model/layers.py, perf/kernels/qkv_rope.py,
perf/residual_fusion.py. Headers read: ngram_table.py, perf/kernels/{ngram_embed,value_embed,mlp}.py, canonical_mask.py.

## Sizes
vocab 50257 padded to 50304; d=768; H=6 heads; head_dim w=128; narrow u=64; 11 layers (0..10).
ATTN_LAYERS (0,1,2,3,5,8,10); NO_ATTN (4,6,7,9); NO_MLP (7,). LONG_WINDOW=WIDE_QK=(3,10) (q width 128, key offset).
PAIRED (0,2,5). HALF_V (1,8) (v width 64). NARROW_QK = (0,2,5) + (1,8) q width 64.
ATTN_GATE (3,10). XSA (1,3). CACHE (3,7). VALUE_EMBED (1,2,8,10); VE gates (1,2,8), 6 channels.
X0_INJECT (0,1,2,4,5,7). BIGRAM_INJECT (0,1,4,5,9). POST_GATE_LAYER 4. PARALLEL MLP at layer 8 (slot 11).
MUDD_GROUPS 12 (=2H, 64 channels each). LAST_LAYER_MUDD_COEFS 14. MLP hidden 2816. mudd hidden 64, gate hidden 64.
attn scales: narrow 0.13, wide 0.085 (YaRN-rescaled with windows). ROTARY_DIM 64: all of a narrow head, first half of a wide head.
RMSNorm eps = fp32 eps 1.1920929e-7 (F.rms_norm default opmath eps), stream and QK-norm alike.
n-gram table 84,602,880 rows x 768 (bigram half, trigram half), sign pool 8192 rows of +-1 per channel.
value_embeds: 4 planes x 50304 x 768. lm_head 768x50304 and embed 50304x768, tied until the extension stage, then untied.
Softcap: 23*sigmoid((logits+5)/7.5) before softmax. Validation masks non-canonical (prev,cur) pairs.

## Parameters (nn.Parameter)
lm_head.weight [768,50304]; embed.weight [50304,768]; value_embeds [4*50304,768]; ve_gate_bank [3,6,12];
qk_bank [48,256,768] (42 live groups = 7 slots x 6 pairs-of-heads... each group = 2 heads x 128 rows; narrow layers read leading 64 rows/head);
vo_bank [16,768,768] (14 live: V,O per slot; half-V layers read leading 64 per head);
mlp_bank [12,2,2816,768] (slot 7 dead; slot 11 = parallel MLP of layer 8);
smear_gate Linear(12,1); post_lambdas [11,2]; resid_lambdas [11,2]; scalars [22 sa_lambdas + smear_lambda + skip_lambda + pad];
mudd_w1 [2,64,768]; mudd_w2 [2,14,64]; mudd_b2 [2,14]; mudd_w2g [14,12,64];
_mudd_gate_scale (); mudd_gate_w1 [2,64,768]; mudd_gate_w2 [2,23,64]; mudd_gate_b2 [2,23].
n-gram table: NgramTable (not in state_dict).

## Forward: see spec/network_spec.md (written from gpt.py forward(), attention.py, qkv_rope.py).
