# Reader report: skipless networks with attention blocks under pre-RMSNorm

The changes to the paper named here were made before it was published. Paper lines are those of a trial copy; Lean paths are inside `SkipsLean/`. Statements only.

**Overall.** The eight theorems say what Theorem 5 (new sentence) and Corollary 6 say, or slightly more.
No Lean statement is weaker than the paper. One sentence of the paper is false (Discussion, "One case is
not proved here"), and two sentences of the sketch are literally inexact.

Extra checks, run from standard input with no file written: all eight theorems depend only on `propext`,
`Classical.choice`, `Quot.sound` in the current build, so the lemma of `AttentionFree.lean` announced as
open is closed there. I instantiated the SwiGLU gain theorem at an alternating attention/SwiGLU
transformer with the causal mask and H d_h = d, and the tanh theorem at attention alone without a mask.
Both elaborate, with every hypothesis discharged.

## 1. Network: Lean more general
Compared: l.226-228, 269-280, 316 with `Theorem.lean` `AttentionOrMlp`, `Network/Defs.lean` `Params`,
`hidden`, `eval`, `Network/Sum.lean`, `Network/Transformer.lean`.
- Each block is attention (no hidden units, d <= H d_h) or MLP (no heads, d <= d_hidden), in any order,
  L any (0 included). Embedding and readout, no biases, `M = 0` for no skips. The scores have 1/sqrt(d_h).
- More general: H, d_h, d_hidden may vary by block; d <= H d_h with d_h <= d replaces H d_h = d.
- Attention alone: all `hid l` empty; any of the four theorems applies.
- Nothing in the paper's scope is excluded. d_in, d_out >= d >= 2 is in both.
- An empty part adds no parameters and no output (`f_sum_mul_of_isEmpty_left/right`).
- Limit shared with the paper: one mask `sees` for all heads and blocks. A model that alternates
  sliding-window and full attention is covered by neither wording.

## 2. Normalization: matches
l.282-287 with `Basic/RMSNorm.lean` `rmsRow`, `rmsNorm`, and `Defs.lean`: v / sqrt(|v|^2/d + eps), eps > 0,
before every block and before the readout; same eps everywhere.

## 3. Mask: matches
l.228, 316, 557 with `hrefl : forall t, sees t t` and `t1 != t2`, `sees t2 t1`.
- `hrefl` is "every token attends to itself"; t2 is the scope's token that attends to itself and to
  another; t1 != t2 forces at least two tokens.
- No mask, causal and sliding window (reaching at least one other token) all satisfy both.
- No position bias, no rotary embedding: `Arch.attention` has neither, as the paper says.

## 4. Value: matches
- Stated as fd + (L+1)(d(d-1)/2) + 2 sum H d_h^2 (+ sum d_hidden if gated) = P, so P is never truncated.
- d - 1 is safe (d >= 2) and d(d-1)/2 is an exact division.
- P = `finrank` of `Params` = number of entries (3 H d_h d + H d_h d per attention block;
  2 d d_hidden + d_hidden d per gated block).

## 5. Almost all weights, functional dimension: matches
- `funDim` (`Dimension/Functional.lean`) is the supremum over finite batches of the rank of the Jacobian,
  bounded by P and attained. All maps are analytic, so no `fderiv` takes a default value.
- "Almost all": every additive Haar measure on `Params` with its Borel sigma-algebra, i.e. Lebesgue up to
  a factor.

## 6. Exact gain: matches
l.231-233 with `..._residual_rmsNorm_eq_add`: fd(skips 1) = fd(skips 0) + L d(d-1)/2 at the same weights.
- `0 < card (dh l)` excludes nothing. In an attention block it follows from d <= H d_h and d >= 2. In a
  block without heads `dh l` occurs in no parameter, so take one element (1 <= d keeps `width_head`).

## 7. Intermediate definitions: no vacuity
- They do not occur in the final statements; only `AttentionOrMlp` does, and it is satisfiable (above).
- `HasBlockStep` quantifies over `Regular` weights. `Rank.lean` builds one regular parameter from the
  chosen blocks and full-rank E, D (uses d <= d_in, d_out), so the hypothesis is never empty.
- `BlockStep` is a real condition: `SuffixFlat` holds at Z = 0, eta = 0, and dim V <= s bounds the count.
- `IsAttentionBlock`, `IsMlpBlock`, `IsGatedBlock` are renamings of rows and columns plus an equation for
  f, and are constructed for the networks of the theorems by `isAttentionBlock_sum` and its two analogues.

## 8. Sketch (l.758-764): true, with two inexact sentences
- "it uses of the network after the block only that ...": true. The MLP steps assume only `A.chi = rmsNorm`,
  analytic blocks and `Regular`, used through the injective derivative on a dense set. tanh does not even
  use the normalization after the block.
- Rates linearly independent over Q: true (`ae_linearIndependent`, `dense_generic_af`; Lean states "dense"
  for xi, and almost all xi follows, the exceptions being countably many zero sets).
- "along the ray the identity is an analytic function of 1/t and of these small terms": **inexact**. The
  left side is t^4 times such a function (`headsLHS_smul_af`).
- Free weights under a mask: true and complete. Lean asks row sums 1 and weight 0 on unseen tokens;
  negative numbers are allowed.
- "the identity becomes the one for the network after the block, with one more term of degree three in n":
  **inexact**. The cubic term is in the direction in which the hidden state moves,
  h Z' - c(n) h with c quadratic in n (`hV` in `AttentionStep.lean`), not a term of the identity itself.
- "Subtract it at the output of the block" needs sum_i C_i invertible. True for almost all weights, not said.
- "Its part of first order ... shows": true. I checked by degrees in the two rows that the first order
  suffices: degree 1 gives C', degree 5 gives Z antisymmetric, degree 3 gives M'. Lean also uses the second
  and third orders, so its route differs.
- The two displayed equations: match `headsStep_of_free`, signs included.
- Not said: when a later block is an attention block, the injective derivative needs a proof of its own
  (`AttentionInvertible.lean`), which also uses that every token attends to itself.

## 9. Other sentences
- Contributions, l.124: true for the blocks of Theorem 5; silent on position biases and rotary embeddings.
- End of Section 2, l.166: same; "transformers" includes rotary ones, for which this is not proved.
- Discussion, l.239: "skipless transformers under pre-RMSNorm among them" is **too broad** for the same reason.
- Discussion, l.241: "One case is not proved here" is **false**. Under pre-RMSNorm the equality at depth is
  also unproved with a position bias, with rotary embeddings, or if some token does not attend to itself.
- Table 1, attention row: true.
- Table 2, starred rows and caption: true.
- Appendix B, masks (l.557): true. "The four results" now follows a sentence on a fifth result and can be
  misread.
- Appendix B, literature (l.555), last sentence: true.
- Scope (l.316), "cor:gain hold with this count" for rotary: true, but only its lower bounds say anything.
- Part (iv) of the reduction inside the blocks now also covers these skipless transformers: consistent.
  The paper already says that part is not formalized.
- Future work (l.261), "if the bound ... is attained": still true; that model has LayerNorm and biases.

## What must be changed
1. l.241, replace the first two sentences and the start of the third:
   "Two cases are not proved here. For skipless networks with attention blocks at depth, we do not prove that
   the bound of \cref{thm:skipless} is attained without normalization, although the ranks that we compute
   agree with it, nor under pre-RMSNorm when the scores have a position bias or rotary embeddings or some
   token does not attend to itself. Without normalization, for attention blocks with one head, without an
   embedding and a readout, \citet[Proposition~4.2]{konda2026identifiability} proves it."
2. l.239: "..., among them skipless transformers under pre-RMSNorm whose attention scores have no position
   bias and no rotary embedding."
3. Sketch: "so along the ray the identity is, up to a factor $t^4$, an analytic function of $1/t$ and of
   these small terms".
4. Sketch: "and the identity becomes the one for the network after the block, except that the direction in
   which its hidden state moves has one more term, of degree three in $n$."

## Recommended, not required
5. l.166: "and under pre-RMSNorm also for transformers that combine them with attention blocks without
   position biases or rotary embeddings". l.124: add "(without position biases or rotary embeddings)".
6. l.557: "The first four results also hold when every head adds ...", and later "the first four results hold
   under a mask ...".
7. l.316: "and the lower bounds of \cref{cor:gain}" for "and \cref{cor:gain}".
8. Sketch, before "Subtract it": "For almost all weights $\sum_i C_i$ is invertible, so every hidden state is
   such an output." After the first use of the injective derivative: "For an attention block this uses that
   every token attends to itself." Add `DepthMixed/AttentionInvertible.lean` to its Lean line.

No change is needed in the Lean statements.
