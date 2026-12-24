# The Lean statements on the theorem of Vlačić and Bölcskei compared with their paper (24 December 2026)

The paper: V. Vlačić and H. Bölcskei, *Affine Symmetries and Neural Network Identifiability*, Advances in Mathematics
376 (2021), 107485, arXiv 2006.11727v2, read whole. The files: `Residual/TanhNetworks.lean` and `TanhIdent/`. The reader did
not write them. The proofs were not judged. All corrections of the parts A and B, and an example of a regular
network, are in the files now; the line numbers refer to the version that was read.

## Verdicts

1. **Main theorem: yes.** `TanhNet.output_eq_iff_isoUpToSigns` says what Proposition 2 says for
   `𝒩_G` and `tanh`. No case of the paper is excluded, nothing makes it weaker or vacuous, and
   `Regular` is satisfiable (two examples compiled).
2. **Layered case: yes.** In the paper `𝒩_L ⊂ 𝒩_G` and the isomorphism is one relation, restricted,
   so the header may say that the layered case is the same statement for a smaller class. The
   library has no definition of "layered".
3. **Affine symmetries: faithful, with two side conditions.** `IsAffineSymmetry` is Definition 1,
   and the family reading of (ii) is the right one. `isAffineSymmetry_tanh` is Lemma 2 with
   `α_s ≠ 0` and `β_s ≠ 0` added; both are needed, because the paper's Lemma 2 read to the letter
   fails without them. `ReducibleByAffineSymmetry` and `irreducible_iff` are the paper's formal
   definition of reducible and Lemma 1, but that definition is number 16, not 8.
4. **Headers: six sentences are wrong or too strong, eight more are unclear.** The worst: the
   bullet "Definition 7 … `IsoUpToSigns`", "Definition 8" (twice), "null-net condition … (their
   Proposition 1)", and "The proof is not the one of that paper". The quotation of Proposition 2,
   its number, the journal reference, and the references to Fefferman and Sussmann are right.
5. **Other objections: none against the main statement.** A referee would ask that the header say
   that `V_out` is not stored, that `lvl` is data, that the function enters as a hypothesis, and
   that an example of a regular network be in the library.


## Details, by severity

### A. Wrong or too strong sentences

**A1. `Main.lean` line 18: "Definition 7 and the relation `∼_±`: `IsoUpToSigns`."**
Definition 7 is "Identifiability" (TeX lines 319–329). The relation `∼_±` has no number: it is
defined in the paragraph after Definition 7 (lines 334–342). Proposed:

> * The relation `∼_±`, isomorphic up to sign changes (the paragraph after Definition 7):
>   `IsoUpToSigns`.
> * Definition 7, identifiable up to an equivalence relation: `IsoUpToSigns.refl`, `.symm`,
>   `.trans` (an equivalence relation), `IsoUpToSigns.output_eq` (it keeps the function),
>   `isoUpToSigns_of_output_eq` (the same function gives isomorphic networks).

**A2. `AffineSymmetries.lean` line 9 "(their Definitions 1 and 8)" and line 140 "(their
Definition 8)".** Definition 8 (lines 427–429) is one informal sentence: irreducible means "does not
admit a ρ-reduction". The three conditions that `ReducibleByAffineSymmetry` copies are
Definition 16, "Irreducibility" (lines 779–787). Only Definition 16 asks for nonzero `α_u`, which
the Lean has and needs. Proposed: "their Definitions 1 and 16; Definition 8 is the informal
version". Definition 17 is "regular".

**A3. `Clusters.lean` lines 10–12: "this is the null-net condition for `tanh` on one input (their
Proposition 1)".** Three things are off.
- The null-net condition is Definition 9, not Proposition 1.
- Proposition 1 (lines 693–695) is for any `σ` that satisfies the two alignment conditions. For
  `tanh` it also needs Theorem 4.
- The Lean statement is more than the null-net condition: it includes the input `a z` as a term
  and does not ask for non-degeneracy.

Proposed: "This gives the general null-net condition (their Definition 9) for `tanh` on one input,
which they get from Proposition 1 and Theorem 4. `clusters` is the counterpart of their
Proposition 8 (ii)."

**A4. `Main.lean` lines 24–26: "The proof is not the one of that paper. It has the same start
…".** Too strong. The plan is the paper's in three places:
- induction on the depth with the same two cases as the proof of their Proposition 8 (the Lean
  even calls them E1 and E2);
- reduction from several inputs to one;
- the two networks joined into one irreducible network, as the network `Ã` in the proof of their
  Proposition 6.

What differs is the argument inside each step. Proposed text:

> The proof follows the plan of that paper, with other arguments in each step. In common, after
> Fefferman (1994): the node functions of a network with one input are continued to complex
> inputs, and by induction on the depth the poles accumulate at every point where a node function
> is not meromorphic (their Proposition 8); several inputs are reduced to one; two networks with
> the same function are joined into one irreducible network (their Proposition 6). Different:
> (1) no ρ-modification and ρ-isomorphism: nodes are matched by `φ'_{u'} = ± φ_u`, and weights are
> compared since `tanh` is injective; (2) in place of the alignment conditions (densities, Weyl,
> Carlson) a count of half-integer values in a local coordinate at a pole of any order;
> (3) in place of the clustering depth, isolated points of a countable closed set; (4) in place of
> input anchoring, the restriction to a line `t = x b`; (5) the induction proves linear
> independence of the node functions, the input and `1` for irreducible networks, degenerate or
> not; (6) Lemma 2 is not taken from Sussmann: it follows from (5) for one layer.

**A5. `AffineSymmetries.lean` lines 11–14: "the only affine symmetries of `tanh` are …".** Add
"with nonzero `α_s` and `β_s`", as the theorem has. Read to the letter, Definition 1 also admits
`(0, {(0, β, γ)})` and `(α tanh γ, {(α, 0, γ)})`, which Lemma 2 does not list. Both compile as
`IsAffineSymmetry Real.tanh …` in the check file. The side conditions cost nothing: Definition 16
supplies them where the lemma is used.

**A6. `Independent.lean` line 8: `TanhNet.eq_zero_of_forall`.** The theorem is
`TanhNet.Irreducible.eq_zero_of_forall`.

### B. Unclear or imprecise

- **B1. `Main.lean` line 14, "`𝒩_L` are the layered ones among them".** `𝒩_L` is the set of the
  *regular* layered networks. Proposed: "the layered networks are those whose edges all go up one
  level; `𝒩_L` is the set of the regular ones".
- **B2. `Main.lean`, bullet on Definition 3.** It should say, as `TanhNetworks.lean` does, that
  `V_out` is not stored: the output nodes are the nodes with a nonzero output scalar. This agrees
  with Definition 5 (ii) on non-degenerate networks.
- **B3. `Main.lean` line 16, "Lemma 1, irreducible for `tanh`: `Irreducible`".** Add that the
  paper's definition is `ReducibleByAffineSymmetry` and that `irreducible_iff`
  (`AffineSymmetries.lean`) proves Lemma 1. `Main.lean` does not import that file.
- **B4. `PolesNear.lean` lines 16–18, "takes the place of the composite alignment condition".** It
  takes the place of both alignment conditions (their Definitions 10 and 13): `Clusters.lean` also
  uses it where the paper uses the simple one.
- **B5. `AffineSymmetries.lean` line 72, "which are equal or odd to each other".** Proposed: "the
  same function with opposite coefficients, or `(β, γ)` and `(-β, -γ)` with equal coefficients".
- **B6. `IsAffineSymmetry`.** The paper's index set is nonempty; in Lean the empty family is an
  affine symmetry (compiled). It does no harm, since the theorems ask for `Nonempty` or
  `A.Nonempty`. Say so in the docstring.
- **B7. `Clusters.lean`, docstring of `eq_zero_of_forall_real`.** It says "linearly independent,
  with `1`, and also with the input", but the conclusion is only `lam v = 0`.
- **B8. `TanhNetworks.lean`.** The title "networks whose hidden units all read the input" names the
  theorem of the file, not `TanhNet`, which is general. The description of `∼_±` omits that the
  additive constants are equal. The sentence "not proved here" was corrected meanwhile.
- **B9. Citation.** `Clusters`, `PolesNear` and `ComplexTanh` cite "arXiv 2006.11727" without
  "v2".

### C. What a referee would still ask (statements are correct)

- `lvl` is data of the structure and any level function is allowed. It does not enter
  `IsoUpToSigns`. A later definition of "layered" must use the longest-path level of the paper,
  not `N.lvl`.
- The function of the network enters as a hypothesis `IsNodeMap φ`. `exists_isNodeMap` and
  `IsNodeMap.unique` make this harmless.
- There is no example of a regular network in the library; the check file has two.
- `ReducibleByAffineSymmetry` is for `tanh` only, under a general name.

## Question 1, clause by clause

| Paper | Lean | Verdict |
|---|---|---|
| Def. 3 (i) acyclic graph | edge where the weight is nonzero; `lt_of_edge` | same |
| (ii) `V_in` = nodes without parent | `parent`; no edge into an input | same |
| (iii) `V_out ⊂ V ∖ V_in` | not stored: support of `out` | same on non-degenerate networks |
| (iv) weights nonzero on edges | by the encoding | same |
| (v) any real biases | `θ : U → ℝ` | same |
| (vi) `λ^{(r)}`, `λ_w^{(r)}` | `c`, `out` | same |
| Def. 4 | `IsNodeMap`, `output` | same |
| Def. 5 | `NonDegenerate` | same; (ii) holds by the encoding |
| Def. 16 with Lemma 1 | `Irreducible`, `irreducible_iff` | same |
| `∼_±` | `IsoUpToSigns` | same; inputs have the sign `1` |
| Def. 7 | the iff, with `refl`, `symm`, `trans` | same |

- **Allowed in both:** several outputs, zero biases, zero additive constants, an output node with
  children, inputs that are not read. The compiled example `twoNodes` has all five and a skip
  connection.
- **Excluded in both:** an input that is an output node (`V_out ⊂ V ∖ V_in`).
- **Lean allows more, trivially:** `D = 0` and an empty input set force `U` to be empty (both
  compiled).
- **Typo in the paper:** line 337 has `V_out' = {π(v) : v ∈ V}`; the Lean follows the evident
  meaning `π(V_out)`.

## Question 2

A layered network is a general one with `lv(ṽ) = lv(v) + 1` on every edge (Definition 3). The
ρ-isomorphism is defined once, on regular general networks (Definition 19); Proposition 5 says it is
an equivalence relation on `𝒩_L` too, because a modification of a layered network is layered
(Proposition 4 (i)). `∼_±` is also defined once. Identifiability in the sense of Definition 7 passes
to subsets, and the paper says "for GFNNs (and thus, in particular, for LFNNs)" (line 361). The two
cases are separate in the paper only because of the null-net theorems, whose converse does not pass
to subsets.

## Question 3, the reading of (ii)

The family reading is right, for three reasons.
- Under the set reading Lemma 2 is false: `(0, {(1, β, γ), (1, β, γ), (-2, β, γ)})` would be an
  affine symmetry with three terms, since every proper subset gives the independent set
  `{tanh(β · + γ), 1}`.
- The proof of Lemma 7 (lines 2102–2108) takes coefficients `α'_s` indexed by `s ∈ 𝓘'`.
- The paper calls (ii) a minimality condition for "atomic" symmetries.

For Lemma 1 and Proposition 2 the reading makes no difference: a family with a repeated function
already contains a pair that is a symmetry.

## What the reader did and did not check

- **Read:** the paper's TeX, lines 1–2344, in order: the main text whole and the whole appendix.
  The appendix has no proof of Lemma 1 or Lemma 2: Lemma 1 is called "a direct consequence" of
  Lemma 2, which is cited from Sussmann. All nine Lean files.
- **Numbers:** counted from the `\begin{definition}`, `lemma`, `prop` environments of the TeX
  (global counters). The reader did not compile the paper.
- **Compiled:** a check file of the reader, not in the repository, against the built library. It
  holds the two regular networks, the cases `D = 0` and no input, and the three degenerate affine symmetries. `#print axioms` gave
  `propext, Classical.choice, Quot.sound` for `output_eq_iff_isoUpToSigns`, `irreducible_iff`,
  `isAffineSymmetry_tanh`, `isAffineSymmetry_tanh_of_pair`, `exists_isNodeMap` and
  `IsNodeMap.unique`.
- **Journal reference:** confirmed, Advances in Mathematics 376 (2021), 107485 (a library catalogue
  record and DOI 10.1016/j.aim.2020.107485).
- **Not checked:** Sussmann's paper itself (only that the paper cites its Lemma 1); the proofs.
- **Changed while the reader read:** the statement of `frequently_forall_ne_half_integer` (no index `i₁`
  now; the reader checked the new statement by hand and found no counterexample), the hypothesis `hα` of
  `isAffineSymmetry_tanh_of_pair` (removed), and the header sentence of `TanhNetworks.lean`.
