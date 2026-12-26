"""Write app_numerics.tex (Appendix: numerical checks, counts at the record's sizes) from the saved outputs of the checks.
Every number of the two appendices is read from a JSON file; a missing file gives "not computed" in the table.
The copies follow the rules of the record (outputs in rec/); the first draws, with smaller sign pools and weights
that were not rescaled, are in the folder above and enter only the paragraph that explains them."""
import json, os, pathlib, sys
RUNS = pathlib.Path(__file__).parent.parent / "outputs"
here = pathlib.Path(__file__).parent


def J(name):
    f = RUNS / name
    return json.load(open(f)) if f.exists() else None


def num(n):
    return f"{n:,}".replace(",", "{,}")


def sci(x):
    import math
    if x == 0:
        return "0"
    e = math.floor(math.log10(abs(x))); m = x / 10 ** e
    return rf"{m:.0f}\cdot10^{{{e}}}" if round(m) != 10 else rf"1\cdot10^{{{e + 1}}}"


def sci1(x):
    """A lower bound with one digit, rounded down."""
    import math
    e = math.floor(math.log10(abs(x))); m = math.floor(x / 10 ** e)
    return rf"{m}\cdot10^{{{e}}}" if m != 1 else rf"10^{{{e}}}"


def sci_up(x):
    """An upper bound with one digit, rounded up."""
    import math
    e = math.floor(math.log10(abs(x))); m = math.ceil(x / 10 ** e)
    if m == 10:
        m, e = 1, e + 1
    return rf"{m}\cdot10^{{{e}}}" if m != 1 else rf"10^{{{e}}}"


def formula(H, dh, dR, hid, m):
    S1 = (3 * H // 2) * (dR // 2) + 2 * H * (dR // 2) + 2 * H * (dR // 2 + dR * (dR - 1) // 2)
    S2 = H * dh * dh + H * (dh * (dh - 1) // 2 + 1) + H // 2 + 4
    return S1, S2, 11 * hid, 10 * m + 4 * H, 42 + 2 * H


SZ = {  # the sizes of the copies, as in net.py; the sign pool has 16 rows in all of them
    "S1": dict(H=2, dh=4, hid=9, m=3, mp=3, V=10, N=5, cs=2, cg=1),
    "S4": dict(H=2, dh=4, hid=9, m=6, mp=5, V=10, N=5, cs=2, cg=1),
    "S3": dict(H=2, dh=8, hid=17, m=4, mp=4, V=18, N=7, cs=3, cg=2),
    "S2": dict(H=4, dh=4, hid=17, m=3, mp=3, V=18, N=7, cs=2, cg=1),
}
ORDER = [("S1", "1", (0, 1)), ("S4", "2", (0, 1)), ("S3", "3", (0,)), ("S2", "4", (0,))]
rows, pending, mismatch, by_test = [], [], [], []


def checked(r, N):
    """The conditions under which a row is a row of the record's rules."""
    assert r["map_rank"] == N, (r["name"], r["map_rank"], N)
    assert r["map_max_resid"] < 1e-12
    assert r["S_pool"] == 16 and r["dedicated"] and r["pool"]["one_sign_channels"] == [] and r["pool"]["untold_pairs"] == []
    assert min(r["calibration"]["min_moderate"].values()) > 0       # no feature of a net is a ReLU up to rounding


for key, label, seeds in ORDER:
    s = SZ[key]; N = sum(formula(s["H"], s["dh"], s["dh"] // 2, s["hid"], s["m"]))
    for k, sd in enumerate(seeds):
        lab = label if len(seeds) == 1 else (label + (", first draw" if k == 0 else ", second draw"))
        r = J(f"rec/{key}_seed{sd}_rec.json"); f = J(f"rec/{key}_seed{sd}_rec_fast.json")
        head = rf"{lab} & ${s['H']}$ & ${s['dh']}$ & ${s['H'] * s['dh']}$ & ${s['hid']}$ & ${s['m']}$ & ${s['V']}$"
        if r is not None:
            checked(r, N)
            if r["nullity"] != N:
                mismatch.append((key, sd, r["nullity"], N))
            rows.append(head + rf" & ${num(r['Params'])}$ & ${N}$ & ${r['nullity']}$ & ${sci(r['last_nonzero_rel'])}$ & ${sci(r['first_zero_rel'])}$ \\")
        elif f is not None:
            # the test by one QR factorization: the kernel is the span exactly when [J / s_max ; Q^T] has a trivial kernel
            checked(f, N)
            null = N if f["smallest"][0] > 1e-12 else None
            if null is None:
                mismatch.append((key, sd, "larger", N))
            by_test.append(label)
            rows.append(head + rf" & ${num(f['Params'])}$ & ${N}$ & ${N if null else 'larger'}$\rlap{{$^\ast$}} & ${sci(f['smallest'][0])}$ & ${sci(f['map_max_resid'])}$ \\")
        else:
            pending.append((key, sd)); rows.append(head + rf" & & ${N}$ & not computed & & \\")
print("mismatch:", mismatch, "| rows by the test without all singular values:", by_test)

N1 = sum(formula(2, 4, 2, 9, 3))
var = {}
for tag in ("gelu", "nocap", "epsrecord", "eps0"):
    var[tag] = J(f"rec/S1_seed0_rec_{tag}.json")
vrows, vmismatch = [], []
def vrow(text, tag, pred):
    r = var[tag]
    if r is None:
        pending.append("S1 " + tag); vrows.append(rf"\multicolumn{{7}}{{@{{}}l}}{{\quad {text}}} & & ${pred}$ & not computed & & \\"); return
    assert r["S_pool"] == 16 and r["dedicated"] and r["calibrated"]
    if r["nullity"] != pred:
        vmismatch.append((tag, r["nullity"], pred))
    vrows.append(rf"\multicolumn{{7}}{{@{{}}l}}{{\quad {text}}} & ${num(r['Params'])}$ & ${pred}$ & ${r['nullity']}$ & ${sci(r['last_nonzero_rel'])}$ & ${sci(r['first_zero_rel'])}$ \\")
vrow(r"GELU in the place of $\relu^2$", "gelu", N1 - 11 * 9)
vrow(r"no cap on the logits", "nocap", N1 + 8)
vrow(r"$\varepsilon = 2^{-23}$ in every normalization, as in the record", "epsrecord", N1)
vrow(r"$\varepsilon = 0$ in every normalization", "eps0", N1 + 17 + 14 * 2)
print("variants that do not match:", vmismatch)
if var["eps0"] is not None:
    assert var["eps0"]["map_rank"] == N1 + 45 and var["eps0"]["map_max_resid"] < 1e-12     # the 45 maps for constant zero, with the list
sm = J("rec/S1_seed0_rec_epsrecord_small.json")
assert sm["nullity"] == N1 and sm["n_small"] == 45 == sm["n_maps"] == sm["maps_rank_outside_listed"]
assert sm["next_larger"] > 10 * sm["small_max"] and sm["small_min"] > 100 * sm["first_zero"]
# the sentence of the main text on this copy carries the same two bounds
_main = (here / "main.tex").read_text()
assert rf"lie below ${sci_up(sm['small_max'])}$ of the largest, where all other nonzero ones are above ${sci1(sm['next_larger'])}$" in _main
# sm["J_on_maps_max"] is not small (4e-3): at this constant the 45 tangent directions for constant zero are not the right
# singular vectors of the 45 small singular values, so the text only compares the two numbers of directions.
fd = J("first_draws_explained.json")

rc = J("record_counts.json")
par, sym, plain, dead = rc["par"], rc["sym"], rc["plain"], rc["dead"]
layers = sum(v for k, v in par.items() if k not in ("embedding E", "readout D", "n-gram table B", "value embeddings"))
tables_small = par["embedding E"] + par["readout D"] + par["value embeddings"]
assert sum(sym.values()) == 204027 and sum(plain.values()) == 1155456 and layers == 60173907
S1r, S2r, S3r, S4r, S5r = formula(6, 128, 64, 2816, 64)
assert (S1r, S2r, S3r, S4r, S5r) == tuple(sym.values()), (S1r, S2r, S3r, S4r, S5r)

tex = r"""\section{Numerical checks}\label{app:numerics}

\para{Small copies.} The definition of \cref{app:model} depends on the sizes of the record only through $H$, $d_h$, $\dhid$, $\nv$, the numbers of rows of $B$ and of $S$, the numbers of leading channels that the gates read, the number $m$ of hidden features of the four small nets ($64$ in the record) and the two windows. A \emph{copy} of the model keeps the eleven layers and every rule of \cref{app:model} and takes small values for these sizes (\cref{tab:copies}). The gates read the first $2$ or $3$ channels of the embedding and the first $1$ or $2$ of the stream, the table $B$ has $5$ or $7$ rows in each half, and the pool $S$ has $16$ sign rows. The four hashes are random maps to these rows, with the rules of \cref{app:model} for the tokens without history. The rotary angles are $1.1\cdot0.7^{j}$, the windows are $\omega_{\mathrm s} = 2$ and $\omega_{\mathrm l} = 4$, and every normalization has $\varepsilon = 0.1$. For a copy, the count \eqref{eq:count} has $10\,m$ in the place of $10\cdot64$.

\para{Weights and inputs.} For a copy we draw sequences of $T = 6$ tokens, uniformly and as many as give $1.75\,\Par$ outputs. All weights $\theta$ are random and none is zero: the matrices have Gaussian entries, and the gains are drawn uniformly from intervals inside $(0.5, 1.4)$, except $\lambda_{\mathrm k}$, which is drawn from $(-0.8, 0.8)$. The nets $g_{\mathrm{post}}$, $\mu$ and $\nu$ read the stream without a normalization. We scale their matrices $A_{\mathrm{post}}$, $A_\mu$ and $A_\nu$ so that the arguments of their GELUs have unit mean square on the first $48$ of these sequences.

\para{The Jacobian.} We compute the Jacobian $J$ of the map from $\theta$ to the logarithms of all outputs $F_\theta(z)_t$ on these sequences, by reverse-mode automatic differentiation in double precision, and its singular values. The rank of $J$ is read at the largest ratio between two consecutive singular values; \cref{tab:copies} gives the two singular values at this gap. For every map of \cref{app:sym} we compute its tangent directions at $\theta$. In every copy, $J$ sends each of them to zero, up to $10^{-16}$ of its largest singular value, and their span has the dimension $\mathcal N$ of \eqref{eq:count}. So the kernel of $J$ is this span exactly when $\Par - \operatorname{rank}J = \mathcal N$.
TESTPAR
\begin{table}[t]
\centering\footnotesize
\renewcommand{\arraystretch}{1.08}\setlength{\tabcolsep}{3.6pt}
\begin{tabular}{@{}lrrrrrrrrrrr@{}}
\toprule
 & & & & & & & & & & \multicolumn{2}{c}{\textbf{At the gap}} \\
\cmidrule(l){11-12}
\textbf{Copy} & $H$ & $d_h$ & $\dm$ & $\dhid$ & $m$ & $\nv$ & $\Par$ & $\mathcal N$ & $\Par - \operatorname{rank}J$ & \textbf{last} & \textbf{next} \\
\midrule
ROWS
\addlinespace[2pt]
\multicolumn{12}{@{}l}{\emph{Variants of copy 1, first draw}}\\
VROWS
\bottomrule
\end{tabular}
\caption{Copies of the record model. $\mathcal N$: independent symmetries by \eqref{eq:count}, for the variants as the text says. At the gap: the last singular value of $J$ that counts for the rank and the next, relative to the largest.CAPTEST}
\label{tab:copies}
\end{table}

\para{Why $16$ sign rows and scaled nets.} Two first draws had larger kernels, and both effects come from the small sizes. With a pool of $6$ sign rows, copy 3 had FD_NSH channels $a$ on which all sign rows agree. There $b_t[a] = \pm\big(B[\beta_t, a] + B[\beta'_t, a]\big)$ with the same sign for all tokens, so a number can be moved between the two halves of $B$. The kernel had $FD_K3$ dimensions for $\mathcal N = FD_N3$, and the tangent directions with these FD_NSH shifts span it. With the three nets not scaled, the stream of a random copy grows through layer $10$. In one draw of copy 2, FD_NF hidden features of the net $\nu$ had arguments above $8$ in absolute value at every token. There a GELU is a ReLU up to rounding, and a ReLU feature can be rescaled. The kernel had $FD_K2$ dimensions for $\mathcal N = FD_N2$, and the tangent directions with these FD_NF rescalings span it. In the record, all $8192$ sign rows agree on a given channel with probability $2^{-8191}$.

\para{Variants.} Four variants of the first draw of copy 1 change one thing each (\cref{tab:copies}).
\begin{itemize}
\item With GELU in the place of the squared ReLU, the $11\,\dhid = 99$ rescalings (S3) are no symmetries, and the kernel has $99$ dimensions fewer.
\item Without the cap, the shift (P3) of the readout returns, with $\dm = 8$ dimensions.
\item With the constant of the record, $\varepsilon = 2^{-23}$, the kernel is the same. The next $45$ singular values of $J$ lie between $SM_MIN$ and $SM_MAX$ of the largest one, and all others are above $SM_NEXT$. Their number is that of the further maps of the next variant.
\item With $\varepsilon = 0$, the kernel gains $17 + 14H = 45$ dimensions, the tangent directions of the further maps of \cref{app:sym}.
\end{itemize}

\section{Counts at the sizes of the record}\label{app:counts}

\para{Parameters.} The function of \cref{app:model} reads the following numbers of entries.
\begin{center}\small
\begin{tabular}{@{}lr@{}}
\toprule
Embedding $E$ and readout $D$ & $2\times PAR_E$ \\
Value embeddings $\Ev1, \Ev2, \Ev8, \Ev{10}$ & $PAR_VE$ \\
N-gram table $B$ & $PAR_B$ \\
\midrule
Queries and keys & $PAR_QK$ \\
Values and outputs & $PAR_VO$ \\
MLPs & $PAR_MLP$ \\
Gate nets, with $\gamma$ & $PAR_GATE$ \\
Coefficient nets $\mu$, $\nu$, $\delta$ & $PAR_COEF$ \\
$w_{\mathrm s}$ and $\Gamma^\ell$ & $PAR_SMALL$ \\
Gains & $PAR_GAINS$ \\
\midrule
Layers, the last seven rows & $PAR_LAYERS$ \\
\bottomrule
\end{tabular}
\end{center}
The tensors of the code hold $PAR_DEAD$ further entries that no forward pass reads: $DEAD_ATT$ in the two tensors of the attention matrices, which have room for more matrices and give every layer the full width $d_h$; $DEAD_MLP$ in a slot for an MLP in layer $7$, which has none; and $DEAD_REST$ outputs of the nets and gains that no layer uses. They are redundant in a trivial way, and we do not count them in $\Par$.

\para{Symmetries.} By \eqref{eq:count}, (S1) has $S1A$ dimensions in the layers $1$ and $8$, $S1B$ in the paired layers and $S1C$ in the layers $3$ and $10$. In (S2), the pairs of the layers $0$ and $5$ have $S2A$, the heads of layer $3$ have $S2B$, and (c), (d), (e) have $7$. Of all symmetries, $32$ change a table: $3$ of (S2)(c), $3$ of (S2)(d), the $24$ of (S4)(b), and the lines 12 and 13 of (S5).

\para{The plain transformer.} A transformer \eqref{eq:plain} with $\dm = 768$ and the heads of the record has $\binom{768}{2} = PL_STREAM$ dimensions in (P1). In (P2) its queries and keys have $6\,(5\cdot64^2 + 2\cdot128^2) = PL_QK$ dimensions and its values and outputs $6\,(5\cdot128^2 + 2\cdot64^2) = PL_VO$. With the $768$ of (P3) this makes $PL_TOTAL$.
"""
S1A = 2 * 6 * 32; S1B = 3 * 3 * 32; S1C = 2 * 6 * (32 + 64 * 63 // 2)
assert S1A + S1B + S1C == sym["S1 queries and keys"]
S2A = 6 * 128 * 128; S2B = 6 * (128 * 127 // 2 + 1)
assert S2A + S2B + 7 == sym["S2 values and outputs"]
dead_att = sum(v for k, v in dead.items() if k.startswith("qk_bank") or k.startswith("vo_bank"))
dead_mlp = dead["mlp_bank slot 7"]
dead_rest = dead["unused outputs of the coefficient and gate nets"] + dead["unused gains"]
assert dead_att + dead_mlp + dead_rest == sum(dead.values())
WORD = {2: "two", 3: "three", 4: "four"}
TEST = ""
CAPTEST = ""
if by_test:
    which = " and ".join(by_test)
    TEST = r"""
For the copies WHICH we have not computed all singular values. Let the columns of $Q$ be an orthonormal basis of the span. We stack $J$, divided by its largest singular value, on $Q^\top$, and compute the smallest singular value of this matrix from its QR factorization. It is positive exactly when the kernel of $J$ meets the orthogonal complement of the span only in zero, and with $JQ = 0$ the kernel is then the span. \Cref{tab:copies} gives this singular value as the last one, and the largest $\norm{Jt}/\norm{t}$ over the tangent directions $t$ as the next.
""".replace("WHICH", which)
    CAPTEST = r" $^\ast$: by the test of the text, without all singular values."
c3, c2 = fd["copy 3, pool of 6 sign rows"], fd["copy 2, second draw, weights not rescaled"]
assert c3["rank_span_with_shifts"] == c3["nullity"] == c3["predicted"] + c3["n_shifts"] and c3["shift_resid"] < 1e-12 and max(c3["extra_kernel_outside_span"]) < 1e-3
assert c2["rank_span_with_rescalings"] == c2["nullity"] == c2["predicted"] + len(c2["features"]) and c2["rescaling_resid"] < 1e-12
assert c2["smallest_argument_of_these_features"] > 8
sub = {
    "TESTPAR": TEST, "CAPTEST": CAPTEST,
    "FD_NSH": WORD[fd["copy 3, pool of 6 sign rows"]["n_shifts"]], "FD_K3": str(fd["copy 3, pool of 6 sign rows"]["nullity"]),
    "FD_N3": str(fd["copy 3, pool of 6 sign rows"]["predicted"]),
    "FD_NF": WORD[len(fd["copy 2, second draw, weights not rescaled"]["features"])],
    "FD_K2": str(fd["copy 2, second draw, weights not rescaled"]["nullity"]), "FD_N2": str(fd["copy 2, second draw, weights not rescaled"]["predicted"]),
    "SM_MIN": sci1(sm["small_min"]), "SM_MAX": sci_up(sm["small_max"]), "SM_NEXT": sci1(sm["next_larger"]),
    "ROWS": "\n".join(rows), "VROWS": "\n".join(vrows),
    "PAR_E": num(par["embedding E"]), "PAR_VE": num(par["value embeddings"]), "PAR_B": num(par["n-gram table B"]),
    "PAR_QK": num(par["queries and keys"]), "PAR_VO": num(par["values and outputs"]), "PAR_MLP": num(par["MLPs"]),
    "PAR_GATE": num(par["gate nets"]), "PAR_COEF": num(par["coefficient nets"]),
    "PAR_SMALL": num(par["value-embedding gates, smear"]), "PAR_GAINS": num(par["gains"]), "PAR_LAYERS": num(layers),
    "PAR_DEAD": num(sum(dead.values())), "DEAD_ATT": num(dead_att), "DEAD_MLP": num(dead_mlp), "DEAD_REST": num(dead_rest),
    "S1A": num(S1A), "S1B": num(S1B), "S1C": num(S1C), "S2A": num(S2A), "S2B": num(S2B),
    "PL_STREAM": num(plain["stream"]), "PL_QK": num(plain["queries and keys"]), "PL_VO": num(plain["values and outputs"]),
    "PL_TOTAL": num(sum(plain.values())),
}
assert par["embedding E"] == par["readout D"]
for k in sorted(sub, key=len, reverse=True):
    assert tex.count(k) >= 1, k
    tex = tex.replace(k, sub[k])
(here / "app_numerics.tex").write_text(tex)
print("written app_numerics.tex; pending:", pending)
print("layers", layers, "tables without B", tables_small, "dead", sum(dead.values()), dead_att, dead_mlp, dead_rest)
