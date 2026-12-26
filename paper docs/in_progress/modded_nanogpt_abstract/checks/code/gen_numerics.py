"""Write app_numerics.tex (Appendix: numerical checks, counts at the record's sizes) from the saved outputs of the checks.
Every number of the two appendices is read from a JSON file; a missing file gives the word PENDING in the table."""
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


def formula(H, dh, dR, hid, m):
    S1 = (3 * H // 2) * (dR // 2) + 2 * H * (dR // 2) + 2 * H * (dR // 2 + dR * (dR - 1) // 2)
    S2 = H * dh * dh + H * (dh * (dh - 1) // 2 + 1) + H // 2 + 4
    return S1, S2, 11 * hid, 10 * m + 4 * H, 42 + 2 * H


SZ = {  # the sizes of the copies, as in net.py
    "S1": dict(H=2, dh=4, hid=9, m=3, mp=3, V=10, N=5, S=4, cs=2, cg=1),
    "S4": dict(H=2, dh=4, hid=9, m=6, mp=5, V=10, N=5, S=4, cs=2, cg=1),
    "S3": dict(H=2, dh=8, hid=17, m=4, mp=4, V=18, N=7, S=6, cs=3, cg=2),
    "S2": dict(H=4, dh=4, hid=17, m=3, mp=3, V=18, N=7, S=4, cs=2, cg=1),
}
ORDER = [("S1", "1", (0, 1)), ("S4", "2", (0, 1)), ("S3", "3", (0,)), ("S2", "4", (0,))]
rows, pending, mismatch = [], [], []
for key, label, seeds in ORDER:
    s = SZ[key]; N = sum(formula(s["H"], s["dh"], s["dh"] // 2, s["hid"], s["m"]))
    for k, sd in enumerate(seeds):
        lab = label if len(seeds) == 1 else (label + (", first draw" if k == 0 else ", second draw"))
        r = J(f"{key}_seed{sd}.json")
        head = rf"{lab} & ${s['H']}$ & ${s['dh']}$ & ${s['H'] * s['dh']}$ & ${s['hid']}$ & ${s['m']}$ & ${s['V']}$"
        if r is None:
            pending.append((key, sd)); rows.append(head + rf" & & ${N}$ & not computed & & \\"); continue
        assert r["map_rank"] == N, (key, r["map_rank"], N)
        assert r["map_max_resid"] < 1e-12
        if r["nullity"] != N:
            mismatch.append((key, sd, r["nullity"], N))
        rows.append(head + rf" & ${num(r['Params'])}$ & ${N}$ & ${r['nullity']}$ & ${sci(r['last_nonzero_rel'])}$ & ${sci(r['first_zero_rel'])}$ \\")
print("mismatch:", mismatch)

N1 = sum(formula(2, 4, 2, 9, 3))
var = {}
for tag in ("gelu", "nocap", "dedicated", "pool16", "eps0"):
    var[tag] = J(f"S1_seed0_{tag}.json")
vrows = []
def vrow(text, tag, pred):
    r = var[tag]
    if r is None:
        pending.append("S1 " + tag); vrows.append(rf"\multicolumn{{7}}{{@{{}}l}}{{\quad {text}}} & & ${pred}$ & PENDING & & \\"); return
    vrows.append(rf"\multicolumn{{7}}{{@{{}}l}}{{\quad {text}}} & ${num(r['Params'])}$ & ${pred}$ & ${r['nullity']}$ & ${sci(r['last_nonzero_rel'])}$ & ${sci(r['first_zero_rel'])}$ \\")
vrow(r"GELU in the place of $\relu^2$", "gelu", N1 - 11 * 9)
vrow(r"no cap on the logits", "nocap", N1 + 8)
vrow(r"pool of $16$ sign rows", "pool16", N1)
vrow(r"reserved rows as in the record", "dedicated", N1)
vrow(r"$\varepsilon = 0$ in every normalization", "eps0", N1 + 17 + 14 * 2)

rc = J("record_counts.json")
par, sym, plain, dead = rc["par"], rc["sym"], rc["plain"], rc["dead"]
layers = sum(v for k, v in par.items() if k not in ("embedding E", "readout D", "n-gram table B", "value embeddings"))
tables_small = par["embedding E"] + par["readout D"] + par["value embeddings"]
assert sum(sym.values()) == 204027 and sum(plain.values()) == 1155456 and layers == 60173907
S1r, S2r, S3r, S4r, S5r = formula(6, 128, 64, 2816, 64)
assert (S1r, S2r, S3r, S4r, S5r) == tuple(sym.values()), (S1r, S2r, S3r, S4r, S5r)

tex = r"""\section{Numerical checks}\label{app:numerics}

\para{Small copies.} The definition of \cref{app:model} depends on the sizes of the record only through $H$, $d_h$, $\dhid$, $\nv$, the numbers of rows of $B$ and of $S$, the numbers of leading channels that the gates read, the number $m$ of hidden features of the four small nets ($64$ in the record) and the two windows. A \emph{copy} of the model keeps the eleven layers and every rule of \cref{app:model} and takes small values for these sizes (\cref{tab:copies}). The gates read the first $2$ or $3$ channels of the embedding and the first $1$ or $2$ of the stream, the table $B$ has $5$ or $7$ rows in each half, and the pool $S$ has $4$ or $6$ sign rows. The four hashes are random maps to these rows, the rotary angles are $1.1\cdot0.7^{j}$, the windows are $\omega_{\mathrm s} = 2$ and $\omega_{\mathrm l} = 4$, and every normalization has $\varepsilon = 0.1$. All weights are random and none is zero: the matrices have Gaussian entries, and the gains are drawn uniformly from intervals inside $(0.5, 1.4)$, except $\lambda_{\mathrm k}$, which is drawn from $(-0.8, 0.8)$. For a copy, the count \eqref{eq:count} has $10\,m$ in the place of $10\cdot64$.

\para{The Jacobian.} For a copy with weights $\theta$ we draw sequences of $T = 6$ tokens, uniformly and as many as give $1.75\,\Par$ outputs. We compute the Jacobian $J$ of the map from $\theta$ to the logarithms of all outputs $F_\theta(z)_t$, by reverse-mode automatic differentiation in double precision, and its singular values. The rank of $J$ is read at the largest ratio between two consecutive singular values; \cref{tab:copies} gives the two singular values at this gap. For every map of \cref{app:sym} we compute its tangent directions at $\theta$. In every copy, $J$ sends each of them to zero, up to $10^{-16}$ of its largest singular value, and their span has the dimension $\mathcal N$ of \eqref{eq:count}. So the kernel of $J$ is this span exactly when $\Par - \operatorname{rank}J = \mathcal N$.

STATUSPAR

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
\multicolumn{12}{@{}l}{\emph{Variants of copy 1}}\\
VROWS
\bottomrule
\end{tabular}
\caption{Copies of the record model. $\mathcal N$: independent symmetries by \eqref{eq:count}, changed as the text says for the variants. At the gap: the last singular value of the Jacobian $J$ that counts for the rank and the next one, relative to the largest. The text explains the rows in which $\Par - \operatorname{rank}J$ is not $\mathcal N$.}
\label{tab:copies}
\end{table}

\para{Variants.} Five variants of the first copy change one thing each (\cref{tab:copies}).
\begin{itemize}
\item With GELU in the place of the squared ReLU, the $11\,\dhid = 99$ rescalings (S3) are no symmetries, and the kernel has $99$ dimensions fewer.
\item Without the cap, the shift (P3) of the readout returns, with $\dm = 8$ dimensions.
\item A pool of $16$ sign rows changes nothing. With $4$ sign rows for $8$ channels the signs do not tell every two channels apart, and the groups, the slices and the leading channels remove what the signs leave.
\item In the copies, n-grams are also hashed to the two reserved rows of $B$. A variant keeps these rows for the tokens without history and lets the row of the second token depend on this token alone, as the hash of the record does. The count is the same.
\item With $\varepsilon = 0$ in every normalization, the kernel gains $17 + 14H = 45$ dimensions (\cref{sec:count}).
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
STATUS = r"""\para{Rows that do not match (state of this draft).} Three things are not settled in this draft.
\begin{itemize}
\item In the second draw of copy 2 the kernel has $2$ dimensions more than $\mathcal N$. In our draws the stream grows through layer $10$, because the nets $\mu$ and $\nu$ read it without a normalization. In this draw, two hidden features of the net $\nu$ have arguments above $8$ in absolute value at every token of the batch. There a GELU is a ReLU up to rounding, and a ReLU feature can be rescaled. We have counted these features, and we have not yet compared the two rescalings with the kernel.
\item In copy 3 the kernel has $2$ dimensions more than $\mathcal N$. On its batch every hidden unit is active at more than $3\,\dm$ tokens, no feature of a net is a ReLU in the sense above, and the sign rows tell all channels of a group apart. We have not yet identified these two directions.
\item Copy 4 is not computed. Its pool of $4$ sign rows leaves two pairs of channels of one group that are not told apart, so by \cref{lem:signs} two rotations of its stream should be symmetries.
\end{itemize}
The copies will be drawn again, with the three nets that read the stream without a normalization rescaled, and with pools of $16$ sign rows for copies 3 and 4."""
sub = {
    "STATUSPAR": STATUS,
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
