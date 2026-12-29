"""Redundant parameters of networks whose layers are  x -> gate(linear_2(tensor product(linear_1(x), directions, radial network)) + self-connection(x)):  NequIP, SevenNet.
The count needs only the channels of every layer.  An irrep that no path connects to the energy is dead, and so are the weights that lead to it."""


def state(m, h, b):
    """redundant parameters around h channels that m channels write and b channels read, through matrices only"""
    r = min(m, h, b); return h*(m + b) - r*(m + b - r)


def scalar(i): return i.startswith('0')


def count(Z, first, layers, attributes, embed, readout, out='0e'):
    """Z elements; first: channels of the first feature vector; layers: a list of dicts with
      ins, outs   channels of every irrep in front of and behind the layer
      paths       (irrep in, irrep out, channels) of the tensor product
      radial      width of the last hidden layer of the radial network
      sc          whether the layer has a self-connection
    attributes: what the self-connection sees of the element: 'one-hot' (a matrix for every element), 'embedding' (of size embed) or 'none' (one matrix)
    readout: widths of the hidden linear maps behind the last layer (none, or one)"""
    T = len(layers); live = [set() for _ in layers]; live[-1] = {out}
    act = lambda t, only=None: {i: n for i, n in _act(layers[t]['outs'], only).items()}
    for t in range(T - 1, 0, -1): need = set(act(t, live[t])); live[t - 1] = {a for a, b, _ in layers[t]['paths'] if b in need} | ({i for i in layers[t]['ins'] if i in need} if layers[t]['sc'] else set())
    dead = scales = readers = 0; per = {'one-hot': Z, 'embedding': embed, 'none': 1}[attributes]; front = first
    for t, K in enumerate(layers):
        full, used = act(t), act(t, live[t]); P = [(a, b, n) for a, b, n in K['paths'] if used.get(b, 0)]; feed = {a for a, _, _ in P}
        dead += K['radial']*sum(n for a, b, n in K['paths'] if not used.get(b, 0)) + sum(n*(full.get(b, 0) - used.get(b, 0)) for a, b, n in K['paths']) + sum(n*n for i, n in K['ins'].items() if i not in feed)
        if K['sc']:
            dead += per*sum(n*(full.get(i, 0) - used.get(i, 0)) for i, n in K['ins'].items())
            if attributes == 'embedding': readers += sum(n*used.get(i, 0) for i, n in K['ins'].items())
            elif t == 0: front = used['0e']
        scales += sum(n for i, n in K['ins'].items() if i in feed) + sum(n for _, _, n in P) + sum(n for i, n in K['outs'].items() if i in live[t] and not scalar(i))
    r = {}
    if attributes == 'embedding': r['embedding of the elements'] = state(Z, embed, embed + readers)
    elif attributes == 'one-hot': r['map in front of the first messages'] = first**2; r['first self-connection'] = Z*(first - 1)*front if layers[0]['sc'] else 0
    else: r['embedding of the elements'] = state(Z, first, first + (front if layers[0]['sc'] else 0))
    r['two linear maps at the end'] = state(layers[-1]['outs'][out], readout[0], 1) if readout else 0
    r['weights without effect'] = dead; r['scales'] = scales; return r


def _act(outs, only=None):
    """channels in front of the gate: the scalars, the gated irreps and one scalar 0e for each gated channel"""
    a = {}
    for i, n in outs.items():
        if only is None or i in only:
            a[i] = a.get(i, 0) + n
            if not scalar(i): a['0e'] = a.get('0e', 0) + n
    return a
