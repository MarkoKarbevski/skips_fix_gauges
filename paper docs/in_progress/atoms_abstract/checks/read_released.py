"""Reads the numbers of a released model file (a zip file with a Python pickle) without running any code named in it.
Every class of the file becomes an empty box that keeps its state.  Only tensors, dictionaries, sets and text are rebuilt."""
import codecs, collections, io, pickle, zipfile
import numpy as np

TYPES = {'DoubleStorage': '<f8', 'FloatStorage': '<f4', 'LongStorage': '<i8', 'IntStorage': '<i4', 'BoolStorage': '?', 'ByteStorage': '<u1', 'HalfStorage': '<f2', 'ShortStorage': '<i2', 'CharStorage': '<i1'}


class Box:
    """in the place of any class: keeps the arguments and the state"""
    def __new__(cls, *a, **k): b = object.__new__(cls); b.__dict__['given'] = a; return b
    def __init__(s, *a, **k): pass
    def __setstate__(s, state): s.__dict__.update(state if isinstance(state, dict) else {'state': state})
    def __call__(s, *a, **k): return Box(*a)
    def append(s, x): s.__dict__.setdefault('items', []).append(x)
    def extend(s, x): s.__dict__.setdefault('items', []).extend(x)
    def __setitem__(s, k, v): s.__dict__.setdefault('entries', {})[k] = v
    def __hash__(s): return id(s)


def tensor(storage, offset, size, stride, *rest):
    if not size: return np.array(storage[offset])
    return np.lib.stride_tricks.as_strided(storage[offset:], size, [q*storage.itemsize for q in stride]).copy()


class Reader(pickle.Unpickler):
    def __init__(s, zf, name): super().__init__(io.BytesIO(zf.read(name))); s.zf, s.folder, s.store = zf, name.rsplit('/', 1)[0], {}

    def find_class(s, module, name):
        if (module, name) == ('torch._utils', '_rebuild_tensor_v2'): return tensor
        if (module, name) == ('torch._utils', '_rebuild_parameter'): return lambda data, *rest: data
        if (module, name) == ('collections', 'OrderedDict'): return collections.OrderedDict
        if (module, name) in (('builtins', 'set'), ('__builtin__', 'set')): return set
        if (module, name) == ('_codecs', 'encode'): return lambda text, kind: codecs.encode(text, kind)
        if module == 'torch' and name in TYPES: return TYPES[name]
        return type(name, (Box,), {'origin': f'{module}.{name}'})

    def persistent_load(s, ident):
        _, kind, key, _, n = ident
        if key not in s.store: s.store[key] = np.frombuffer(s.zf.read(f'{s.folder}/data/{key}'), kind)
        return s.store[key]


def load(path):
    zf = zipfile.ZipFile(path); return Reader(zf, next(n for n in zf.namelist() if n.endswith('data.pkl'))).load()


def tensors(box, prefix='', kinds=('_parameters',)):
    """all parameters (or buffers) of a module and of the modules in it, by name"""
    out = {}
    for kind in kinds:
        for k, v in (box.__dict__.get(kind) or {}).items():
            if v is not None: out[prefix + k] = v
    for k, m in (box.__dict__.get('_modules') or {}).items():
        if isinstance(m, Box): out.update(tensors(m, f'{prefix}{k}.', kinds))
    return out


if __name__ == '__main__':
    import sys
    for path in sys.argv[1:]:
        m = load(path); P = tensors(m); B = tensors(m, kinds=('_buffers',)); print(f'{path}: {type(m).origin}, {sum(v.size for v in P.values()):,} parameters')
        for k, v in P.items(): print(f'   {k:75s} {str(tuple(v.shape)):18s} {v.size:>10,}')
        print('   blocks:', [type(i).origin.split('.')[-1] for i in m._modules['interactions']._modules.values()], '| buffers:', {k: v.tolist() for k, v in B.items() if v.size == 1 and 'zeroed' not in k and 'interactions' not in k and 'contract' not in k})
