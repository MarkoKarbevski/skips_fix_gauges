"""Qwen-Image-2.1-Turbo on a CPU: the released transformer with its weights read from disk, and the same network in a rotated basis."""
import json, math, os, time
import numpy as np, torch
import warnings
warnings.filterwarnings('ignore', message='The given')
M = os.environ.get("QWEN", "Qwen-Image-2.1-Turbo"); D = 4096       # the folder with the files of the release
SIGMA = [1.0, .978453, .95418, .926626, .89508, .845148, .704534, .414568]


def open_all(folder, want=None):
    """the tensors of a folder of safetensors files, as read-only views of the files on disk"""
    out = {}; kinds = {"BF16": (np.uint16, torch.bfloat16), "F32": (np.float32, None), "F16": (np.float16, None)}
    for f in sorted(os.listdir(folder)):
        if not f.endswith(".safetensors"): continue
        p = os.path.join(folder, f); n = int.from_bytes(open(p, "rb").read(8), "little")
        head = json.loads(open(p, "rb").read(8 + n)[8:]); raw = np.memmap(p, np.uint8, "r", 8 + n)
        for k, v in head.items():
            if k == "__metadata__" or (want and not k.startswith(want)): continue
            i, j = v["data_offsets"]; kind, as_ = kinds[v["dtype"]]
            x = torch.from_numpy(np.frombuffer(raw[i:j], kind)); out[k] = (x.view(as_) if as_ else x).view(v["shape"])
    return out


def transformer():
    from diffusers import QwenImage21Transformer2DModel as T
    c = json.load(open(f"{M}/transformer/config.json"))
    with torch.device("meta"): m = T.from_config(c)
    sd = open_all(f"{M}/transformer"); missing = m.load_state_dict(sd, strict=True, assign=True)
    m.pos_embed = type(m.pos_embed)(theta=10000, axes_dim=list(c["axes_dims_rope"]))
    e = m.time_text_embed.time_proj; m.time_text_embed.time_proj = type(e)(timestep_dim=256)
    return m.eval()


@torch.no_grad()
def modulation_rows(m):
    """the rows (scale, gate, scale', gate', readout scale) at the eight timesteps and at t = 0, in double precision"""
    t = torch.tensor(SIGMA + [0.0], dtype=torch.float64); f = torch.exp(-math.log(10000) * torch.arange(128, dtype=torch.float64) / 128)
    a = 1000 * t[:, None] * f; w = lambda n: m.get_parameter(n).double()
    silu = lambda z: z / (1 + torch.exp(-z))
    phi = silu(silu(torch.cat([a.cos(), a.sin()], 1) @ w("time_text_embed.timestep_embedder.linear_1.weight").T) @ w("time_text_embed.timestep_embedder.linear_2.weight").T)
    r = phi @ w("modulation.1.weight").T
    return dict(s=1 + r[:, :D], g=torch.tanh(r[:, D:2 * D]), s2=1 + r[:, 2 * D:3 * D], g2=torch.tanh(r[:, 3 * D:]), so=1 + phi @ w("norm_out.linear.weight").T)
