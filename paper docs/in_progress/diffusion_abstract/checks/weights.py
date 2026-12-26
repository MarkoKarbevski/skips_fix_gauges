"""Shapes and tensors of released safetensors files, read over HTTP from Hugging Face, one block at a time, in double precision."""
import json, os, struct, subprocess, sys, tempfile, time
import numpy as np


def fetch(url, a, b):
    """bytes a to b - 1 of a file; waits and repeats when the server asks for it"""
    f = os.path.join(tempfile.gettempdir(), f"part_{os.getpid()}")
    for k in range(15):
        r = subprocess.run(["curl", "-sSL", "-m", "900", "-r", f"{a}-{b - 1}", "-w", "%{http_code}", "-o", f, url], capture_output=True, text=True)
        if r.stdout.strip() in ("206", "200") and os.path.exists(f) and os.path.getsize(f) == b - a: break
        print("retry", os.path.basename(url), k, r.stdout.strip(), file=sys.stderr, flush=True); time.sleep(15 * (k + 1))
    else: raise RuntimeError(url)
    raw = open(f, "rb").read(); os.remove(f); return raw


def headers(repo, files, sub="transformer"):
    """name -> shape, type and place of every tensor of a model that is stored in `files` files"""
    out, base = {}, f"https://huggingface.co/{repo}/resolve/main/{sub}/"
    for i in range(1, files + 1):
        name = f"diffusion_pytorch_model-{i:05d}-of-{files:05d}.safetensors"
        n = struct.unpack("<Q", fetch(base + name, 0, 8))[0]
        for k, v in json.loads(fetch(base + name, 8, 8 + n)).items():
            if k != "__metadata__": out[k] = dict(shape=v["shape"], dtype=v["dtype"], file=name, start=8 + n + v["data_offsets"][0], end=8 + n + v["data_offsets"][1])
    return out


class Remote:
    def __init__(self, index, repo, sub="transformer"):
        self.t, self.base, self.bytes, self.cache = index, f"https://huggingface.co/{repo}/resolve/main/{sub}/", 0, {}

    def prefetch(self, prefix):
        """download all tensors of a block with few requests"""
        self.cache, groups = {}, []
        for f, a, b, k in sorted((v["file"], v["start"], v["end"], k) for k, v in self.t.items() if k.startswith(prefix)):
            if groups and groups[-1][0] == f and a - groups[-1][2] < 2 ** 21: groups[-1][2] = max(groups[-1][2], b); groups[-1][3].append((k, a, b))
            else: groups.append([f, a, b, [(k, a, b)]])
        for f, a, b, ks in groups:
            raw = fetch(self.base + f, a, b); self.bytes += b - a
            for k, x, y in ks: self.cache[k] = raw[x - a:y - a]

    def get(self, name):
        v = self.t[name]
        if name in self.cache: raw = self.cache.pop(name)
        else: raw = fetch(self.base + v["file"], v["start"], v["end"]); self.bytes += v["end"] - v["start"]
        if v["dtype"] == "BF16": x = (np.frombuffer(raw, "<u2").astype("<u4") << 16).view("<f4")
        elif v["dtype"] == "F32": x = np.frombuffer(raw, "<f4")
        else: raise ValueError(v["dtype"])
        return x.astype(np.float64).reshape(v["shape"])
