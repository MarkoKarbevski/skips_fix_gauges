"""python decode.py: turns latents.pt into pictures/<prompt>_<variant>.png with the image decoder of the release, and prints the PSNR
against the picture of the original network."""
import os
import numpy as np, torch
from PIL import Image
from diffusers import AutoencoderKLQwenImage21
from common import M
S = 32; vae = AutoencoderKLQwenImage21.from_pretrained(f"{M}/vae", torch_dtype=torch.float32).eval(); os.makedirs("pictures", exist_ok=True); pic = {}
mean, std = (torch.tensor(x).view(1, -1, 1, 1, 1) for x in (vae.config.latents_mean, vae.config.latents_std))
for (name, p), x in sorted(torch.load("latents.pt")[7].items(), key=lambda i: (i[0][1], i[0][0] != "original")):
    with torch.no_grad(): y = vae.decode(x.T.view(1, 64, 1, S, S) * std + mean, return_dict=False)[0][0, :, 0]
    a = ((y.permute(1, 2, 0).numpy() + 1) / 2).clip(0, 1); a = a[..., :3] * a[..., 3:] + 1 - a[..., 3:] if a.shape[-1] == 4 else a
    fn = f"pictures/{p}_{name.replace(' ', '_')}.png"; Image.fromarray((a * 255).round().astype(np.uint8)).save(fn)
    if name == "original": pic[p] = a
    else: print(fn, f"PSNR {-10 * np.log10(((a - pic[p]) ** 2).mean()):.1f} dB", flush=True)
