"""The text embeddings of the prompts, as the released pipeline computes them (last layer without the final norm).
Usage: python encode.py     writes embeds.pt"""
import json, sys, time
import torch
from common import M, open_all
from transformers import Qwen3VLForConditionalGeneration, Qwen3VLConfig, Qwen3VLProcessor
PROMPTS = json.load(open("prompts.json"))
cfg = Qwen3VLConfig.from_pretrained(f"{M}/text_encoder"); cfg._attn_implementation = "sdpa"
with torch.device("meta"): m = Qwen3VLForConditionalGeneration(cfg)
sd = open_all(f"{M}/text_encoder"); print(m.load_state_dict(sd, strict=False, assign=True))
lm = m.model.language_model
r = type(lm.rotary_emb)(cfg.text_config); lm.rotary_emb = r
lm.norm.register_forward_hook(lambda mod, a, o: a[0])
p = Qwen3VLProcessor.from_pretrained(f"{M}/processor"); sysp = "Comprehend and analyze the provided prompt."
drop = len(p.apply_chat_template([{"role": "system", "content": [{"type": "text", "text": sysp}]}], tokenize=True, return_dict=False)[0])
out = {}
for k, t in PROMPTS.items():
    t0 = time.time(); q = f"<|im_start|>system\n{sysp}<|im_end|>\n<|im_start|>user\n{t}<|im_end|>\n<|im_start|>assistant\n"
    x = p(text=[q], return_tensors="pt")
    with torch.no_grad(): h = lm(input_ids=x.input_ids, attention_mask=x.attention_mask, use_cache=False).last_hidden_state
    out[k] = h[0, drop:].clone(); print(k, out[k].shape, float(out[k].float().pow(2).mean().sqrt()), f"{time.time() - t0:.0f} s", flush=True)
torch.save(out, "embeds.pt")
