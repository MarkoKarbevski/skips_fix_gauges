"""A figure as an image with one line of description under it.
Usage: python3 post_image.py <figure.png> <out.png> <line of description (mathtext allowed)> [font size, default 16]"""
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.image as mpimg

src, out, line = sys.argv[1], sys.argv[2], sys.argv[3]
size = float(sys.argv[4]) if len(sys.argv) > 4 else 16
plt.rcParams.update({"font.family": "serif",
                     "font.serif": ["Times New Roman", "Times", "Nimbus Roman", "TeX Gyre Termes", "Liberation Serif", "DejaVu Serif"],
                     "mathtext.fontset": "stix"})
im = mpimg.imread(src)
h, w = im.shape[:2]
dpi, pad, text_h = 200, 70, 110
W, H = w + 2 * pad, h + pad + text_h + 40
fig = plt.figure(figsize=(W / dpi, H / dpi), dpi=dpi, facecolor="white")
ax = fig.add_axes([pad / W, (text_h + 40) / H, w / W, h / H]); ax.imshow(im); ax.axis("off")
t = fig.text(0.5, (text_h * 0.5 + 30) / H, line, fontsize=size, va="center", ha="center")
fig.canvas.draw()
bb = t.get_window_extent(fig.canvas.get_renderer())
assert bb.x0 > pad * 0.5 and bb.x1 < W - pad * 0.5, (bb.x0, bb.x1, W)   # the line fits in the width
fig.savefig(out, dpi=dpi, facecolor="white")
print(W, H)
