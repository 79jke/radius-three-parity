"""Regenerate the three manuscript figures with Python and Matplotlib."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch
from matplotlib.path import Path as PlotPath
from matplotlib.colors import ListedColormap

OUT = Path(__file__).resolve().parent
RULE = 0xd3ffd3902380c390d300ec90d08fc390
INK = "#222529"
ACCENT = "#125c67"
GRAY = "#747777"
plt.rcParams.update({
    "font.family": "serif", "font.serif": ["STIXGeneral"],
    "mathtext.fontset": "stix", "font.size": 10, "pdf.fonttype": 42,
    "axes.linewidth": .7, "xtick.major.width": .65, "ytick.major.width": .65,
    "text.color": INK, "axes.edgecolor": INK, "xtick.color": INK, "ytick.color": INK,
})


def save(fig, name):
    fig.savefig(OUT / (name + ".pdf"), metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def step(row):
    updated = []
    for i in range(len(row)):
        word = 0
        for d in range(-3, 4):
            word = 2 * word + row[(i + d) % len(row)]
        updated.append((RULE >> word) & 1)
    return updated


def trajectories():
    initial = [int(c) for c in "0001000010101110110111001101011"]
    fig, axes = plt.subplots(1, 2, figsize=(6.0, 2.45), sharey=True)
    fig.subplots_adjust(left=.095, right=.985, top=.85, bottom=.21, wspace=.20)
    for parity, ax in enumerate(axes):
        row = initial.copy()
        row[0] = parity
        assert sum(row) == 16 + parity
        first_uniform = None
        history = []
        for t in range(33):
            if all(x == parity for x in row) and first_uniform is None:
                first_uniform = t
            history.append(row)
            row = step(row)
        assert first_uniform == (29, 32)[parity]
        ax.imshow(history, cmap=ListedColormap(["white", INK]), vmin=0, vmax=1,
                  origin="upper", aspect="auto", interpolation="none")
        ax.set(xlim=(-.5, 30.5), ylim=(32.5, -.5), xticks=[0, 10, 20, 30],
               yticks=[0, 8, 16, 24, 32], xlabel="site")
        ax.set_title(f"{16 + parity} initial ones", fontsize=11)
        ax.tick_params(labelsize=9, length=2.5, pad=2)
    axes[0].set_ylabel("time")
    save(fig, "trajectories")


def word_graph():
    fig, ax = plt.subplots(figsize=(5.15, 1.98))
    fig.subplots_adjust(left=.01, right=.99, top=.99, bottom=.01)
    ax.set(xlim=(-2.97, 2.97), ylim=(-1.14, 1.14), aspect="equal")
    ax.axis("off")
    centers = {"00": (-1.80, 0), "01": (0, .85),
               "10": (0, -.85), "11": (1.80, 0)}
    labels = {"000": (-2.68, .25), "001": (-1.03, .68),
              "010": (-.39, 0), "011": (1.03, .68),
              "100": (-1.03, -.68), "101": (.39, 0),
              "110": (1.03, -.68), "111": (2.68, .25)}
    walk = {"001", "010", "100"}
    for number in range(8):
        word = format(number, "03b")
        p, q = centers[word[:2]], centers[word[1:]]
        color = ACCENT if word in walk else GRAY
        width = 1.65 if word in walk else .95
        options = dict(arrowstyle="-|>", mutation_scale=10, lw=width,
                       color=color, zorder=1)
        if p == q:
            sign = 1 if p[0] > 0 else -1
            x, y = p
            points = [(x+sign*.13, y+.15), (x+sign*1.04, y+.83),
                      (x+sign*1.04, y-.83), (x+sign*.13, y-.15)]
            path = PlotPath(points, [PlotPath.MOVETO] + [PlotPath.CURVE4]*3)
            arrow = FancyArrowPatch(path=path, **options)
        else:
            bend = .25 if word in ("010", "101") else 0
            arrow = FancyArrowPatch(p, q, shrinkA=12, shrinkB=12,
                                    connectionstyle=f"arc3,rad={bend}", **options)
        ax.add_patch(arrow)
        ax.text(*labels[word], word, ha="center", va="center",
                color=color, fontsize=9, fontfamily="monospace")
    for word, (x, y) in centers.items():
        ax.add_patch(Circle((x,y), .21, facecolor="white", edgecolor=INK, lw=.9))
        ax.text(x, y, word, ha="center", va="center", fontsize=10, fontfamily="monospace")
    save(fig, "word-graph")


def height_cover():
    # A prescribed schematic sequence of L-periodic charges, not a CA orbit.
    L = 11
    charge = [0, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0]
    raw = [0]
    for i in range(2*L):
        raw.append(raw[-1] + (-1)**i * charge[i % L])
    height = [v - raw[L]//2 for v in raw]
    epsilon = raw[L] % 2
    assert all(height[i+L] == epsilon-height[i] for i in range(L+1))
    assert height[6] == max(height) and height[7] == height[6]-1
    fig, ax = plt.subplots(figsize=(6, 2.07))
    fig.subplots_adjust(left=.088, right=.965, top=.86, bottom=.21)
    ax.set(xlim=(-.35, 22.4), ylim=(-1.42, 2.7), ylabel=r"$H(i)$")
    ax.spines[["right", "top"]].set_visible(False)
    ax.set_yticks([-1, 0, 1, 2])
    ax.set_xticks([0, 6, 11, 17, 22], ["0", "6", r"$L=11$", r"$6+L$", r"$2L=22$"])
    ax.tick_params(labelsize=9, length=2.5, pad=3)
    ax.axvline(L, color="#a2a4a4", ls=":", lw=.8)
    ax.axhline(epsilon/2, color="#878989", ls=(0,(2,3)), lw=.8)
    ax.plot(range(L+1), height[:L+1], "-o", color=INK, lw=1.35, ms=3)
    ax.plot(range(L, 2*L+1), height[L:], "--o", color=ACCENT, lw=1.3,
            ms=3.5, mfc="white", mew=.8)
    ax.text(4.7, 1.065, "First circuit", transform=ax.get_xaxis_transform(), ha="center")
    ax.text(16.4, 1.065, "Second circuit", transform=ax.get_xaxis_transform(), ha="center")
    ax.annotate("departure", xy=(6.46, 1.54), xytext=(7.5, 2.16), fontsize=10,
                arrowprops=dict(arrowstyle="->", color=INK, lw=.8))
    ax.annotate(r"$\epsilon/2$", xy=(21.5, .5), xytext=(21.2,.70), fontsize=9)
    save(fig, "height-cover")


if __name__ == "__main__":
    trajectories()
    word_graph()
    height_cover()
