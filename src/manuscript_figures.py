"""Regenerate the vector research figures. Curves use mpmath, not Arb."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp

from src.critical_wave import primitive, wave_energy
from src.dispersion import divided_symbol, poisson_symbol, threshold, weight
from src.gaussian import dipole_energy, energy, fourier_gap, kernel


def save(fig, name, output):
    fig.tight_layout(pad=1.1)
    for extension in ("pdf", "svg"):
        metadata = {"CreationDate": None, "ModDate": None} if extension == "pdf" else {"Date": None}
        path = output / f"{name}.{extension}"
        fig.savefig(path, metadata=metadata)
        if extension == "svg":
            text = path.read_text(encoding="utf-8")
            path.write_text("\n".join(line.rstrip() for line in text.splitlines()) + "\n",
                            encoding="utf-8", newline="\n")
    plt.close(fig)


def angle_threshold(fraction):
    angle = mp.pi*fraction
    low, high = mp.mpf(".08"), mp.mpf("1.2")
    assert poisson_symbol(low, angle) < 0 < divided_symbol(high, angle)
    for _ in range(42):
        middle = (low+high)/2
        value = poisson_symbol(middle, angle) if middle < mp.mpf(".6") else divided_symbol(middle, angle)
        if value < 0:
            low = middle
        else:
            high = middle
    return float((low+high)/2)


def main():
    output = Path(__file__).resolve().parents[1] / "figures"
    output.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "DejaVu Serif", "font.size": 9, "axes.spines.right": False,
        "axes.spines.top": False, "axes.grid": True, "grid.alpha": .22,
        "legend.frameon": False, "svg.hashsalt": "alternating-gaussian-chain",
        "pdf.fonttype": 42, "svg.fonttype": "none",
    })
    blue, orange, green = "#245c83", "#b75423", "#318274"
    with mp.workdps(60):
        sc = mp.findroot(fourier_gap, (14, 15))
        tlim = threshold()
        us = [mp.mpf(j)/4 for j in range(4)]
        dipole_signed = lambda s: energy(s, us)-dipole_energy(s)
        sd = mp.findroot(dipole_signed, (21, 22))
        samples = [mp.mpf(6)+mp.mpf(i)/10 for i in range(191)]
        x = list(map(float, samples))

        fig, ax = plt.subplots(figsize=(5.8, 2.8))
        ax.plot(x, [float(fourier_gap(s)) for s in samples], color=blue, label=r"$\lambda_1=\lambda_3$")
        ax.plot(x, [float(2*kernel(s, mp.mpf(1)/4, 2)) for s in samples], color=orange, label=r"$\lambda_2$")
        ax.axvline(float(sc), ls="--", color="0.35", label=r"$s_c$")
        ax.axhline(0, lw=.7, color="0.35")
        ax.set(xlabel=r"Unit-period parameter $s$", ylabel="Hessian eigenvalue")
        ax.legend()
        save(fig, "four-site-spectrum", output)

        fig, ax = plt.subplots(figsize=(5.8, 2.8))
        fractions = [mp.mpf(k)/100 for k in range(2, 100, 2)] + [mp.mpf(".99"), mp.mpf(".999")]
        ax.plot([0, *map(float, fractions), 1],
                [float(tlim), *map(angle_threshold, fractions), 0], color=blue,
                label="Continuous crossing curve")
        for n, marker, color in ((8, "o", orange), (16, "s", green)):
            xx = [mp.mpf(2*m)/n for m in range(1, n//2)]
            ax.scatter(list(map(float, xx)), list(map(angle_threshold, xx)), marker=marker,
                       facecolors="none", edgecolors=color, label=f"N = {n}", zorder=3)
        ax.set(xlabel=r"Normalized angle $\theta/\pi$", ylabel="Crossing parameter",
               xlim=(-.02, 1.02))
        ax.legend()
        save(fig, "modal-thresholds", output)

        periods = (4, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128, 256)
        roots = [threshold(n) for n in periods]
        fig, ax = plt.subplots(figsize=(5.8, 2.8))
        ax.semilogx(periods, list(map(float, roots)), "o-", ms=3, color=blue, label=r"$t_N$")
        ax.axhline(float(tlim), ls="--", color=orange, label=r"$t_\infty$")
        ax.set(xlabel="Even period N", ylabel="Stability threshold")
        ax.legend(loc="lower right")
        save(fig, "finite-period-limit", output)

        slope = mp.diff(lambda t: divided_symbol(t, 0), tlim)
        angular = mp.fsum((-1)**(j+1)*weight(tlim, j)*j*j*(j*j-1)/6 for j in range(1, 28))
        coefficient = -2*mp.pi**2*angular/slope
        xx = [1/n**2 for n in periods]
        fig, ax = plt.subplots(figsize=(5.8, 2.8))
        ax.plot(xx, [float((tlim-r)*n*n) for n, r in zip(periods, roots)], "o-",
                color=blue, ms=3, label=r"$N^2(t_\infty-t_N)$")
        ax.axhline(float(coefficient), ls="--", color=orange, label="Asymptotic coefficient")
        ax.set(xlabel=r"$N^{-2}$", ylabel="Scaled threshold gap")
        ax.legend()
        save(fig, "inverse-square-convergence", output)

        fig, ax = plt.subplots(figsize=(5.8, 2.8))
        near = [mp.mpf(0), mp.mpf(".4999"), mp.mpf(".5"), mp.mpf(".5001")]
        ax.plot(x, [float(dipole_signed(s)) for s in samples], color=blue, label=r"$E(U)-E(Y)$")
        ax.plot(x, [float(energy(s, us)-energy(s, near)) for s in samples],
                color=orange, lw=1, ls=":", label=r"$E(U)-E(X_{10^{-4}})$")
        ax.axvspan(float(sc), float(sd), color=green, alpha=.12, label="Proven metastability")
        ax.axhline(0, lw=.7, color="0.35")
        ax.set(xlabel=r"Unit-period parameter $s$", ylabel="Energy difference")
        ax.legend()
        save(fig, "dipole-comparison", output)

        fig = plt.figure(figsize=(7.0, 4.3))
        panels = fig.add_gridspec(2, 2, height_ratios=(3, 2))
        left, right = fig.add_subplot(panels[0, 0]), fig.add_subplot(panels[0, 1])
        profile = fig.add_subplot(panels[1, :])
        eps = [mp.mpf(10)**(-3+mp.mpf(i)/30) for i in range(51)]
        direction = (1, 0, -1, 0)
        values = [(energy(sc, [u+h*v for u, v in zip(us, direction)])-energy(sc, us))/h**4
                  for h in eps]
        left.semilogx(list(map(float, eps)), list(map(float, values)), color=blue)
        left.set(xlabel=r"Four-site amplitude $u$", ylabel=r"$\Delta E/u^4$")
        widths = (16, 32, 64, 128, 256, 512, 1024)
        changes = [wave_energy(float(tlim), width)[1] for width in widths]
        right.loglog(widths[:2], changes[:2], "o", color=orange, label="Increase")
        right.loglog(widths[2:], [-y for y in changes[2:]], "o-", color=blue, label="Decrease")
        right.set(xlabel="Compact wave width M", ylabel=r"$|\Delta\mathcal{E}|$")
        right.legend()
        width = 128
        xx = [i/width for i in range(-width//5, 3*width+width//5)]
        profile.plot(xx, [-primitive(2*x)+primitive(x-2) for x in xx], color=green)
        profile.axhline(0, lw=.7, color="0.35")
        profile.set(xlabel=r"Scaled site $i/M$", ylabel=r"Profile $u_i/a_M$")
        save(fig, "critical-descent", output)


if __name__ == "__main__":
    main()
