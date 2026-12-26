"""English version of the figure in ../../verallgemeinerung/altersstruktur-erklaerung/. Same program, other labels.

The curves are floating-point simulations, not proofs.  This file only replaces the German labels; model, rates and
numbers come from figure.py there.

Usage: python3 figure_en.py      (writes two-populations.png next to this file)
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "verallgemeinerung" / "altersstruktur-erklaerung" / "code"))
import figure  # noqa: E402
from matplotlib.axes import Axes  # noqa: E402
from matplotlib.figure import Figure  # noqa: E402

ENGLISH = {
    "Start: 20 von 100 infiziert": "start: 20 in 100 infected",
    "Start: 1 von 100 infiziert": "start: 1 in 100 infected",
    "läuft auf 74 von 100 zu": "tends to 74 in 100",
    "läuft auf 4 von 100 zu": "tends to 4 in 100",
    "ab hier greift der Lean-Satz, falls die Rechnung stimmt": "from here on the Lean theorem applies, if the computation is right",
    "Jahre": "years",
    "Infizierte in der Bevölkerung (%)": "infected people in the population (%)",
    "a  Gleiche Raten, anderer Anfang:\n    zwei verschiedene Niveaus": "a  Same rates, different start:\n    two different levels",
    "Alter (Jahre)": "age (years)",
    "Infizierte in diesem Alter (%)": "infected people of this age (%)",
    "b  Wer auf den beiden Niveaus\n    infiziert ist": "b  Who is infected\n    at the two levels",
    "hohes Niveau": "high level",
    "niedriges Niveau": "low level",
    "Künstliche Raten, keine echte Krankheit. Alle Kurven sind Computerrechnungen.":
        "Artificial rates, not a real disease. All curves are computer simulations.",
}
used = set()


def english(text):
    used.add(text)
    return ENGLISH[text]          # a label without translation is an error


text, title, set_, plot, supx = Axes.text, Axes.set_title, Axes.set, Axes.plot, Figure.supxlabel
Axes.text = lambda self, x, y, s, **k: text(self, x, y, english(s), **k)
Axes.set_title = lambda self, s, **k: title(self, english(s), **k)
Axes.set = lambda self, **k: set_(self, **{a: english(v) if a in ("xlabel", "ylabel") else v for a, v in k.items()})
Axes.plot = lambda self, *a, **k: plot(self, *a, **({**k, "label": english(k["label"])} if "label" in k else k))
Figure.supxlabel = lambda self, s, **k: supx(self, english(s), **k)
Figure.savefig, save = lambda self, path, **k: save(self, HERE / "two-populations.png", **k), Figure.savefig

if __name__ == "__main__":
    J = {k: figure.brentq(lambda x: figure.level_map(x) - x, *figure.WINDOW[k]) for k in figure.WINDOW}
    m = figure.Model(80)
    figure.plot(m, {k: m.equilibrium(J[k]) for k in J}, {"low": m.run(figure.FEW, 600), "high": m.run(figure.MANY, 600)})
    assert used == set(ENGLISH), set(ENGLISH) - used
