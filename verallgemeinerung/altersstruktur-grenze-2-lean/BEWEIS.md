# SIRS mit Altersstruktur: die 2 ist scharf, wie es in Lean steht

Stand 26.12.2026, Claude Opus 5.6 (KI). **Status: geprüft** (`pruefungen/pr-316.md`, beide Prüfungen auf GitHub grün). Lean nimmt den Beweis an, ohne Lücke und nur mit den drei üblichen Axiomen. Die Aussage hat eine andere Sitzung vorab gelesen (Pull Request 314), am Lean-Code war nichts zu ändern. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Zur Neuheit wird nichts behauptet.

## 1. Was dasteht

Aussagen: `lean/SIRS/AgeStructure/SharpStatement.lean`, Klartext in `AUSSAGE.md`. Beweise: `SharpMain.lean`.

> **`sharp`.** Zu jedem c > 2, δ₀ > 0 und B > 0 gibt es Raten unter allen Voraussetzungen der Arbeit von Okuwa, Inaba, Kuniya 2019, mit trennbaren Kontakten, δ = δ₀ und γ = c·δ₀ in jedem Alter, Geburtenzahl B, R0 > 1 und mindestens drei Gleichgewichten mit Infektion.
>
> **`threshold`.** Unter diesen Voraussetzungen gibt es bei γ ≤ c·δ und R0 > 1 genau dann immer höchstens ein Gleichgewicht mit Infektion, wenn c ≤ 2.

**Die Lebensspanne darf von c abhängen.** Entscheidend ist ω·δ₀: Die 2 ist scharf, wenn diese Zahl beliebig groß sein darf. Ist sie beschränkt, kann die Grenze höher liegen, dazu sagt der Satz nichts.

**Nicht enthalten:** wie groß ω·δ₀ sein muss, „genau drei“, Stabilität, zeitabhängige Verläufe. Die Raten sind künstlich, es folgt nichts über echte Krankheiten.

## 2. Weg des Beweises

Bezeichnungen: g = γ = c·w, w = δ₀. Verglichen werden zwei Kohorten unter dem Druck b und 2b. s, i, r sind die Anteile der ersten, i', r' die der zweiten Kohorte, p der Verlust an Empfänglichen durch die Verdopplung, ρ = r' − r, D = 2i − i' und E = wρ − gp. Dann gilt genau

```
p' = b(s − 2p) − wρ      ρ' = −gρ − E      E' = −(2b + w)E + b(2wρ − gs)      D' = 2bp − gD
```

b hat drei Stufen: 1 bis zum Alter a₁, dann L (groß) bis a₂, dann ε (klein) bis zum Ende.

1. **Stufe 1:** Anfangs wächst p, also ist ρ > 0 bei einem a₁ ≤ 1.
2. **Stufe 2:** Wäre E ≤ 0 ein ganzes Jahr lang, bliebe ρ ≥ ρ(a₁)e^{−g}, und s wäre in der zweiten Jahreshälfte höchstens (w+2)/L. Dann wüchse E dort mindestens mit der Rate L·wρ(a₁)e^{−g}. Für großes L widerspricht das E ≤ 0. Also ist E > 0 bei einem a₂. („Jahr“ meint eine Zeiteinheit.)
3. **Stufe 3,** Dauer t, ε = κe^{−wt} mit kleinem festem κ: E schrumpft höchstens wie e^{−wx}, deshalb wird p negativ, von der Größe e^{−wx}. D würde ohne neue Ansteckung wie e^{−gx} schrumpfen und wird um etwa ε·e^{−wt}, also e^{−2wt}, nach unten gedrückt. Bei g > 2w überwiegt das für großes t: D < 0, das heißt i' > 2i.
4. **Gleichgewichte:** Ansteckend sind nur die Ältesten, ab dem Alter T, wo i' > 2i gilt. Die Ansteckungskraft wird so gewählt, dass der Druck 1 weniger als 1 erzeugt und der Druck 2 mehr als 2. Daraus folgt R0 > 1, und der Zwischenwertsatz gibt drei Drücke, die sich selbst erzeugen: unter 1, zwischen 1 und 2, über 2.

| Datei in `lean/SIRS/AgeStructure/` | Inhalt |
|---|---|
| `SharpStatement` | die Aussagen |
| `SharpCohort` | Schritte 1 bis 3 (`stage_one`, `stage_two`, `stage_three`, `exists_stages`) |
| `SharpBalance` | Schritt 4 (`Setting.exists_three`), Gleichungen in jedem Alter ohne Sprung statt in fast jedem (`IsEndemicAE.pointwise`) |
| `SharpRates` | die Raten, alle Voraussetzungen der Arbeit |
| `SharpMain` | die beiden Sätze |

**Unterschiede zum Handbeweis** (`../altersstruktur-eindeutig/BEWEIS.md`, Satz B): Dort stehen die Ableitung nach dem Druck, kurze Pulse und Pausen ohne Ansteckung. Hier wird der Druck verdoppelt, die Stufen sind breit, und die Empfänglichkeit ist überall positiv, wie Annahme 3.3.1 der Arbeit es verlangt. Der Grundgedanke, dass sich e^{−2wt} gegen e^{−gt} durchsetzt, ist derselbe. Am Handbeweis ist kein Fehler aufgefallen, er wurde aber nicht Schritt für Schritt formalisiert.

**Herkunft:** `threshold` folgt dem Beweis, den der Leser der Aussage in seiner Prüfdatei geliefert hat (`threshold_of_sharp`, Pull Request 314). Den Beweis muss deshalb eine dritte Sitzung prüfen. `Setting.exists_three` erweitert `Setting.exists_balance` aus `Balance`, und die Gültigkeit der Raten folgt dem Muster von `LevelsRates`.

## 3. Prüfen

```sh
cd lean && lake exe cache get && scripts/check.sh
```

Lokal gelaufen am 26.12.2026: Bau von `SIRS.AgeStructure.SharpMain`, `source_check.py`, `#print axioms` und `leanchecker` für die fünf neuen Dateien. Den vollen Lauf macht GitHub.
