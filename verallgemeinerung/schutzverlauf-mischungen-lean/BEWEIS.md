# Gemischter Schutz: Einpendeln bis R0 = 10, der Beweis in Lean

1.1.2027, Claude Opus 5.6 (KI). In Lean ausgeführt in `lean/SIRS/MixedProtection/`. Eine dritte, unbeteiligte Sitzung desselben KI-Modells hat Beweis und Text geprüft (`../../pruefungen/pr-435.md`, bestanden). Status **geprüft**: Der volle GitHub-Lauf zu PR 435 ist grün, gemergt als `26414fbbb19112f98136f90e4dcb82f5605c227a`. Kein Mathematiker hat ihn gelesen. Die Aussage hat eine andere Sitzung vor dem Beweis gelesen und freigegeben (`../../pruefungen/schutzverlauf-mischungen-lean-aussage/BERICHT.md`, zweite Fassung), sie ist seitdem unverändert. Handbeweis: `../schutzverlauf-mischungen/ERWEITERUNG.md` (Satz 4) und `SATZ.md` (Modell). Neuheit wird nicht behauptet.

## 1. Was bewiesen ist

Nach der Ansteckung folgt die ansteckende Phase, danach mit Wahrscheinlichkeit w_i ein Schutz vom Typ i, der mit Rate γ_i endet. Es gibt endlich viele Typen, dazu Geburten und natürliche Todesfälle mit Rate m ≥ 0. Lebenslanger Schutz und Tod an der Krankheit sind Typen mit γ_i = 0, dafür muss m > 0 sein. Wann im Verlauf jemand wie ansteckend ist, bleibt beliebig.

τ_i = 1/(c + m) + 1/(γ_i + m) ist die mittlere Schutzdauer ab der Ansteckung für jemanden, der die ansteckende Phase übersteht und Typ i bekommt. c ist die Rate, mit der diese Phase endet, T die mittlere Schutzdauer über alle Ansteckungen.

| Satz in `Main.lean`, `Protection.lean` | Inhalt |
|---|---|
| `settling` | Ist 1 < R0 ≤ 10 und (τ_i/T − 1)(R0 − 1) ≤ 9 für jeden vorkommenden Typ, dann läuft jeder Verlauf, dessen Vergangenheit Infektion enthält, ins Gleichgewicht S = 1/R0, F = (R0 − 1)/T |
| `exactlyOneCourse` | jede zulässige Vergangenheit hat genau einen Verlauf, ohne die Bedingung |
| `oneEquilibrium` | dieses Gleichgewicht ist der einzige konstante Zustand mit Infektion |
| `meanDurations`, `ordinaryEquations` | T ist das Integral der Schutzwahrscheinlichkeit, und das Modell erfüllt die üblichen Differentialgleichungen |
| `shareSuffices` | die Bedingung gilt, wenn mindestens der Anteil (R0 − 1)/(R0 + 8) aller Ansteckungen zu den Typen mit dem längsten Schutz führt |
| `exampleInNumbers`, `exampleTheorem` | ein Zahlenbeispiel bis R0 = 5, und die Voraussetzungen sind gemeinsam erfüllbar |

Alle hängen nur an `propext`, `Classical.choice` und `Quot.sound`.

**Nicht enthalten:** Satz 1 aus `SATZ.md`, der bei kleinem R0 stellenweise längeren Schutz erlaubt, R0 > 10, sehr seltene Typen mit sehr langem Schutz, unendlich viele Typen, mehrere Städte, Ansteckung nach Anteilen der Lebenden und die Geschwindigkeit des Einpendelns. Die Fassung ohne die Bedingungen an R0 und den längsten Schutz steht in `../schutzverlauf-mischungen-alle-lean/BEWEIS.md`.

## 2. Abweichungen vom Handbeweis

1. **Ein Modell statt Folgerung 3.** Geburten, Todesfälle, lebenslanger Schutz und Krankheitstote stehen von Anfang an im Modell. Mit κ = c + m, g_i = γ_i + m und p_i = c·w_i/κ hat es die Form des Handbeweises: ansteckende Phase mit Rate κ, danach mit Wahrscheinlichkeit p_i eine Phase mit Rate g_i > 0.
2. **Ein Rest statt des Gleichheitsfalls.** Der Handbeweis zeigt 𝓡 ≥ 0 und behandelt Gleichheit gesondert. In Lean ist 𝓡 ≥ `gain s` mit s = R0·S und `gain s` = min(ln s − 1 + 1/s, s − 1 − ln s)/1000, und das ist nur bei s = 1 null. Alle Ungleichungen in Fall 1 bis 3 gelten noch mit diesem Rest.
3. **Keine Mittel über lange Zeiten.** Statt ⟨N⟩ = 0 steht hier eine beschränkte Energie, deren Ableitung N ist. Damit ist ∫ `gain s` ≤ K + ∫ [ln s − u(1 − 1/s)] mit festem K. Das ist die Lückenbedingung (L) aus `../schutzverlauf-gamma-lean/BEWEIS.md`, Abschnitt 4, und von dort läuft der vorhandene Beweis unverändert weiter.
4. Satz 5 des Handbeweises (die Ungleichung (∗) für Mittelwerte) steht nicht als eigener Satz in Lean.

## 3. Dateien

| Datei in `lean/SIRS/MixedProtection/` | Inhalt |
|---|---|
| `Statement.lean` | Modell und alle Aussagen |
| `Poly.lean` | Polynome, die auf einem Rechteck nicht negativ sind. Erzeugt von `gen.py` in diesem Ordner, jede Ungleichung prüft Lean selbst |
| `Scalar.lean` | Schranken für den Logarithmus, Fall 1 |
| `Key.lean` | Fall 2 und 3, `key` (alle Fälle), `mixture` (Schritt (3) des Handbeweises: von den Typen zu drei Zahlen, mit Jensen und Cauchy-Schwarz) |
| `Kernel.lean`, `Protection.lean` | die Schutzwahrscheinlichkeit als Summe von Exponentialkernen, ihre Ableitung, Integral und Abklingen |
| `Course.lean` | Übergang zu den Sätzen in `SIRS/GammaProtection/`, konstante Verläufe |
| `Energy.lean` | die Energie, ihre Schranke und die Lückenbedingung |
| `Main.lean` | die Sätze |

`gen.py` braucht nur Python und `../schutzverlauf-mischungen/extended_check.py`. Ein neuer Lauf ergibt dieselbe Datei `Poly.lean`.

## 4. Wo man beim Prüfen hinsehen sollte

1. `Params.Valid`, `LongestBounded` und `Settling` in `Statement.lean`: Sagt der Satz, was er sagen soll?
2. Zulässig ist ein Ansteckungsverlauf nur, wenn er höchstens ein festes Vielfaches der Schutzwahrscheinlichkeit ist (`ProtectionSpread.IsInfectivity`). Wer ansteckt, ist also noch geschützt, wie in den früheren Sätzen.
3. Vier Hilfssätze in `Main.lean` stammen aus dem Prüfbericht zur Aussage (dort `code/Check2.lean.txt`). Die dritte Sitzung hat sie mitgeprüft.
