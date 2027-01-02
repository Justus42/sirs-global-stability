# Gemischter Schutz: Einpendeln für jedes R0, der Beweis in Lean

1.1.2027, Claude Opus 5.6 (KI). In Lean ausgeführt in `lean/SIRS/MixedProtection/`. Eine unbeteiligte Sitzung desselben KI-Modells hat Beweis und Text geprüft (`../../pruefungen/schutzverlauf-mischungen-alle-lean.md`, bestanden). Status **geprüft**: Der volle GitHub-Lauf zu Pull Request 452 ist grün, gemergt als `0de250ce9c24581b23ea8b4c13d9ec1c7422ee1c`. Kein Mathematiker hat ihn gelesen. Die Aussage hat eine andere Sitzung vor dem Beweis gelesen und freigegeben, danach kam nur im Kopftext „or about local stability“ hinzu. Handbeweis: `../schutzverlauf-mischungen-alle/SATZ.md`. Neuheit wird nicht behauptet.

## 1. Was bewiesen ist

`settlingAlways` in `MainAll.lean`: eine Bevölkerung, nach jeder Ansteckung wird die Schutzart neu gezogen, endlich viele Arten, dazu Geburten und natürliche Todesfälle mit Rate m ≥ 0. Lebenslanger Schutz und Tod an der Krankheit sind Arten mit γ_i = 0, dafür muss m > 0 sein. **Für jedes R0 > 1 und jede zulässige Wahl der Zahlen läuft jeder Verlauf, dessen Vergangenheit Infektion enthält, ins Gleichgewicht S = 1/R0, F = (R0 − 1)/T.** Der Verlauf der Ansteckungskraft ist beliebig, solange er höchstens ein festes Vielfaches der Schutzwahrscheinlichkeit ist. „Vergangenheit“ heißt: eine beschränkte Rate früherer Ansteckungen, nach denen zur Zeit 0 höchstens alle geschützt sind. Wer ohne Ansteckung geschützt ist, etwa durch Impfung, kommt nicht vor.

Modell und Begriffe sind unverändert die aus `Statement.lean` (`../schutzverlauf-mischungen-lean/BEWEIS.md`). Gegenüber `settling` dort entfallen R0 ≤ 10 und `LongestBounded`. Der Satz hängt nur an `propext`, `Classical.choice` und `Quot.sound`.

**Nicht enthalten:** R0 ≤ 1, unendlich viele Arten, Arten, die nicht mit fester Rate enden, mehrere Städte, Sättigung, Ansteckung nach Anteilen der Lebenden, Geschwindigkeit, lokale Stabilität und Satz 1 des Handbeweises als eigener Satz.

## 2. Der Beweis

Mit κ = c + m, p_i = c·w_i/κ, g_i = γ_i + m ist y die Zahl der Ansteckenden, u_i' = g_i(y − u_i), r der Rückfluss geteilt durch κ, Z die Zahl der Geschützten nach der ansteckenden Phase, B = 1 − Z, S = B − y, ρ = 1/R0, e = (1 − ρ)/(κT), b = ρ + e.

1. **Zu jedem Zeitpunkt** (`pointwise`): Die Größe 𝓡 aus (4) des Handbeweises ist nicht nur ≥ 0, sondern mindestens (S − ρ)²/8. Statt der Ableitung von g in (5) genügt ln x ≥ 1 − 1/x. Das gibt 𝓡 ≥ (t − τ)² + (b − B)².
2. **Zerlegung** (`split`): e·ln(S/ρ) − r(1 − ρ/S) = e·𝓡 + (b/B − 1)(y − Z/θ) − (ρ/B − 1)(y − r) + (e²/b)(1 − y/r).
3. **Zwei Glieder sind bis auf ein Vorzeichen Ableitungen** (`energy_deriv`, `div_mean_le`): (ρ/B − 1)(y − r) ist die Ableitung von (−ρ ln B − Z)/κ, und 1 − y/r ist nach Jensen mindestens −Σ p_i(y/u_i − 1), die Ableitung von −Σ (p_i/g_i) ln u_i. Die Energie ist nach oben beschränkt (`energy_le`).
4. **Die Geschützten** (`later_bound`): ∫(b/B − 1)(y − Z/θ) ist nach unten beschränkt. Σ p_i e^{−g_i t} ist log-konvex (`expSum_logConvex`), also greift `GammaProtection.small_shape_bound`. Was zu Beginn schon geschützt war, klingt exponentiell ab und ändert das Integral nur um eine feste Zahl.
5. Zusammen ist das die Lückenbedingung (`gap_always`), und der vorhandene Weg `settles_of_gap` führt zu den Grenzwerten.

## 3. Dateien

| Datei in `lean/SIRS/MixedProtection/` | Inhalt |
|---|---|
| `StatementAll.lean` | die Aussage `SettlingAlways` |
| `Pointwise.lean` | Schritt 1 und 2 |
| `Shape.lean` | Schritt 4 |
| `EnergyAll.lean` | Schritt 3 und 5 |
| `MainAll.lean` | der Satz |

Benutzt werden `Kernel.lean`, `Protection.lean`, `Course.lean` und aus `Energy.lean` nur Hilfssätze. `Poly.lean`, `Scalar.lean` und `Key.lean`, also der ganze rechnergestützte Teil des Beweises bis R0 = 10, werden nur mit eingelesen, in den Beweis von `settlingAlways` gehen sie nicht ein.

## 4. Wo man beim Prüfen hinsehen sollte

1. `SettlingAlways`: Stimmt die Aussage Wort für Wort mit `Settling` ohne die zwei Bedingungen überein?
2. `later_bound` verlangt Σ p_i > 0. Der Fall ohne jeden Schutz nach der ansteckenden Phase (θ = 0) steht in `Numbers.gap` gesondert, dort ist b = 1 und Z = 0.
3. In Lean ist Z/θ = 0 für θ = 0. Davon macht `pointwise` Gebrauch, aber nur zusammen mit Z = 0.
