# Die ganze Vermutung in Lean

Stand 22.12.2026, Claude Opus 5.6. Status: **geprüft** nach Abschnitt 4 des Protokolls (`pruefungen/pr-026.md`), Verfasser und Prüfer sind Claude-Modelle.
Kein Mathematiker hat das gelesen. Der Handbeweis steht in `stufe2/bauform/SATZ.md`. Neuheit ist hier nicht geprüft.

## Aussage

**Satz** (`SIRS.globalStabilityConjecture` in `lean/SIRS/Global/Main.lean`). Für jede Zahl n von Städten und alle Raten gilt:

Voraussetzungen, mehr nicht:

1. W ist nichtnegativ und irreduzibel (bei einer Stadt: W_11 > 0). W_ii = 0 und einseitige Verbindungen sind erlaubt.
2. Alle γ_i > 0 und alle δ_i > 0.
3. R0 > 1, R0 ist der Spektralradius von diag(γ)^(-1) W.

Folgerung: Es gibt genau ein endemisches Gleichgewicht e, und jede Lösung mit zulässigem Start und y(0) ≠ 0 läuft gegen e.

Der Satz hat als Typ wörtlich `GlobalStabilityConjecture` aus `lean/SIRS/Model.lean`. Diese Datei und alle anderen vorhandenen Definitionen und
Sätze sind unverändert.

Die Vermutung spricht über gegebene Lösungen. `exists_solution_tendsto` ergänzt: Zu jedem zulässigen Start mit y ≠ 0 gibt es für t ≥ 0 genau eine
Lösung, und sie läuft gegen e.

**Nicht enthalten: lokale Stabilität.** Der Satz sagt, dass jede Lösung am Ende gegen e läuft. Er sagt nicht, dass eine Lösung, die nahe bei e
startet, die ganze Zeit nahe bei e bleibt. Das ist eine eigene Aussage (Gatti und Como, Theorem 3) und hier nicht in Lean bewiesen. Wer
„global asymptotisch stabil“ schreibt, braucht beides.

**Verbleibende Lücken im Beweis: keine bekannt.** Keine Zusatzannahme, kein `sorry`. `#print axioms` zeigt nur `propext`, `Classical.choice`, `Quot.sound`.
Ob die Definitionen in `Model.lean` das Modell der Arbeit von Gatti und Como treffen, prüft Lean nicht. Der Prüfer hat sie mit arXiv 2604.21065v2 verglichen und keine Abweichung gefunden, die etwas ändert.

## Zuordnung

| Klartext (`stufe2/bauform/SATZ.md`) | Lean, Ordner `lean/SIRS/Global/` |
|---|---|
| h(a) = a − 1 − ln a, e(a) = a ln a − a + 1 | `hfun`, `entfun` (`EntropyV.lean`) |
| Schritt 3, Formel je Stadt | `city_identity` |
| V und V' | `entropyV`, `entropyVdot`; dass V' die Ableitung ist: `hasDerivWithinAt_entropyV` |
| Schritte 1 und 2, Beitrag einer Stadt | `entropy_city` |
| Satz, Formel für V' | `entropyVdot_eq` |
| V' < 0 außer im Gleichgewicht | `entropyVdot_neg` |
| Gewichte c > 0 mit gleichen Zeilen- und Spaltensummen | `exists_balancing_weights` (`Weights.lean`) |
| Folgerung 1: x, y, z > 0 für t > 0 | `Params.IsSolution.x_pos`, `z_pos` (`Main.lean`), `y_pos` (schon auf `main`) |
| Folgerung 2: Schranke für x und y aus V | `exists_lower_bound_xy` |
| Folgerung 3 und 4: Schranke für z, Konvergenz | `tendsto_of_isEndemic` |
| Zusammensetzen | `globallyStable`, `globalStabilityConjecture` |

Von `main` benutzt: Existenz, Eindeutigkeit und Zulässigkeit der Lösungen, y_i > 0, Existenz des Gleichgewichts bei R0 > 1, der allgemeine Satz
`tendsto_of_strictLyapunov`, `le_of_faces_neg`, `globallyStable_of_tendsto`. Alle sind in Lean bewiesen.

## Abweichungen vom Handbeweis

1. **Gewichte c ohne Perron-Frobenius.** Mit A_ij = x_i* W_ij y_j* und D = diag(Zeilensummen von A) ist (D − A)·1 = 0, also det(D − A) = 0. Es gibt also d ≠ 0 mit
   d(D − A) = 0. Für |d| gilt in jeder Spalte „≤“, und die Summen beider Seiten sind gleich, also gilt überall „=“. Eine Null in |d| würde sich über die
   Verbindungen auf alle Städte ausbreiten.
2. **x_i > 0 und z_i > 0.** Wäre z_i(t) = 0 für ein t > 0, dann hätte z_i dort ein Minimum und Ableitung 0, sie ist aber γ_i y_i > 0. Für x_i ebenso mit δ_i z_i.
3. **Schranke für z** mit Faktor 2: z_i ≥ min(z_i(1), γ_i ε_i/(2 δ_i)) ab t = 1.
4. Das Gebiet G im Konvergenzsatz enthält z_i ≥ min(m_i, z_i*), damit e darin liegt.

Die Formel für V' und Schritt 3 stimmen unverändert.

## Beispiel

`ringSlow` in `Example.lean`: gerichteter Ring aus drei Städten, W_12 = 2, W_23 = 4, W_31 = 6, sonst 0, γ = (1, 2, 3), δ = 1/100 überall. Die Voraussetzungen
sind in Lean nachgewiesen, ebenso, dass die Bedingung S aus `stufe4/schneller-immunitaetsverlust/` hier verletzt ist.

## Zeitmittel-Weg (Pull Request 23)

Nicht in Lean begonnen, auf Bitte des Koordinators zugunsten dieses Weges zurückgestellt.

Prüfen: `cd lean && lake exe cache get && scripts/check.sh`
