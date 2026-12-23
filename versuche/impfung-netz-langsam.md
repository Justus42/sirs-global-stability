# Langsame Impfung mit zwei Stadien auf mehreren Städten: Wege, die nicht reichen

23.12.2026, Claude Opus 5.6. Der Weg, der trägt: `verallgemeinerung/impfung-netz-langsam/SATZ.md`, Bezeichnungen und Einheiten von dort. Alles hier ist Numerik, die Programme dazu sind nicht abgelegt und **nicht nachprüfbar**.

**1. Eine einzige Konstante in g = c(1 − z*/z).** Mit c = 1 (die übliche Funktion z − z* − z* ln z) scheitert (1) bei u > 0 und wenig Immunen, sobald ν klein ist. Mit c = c* = (HP + ν)/R scheitert sie für γ ≫ α (etwa Faktor 50) oder sehr kleines P.
Deshalb hat g mehrere Stücke.

**2. Dieselbe Steigung c*Q/z auch für Q > 0.** Gilt numerisch fast überall, für den Beweis ist die kleinere Steigung ρQ mit δ² statt δ aber viel bequemer: Ihr Verlust durch den Altersaufbau der Infizierten ist kleiner.

**3. Funktion nur von z, aber beliebig geformt.** Bei Raten mit δ ≤ ½ min(α, γ) ging es in 851 von 851 Fällen, bei viel kürzerer Immunität scheitern 9 %. Dort muss y in der Funktion vorkommen.

**4. Der Fall κ > γ.** Dieselbe Formel scheitert bei der Hälfte bis vier Fünfteln der offenen Städte, oft schon bei Q < 0. Es fehlt κa + γy ≥ N/(1 + a*T): Dort bringt ein Überschuss im ersten Stadium mehr Immune, nicht weniger.

**5. Ohne die Reserve h(j/e)** scheiterte das lineare Programm bei 6,5 % der Städte, alle mit sehr kleinem ν. Sie ist also nötig.

## Lohnender nächster Schritt

Eine quadratische Form in (y − y*, z − z*) plus ein Vielfaches von z − z* − z* ln z, dazu das logarithmische Glied L. Ein lineares Programm fand damit für alle rund 450 zufälligen Raten eine Lösung, auch für κ > γ und kurze Immunität.
Eine Formel für die Koeffizienten fehlt. Das Programm prüfte auf einem Gitter, ist also nur ein Hinweis.

Die „Offene Ungleichung“ aus `impfung/SATZ.md`, Abschnitt 7, wird für Städte mit (d) nicht mehr gebraucht. Entschieden ist sie nicht.
