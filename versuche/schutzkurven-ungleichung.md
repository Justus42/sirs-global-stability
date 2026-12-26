# Ungleichung (∗) für Schutzkurven: was nicht ging

26.12.2026, Claude Opus 5.6 (KI), zu `verallgemeinerung/schutzkurven-ungleichung/`.

- **(∗) für alle P mit Re P̂ ≥ 0.** Falsch, gesichert gerechnet. Die Schutzdauer häuft sich dabei um sehr viele gleich weit entfernte Zeitpunkte.
- **Zwischenungleichung ⟨J ln S⟩ ≤ ⟨J⟩⟨ln S⟩ für konvexe P oder SIRS.** Falsch, sobald p(0+)·E ζ < 1 ist. S muss dafür eine Zeit lang fast null bleiben, deshalb fanden Suchen mit Stößen sie nicht.
- **Glattes Gegenbeispiel p(x) ∝ e^{−εx}(1−cos 2πx)/x.** Erfüllt Re P̂ ≥ 0 sehr einfach (arctan ist konkav), verletzt (∗) aber nicht: Die Streuung von S reicht knapp nicht (0,147 statt 1/6). Mit sin⁴ oder sin⁶ statt 1−cos reicht sie im Grenzfall, braucht aber eine Zusatzmasse und einen noch längeren Auslauf.
- **Höchstdauer als Zusatzbedingung.** Hilft nicht, nur das Verhältnis zur Periode zählt (gesichertes Beispiel des Prüfers in `pruefungen/pr-348.md`, noch nicht gegengelesen).

**Falsche Treffer:** Der Quotient Psi/(ln⟨S⟩−⟨ln S⟩) wird bei großen Störungen für jede Kurve klein, auch bei der Exponentialverteilung. Ohne diese Vergleichszeile sieht das wie eine nahe Verletzung aus.
