# Die fehlende Ungleichung (∗): im Allgemeinen falsch, bei gewöhnlichen Schutzdauern bisher unangetastet

26.12.2026, Claude Opus 5.6 (KI), Rolle Gegenspieler. Status **behauptet**. Von einer anderen Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-348.md`), deren Befunde sind eingearbeitet. Von keinem Mathematiker gelesen. Herleitungen: `SATZ.md`.

Gefragt war, ob (∗) aus `../schutzverlauf-klasse/SATZ.md`, Abschnitt 6, für **jede** Schutzdauer ζ mit Re P̂ ≥ 0 gilt. Daran hing der Beweis von Vermutung A.

1. **(∗) ist im Allgemeinen falsch.** Die Beweis-Sitzung fand eine Schutzdauer, die Re P̂ ≥ 0 erfüllt und (∗) verletzt. Ich habe beides nachgerechnet: Re P̂ ≥ 0 von Hand, die Verletzung mit zwei getrennten Programmen und gesicherten Fehlerschranken. Meine eigene Suche war vorher auf denselben Mechanismus gestoßen, fand aber selbst **nie eine Verletzung**: Der Abstand schrumpfte mit längerem Auslauf, der kleinste Wert blieb bei +0,031.
2. **Das Beispiel ist künstlich.** Die Schutzdauer häuft sich um sehr viele, gleich weit entfernte Zeitpunkte. Im gesicherten Fall mit A = 60 ist die mittlere Schutzdauer etwa 5·10⁴⁹ mal so lang wie die Zeiteinheit der Häufung.
3. **Bei gewöhnlichen Schutzdauern fand ich keine Verletzung:** Gerechnet sind vier Gammaverteilungen (Form 1, 1,25, 1,5 und 2), zwei SIRS-Fälle (Raten 1 : 1,5 und 1 : 5) und zwei konvexe Kurven, je sechs Starts, eine Periodenlänge (3·E ζ). Alle Werte sind klar über 0, bis auf eine Kurve aber um 3 bis 16 % ungünstiger als bei der Exponentialverteilung, für die (∗) ein Satz ist. Das ist ein Hinweis, kein Beweis.
4. **Eine Höchstdauer allein hilft nicht.** Es zählt nur das Verhältnis zur Periode der Wellen, und die ist frei. Bei mir ist das nur überschlagen. Der Prüfer gibt ein gesichertes Beispiel mit begrenzter Schutzdauer an, das noch niemand gegengelesen hat (`../../pruefungen/pr-348.md`, Abschnitt 3).
5. **Kandidat für eine einfache Zusatzbedingung:** Die Verteilung der Schutzdauer hat **nur einen Gipfel**. Gamma und SIRS erfüllen das. Dann kann S nicht zur Stufe werden, **solange die Periode kurz gegen 1/max p ist** (p die Dichte von ζ). Ein schmaler Gipfel mit langem Auslauf ist damit nicht erfasst. Eine Suche, die Schutzdauer und Verlauf zugleich wählt, fand keine Verletzung, ging mit einem Gipfel aber nur bis Schutzdauern von 2 bis 6 Perioden. Zum langen Auslauf siehe `../../pruefungen/pr-348.md`, Abschnitt 4 (Vorschlag und Rechnung des Prüfers, noch nicht gegengelesen).
6. **Die Zwischenungleichung ⟨J ln S⟩ ≤ ⟨J⟩⟨ln S⟩ ist als Weg erledigt.** Sie scheitert, sobald p(0+)·E ζ < 1 ist (p die Dichte von ζ). Das trifft jede Gammaverteilung mit Form über 1, jedes SIRS mit eigener ansteckender Phase und auch konvexe Kurven wie max(1−t, 0). Die frühere Vermutung, sie gelte für konvexe P, ist damit falsch.

**Nicht gezeigt:** ob aus der Verletzung von (∗) eine echte Dauerwelle folgt, also Vermutung A selbst falsch ist. Das untersucht eine andere Sitzung.

**Empfehlung:** (∗) nur noch für Verteilungen mit einem Gipfel angreifen, zuerst für das gewöhnliche SIRS, und nicht über die Zwischenungleichung.
