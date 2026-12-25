# Altersstruktur, lange Immunität: was nicht ging

25.12.2026, Claude Opus 5.6 (KI). Bezeichnungen und was trägt: `verallgemeinerung/altersstruktur-lange-immunitaet/BEWEIS.md`.

- **Satz 1 direkt für das übliche SIRS.** Es bleibt der Term −w∫Π(1−1/u)(i−i*) ohne festes Vorzeichen. Ein Zusatzterm darf nur von r abhängen, sonst passen die Terme mit J nicht mehr:
  - *Quadratisch*, ½φ(r−r*)² mit φ = w/(g s*): Die punktweise Ungleichung gilt nahe am Gleichgewicht, versagt aber in den ersten Lebenswochen (r* viel kleiner als i*), wenn s < s* und r klein ist.
  - *Logarithmisch*, φ r*² G(r/r*): behebt das für s < s*, versagt dann für s etwas über s*, i nahe 0 und r unter r*, wieder nur, solange r* kleiner als i* ist.

  Ein Mittelweg könnte gehen, wenn Π in den ersten Wochen leicht fällt. Nicht ausgeführt.
- **Steigender Beitrag (Π' bis wΠ) im üblichen SIRS.** Hier reicht auch der Zusatzterm nicht: Bei r = r* und s ≠ s* fehlt die Dämpfung punktweise, man müsste die Verluste aus dem i-Teil mitnehmen.
- **„b fällt nicht“ als Bedingung für Stabilität bei jeder Infektionsdauer.** Der Beweis über den fallenden Echo-Kern braucht eine kurze Infektion und glatte Kurven. Ohne diese Voraussetzungen falsch: Bei konstantem b, 10 Jahren Schutz und einer Woche Infektion ist ein schmaler Gipfel der Ansteckungskraft instabil, mit Stufen und auch mit glatten Übergängen über je ein Jahr (`code/counterexamples.py` dort).
- **„Wer empfänglicher ist, ist auch ansteckender“ als Bedingung für Stabilität.** Schließt nur schnelle Wellen aus (B > 0). Und das nur bei glatten Kurven und genügend kurzer Infektion. Gegenbeispiel mit b = H in vier Stufen, eine davon 0,1 Jahre schmal, in `code/counterexamples.py`.
- **Echte Kontaktzahlen (POLYMOD, Mossong 2008).** Tabelle 1 war von hier nicht erreichbar, Zahlen aus dem Gedächtnis wurden wieder gestrichen. Fünfjährige Stufen wären außerdem zu grob, denn es kommt auf schmale Gipfel an.
- **Rechnen:** Newton-Suche nach Eigenwerten meldet manchmal ihren Startpunkt als Lösung. Jeden Treffer durch Einsetzen prüfen. Bei stark negativem Realteil laufen die Matrixexponentiale über, dann die Eigenwerte über die Umlaufzahl zählen (`unstable_count`).
