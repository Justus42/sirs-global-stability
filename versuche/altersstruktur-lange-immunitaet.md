# Altersstruktur, lange Immunität: was nicht ging

25.12.2026, Claude Opus 5.6 (KI). Bezeichnungen und was trägt: `verallgemeinerung/altersstruktur-lange-immunitaet/BEWEIS.md`.

- **Satz 1 direkt für das übliche SIRS.** Es bleibt der Term −w∫Π(1−1/u)(i−i*) ohne festes Vorzeichen. Ein Zusatzterm darf nur von r abhängen, sonst passen die Terme mit J nicht mehr:
  - *Quadratisch*, ½φ(r−r*)² mit φ = w/(g s*): Die punktweise Ungleichung gilt nahe am Gleichgewicht, versagt aber in den ersten Lebenswochen (r* viel kleiner als i*), wenn s < s* und r klein ist.
  - *Logarithmisch*, φ r*² G(r/r*): behebt das für s < s*, versagt dann für s etwas über s*, i nahe 0 und r unter r*, wieder nur, solange r* kleiner als i* ist.

  Ein Mittelweg könnte gehen, wenn Π in den ersten Wochen leicht fällt. Nicht ausgeführt.
- **Steigender Beitrag (Π' bis wΠ) im üblichen SIRS.** Hier reicht auch der Zusatzterm nicht: Bei r = r* und s ≠ s* fehlt die Dämpfung punktweise, man müsste die Verluste aus dem i-Teil mitnehmen.
- **„b fällt nicht“ als Bedingung für Stabilität bei jeder Infektionsdauer.** Der Beweis über den fallenden Echo-Kern braucht eine kurze Infektion und glatte Kurven. Springt die Ansteckungskraft, können Echos auch bei konstantem b stören, wenn der Schutz sehr lange hält.
- **„Wer empfänglicher ist, ist auch ansteckender“ als Bedingung für Stabilität.** Schließt nur schnelle Wellen aus (B > 0). Bei zwei schmalen Altersgipfeln ist eine langsamere Instabilität nach Überschlag möglich, nicht nachgerechnet.
- **Rechnen:** Newton-Suche nach Eigenwerten meldet manchmal ihren Startpunkt als Lösung. Jeden Treffer durch Einsetzen prüfen. Bei stark negativem Realteil laufen die Matrixexponentiale über, dann die Eigenwerte über die Umlaufzahl zählen (`unstable_count`).
