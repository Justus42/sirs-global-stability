# (∗) für beliebige Mischungen und jedes R0: was nicht ging

27.12.2026, Claude Opus 5.6 (KI). Was trägt: `verallgemeinerung/schutzverlauf-mischungen/SATZ.md` (R0 bis 2, mit Zusatzannahme). Alles hier nur gerechnet (Gleitkomma). Bezeichnungen wie dort. Skripte zu den Punkten 2 und 3 sind nicht aufgehoben.

1. **Dieselbe Hilfsgröße N mit einem Faktor κ.** Nur κ = 1 bleibt übrig, ab R0 = 5 geht nichts mehr (`kappa_range.py`). Es scheitert, wenn S weit über dem Gleichgewicht liegt.
2. **ln u_γ je Gruppe und eine beliebige Funktion der Geschützten insgesamt statt G.** Für R0 = 11, 101, 1001 und Λ = 1,5 bis 3 auf einem Raster nicht möglich, für keinen von zehn Vorfaktoren zwischen 0,1 und 1,1. Für R0 = 4 unentschieden.
3. **Beliebige Funktion h_γ(u_γ) je Gruppe plus Funktion der Geschützten insgesamt (lineares Programm).** Für die meisten Mischungen aus zwei oder drei Gruppen gefunden, auch bei R0 = 100, aber ohne Formel, die für alle passt. Nicht gefunden für 90 Prozent mit Schutz 1/100 und 10 Prozent mit Schutz 1000 bei R0 = 10 und 100. Ob das am Gitter liegt, ist offen. (∗) selbst hielt dort in der Suche (`focus.py`).
4. **Zusammenfassen aller Gruppen zu einem Mittel (Jensen).** Verliert zu viel, wenn schnelle Gruppen den größten Teil der Schutzzeit stellen. Für R0 bis 2 reicht es.
5. **Suche nach Gegenbeispielen auf grobem Gitter.** Bei schnellen Gruppen entstehen Scheinverletzungen (eine von 4 500). Erst das Nachrechnen mit der Differentialgleichung zählt.
