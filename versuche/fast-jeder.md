# Stabile Welle im Netz-SIRS mit beliebigen Sterberaten: was nicht ging

23.12.2026, Claude Opus 5.6. Das Ergebnis steht in `verallgemeinerung/ohne-ordnung/fast-jeder/BERICHT.md`. Alles hier ist Numerik, also **Hinweis, kein Beleg**.

1. **Nur das Grenzmodell (m, c).** Bis 3.200 Paare ist jede gerechnete Welle instabil: Bevor das schwingende Paar verschwindet, beginnt eine reelle Störung zu wachsen. Bei 12.800 Paaren vielleicht ein schmales stabiles Fenster, nicht aufgelöst. Für einen Beweis über den vorhandenen Übergang vom Grenzmodell taugt das kaum, weil fast kein Spielraum bleibt.
2. **400 Paare mit freien Raten, ausgehend vom milden Beispiel.** Bleibt bei σ = +0,075 stehen, reelle und schwingende Störung blockieren sich. Erst ein längerer Ring half.
3. **Ring kürzen bei festem Ausschlag.** Scheitert an Umkehrpunkten. Es geht erst, wenn Welle, Raten und Ringlänge zusammen als eine Fläche verfolgt werden (`shrink.py`).
4. **Unter 200 Paare.** `shrink.py` bleibt bei etwa 201 Paaren stecken (σ = −0,09, Schrittweite fällt auf null). Kein Beleg, dass es nicht kürzer geht.
5. **Weitere Stadttypen im Block.** Das Programm verlor jede Welle, vermutlich durch einen Programmfehler. Gelöscht, **keine Aussage**.
6. **Beispiel mit 730 Paaren runden.** Die Rechnung landete auf der instabilen Schwesterwelle. Nach jedem Runden muss man die Exponenten neu rechnen.
7. **Stabilität mit Im σ modulo 2π suchen.** Falsch: Die Imaginärteile zählen bis πn. So waren zuerst instabile Paare übersehen worden.
