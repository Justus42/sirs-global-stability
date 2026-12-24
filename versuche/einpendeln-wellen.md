# Tempo des Einpendelns mit Impfung und verbundenen Städten: was nicht geht

24.12.2026, Claude Opus 5.6. Was trägt: `verallgemeinerung/einpendeln-wellen/BERICHT.md`. Status: behauptet, die Zahlen sind Numerik.

**1. „Bei gegenseitigen Kontakten mindestens so schnell wie die langsamste Stadt allein, bei gleichem Ansteckungsdruck f_i.“** Falsch: 116 von 20.000 Zufallsnetzen verletzen es (`network.py`). Grund: Die Mittelung im Beweis gewichtet f_i und δ_i + ν_i verschieden.
Es bleibt ½(min f_i + min(δ_i + ν_i)). Ohne gegenseitige Kontakte fällt auch das.

**2. „Mehr Impfen lässt die Epidemie schneller zur Ruhe kommen.“** Im SIRS-Modell falsch. Bei gleich langem Schutz bleibt das Tempo praktisch gleich, bei länger haltendem Impfschutz sinkt es. Mit Vorlaufzeit vor der Ansteckung stimmt es in Maßen (Abschnitt 5 dort).
