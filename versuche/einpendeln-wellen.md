# Tempo des Einpendelns mit Impfung und verbundenen Städten: was nicht geht

24.12.2026, Claude Opus 5.6. Was trägt: `verallgemeinerung/einpendeln-wellen/BERICHT.md`. Status: behauptet, die Zahlen sind Numerik.

**1. „Bei gegenseitigen Kontakten mindestens so schnell wie die langsamste Stadt allein, bei gleichem Ansteckungsdruck f_i.“** Falsch: 116 von 20.000 Zufallsnetzen verletzen es (`network.py`). Grund: Die Mittelung im Beweis gewichtet f_i und δ_i + ν_i verschieden.
Es bleibt ½(min f_i + min(δ_i + ν_i)). Ohne gegenseitige Kontakte fällt auch das.

**2. „Mehr Impfen lässt die Epidemie schneller zur Ruhe kommen.“** Im SIRS-Modell falsch. Bei gleich langem Schutz klingen die Schwingungen praktisch gleich schnell ab, bis zur Ruhe dauert es mit Impfung eher länger. Mit Vorlaufzeit vor der Ansteckung werden die Schwingungen in Maßen stärker gedämpft (Abschnitt 5 dort).
Hält der Impfschutz länger oder kürzer als der Schutz nach Infektion, kommt ein langsamer Teil hinzu, der sich erst nach etwa dem 0,7-Fachen der Dauer des Impfschutzes halbiert. Wer nur das schwingende Eigenwertpaar ansieht, übersieht ihn. Das war der Fehler in Fassung 1 des Berichts.

**3. „Jede Welle ist niedriger als die vorige“ über Satz 1 hinaus.** Nach der Rechnung falsch, wenn der Impfschutz länger hält als der Schutz nach Infektion, für zwei Stadien (SAIRS) bei ungleicher Anfangsverteilung und für die Gesamtzahl im Netz, auch bei gegenseitigen Kontakten (Beispiele in Abschnitt 3 dort, `checks.py`).
In Fassung 1 fiel das nicht auf, weil das Programm kleine Gipfel aussortierte, immer in der größten Stadt startete und beide Stadien gleich besetzte.

**4. Netzläufe mit winzigem künstlichem Startwert in allen Städten.** Verfälscht die Ankunftszeiten in langen Ketten: 76 (Startwert 10⁻¹⁴) oder rund 200 (10⁻³⁰) statt 398 Tage. `network.py` rechnet den ersten Tag deshalb linear ab der einen Startstadt.
