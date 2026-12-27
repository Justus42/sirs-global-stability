# SIRS-Satz verstärken: was nicht ging

27.12.2026, Claude Opus 5.6 (KI). Was trägt: `verallgemeinerung/schutzverlauf-verstaerkung/SATZ.md`. Alles nur gerechnet oder skizziert.

- **(∗) für Mischungen aus kurzem und langem Schutz mit einem Zertifikat, das nur vom Anteil der Genesenen abhängt.** Nach der Rechnung (`lp1.py`) gibt es keines, auch bei zwei Schutzklassen. Für exponentiellen Schutz findet dasselbe Programm eines.
- **Zertifikat mit zwei Veränderlichen (Splines).** Ohne Ergebnis: Auf dem Gitter erfüllt, an neuen Punkten zu 0,2 bis 0,4 Prozent verletzt, auch im bewiesenen Kontrollfall. Skript nicht aufgehoben.
- **Zusatzterm in Lemma 1 von `schutzverlauf-sirs`.** Trägt schon für kleine Störungen nur bis zum Faktor (1−ρ)/(1+ρ), zu wenig für langen Schutz.
- **Suche nach Verletzungen von (∗) auf grobem Gitter oder mit rückwärtigem Euler-Schritt.** Scheinverletzungen, oder die Kontrolle mit Form 3 wird nicht gefunden. Erst das Nachrechnen derselben Funktion auf 4- und 8-fach feinerem Gitter ist brauchbar.
- **Umkehrung der 48-Prozent-Schranke.** Falsch, Gegenbeispiel Gammaform 3 (58 Prozent).
- **Allmählich nachlassender Schutz über Momente ∫γⁿ.** Die Kette schließt nicht.
- **Vermutung 8 für jedes D mit nie steigendem Risiko.** Falsch, Gegenbeispiel des Prüfers (`pruefungen/pr-383-rest.md`): Rate der Ansteckungszeit 1/4, Risiko des Schutzverlusts 1/2 bis zur Zeit 1, danach 1/20. Übersehen war, dass E cos(ωD) dann negativ sein kann. Bei Mischungen aus Exponentialzeiten kann es das nicht.
