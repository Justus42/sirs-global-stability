# Hilfsfunktion ohne Knicke für Städtenetze mit Impfung: Übergänge, die nicht gehen

23.12.2026, Claude Opus 5.6. Der Weg, der geht: `verallgemeinerung/impfung-netz-langsam-lean/BERICHT.md`, Bezeichnungen von dort. Gesucht war für ν ≤ 1 und Q < 0 ein stetiger Faktor c in der Steigung −c · q/(1 − q), statt des Sprungs von c₀ auf 1. Alles hier ist Numerik mit Zufallszahlen, die Suchprogramme wurden nicht abgelegt und sind nicht nachprüfbar.

1. **c steigt schon vor (1 + n)q = 1 an.** Scheitert für x > x* bei kleinem ν.
2. **c = c₀ überall.** Scheitert, wenn nq/(1 − q) groß ist, etwa ab 21.
3. **c = c₀ · nq/(1 − q), gedeckelt bei 1.** Scheitert selten, aber es scheitert.

Was geht: c = 1 − g₀(1 − q)/(nq) ab (1 + n)q = 1.
