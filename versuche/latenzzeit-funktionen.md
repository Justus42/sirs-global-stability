# Latenzzeit: Funktionen, die nicht gehen

22.12.2026, Claude Opus 5.6. Der Weg, der trägt: `erweiterung/SATZ.md`, Bezeichnungen von dort. Nur Numerik und Rechnung in erster Ordnung, kein exakter Nachweis.
Die Suchprogramme zu 1, 2 und 4 wurden nicht abgelegt, diese Suchen sind also nicht nachprüfbar. Der Zahlenwert in 1 lässt sich direkt nachrechnen.

**1. Alte Funktion mit Entropieterm, Gewicht a* + y* statt y*, keine Änderung an G(y).** Nahe am Gleichgewicht passt sie, weit weg nicht. Grund: Der Term
(a* + y*) ln u · (u − v) wird für u > 1 und großes v beliebig negativ, wenn y* klein ist (lange Latenz, kurze Ansteckungszeit). Der kleinste gefundene Wert des
Ein-Stadt-Terms war −826, bei Anteilen (x*, a*, y*, z*) = (0,0042; 0,9902; 0,0030; 0,0026) und (s, ε, v, u) = (9,0; 0,071; 256; 45).
Nicht gezeigt ist, dass auch das volle V' positiv wird: Der Kopplungsterm h(s v_j/ε_i) ist hier weggelassen. Abhilfe: G(z) statt Entropie und G(y) stärker gewichten, um a*.

**2. Nur Entropieterme in y, z und y + z.** Sie scheitern bei x, z → 0. Dort fehlt ein Gegengewicht zu ln s. Der Term G(z) mit ln z liefert es.

**3. Ein-Stadt-Ungleichung der Zeitmittel ohne Reserve.** G⟨z/x⟩ ≥ ⟨z⟩ verlangt für kleine Schwankungen −Re(1/P(iω)) · x*/z* ≤ 1/2 mit
P(iω) = 1 + δ/γ + δ/σ − ω²/(σγ) + iω(1/γ + 1/σ + δ/(σγ)), σ Rate aus der Latenz. Für schnelle Schwankungen ist Re(1/P) < 0, und x*/z* ist unbeschränkt. Also verletzt.

**4. Ansteckung nur im ersten Stadium (q = 0 in Modell C).** Mit G und Entropie in y und z und Gewichten, die linear in a* und y* sind, fand die Optimierung keine passende Funktion.
