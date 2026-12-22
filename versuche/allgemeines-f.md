# Allgemeines f(S) bei verschiedenen Sterberaten: was nicht geht

22.12.2026, Claude Opus 5.6. Gehört zu `verallgemeinerung/allgemeines-f/SATZ.md`, Bezeichnungen von dort. Offen bleibt: (6) gilt, (D) nicht, f beliebig. Alles hier sind Handrechnungen oder abgebrochene Suchen, nicht gegengelesen.

1. **V mit einem festen Glied in z (oder in z und x + y + tz), wie bei f(S) = S.** Geht nicht für alle f. Ist f über einem breiten Bereich fast konstant, kostet dort Ansteckung mit φ = v nichts, y steht still, und x ist frei. Ein Glied Ψ(z, n) müsste dann für
   jedes x fallen, z' ändert aber mit y das Vorzeichen. Glieder in z müssen also klein werden, wenn f flach wird. P(η) leistet das.
2. **V = G(y) + U(x, n), n = x + y + (1 + p/γ)z, p = μ_2 − μ_1.** Geht nicht, wenn f nahe x* eine kleine Stufe hat und n über n* liegt: Bei x = x*, i = v > 1 (i = Zufluss/J*) steht x still, und V' ist > 0.
3. **P(η) mit der zweiten Lösung von (r − s)(d − s) = γδ dazunehmen.** Erlaubt, macht K aber größer und (D) schlechter.
4. **h durch eine Funktion ersetzen, die für große v langsamer wächst** (Steigung höchstens 1 − K). Behebt Kv > 1 bei x > x*, verletzt dann aber x < x* mit v > 1/K, und verschiedene Städte brauchen verschiedene Funktionen.
5. **Quadratisches Glied in z' = γy − dz.** Geht für kleine Unterschiede der Sterberaten, gibt aber wieder nur eine Bedingung an die Raten. Nicht zu Ende gerechnet.

**Gegenbeispielsuche ohne (6).** Ein vereinfachtes Modell (langer Ring, langsame Änderung je Umlauf, x darf dort negativ werden) lieferte ohne (6) unbegrenzt wachsende Wellen, mit (6) keine. **Am vollen Modell bestätigte sich das nicht:** In Ringen aus 32 Städten nahmen die lang genug
gerechneten Wellen ohne (6) alle ab. Vermutlich lag es an den negativen x. Die Programme dazu sind nicht abgelegt. Ohne (6) reicht die Ungleichung mit h(φ) − h(v) je Stadt wahrscheinlich nicht: Eine Suche mit linearisiertem Rest und steilem f fand dort klare Verletzungen.
Wer ohne (6) sucht, sollte dort anfangen: μ_1 viel größer als μ_2 und μ_3, steiles f, x* nahe 1.
