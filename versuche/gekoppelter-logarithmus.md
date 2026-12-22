# Gekoppelter Logarithmus: was nicht geht

22.12.2026, Claude Opus 5.6. Bezeichnungen und der Weg, der trägt: `stufe1/gekoppelt/SATZ.md`. Status: behauptet.

**1. Gewichte von Gatti und Como unverändert (μ = 0).** Scheitert, sobald p_1 m_1 y_1* + p_2 m_2 y_2* ≠ 0 ist, auch bei beliebig
kleiner Abweichung vom Rang eins. Grund: Für y → 0 bei z = z* und festem Anteil p_1 y_1/h = θ + w ergibt Gleichung (1)

    V' → − w (p_1 m_1 y_1* + p_2 m_2 y_2*),

und w hat je nach Anteil beide Vorzeichen. Im Rang-eins-Fall ist V' dort genau null, es gibt also keine Reserve.
Abhilfe: Gewichte der x- und z-Terme etwas verkleinern (μ > 0). Das schafft dort Reserve.

**2. Zusätzlicher Strafterm Φ(y_1/y_2) mit Minimum im Gleichgewicht, Gewichte unverändert.** Verdirbt schon den
Rang-eins-Fall mit W = a b^T, γ_1 = γ_2. Für y → 0 bei z = z* ist der übrige Teil von V' null, und y_1/y_2 läuft gegen
a_1 (x_1* + y_1*) / (a_2 (x_2* + y_2*)) statt gegen den Gleichgewichtswert a_1 x_1* / (a_2 x_2*). Ist
y_1*/x_1* ≠ y_2*/x_2*, dann wächst Φ zwischen beiden Werten, also V' > 0. Zusammen mit μ > 0 nicht untersucht.

**3. Grenze der Bauform.** Fern vom Rang eins und bei langsamem Immunitätsverlust findet die Suche meist keine μ_1, μ_2
(allgemeine Raten „slow“: 1 von 120, auch das Beispiel aus `ZIEL.md` nicht). Nur Numerik, kein Nachweis der Unmöglichkeit.
