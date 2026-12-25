# Altersstruktur, eindeutiges Gleichgewicht: was nicht ging

25.12.2026, Claude Opus 5.6 (KI). Bezeichnungen und was trägt: `verallgemeinerung/altersstruktur-eindeutig/BEWEIS.md`.

**Aufgegeben:**

- **„g und w konstant genügt“.** Falsch, sobald g > 2w (dort Satz B und `code/certificate.py`).
- **„Mehr Ansteckung heißt in jedem Alter weniger Empfängliche“ als Beweisweg.** Das reicht zwar, gilt aber auch bei g ≤ 2w nicht immer. Es gilt, wenn b/w mit dem Alter nicht fällt (Satz C).
- **Die Schranke D ≥ s(e^{−y} − 1 + y) statt 2sD ≥ p².** Sie bleibt bei jedem Ansteckungsschub genau erhalten, trägt aber in den Pausen nur bis etwa g ≤ 1,09·w.
- **Nur Störungen mit einem Vorzeichen (alles wird stärker).** Damit bekommt man die Eindeutigkeit, aber kein Einpendeln, und der Beweis wird länger. Mit beliebigem Vorzeichen in jedem Alter ist er kürzer, weil |j| ≤ i und |ρ| ≤ r gleichzeitig zur Verfügung stehen.
- **g + δ ≤ 2w bei Tod durch die Krankheit.** Falsch, wenn δ vom Alter abhängt (Beispiel D in `certificate.py`).

**Falsche Treffer in der Suche:** D/i nahe 0 für winzige erste Schübe ist trivial, und bei s oder i nahe 0 erzeugt Rundung scheinbar negative Werte.
