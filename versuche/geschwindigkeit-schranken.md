# Geschwindigkeit des Einpendelns: was nicht geht

22.12.2026, Claude Opus 5.6. Was trägt: `verallgemeinerung/geschwindigkeit/SATZ.md`, Bezeichnungen von dort. Status: behauptet.

**1. Rate direkt aus V' ≤ −κV.** κ > 0 gibt es nahe dem Gleichgewicht, aber viel zu klein. Bei einer Stadt nimmt man ζ = 0, σ = −(y*/x*)ν: Dann ist V ≈ y*ν²/2 und −V' ≈ γ y*(y*/x*)²ν²,
also κ ≤ 2γ(y*/x*)² ~ δ². Die wahre Rate ist ~ δ. Grund: V' misst fast nur die Abweichung von x, der Schwung steckt aber die halbe Zeit in y. Man müsste über eine Welle mitteln oder einen
gemischten Term dazunehmen. Nicht ausgeführt.

**2. V' ≤ −κV auf dem ganzen Zustandsraum.** Unmöglich. Für y → 0 geht V gegen unendlich, V' bleibt aber beschränkt, wenn die Verhältnisse der y_i und z_i/z_i* fest bleiben. Das passt zur Wartezeit (1/r) ln(1/Y0).

**3. Schranke „mindestens so schnell wie die langsamste Stadt allein“.** Falsch, auch mit demselben Ansteckungsdruck f_i: in 1.497 von 20.000 Zufallsnetzen verletzt (`spectrum.py`), im Ring aus vielen Städten deutlich.
