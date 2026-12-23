# Todesfälle durch die Krankheit: Funktionen, die nicht gehen

22.12.2026, Claude Opus 5.6. Der Weg, der trägt: `verallgemeinerung/todesfaelle/SATZ.md`, Bezeichnungen von dort. Rechnung von Hand und Numerik, kein Nachweis der Unmöglichkeit.
Suchprogramme zu 1 bis 3 wurden nicht abgelegt.

**Modell I (konstanter Zustrom, Ansteckung nach Anzahl)**

1. *G(z) plus Quadrat in S.* Das passt für u > 1, scheitert aber für u < 1 bei großem x, sobald μx* < δz* ist. Quadrate in z und S führen genau auf die Bedingung von Muroya, Enatsu und Kuniya (2013).
2. *Funktion von (u − 1)² + (n − 1)²/ε allein.* Scheitert, wenn q nahe 1 und x*/z* groß ist: Für u nahe 0 braucht man ein großes, für u > 1 ein kleines Gewicht.
3. *Φ = (n − 1 − ln n)/ε + (u − 1 − ln u)/n.* Ist richtig, solange S fest ist (ε = 0). Für ε > 0 bleibt ein Rest −ε(u − 1 − ln u)(u − 1)/n², der für großes u nicht gedeckt ist, wenn
   dδ/(γ + d)² groß ist. Abhilfe: für u > 1 den Term in den Logarithmus ziehen, ln(n − εf(u)).
4. *Dort f = u ln u − u + 1 für alle u.* n − εf wird negativ. Abhilfe: ab u = e^σ linear fortsetzen (`check_theorem1.py no_cap`: 25 von 600 Netzen mit V' > 0).

**Modell C (konstanter Zustrom, Ansteckung nach Anteil)**, inzwischen behauptet in `verallgemeinerung/todesfaelle-anteil/SATZ.md`

5. *Glied in N, das den Unterschied zwischen y und y/N genau ausgleicht.* Es hat das falsche Vorzeichen, −(N/N* − 1 − ln(N/N*)), und kostet zu viel, wenn μ groß gegen d ist.
6. *Funktion von Modell B in Anteilen plus C·h(N*/N).* Mit dem besten C aus einem Gitter blieben in 13 von 700 Zufallsfällen mit d ≤ μ negative Werte (ohne Einschränkung an d: 110 von 700). Programm
   nicht abgelegt. Eine lineare Optimierung findet trotzdem Funktionen von z und S (`hints.py storage`), es fehlt also nur die Formel.
