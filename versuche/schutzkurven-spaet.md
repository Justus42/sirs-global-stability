# Schutz, der erst hält und später nachlässt: was nicht ging

25.12.2026, Claude Opus 5.6 (KI). Bezeichnungen und was trägt: `verallgemeinerung/schutzkurven-spaet/SATZ.md`.

**Aufgegeben:**

- **Die Ungleichung E y·E[f/y] ≤ E f für steigendes Risiko.** Sie trägt den Beweis für nie steigendes Risiko, ist aber schon bei zwei Stufen im Grenzfall langer Immunität falsch (nur überschlagen). Man muss auf Q(y) ≤ Q(f) ausweichen.
- **Gewichte für zwei Schutzzustände, die auch e > δ abdecken.** Die naheliegende Fortsetzung (Gewichte linear in den Anteilen ζ und π, mit einer Stufe als Randfall π = 1) ist numerisch falsch, V' wird positiv. Richtig ist der Randfall π = ζ (konstantes Risiko) mit Gewicht null für z_1 und z_2. Für e > δ hilft der andere Beweis (Mischungen).
- **Volterra-Funktionen ∫k(a) g(y(t−a)/y*) da für beliebige Kurven.** Für y → 0 bei fester Vorgeschichte geht der Term k·ln y gegen unendlich mit falschem Vorzeichen. Es braucht Funktionen von Mittelwerten der Vorgeschichte, wie G(z_1), G(z_2).

**Falsche Treffer in der Suche:** Zu grobes Raster, sobald fast alle Empfänglichen verbraucht sind (x nahe 0). Mit x ≥ 0,1 und Nachrechnung auf 16-mal feinerem Raster verschwanden sie.

**Offen:** Q(y) ≤ Q(f) für alle Kurven mit E h(D) ≤ 2h(0). Damit folgte die Konvergenz in jedem Netz.
