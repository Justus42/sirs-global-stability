# Auffrischungs-Dilemma: was nicht ging

25.12.2026, Claude Opus 5.6 (KI). Bezeichnungen und Zahlen: `verallgemeinerung/auffrischung/BERICHT.md`.

- **Widerlegte Vermutung (nur gerechnet):** Streut die Schutzdauer um mindestens 71 % und der Impfabstand um mindestens 25 %, sei das Gleichgewicht immer stabil. Bei allmählich nachlassendem Schutz fand die Suche 8 instabile Fälle in 525, zum Beispiel R0 ≈ 3,34, Schutz 663 Ansteckungsdauern, Abstand 1,05-mal so lang. Das Raster mit plausiblen Raten hatte das nicht gezeigt.
- **Satz 1 für allmählich nachlassenden Schutz:** Der Beweis lässt sich nicht übertragen. Die Geschützten sind dann keine Gruppe, die nur von den Neustarts abhängt. Bei 50 % Streuung der Schutzdauer gibt es dort auch mit rein zufälligen Abständen instabile Fälle.
- **Wellen bei exakt vorgegebener Dosenzahl:** Der Abstand lässt sich im Wellenzustand nicht einfach nachregeln, die Iteration läuft davon, weil in Wellen weniger geimpft wird. Stattdessen wird jede Welle mit zufälligen Abständen bei der tatsächlich verbrauchten Dosenzahl verglichen.
- **Satz 2 ohne Voraussetzung an die Verlustrate ist falsch** (vom Prüfer gefunden): Fällt die Rate, den Schutz zu verlieren, mit der Zeit, können feste Abstände mehr Infizierte haben als rein zufällige (`falling_hazard.py`: 2,07 % gegen 1,25 %).
