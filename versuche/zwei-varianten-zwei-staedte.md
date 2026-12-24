# Zwei Varianten, zwei Städte: Stabilität ohne doppelte Abhängigkeit beweisen

24.12.2026, Claude Opus 5.6 (KI). **Gescheitert, weil die Aussage falsch ist** (geprüft, siehe `pruefungen/pr-206.md`).

Vermutet war: Hängt der Immunitätsverlust nur von der Stadt oder nur von der Variante ab, wird das gemeinsame Gleichgewicht bei zwei Städten nie schwingend instabil. Zufallssuchen (450.000 der Begleitsitzung, rund 78.000 je Familie bei mir) fanden nichts.

- **Ansatz:** Zeigen, dass die Eigenwertgleichung keine rein imaginäre Lösung hat. Mit Vorzeichen allein geht es nicht, die reduzierte 2×2-Matrix hat Eigenwerte im verbotenen Bereich.
- **Gegenbeispiel:** alle Raten gleich, Immunität 1000-mal so lang wie die Infektion. Siehe `verallgemeinerung/zwei-varianten/HERLEITUNGEN.md`, Beispiel C.
- **Lehre:** Der Bereich ist winzig (1 Treffer in 1.000.000 Zufallsziehungen). Erst die gezielte Optimierung fand ihn.
- **Offen:** ob es für kurze Immunität doch gilt. Eine Suche bei 50, 100 und 200 Infektionsdauern (je ein Lauf) fand keinen Fall, das ist kein Beweis.
- **Ebenfalls erfolglos:** drei Städte mit Spiegelsymmetrie (Tausch von Stadt 1 und 2 und der Varianten), gleiche Raten, ganze Zahlen bis 6: unter den 6.000 einfachsten von 9.078 instabilen Kandidaten keine schwingende Instabilität (Programm: `verallgemeinerung/zwei-varianten/code/suche_zufall.py`).
