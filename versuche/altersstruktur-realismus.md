# Altersstruktur, Realismus: was nicht ging

25.12.2026, Claude Opus 5.6 (KI). Ergebnis und Bezeichnungen: `verallgemeinerung/altersstruktur-realismus/BERICHT.md`.

- **Suche von zufälligen Starts aus.** Sie bleibt in einem flachen Bereich hängen, in dem Φ fast konstant ist, aber nie steigt (R knapp unter 0), und verfehlt selbst bei 1.000-fachen Unterschieden die bekannten Beispiele. Ein „nichts gefunden“ von dort ist wertlos. Abhilfe: von einem Beispiel mit steigendem Φ aus die Unterschiede schrittweise verkleinern.
- **Reines Würfeln** (`zufall.py`): 0 Treffer in je 200.000 Zufallsverläufen, auch ohne jede Einschränkung bei 10.000-fachen Unterschieden. Das zeigt, wie selten der Effekt ist, taugt aber nicht, um etwas auszuschließen.
- **Steigung von Φ allein als Suchziel.** Sie geht für kleine J immer gegen 0 und täuscht Nähe vor. Deshalb das Maß R.
- **Einfaches Runge-Kutta-Verfahren mit festem Schritt.** Bei großen Raten instabil, lieferte falsche Treffer. Jetzt Matrixexponentiale und Nachrechnen jedes Treffers mit scipy.
- **„Mehr Ansteckung heißt weniger Empfängliche“ für kurze Infektionen ohne Schranke an J.** Der Hilfssatz braucht die Schranke an J. Bei sehr starker Ansteckung gibt es auch für g viel größer als w Gegenbeispiele (PR 261, Satz B).
