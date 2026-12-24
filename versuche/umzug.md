# Umzug zwischen Städten: Bedingungen, die nicht genügen

24.12.2026, Claude Opus 5.6 (KI). Einzelheiten: `verallgemeinerung/umzug/SATZ.md`. Gegenbeispiele dort exakt gerechnet und mit einem zweiten Programm bestätigt (`pruefungen/pr-217.md`).

- **„Alle ziehen gleich schnell um, egal ob gesund oder infiziert“:** genügt nicht, schon bei drei Städten (E2). Bei SIS genügt es, weil das System dort monoton ist. Die Immunen zerstören das.
- **„Jede Stadt hat für sich R > 1“:** genügt nicht (E4). Eine Zufallssuche fand das nicht, erst die gezielte Optimierung.
- **„Der Umzug ist symmetrisch“:** genügt nicht bei einseitiger Ansteckung zwischen zwei gleich großen Städten (E1).
- **„Der Verkehr ist ausgeglichen, Ansteckung nur zu Hause“:** genügt nicht (E3, E3b), bekannt aber nur bei sehr verschieden großen Städten und Immunität ab 2.500 Krankheitsdauern. Für gleich große Städte ist nichts widerlegt.
- **„Jede Stadt trägt ihre Infektion vor allem selbst“:** genügt nicht (E4, in jeder Stadt mindestens 70 % der neuen Fälle vor Ort). Bedingung (A) verlangt, dass der Zuschuss von außen im Promillebereich bleibt.
- **„Umzüge sind selten“ ohne Zusatz:** genügt nicht (E1c, Aufenthalt 2.500 Krankheitsdauern, fünfmal die Immunität). Dort wird auch zwischen den Städten angesteckt, und eine Stadt hat für sich R = 0,013. Satz 2 schließt beides aus.
- **Beweis für ausgeglichenen Verkehr über Symmetrie:** Der Operator für die Infizierten ist dann selbstadjungiert, der für die Immunen auch. Nach Division durch die Ansteckungskraft ist es das Produkt aber nicht mehr, der Realteil hat kein festes Vorzeichen. Störungsrechnung für sehr lange Immunität zeigt, dass das kein Mangel des Beweises ist, sondern zu E3 führt.
- **Funktion V aus `stufe2/bauform`** mit Umzug: Der Rest x*(c^T P)h(s) bleibt, siehe SATZ.md, Abschnitt 6, Punkt 3. Nur unter Bedingung (A) gedeckt.
- **Suchziel „Re λ geteilt durch mittlere Dämpfung“:** unbrauchbar, eine einzige Stadt mit riesiger Ansteckung zieht den Wert künstlich gegen 0. Re λ/|λ| mit fester Immunitätsdauer funktioniert.
