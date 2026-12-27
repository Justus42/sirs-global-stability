# Das gewöhnliche SIRS pendelt sich bei jedem Verlauf der Ansteckungskraft ein

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Beweis von Hand, kein Lean, von einer anderen Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-355.md`, ihre Befunde sind eingearbeitet), von keinem Mathematiker. Beweis: `SATZ.md`. Der Absatz zu Geburten und Todesfällen kam am 27.12.2026 dazu (gelesen in `../../pruefungen/pr-362.md`, Befunde eingearbeitet).

**Ergebnis.** Jeder ist nach der Ansteckung eine Zeit lang geschützt und verliert den Schutz dann auf einen Schlag. Die Infektion pendelt sich dann in jedem Netz von Städten, für jedes R0 über 1 und bei jedem Start mit Infektion ein, wenn die Zeit von der Ansteckung bis zum Ende des Schutzes

- die Summe aus ansteckender Zeit und Schutzzeit ist, beide exponentiell verteilt, mit beliebigen Mittelwerten (**das gewöhnliche SIRS**), oder
- gammaverteilt mit Form zwischen 1 und 2 ist.

**Wie ansteckend jemand in den Tagen nach der Infektion ist, darf dabei beliebig verlaufen**, auch mit Latenzzeit oder Spitzen. Die einzige Grenze: Niemand steckt noch an, wenn sein Schutz schon zu Ende ist. Für den Schutz zählt nur die Gesamtzeit, nicht, wie sie sich auf Ansteckung und Schutz danach aufteilt. Am Anfang dürfen auch schon Genesene da sein, die noch geschützt sind.

In diesem Projekt war das beim gewöhnlichen SIRS bisher nur für Verläufe gezeigt, die langsamer als exponentiell abfallen oder zuerst steigen (Satz 2 aus Runde 15). Einzelne weitere Fälle für eine Stadt folgen aus Gripenberg 1981.

**Mit Geburten und Todesfällen (behauptet).** Dasselbe gilt, wenn in jeder Stadt ständig Menschen sterben und empfängliche Kinder geboren werden. Die Sterberate muss für alle in einer Stadt gleich sein, von Stadt zu Stadt darf sie sich unterscheiden. Sterberate und Zahl der Geburten bleiben über die Zeit gleich, die Bevölkerung ist also gleich groß oder nähert sich einem festen Wert. Der Grund ist einfach: Stirbt jemand und kommt ein empfängliches Kind dazu, wirkt das im Modell so, als hätte dieser Mensch in dem Moment seinen Schutz verloren. Das ändert nur, wie lange Schutz und Ansteckung dauern, und der Beweis verträgt diese Änderung. Die Idee stammt vom Prüfer des Neuheitsberichts (`../../pruefungen/pr-358.md`), eine dritte Sitzung hat sie genauer gefasst (`../../pruefungen/pr-360.md`).

**Was gefehlt hatte.** Aus Runde 15 fehlte eine einzige Ungleichung (∗). Allgemein ist sie falsch (`../schutzverlauf-ungleichung/`). Für diese Schutzverläufe ist sie jetzt von Hand gezeigt (Status behauptet), der Beweis ist etwa eine Seite lang.

**Der Gedanke.** Zu jedem Zeitpunkt vergleicht man die wirkliche Empfänglichkeit mit der, die im Gleichgewicht zum augenblicklichen Rückstrom gehörte. Die Abweichung hebt sich beim gewöhnlichen SIRS über die Zeit genau auf. Bei den Gammaverteilungen hat sie im Mittel das richtige Vorzeichen.

**Grenzen.**

- Nur für plötzlichen Verlust des Schutzes, nicht für allmählichen.
- Für alle Verteilungen mit einem Gipfel trägt der Weg nicht. Offen sind zum Beispiel eine kurze ansteckende Zeit mit sehr verschieden langem Schutz danach, und konvexe Schutzkurven allgemein.
- Bei Geburten und Todesfällen nicht erfasst: Krankheitstote, verschiedene Sterberaten im selben Ort (auch nach Alter), nichtlineare Ansteckungsgesetze, Umzüge und Neugeborene, die schon geschützt sind.
- Neuheit ist nicht behauptet. Eine Suche steht in `../../literatur/2026-12-27_schutzverlauf-sirs-neuheit.md`.

**Empfehlung.** Der Beweis der Ungleichung ist kurz und elementar und damit ein guter Kandidat für Lean.
