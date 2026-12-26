# Das gewöhnliche SIRS pendelt sich bei jedem Verlauf der Ansteckungskraft ein

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: von Hand bewiesen, noch von niemandem gelesen, kein Lean. Beweis: `SATZ.md`.

**Ergebnis.** Jeder ist nach der Ansteckung eine Zeit lang geschützt und verliert den Schutz dann auf einen Schlag. Die Infektion pendelt sich dann in jedem Netz von Städten, für jedes R0 über 1 und bei jedem Start ein, wenn die Zeit von der Ansteckung bis zum Ende des Schutzes

- die Summe aus ansteckender Zeit und Schutzzeit ist, beide exponentiell verteilt, mit beliebigen Mittelwerten (**das gewöhnliche SIRS**), oder
- gammaverteilt mit Form zwischen 1 und 2 ist.

**Wie ansteckend jemand in den Tagen nach der Infektion ist, darf dabei beliebig verlaufen**, auch mit Latenzzeit oder Spitzen. Bisher war das beim gewöhnlichen SIRS nur für Verläufe bekannt, die langsamer als exponentiell abfallen oder zuerst steigen (Satz 2 aus Runde 15).

**Was gefehlt hatte.** Aus Runde 15 fehlte eine einzige Ungleichung (∗). Allgemein ist sie falsch (`../schutzverlauf-ungleichung/`). Für diese Schutzverläufe ist sie jetzt bewiesen, der Beweis ist etwa eine Seite lang.

**Der Gedanke.** Zu jedem Zeitpunkt vergleicht man die wirkliche Empfänglichkeit mit der, die im Gleichgewicht zum augenblicklichen Rückstrom gehörte. Die Abweichung hebt sich beim gewöhnlichen SIRS über die Zeit genau auf. Bei den Gammaverteilungen hat sie im Mittel das richtige Vorzeichen.

**Grenzen.**

- Nur für plötzlichen Verlust des Schutzes, nicht für allmählichen.
- Für alle Verteilungen mit einem Gipfel trägt der Weg nicht. Offen sind zum Beispiel eine kurze ansteckende Zeit mit sehr verschieden langem Schutz danach, und konvexe Schutzkurven allgemein.
- Neuheit ist nicht gesucht und nicht behauptet.

**Empfehlung.** Gegenlesen lassen. Hält der Beweis, ist er kurz und elementar und damit ein guter Kandidat für Lean.
