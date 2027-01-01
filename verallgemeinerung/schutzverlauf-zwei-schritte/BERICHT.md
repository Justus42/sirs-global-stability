# Schutz, der in zwei Schritten nachlässt: pendelt sich jeder Start ein?

1.1.2027, Claude Opus 5.6 (KI). **Status behauptet:** Handbeweis, kein Lean, von einer anderen Sitzung desselben KI-Modells gegengelesen (`../../pruefungen/pr-429.md`, kein Fehler, der den Satz umwirft, Befunde eingearbeitet), von keinem Mathematiker. Beweis: `SATZ.md`. Vorprüfung: `../schutzverlauf-allmaehlich/`. Gescheitertes: `../../versuche/schutzverlauf-zwei-schritte.md`.

## Antwort

**Ja, nach diesem Beweis.** Die drei fehlenden Teile sind von Hand ausgeführt, ohne Zusatzannahmen und auch für mehrere Städte.

**Die Aussage in Worten.** Wer angesteckt wird, ist erst voll geschützt (die Infektion zählt mit), dann teilweise geschützt, dann wieder voll empfänglich. Ansteckend ist man nur, solange man voll geschützt ist. Steckt jeder im Mittel mehr als einen an, läuft **jeder** Verlauf in dasselbe Gleichgewicht, sobald überhaupt jemand Empfängliches angesteckt wird. Dauerhafte Wellen gibt es in diesem Modell nicht.

**Beliebig sind:** wie gut der Teilschutz ist, wie lange beide Phasen im Mittel dauern, wie ansteckend man zu welchem Zeitpunkt ist, R0 über 1, der Anfangszustand, die Zahl der Städte und ihre Verbindungen (von jeder muss die Infektion in jede andere kommen können).

**Nicht beliebig ist:** Beide Phasen sind exponentiell verteilt, das Risiko, in die nächste zu kommen, bleibt also immer gleich. Kommt eine zweite Phase mit vollem Schutz dazu, kann das Gleichgewicht schon für kleine Störungen instabil sein (`../schutzverlauf-allmaehlich/BERICHT.md`, Punkt 2). Lässt der Schutz bei allen gleichmäßig nach, sagt der Satz nichts.

## Die drei Teile

1. **Die Ungleichung** ist von Hand bewiesen (Abschnitt 2 bis 5). Der Schlüssel: Nach geeigneter Normierung passen fast immer drei einfache Werte der freien Größe. Übrig bleiben zwei schwierige Fälle, die auf eine Ungleichung in einer Zahl zurückgehen.
2. **Die Hilfsfunktion** ist ausdrücklich angegeben, beschränkt und messbar. Das genügt (Abschnitt 6).
3. **Der Übertragungsschritt** geht durch, auch im Netz (Abschnitt 7). Er stützt sich auf `../schutzverlauf-klasse/SATZ.md`, das selbst nur behauptet ist.

## Nachgerechnet

Jede Ungleichung des Beweises wurde einzeln an sehr vielen Zufallspunkten geprüft, ohne Verletzung. Wo sie falsch sein muss, schlug die Rechnung an. 60 zufällige Verläufe mit 1 bis 4 Städten pendelten sich alle ein, eine Kontrolle mit 20 voll geschützten Stufen nicht. Alles Gleitkomma bis auf die Normierung: ein Hinweis, kein Beleg.

## Offen

- **Weitere Gegenlese.** Der Beweis hat viele Fälle. Bisher hat ihn nur dasselbe KI-Modell in einer anderen Sitzung gelesen. Am knappsten sind die Ungleichungen (9) und (10).
- **Neuheit ist nicht belegt.** In dieser Runde wurde nicht neu gesucht. Für konstante Ansteckungskraft könnte **Thieme und Yang 2002** den Satz enthalten (nur Abstract gelesen). Li und Guo 2017 sowie Magal und Ruan 2010 waren nicht erreichbar, siehe Vorprüfung.
- **Lean:** nicht begonnen.
