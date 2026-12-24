# Umzug zwischen Städten: Wann pendelt sich die Infektion trotzdem ein?

24.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Von Hand bewiesen oder gerechnet, noch von niemandem gegengelesen. Herleitungen für den Prüfer: `SATZ.md`.

**Frage.** Menschen ziehen zwischen Städten um und nehmen Infektion und Immunität mit. Der R-Wert liegt über 1. Läuft trotzdem jeder Verlauf in ein festes Gleichgewicht?

**Antwort.** Ja, wenn Umzüge selten genug sind oder jede Stadt ihre Infektion vor allem selbst trägt. Allgemein nein, und das liegt nicht daran, dass Kranke anders reisen als Gesunde.

## Was hält (Beweise von Hand)

1. **Messbare Bedingung je Stadt.** Im Gleichgewicht gilt in jeder Stadt: *R-Wert der Stadt × Anteil der nicht Immunen ≥ 1*. Dazu kommt eine zweite Bedingung, die bei Aufenthalten viel länger als die Krankheit praktisch immer erfüllt ist.
2. **Seltener Umzug.** Ansteckung nur in der eigenen Stadt, überall gleich lange Krankheit und Immunität, Immunität mindestens 20-mal so lang wie die Krankheit. Dann genügt es, dass Menschen im Mittel lange genug in jeder Stadt bleiben. Wohin sie ziehen, ist egal:

| kleinster R-Wert einer Stadt (etwa) | 1,5 | 2 | 3 | ab 4,5 |
|---|---|---|---|---|
| Aufenthalt mindestens … mal so lang wie die Immunität | 11 | 4,3 | 1,9 | 1 |

   Beispiel: Immunität ein Jahr, R mindestens 2, dann genügen gut vier Jahre je Stadt. Das passt zu echten Wohnortwechseln.
3. **Gleiche Städte:** Es pendelt sich bei jedem Umzug ein. Das ist vermutlich bekannt.

Pendler, die abends zurückkehren, sind kein Umzug. Für sie gilt der Netzsatz schon.

## Was nicht genügt (Gegenbeispiele, exakt gerechnet, zweites Programm fehlt noch)

In allen Beispielen ziehen Gesunde, Infizierte und Immune **gleich schnell** um.

| Vermutete Bedingung | Gegenbeispiel |
|---|---|
| Alle ziehen gleich schnell um | **Drei Städte statt bisher fünf**, Ansteckung nur in der eigenen Stadt |
| Dazu hat jede Stadt für sich R > 1 | drei Städte mit R 1,06, 8,65 und 1,45. Bei einer Woche Krankheit und knapp zehn Jahren Immunität: Aufenthalt 31 Wochen, gut ein Tag, gut zwei Jahre, dann von vorn. In der Simulation kommt etwa alle 3,4 Jahre eine Welle, dauerhaft |
| Es ziehen gleich viele hin wie zurück | zwei Städte, aber mit unnatürlich einseitiger Ansteckung. Steckt man sich nur in der eigenen Stadt an, brauchte es drei Städte und eine Immunität 10.000-mal so lang wie die Krankheit, also medizinisch sinnlos |

**Warum es schwingt (Deutung).** Alle kommen im Kreis immer wieder durch einen Ort, an dem man sich leicht ansteckt. Nach einer Welle ziehen die Immunen weiter und kommen erst Jahre später zurück. Die Bremse wirkt dadurch verspätet, und das schaukelt auf.

**Wie oft kommt das vor?** In 6,4 Millionen Zufallsnetzen mit plausibleren Raten war das Gleichgewicht 9-mal instabil, immer bei Umzug im Kreis und nie bei ausgeglichenem Verkehr. Das ist nur gerechnet, und Zufallssuchen übersehen seltene Fälle.

## Was offen ist

- **Ausgeglichener Verkehr, Ansteckung nur in der eigenen Stadt, Immunität bis etwa 1.000 Krankheitsdauern:** Wir fanden kein Gegenbeispiel und haben keinen Beweis (vermutet). Das wäre der schönste fehlende Satz, weil echter Reiseverkehr ungefähr so aussieht.
- Die Schranken oben sind vorsichtig. Meist ist das Gleichgewicht auch dann stabil, wenn sie verletzt sind (gerechnet).

## Neuheit

Die Bedingung in Punkt 1 ist **nicht neu gedacht**: Kuniya, Muroya und Enatsu haben sie 2014 für lebenslange Immunität bewiesen, mit gleich schnellem Umzug für alle. Unser Zusatz ist die nachlassende Immunität. Zu Gegenbeispielen dieser Art fanden wir nichts, belegt ist das nicht. Eine Arbeit (Liu und Tian 2020) kennen wir nur aus Auszügen. Sie könnte Punkt 3 enthalten oder, falls dort die Städte verschieden sein dürfen, unseren Gegenbeispielen widersprechen.

## Empfehlung

1. **Prüfen lassen:** die Gegenbeispiele mit einem zweiten Programm, dazu die Sätze 1 und 2.
2. **Danach vorerst aufhören.** Für den Alltag reicht das Ergebnis: Seltene Wohnortwechsel stören nicht, Kreisen durch einen Ansteckungsort kann es.
3. **Kein Lean und keine Einreichung**, bevor Liu und Tian 2020 gelesen ist. Vielleicht kommst du über den Browser an den [Volltext](https://doi.org/10.1016/j.jde.2020.07.038).
