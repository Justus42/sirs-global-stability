# Umzug zwischen Städten: Wann pendelt sich die Infektion trotzdem ein?

24.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Eine zweite KI-Sitzung hat Beispiele und Sätze nachgerechnet und bestätigt (`pruefungen/pr-217.md`), kein Mathematiker hat sie gelesen, nichts davon ist in Lean. Diese Fassung enthält ihre Korrekturen. Herleitungen: `SATZ.md`.

**Frage.** Menschen ziehen zwischen Städten um und nehmen Infektion und Immunität mit. Der R-Wert liegt über 1. Läuft trotzdem jeder Verlauf in ein festes Gleichgewicht?

**Antwort.** Allgemein nein, auch wenn Kranke, Gesunde und Immune gleich schnell umziehen. Ja in diesen Fällen:

- Jede Stadt trägt ihre Infektion **praktisch vollständig** selbst (Punkt 1). „Vor allem“ genügt nicht: Im zweiten Beispiel unten stecken sich in jeder Stadt mindestens 70 % der neuen Fälle vor Ort an, und es schwingt trotzdem.
- Man steckt sich **nur** in der eigenen Stadt an, und Umzüge sind selten genug (Punkt 2, mit weiteren Voraussetzungen).
- Alle Städte sind gleich, auch bei den Kontakten (Punkt 3).

## Was hält (Beweise von Hand)

Überall vorausgesetzt: Die Städte hängen durch Umzug oder Ansteckung zusammen. Bei getrennten Städten hängt das Ergebnis davon ab, wo die Infektion beginnt.

1. **Messbare Bedingung je Stadt.** Im Gleichgewicht gilt in jeder Stadt: *R-Wert der Stadt × Anteil der nicht Immunen ≥ 1*. Dazu kommt eine zweite Bedingung, die bei Aufenthalten viel länger als die Krankheit praktisch immer erfüllt ist, außer bei sehr hohem R.
2. **Seltener Umzug.** Ansteckung nur in der eigenen Stadt, überall gleich lange Krankheit und Immunität, Immunität mindestens 20-mal so lang wie die Krankheit. Dann genügt es, dass Menschen im Mittel lange genug in jeder Stadt bleiben. Wohin sie ziehen, ist egal:

| kleinster R-Wert einer Stadt | 1,5 | 2 | 3 | ab 4,7 |
|---|---|---|---|---|
| Aufenthalt mindestens … mal so lang wie die Immunität | 11 | 4,4 | 2 | 1 |

   Beispiel: Immunität ein Jahr, R mindestens 2, dann genügen 4,4 Jahre je Stadt.

   **Das gilt nicht mehr, wenn man sich auch zwischen Städten ansteckt**, etwa durch Besuche oder Pendeln. In einem Beispiel (E1b) mit einer Woche Krankheit, knapp zehn Jahren Immunität und 7,7 Jahren Aufenthalt schwingt es trotzdem. Die Ansteckung ist dort allerdings unnatürlich einseitig.
3. **Gleiche Städte** (gleiche Raten, gleich starke und gegenseitige Kontakte, die Größe darf verschieden sein): Es pendelt sich bei jedem Umzug ein. Das ist vermutlich bekannt.

Reines Pendeln ohne Umzug ist ein anderer Fall. Dafür gilt der Netzsatz schon.

## Was nicht genügt (Gegenbeispiele, exakt gerechnet, von zwei unabhängig geschriebenen Programmen)

In allen Beispielen ziehen Gesunde, Infizierte und Immune **gleich schnell** um. Es gibt dort nur ein einziges Gleichgewicht mit Infizierten, und es ist instabil. Fast alle Verläufe kommen also nie zur Ruhe.

| Vermutete Bedingung | Gegenbeispiel |
|---|---|
| Alle ziehen gleich schnell um | **Drei Städte statt bisher fünf**, Ansteckung nur in der eigenen Stadt |
| Dazu hat jede Stadt für sich R > 1 | drei Städte mit R 1,06, 8,65 und 1,45. Bei einer Woche Krankheit und knapp zehn Jahren Immunität: Aufenthalt 31 Wochen, gut ein Tag, gut zwei Jahre, dann von vorn. In der Simulation kommt etwa alle 3,4 Jahre eine Welle, dauerhaft |
| Es ziehen gleich viele hin wie zurück | zwei Städte, aber mit unnatürlich einseitiger Ansteckung. Steckt man sich nur in der eigenen Stadt an, kennen wir Beispiele mit drei sehr verschieden großen Städten und einer Immunität von 10.000 und von 2.500 Krankheitsdauern. Bei einer Woche Krankheit sind auch 2.500 noch 48 Jahre. Eine untere Grenze ist das nicht |

**Warum es schwingt (Deutung).** Alle kommen im Kreis immer wieder durch einen Ort, an dem man sich leicht ansteckt. Nach einer Welle ziehen die Immunen weiter und kommen erst Jahre später zurück. Die Bremse wirkt dadurch verspätet, und das schaukelt auf.

**Wie oft kommt das vor?** In 6,4 Millionen Zufallsnetzen mit plausibleren Raten war das Gleichgewicht 9-mal instabil, immer bei Umzug im Kreis und nie bei ausgeglichenem Verkehr. Das ist nur gerechnet, und Zufallssuchen übersehen seltene Fälle.

## Was offen ist

- **Ausgeglichener Verkehr, Ansteckung nur in der eigenen Stadt, Immunität bis etwa 1.000 Krankheitsdauern:** Weder wir noch der Prüfer fanden ein Gegenbeispiel, einen Beweis haben wir nicht (vermutet). Das wäre der schönste fehlende Satz, weil echter Reiseverkehr ungefähr so aussieht.
- **Seltener Umzug, Ansteckung nur in der eigenen Stadt, aber ohne die übrigen Voraussetzungen aus Punkt 2:** wenn eine Stadt für sich R ≤ 1 hat, Krankheit oder Immunität je Stadt verschieden lang dauern oder die Immunität kürzer als 20 Krankheitsdauern ist.
- Die Schranken oben sind vorsichtig. Meist ist das Gleichgewicht auch dann stabil, wenn sie verletzt sind (gerechnet).

## Neuheit

Die Bedingung in Punkt 1 ist **nicht neu gedacht**: Kuniya, Muroya und Enatsu haben sie 2014 für lebenslange Immunität bewiesen, mit gleich schnellem Umzug für alle. Unser Zusatz ist die nachlassende Immunität. Zu Gegenbeispielen dieser Art fanden wir nichts, belegt ist das nicht. Eine Arbeit (Liu und Tian 2020) kennen wir nur aus Auszügen. Sie könnte Punkt 3 enthalten oder, falls dort die Städte verschieden sein dürfen, unseren Gegenbeispielen widersprechen.

## Empfehlung

1. **Vorerst aufhören.** Die Grundfrage ist beantwortet: Gleich schneller Umzug allein genügt nicht, und für einige klare Fälle gibt es eine Bedingung, die man nachrechnen kann. Den Alltag mit Besuchen, Pendeln **und** Umzug deckt das nicht ab.
2. **Kein Lean und keine Einreichung**, bevor Liu und Tian 2020 gelesen ist. Vielleicht kommst du über den Browser an den [Volltext](https://doi.org/10.1016/j.jde.2020.07.038).
