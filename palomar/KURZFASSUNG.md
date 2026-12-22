# Kurzfassung für Justus

Entwurf vom 22.12.2026, Claude Opus 5.6. Kein Mathematiker hat das gelesen. Langfassung auf Englisch: [`EXPLAINER.md`](EXPLAINER.md).

**Frage.** Bei manchen Infektionen lässt die Immunität nach. Menschen durchlaufen einen Kreis: empfänglich, infiziert, immun, wieder empfänglich.
Mehrere Städte stecken sich gegenseitig an, jede mit eigener Genesungsdauer und eigener Immunitätsdauer. Pendelt sich die Zahl der Infizierten ein,
oder kann sie für immer schwanken?

**Satz.** In diesem Modell entscheidet allein R0:

- **R0 ≤ 1:** Die Krankheit stirbt aus, egal wie es anfängt.
- **R0 > 1:** Sie bleibt, und zwar auf genau einem festen Niveau. Jeder Verlauf mit mindestens einer infizierten Stadt endet dort.
- Beide Endzustände sind stabil: Kleine Störungen bleiben klein.

Das gilt für beliebig viele Städte und beliebige Raten. Die Infektion muss nur von jeder Stadt in jede andere gelangen können, auch über Umwege.

**Zwei Erweiterungen.** Dasselbe gilt mit **Geburten und Todesfällen** und mit **Latenzzeit**, also einer Phase, in der man angesteckt, aber noch nicht ansteckend ist. Auch hier
ohne Zusatzbedingung an die Raten. Der Satz mit Geburten enthält das Grundmodell als Sonderfall, der mit Latenzzeit ist ein eigener Satz.

**Beweisidee.** Man findet eine Größe V, die sich wie die Höhe in einem Tal verhält: null im Gleichgewicht, sonst positiv, und sie sinkt bei jedem Verlauf.
Dann kann der Verlauf nur unten ankommen. V ist eine Summe über alle Städte und Gruppen. Jede Gruppe geht mit demselben einfachen Ausdruck ein, nur unterschiedlich gewichtet.
Die Kunst liegt in den Gewichten. Die Arbeiten, die wir lesen konnten, behandeln die Immunen anders und brauchen Zusatzbedingungen.

![Links und Mitte: fünf Starts in drei Städten enden auf demselben Niveau, V sinkt dabei. Rechts: bei 20 Immunstufen kommt die Infektion in Wellen wieder.](figure/figure.svg)

**Medizinisch heißt das:** Unterschiede zwischen Städten und ihre Verbindungen reichen in diesem Modell nicht aus, um dauerhafte Wellen zu erzeugen. Nach einem
Ausbruch kann es weitere Wellen geben, am Ende laufen sie aber aus. Kommt eine echte Infektion in gleich starken Wellen wieder, steckt etwas dahinter, das im Modell
fehlt: Jahreszeit, Verhalten, neue Varianten, Zufall oder eine regelmäßigere Immunitätsdauer. Gleichmäßige Geburten oder eine Latenzzeit, wie sie hier
im Modell stehen, reichen auch nicht.

**Was der Satz nicht sagt:** wie lange das Einpendeln dauert, wie hoch die erste Welle wird und was für eine bestimmte Krankheit gilt. Er begründet keine Maßnahme.

**Wo er aufhört.** Im Modell kann die Immunität jederzeit mit gleicher Wahrscheinlichkeit enden, egal wie lange sie schon besteht. Verläuft der Verlust in mehreren
Stufen, ist die Dauer von Mensch zu Mensch ähnlicher. Dann sind dauerhafte Wellen schon in einer einzigen Stadt möglich. Ab drei Stufen geht das auf Hethcote, Stech
und van den Driessche (1981) zurück, hier nach [Vassena u. a. 2024](https://arxiv.org/abs/2405.14576v2) zitiert, das Original lag nicht vor.

**Stand.**

| Satz | In Lean bewiesen | Unabhängig geprüft |
|---|---|---|
| Grundmodell, ganzer Satz | ja | ja, von getrennten Sitzungen desselben KI-Modells |
| Mit Geburten | ja (PR 37) | läuft noch |
| Mit Latenzzeit | ja (PR 37) | läuft noch |
| Die einfachere Funktion V | ja (PR 37) | läuft noch |
| Ansteckung schon vor den Symptomen, nur unter einer Bedingung | nein, nur von Hand | gehört nicht zum Eintrag |

**Was bekannt war.** Für das Grundmodell haben Gatti und Como fast alles schon von Hand bewiesen: das Aussterben, das eine feste Niveau und seine Stabilität. Offen war bei ihnen, ob
wirklich jeder Start mit Infizierten dort endet. Lin und So nannten das schon 1993 ein herausragendes ungelöstes Problem.

**Neu? Unbekannt.** Wir haben keinen früheren Beweis gefunden, aber die Suche hat Lücken. Zwei Arbeiten konnten wir nicht lesen, sie könnten Teile enthalten: Fan, Hao, Sun, Wei 2018
(Latenzzeit, mehrere Gruppen) und Muroya, Kuniya, Enatsu 2015.
