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

**Beweisidee.** Man findet eine Größe V, die sich wie die Höhe in einem Tal verhält: null im Gleichgewicht, sonst positiv, und sie sinkt bei jedem Verlauf.
Dann kann der Verlauf nur unten ankommen. Die Schwierigkeit waren die Immunen. Die bisher gefundenen Arbeiten bauen sie als Quadrat ein und brauchen
Zusatzbedingungen. Hier stehen sie in einem Ausdruck mit Logarithmus, und die Bedingungen fallen weg.

![Links und Mitte: fünf Starts in drei Städten enden auf demselben Niveau, V sinkt dabei. Rechts: bei 20 Immunstufen kommt die Infektion in Wellen wieder.](figure/figure.svg)

**Medizinisch heißt das:** Unterschiede zwischen Städten und ihre Verbindungen reichen in diesem Modell nicht aus, um dauerhafte Wellen zu erzeugen. Nach einem
Ausbruch kann es weitere Wellen geben, am Ende laufen sie aber aus. Kommt eine echte Infektion in gleich starken Wellen wieder, steckt etwas dahinter, das im Modell
fehlt: Jahreszeit, Geburten, Verhalten, neue Varianten, Zufall oder eine regelmäßigere Immunitätsdauer.

**Was der Satz nicht sagt:** wie lange das Einpendeln dauert, wie hoch die erste Welle wird und was für eine bestimmte Krankheit gilt. Er begründet keine Maßnahme.

**Wo er aufhört.** Im Modell kann die Immunität jederzeit mit gleicher Wahrscheinlichkeit enden, egal wie lange sie schon besteht. Verläuft der Verlust in mehreren
Stufen, ist die Dauer von Mensch zu Mensch ähnlicher. Dann sind dauerhafte Wellen schon in einer einzigen Stadt möglich. Ab drei Stufen geht das auf Hethcote, Stech
und van den Driessche (1981) zurück, hier nach [Vassena u. a. 2024](https://arxiv.org/abs/2405.14576v2) zitiert, das Original lag nicht vor.

**Stand.** In Lean bewiesen: das Einpendeln bei R0 > 1, das eine feste Niveau und die Funktion V. Für das Aussterben bei R0 ≤ 1 und die Stabilität liegt der
Lean-Beweis vor (PR 34), die unabhängige Prüfung fehlt noch. Beides haben Gatti und Como schon von Hand bewiesen. Offen war bei ihnen das Einpendeln aus jedem Start. Ob das vor uns jemand gezeigt hat, ist **unbekannt**, die Suche hat Lücken.
