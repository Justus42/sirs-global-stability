# Kurzfassung für Justus (Entwurf, noch nicht vorgelegt)

Stand 24.12.2026, Claude Opus 5.6. Lean nimmt den Beweis an, die unabhängige Prüfung läuft noch. Nichts eingereicht.

**Worum es geht.** Eine Krankheit läuft in zwei ansteckenden Stadien durch viele Städte. Es gibt Impfung, die Immunität kann nachlassen, und neu: Menschen können an der Krankheit sterben, und Neugeborene können geimpft sein. Pendelt sich das in jeder Stadt ein, oder schwankt es ewig?

**Antwort im Modell.**
- R0 ≤ 1: Die Infektion stirbt aus. Einzige Ausnahme ohne Beweis: In einer Stadt wird nach der Geburt geimpft, Immune sterben zusätzlich, und die Immunität lässt nach.
- R0 > 1: Es gibt genau einen Dauerzustand mit Infektion. Jeder Verlauf, bei dem am Anfang noch jemand anstecken kann, läuft dorthin, wenn jede Stadt eine von drei Bedingungen erfüllt:
  - (A) Niemand stirbt an der Krankheit. Das ist der bisherige Netzsatz, weiter ohne Bedingung an die Raten.
  - (B) Man wird aus dem zweiten Stadium gesund, und entweder wird nach der Geburt nicht geimpft, oder Immune sterben nicht zusätzlich und das erste Stadium oder die Immunität dauert im Mittel mindestens so lang wie das zweite Stadium.
  - (C) Die Immunität hält lebenslang.

**Offen** sind nur Städte mit Todesfällen, in denen die Immunität nachlässt und keine der Bedingungen gilt. Ein Gegenbeispiel kennen wir nicht.

**Nicht enthalten:** Ansteckung nach dem Anteil statt nach der Zahl der Infizierten, Jahreszeiten, Reisen, neue Varianten, wie lange das Einpendeln dauert. Beim Anteil zeigen Rechnungen für extreme Raten dauerhafte Wellen.
