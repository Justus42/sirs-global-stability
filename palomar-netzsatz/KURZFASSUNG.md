# Kurzfassung für Justus (Entwurf, noch nicht vorgelegt)

Stand 24.12.2026, Claude Opus 5.6. Lean nimmt den Beweis an, eine andere Sitzung desselben KI-Modells hat ihn geprüft (Pull Request 198). Kein Mathematiker hat ihn gelesen. Nichts eingereicht.

**Worum es geht.** Eine Krankheit läuft in zwei ansteckenden Stadien durch viele Städte. Es gibt Impfung, die Immunität kann nachlassen, und neu: Menschen können an der Krankheit sterben, und Neugeborene können geimpft sein. Pendelt sich das in jeder Stadt ein, oder schwankt es ewig?

**Antwort im Modell.**
- R0 ≤ 1: Die Infektion stirbt aus. Einzige Ausnahme ohne Beweis: In einer Stadt wird nach der Geburt geimpft, die Immunität lässt nach, und Immune sterben häufiger zusätzlich als Kranke in einem der beiden Stadien.
- R0 > 1: Es gibt genau einen Dauerzustand mit Infektion. Jeder Verlauf, bei dem am Anfang noch jemand anstecken kann, läuft dorthin, wenn jede Stadt eine von drei Bedingungen erfüllt. Kann am Anfang niemand mehr anstecken, verschwindet die Infektion, auch ohne diese Bedingungen. Die drei Bedingungen:
  - (A) Niemand stirbt an der Krankheit. Das ist der bisherige Netzsatz, jetzt auch mit geimpften Neugeborenen, ohne weitere Bedingung an die Raten.
  - (B) Man wird aus dem zweiten Stadium gesund, und entweder wird nach der Geburt nicht geimpft, oder Immune sterben höchstens so häufig zusätzlich wie Kranke in jedem der beiden Stadien und das erste Stadium oder die Immunität dauert im Mittel (Todesfälle mitgerechnet) mindestens so lang wie das zweite Stadium.
  - (C) Die Immunität hält lebenslang.

**Vorausgesetzt ist immer:** feste Raten; man kommt vom ersten ins zweite Stadium und aus dem zweiten wieder heraus, durch Genesung oder natürlichen Tod; in jeder Stadt werden Menschen wieder oder neu empfänglich; eine Stadt ohne Geburten hat keine Todesfälle; die Infektion kann von jeder Stadt in jede gelangen, auch über andere.

**Hier nicht bewiesen** sind nur Städte mit Todesfällen, in denen die Immunität nachlässt: bei R0 > 1, wenn keine der Bedingungen gilt, bei R0 ≤ 1 die oben genannte Ausnahme. Ganz weglassen kann man die Bedingungen nicht, auch das ist in Lean bewiesen: Es gibt ein Netz mit unrealistischen Raten, in dem ein Verlauf mit Infizierten nie zur Ruhe kommt. Dort wird in jeder Stadt, die keine Bedingung erfüllt, nach der Geburt geimpft, und nur Immune sterben zusätzlich. Sterben Immune in keiner dieser Städte mit Impfung häufiger zusätzlich als Kranke, kennen wir kein Gegenbeispiel. Für einen Sonderfall (ein Malaria-Modell ohne Genesung) gibt es einen fremden Lean-Beweis, den wir nicht geprüft haben.

**Nicht enthalten:** Ansteckung nach dem Anteil statt nach der Zahl der Infizierten, Jahreszeiten, Reisen, neue Varianten, wie lange das Einpendeln dauert. Beim Anteil zeigen Rechnungen für extreme Raten dauerhafte Wellen.
