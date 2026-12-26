# Die fehlende Ungleichung: Ergebnis der Runde 16

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: von Hand, noch von niemandem gelesen, kein Lean. Beweise: `SATZ.md`.

**Die Frage.** In Runde 15 fehlte zu Vermutung A eine einzige Ungleichung (∗). Mit ihr wäre gezeigt: Ist der Schutzverlauf „gutartig“ (Bedingung (b)), pendelt sich die Infektion bei jeder Ansteckungskurve ein.

**Die Antwort ist nein.**

1. (∗) gilt nicht für alle gutartigen Schutzverläufe. Es gibt ein ausdrückliches Gegenbeispiel.
2. Dazu gibt es eine Ansteckungskurve, bei der eine **Dauerwelle** möglich ist, obwohl das Gleichgewicht gegen kleine Störungen stabil ist. Vermutung A ist in dieser Allgemeinheit also falsch.
3. Für konvexe Schutzkurven (von Tag zu Tag verlieren immer weniger Menschen den Schutz) gilt (∗) wenigstens für regelmäßige gleiche Infektionsstöße. Der allgemeine Fall bleibt offen.

**Wie das Gegenbeispiel aussieht.** Die Schutzdauer ist fast genau 1, 3, 5, 7 … Zeiteinheiten, mit sehr langsam fallenden Anteilen. Die Welle kommt alle 2 Einheiten. Wer sich in einer Welle ansteckt, wird genau zwischen zwei Wellen wieder empfänglich. Nach jeder Welle ist eine Zeit lang kaum jemand empfänglich, dort erlischt die Infektion fast. Deshalb füllen sich die Täler nicht auf.

**Was es praktisch heißt: fast nichts.** Der Mittelwert der Schutzdauer ist in diesem Beispiel unvorstellbar groß, R0 auch. Es sagt nichts gegen das Einpendeln bei üblichen Schutzverläufen, etwa beim gewöhnlichen SIRS. Es zeigt aber, dass Bedingung (b) allein als Voraussetzung nicht reicht. Ein Satz braucht mehr, zum Beispiel ein nie steigendes Risiko (Satz 1 aus Runde 15) oder vielleicht konvexe Schutzkurven.

**Einschränkung.** Die Dauerwelle gehört zu einem Anfang, bei dem schon Menschen da sind, die nicht mehr anstecken, aber noch geschützt sind. Die Autoren der ursprünglichen Vermutung erlauben am Anfang nur ganz Empfängliche und gerade Infizierte. Dass auch ein solcher Anfang nicht einläuft, ist nicht gezeigt.

**Empfehlung.** Erst den Beweis von einer anderen Sitzung lesen lassen. Danach lohnt sich als nächstes Ziel die Ungleichung für konvexe Schutzkurven, weil sie noch wahr sein kann und praktisch vorkommende Fälle trifft.
