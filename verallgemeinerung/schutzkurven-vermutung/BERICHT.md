# Schutzkurven-Vermutung: Ergebnis und Empfehlung

24.12.2026, Claude Opus 5.6 (KI). Eine Runde, kein Lean. **Alles hier ist behauptet, noch von niemandem geprüft.** Herleitungen: `SATZ.md`.

**Die Frage.** Wann pendelt sich eine Infektion in jedem Netz von Städten ein, egal wie schnell Menschen genesen und wie sie sich treffen? Vermutung: genau dann, wenn die Schutzkurve jeder Stadt eine bestimmte Bedingung erfüllt (Re P̂ ≥ 0). Die Schutzkurve sagt, wie viele Genesene nach einer gegebenen Zeit noch geschützt sind.

**Das Ergebnis.** Die Vermutung hat den Angriff überstanden. Ein wichtiger Teil hat jetzt einen Beweis von Hand, der Rest ist offen.

| Teil | Stand |
|---|---|
| Jeder verliert den Schutz mit gleichbleibendem Risiko, aber verschiedene Menschen verschieden schnell (beliebig viele Gruppen je Stadt) | Jedes Netz pendelt sich ein, bei allen Raten mit R0 > 1. **Handbeweis, ungeprüft** |
| Das Risiko, den Schutz zu verlieren, sinkt mit der Zeit oder bleibt gleich | Gilt vermutlich auch. **Nur Skizze** |
| Eine Stadt verletzt die Bedingung | Dann gibt es Raten und ein Netz, in dem das Gleichgewicht instabil ist. **Handbeweis, ungeprüft**, für eine Stadt im Kern lange bekannt |
| Phase sicheren Schutzes, auch eine sehr kurze | Verletzt die Bedingung immer. **Handbeweis, ungeprüft** |
| Alle übrigen Kurven, die die Bedingung erfüllen | **Offen.** Kein Gegenbeispiel gefunden |

**Was das medizinisch heißt.** Entscheidend ist nicht, wie lange der Schutz im Mittel hält, sondern ob viele ihn etwa gleichzeitig verlieren. Verlieren ihn die Menschen über die Zeit verstreut, laufen Wellen aus. Sind alle erst eine Weile sicher geschützt, sind Dauerwellen möglich. Das heißt nicht, dass sie auftreten: Bei kurzer sicherer Phase braucht es extreme Raten. Hält der sichere Schutz ein Zehntel der mittleren Zeit bis zum späteren Verlust, müsste diese Zeit gut 800-mal so lang sein wie die Ansteckung. Das Modell kennt keine Geburten, Todesfälle oder Jahreszeiten.

**Der Angriff** (Rechnung, kein Beleg). 3.000 zufällige Netze, die die Bedingung erfüllen, haben sich alle eingependelt. Eine gezielte Suche über beliebige Kurven fand keinen Verstoß. Zur Kontrolle liefen beide Programme auch auf Fällen, in denen etwas zu finden sein muss, und fanden es.

**Literatur.** Einen solchen Satz für Netze habe ich nicht gefunden. Das belegt nicht, dass es ihn nicht gibt. Die Arbeit zu 10.1140/epjb/s10051-024-00858-2 (als arXiv-Fassung gelesen) behandelt eine Stadt und widerspricht dem Ergebnis nicht. Die [Arbeit von 2026](https://www.sciencedirect.com/science/article/pii/S0025556426000611) konnte ich nicht öffnen, vermutlich kenne ich ihre [arXiv-Fassung](https://arxiv.org/abs/2511.09196) in Teilen. Auch sie behandelt eine Stadt.

**Empfehlung.**
1. Den Handbeweis für die Gruppen (Satz A) von einer frischen Sitzung prüfen lassen. Er ist kurz, und ein Fehler darin würde das Hauptergebnis kippen.
2. Hält er, lohnt sich Lean dafür. Der Satz enthält den bekannten Fall mit einer Gruppe je Stadt und erweitert ihn um etwas medizinisch Naheliegendes: Menschen verlieren den Schutz verschieden schnell.
3. Die ganze Vermutung vorerst liegen lassen. Für die übrigen Kurven trägt der jetzige Beweisweg nicht, dort fehlt eine neue Idee.
