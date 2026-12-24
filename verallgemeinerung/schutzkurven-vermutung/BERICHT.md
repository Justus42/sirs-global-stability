# Schutzkurven-Vermutung: Ergebnis und Empfehlung

24.12.2026, Claude Opus 5.6 (KI). Eine Runde, kein Lean. **Alles hier ist behauptet, nicht bewiesen.** Herleitungen: `SATZ.md`.

**Die Frage.** Wann pendelt sich eine Infektion in jedem Netz von Städten ein, egal wie schnell Menschen genesen und wie sie sich treffen? Vermutung: genau dann, wenn die Schutzkurve jeder Stadt eine bestimmte Bedingung erfüllt (Re P̂ ≥ 0). Die Schutzkurve sagt, wie viele Genesene nach einer gegebenen Zeit noch geschützt sind. „Netz“ heißt hier immer: Von jeder Stadt kann die Infektion jede andere erreichen, auch auf Umwegen, und zurück.

**Das Ergebnis.** Die Vermutung hat den Angriff überstanden. Ein wichtiger Teil hat jetzt einen Beweis von Hand, der Rest ist offen.

| Teil | Stand |
|---|---|
| Bei jeder Genesung entscheidet der Zufall neu, ob der Schutz schnell oder langsam nachlässt, danach bleibt das Risiko gleich (beliebig viele Möglichkeiten je Stadt) | Jedes Netz pendelt sich ein, bei allen Raten mit R0 > 1. **Handbeweis** |
| Jeder Mensch gehört dauerhaft zu einer Gruppe, die den Schutz schnell oder langsam verliert | Folgt schon aus dem Hauptsatz im Repo: Jede Gruppe zählt dort als eigene Stadt |
| Das Risiko, den Schutz zu verlieren, sinkt mit der Zeit oder bleibt gleich | Gilt auch, wenn der Schutz im Mittel endlich lange hält und auch die anfangs Immunen ihn irgendwann verlieren. Nachträglich ausgeführt in `../schutzkurven-logkonvex/BERICHT.md`. **Handbeweis** |
| Eine Stadt verletzt die Bedingung | Dann gibt es Raten und ein Netz, in dem das Gleichgewicht instabil ist. **Handbeweis**, für eine Stadt im Kern lange bekannt |
| Phase sicheren Schutzes, auch eine sehr kurze | Verletzt die Bedingung immer. **Handbeweis** |
| Alle übrigen Kurven, die die Bedingung erfüllen | **Offen.** Kein Gegenbeispiel gefunden |

**Was das medizinisch heißt.** Entscheidend ist nicht nur, wie lange der Schutz im Mittel hält, sondern auch, wie sich der Verlust über die Zeit verteilt. Bleibt das Risiko nach jeder Genesung gleich, hoch oder niedrig, laufen Wellen aus. Sind alle erst eine Weile sicher geschützt, kann das Gleichgewicht instabil werden. Verstreuter Verlust allein genügt nicht: Schon drei Stufen nacheinander können es instabil machen. Bei kurzer sicherer Phase braucht es dafür extreme Raten: Dauert sie ein Zehntel der mittleren Zeit bis zum späteren Verlust, müsste diese Zeit in einer einzelnen Stadt gut 800-mal so lang sein wie die Ansteckung. Das ist nur die Schwelle für ein instabiles Gleichgewicht. Große Dauerwellen kann es auch neben einem stabilen Gleichgewicht geben, das zeigen Rechnungen für andere Kurven. Das Modell kennt keine Geburten, Todesfälle oder Jahreszeiten.

**Der Angriff** (Rechnung, kein Beleg). 3.000 zufällige Netze, die die Bedingung erfüllen, haben sich alle eingependelt, auch mit Starts bei fast null Infizierten. Eine gezielte Suche über beliebige Kurven fand keinen Verstoß. Zur Kontrolle liefen beide Programme auch auf Fällen, in denen etwas zu finden sein muss, und fanden es.

**Literatur.** Einen solchen Satz für Netze habe ich nicht gefunden. Das belegt nicht, dass es ihn nicht gibt. Die Arbeit zu 10.1140/epjb/s10051-024-00858-2 (als arXiv-Fassung gelesen) behandelt eine Stadt und widerspricht dem Ergebnis nicht. Die [Arbeit von 2026](https://www.sciencedirect.com/science/article/pii/S0025556426000611) konnte ich nicht öffnen, vermutlich kenne ich ihre [arXiv-Fassung](https://arxiv.org/abs/2511.09196) in Teilen. Auch sie behandelt eine Stadt.

**Empfehlung.**
1. Den Handbeweis zu Ende prüfen lassen und die Runde damit abschließen.
2. Lean dafür nicht sofort. Der Satz ist mathematisch eine echte Erweiterung, medizinisch aber kleiner, als er zuerst klingt: Feste Gruppen von Menschen deckt schon der Hauptsatz ab. Hinzu kommt nur der Zufall bei jeder Genesung.
3. Die ganze Vermutung vorerst liegen lassen. Für die übrigen Kurven trägt der jetzige Beweisweg nicht, dort fehlt eine neue Idee.
