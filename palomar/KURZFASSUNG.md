# Kurzfassung für Justus

Fassung vom 23.12.2026, Claude Opus 5.6, die fünfte: mit beliebigen Sterberaten und dem Gegenbeispiel dazu. Kein Mathematiker hat das gelesen. Langfassung auf Englisch, auch mit der Liste der Beiträge: [`EXPLAINER.md`](EXPLAINER.md).

**Frage.** Bei manchen Infektionen lässt die Immunität nach. Menschen durchlaufen einen Kreis: empfänglich, infiziert, immun, wieder empfänglich.
Mehrere Städte stecken sich gegenseitig an, jede mit eigenen Raten. Stadt A darf B stärker anstecken als umgekehrt. Pendelt sich die Zahl der Infizierten ein,
oder kann sie für immer schwanken?

**Hauptsatz.** In diesem Modell entscheidet unter den Bedingungen unten allein R0:

- **R0 ≤ 1:** Die Krankheit stirbt aus, egal wie es anfängt.
- **R0 > 1:** Sie bleibt, und zwar auf genau einem festen Niveau. Jeder Verlauf mit mindestens einer infizierten Stadt endet dort. Startet niemand infiziert, bleibt die Krankheit weg.
- Der Endzustand ist jeweils stabil: Kleine Störungen bleiben klein.

**Was das Modell alles zugleich enthält:**

- **Geburten und Todesfälle.** Empfängliche, Infizierte und Immune dürfen verschieden schnell sterben. Die Krankheit darf also töten, und die Stadt darf ihre Größe ändern.
- **Impfung** der Empfänglichen. Der Impfschutz lässt nach wie die natürliche Immunität.
- **Sättigung:** Doppelt so viele Infizierte dürfen weniger als doppelt so viele Ansteckungen auslösen. Mehr Infizierte bedeuten aber nie weniger Ansteckungen. Für jedes Städtepaar darf das anders sein.
- Das einfache Modell von Gatti und Como ist der Sonderfall ohne all das.

**Bedingungen.**

- Die Infektion kann von jeder Stadt in jede andere gelangen, in beide Richtungen, auch über Umwege. Eine einzelne Stadt muss sich selbst anstecken können.
- Es gibt überall Genesung und Immunitätsverlust.
- Infizierte und Immune sterben mindestens so schnell wie Empfängliche.
- Wo schneller geimpft als genesen wird, sterben Immune höchstens so schnell wie Infizierte.
- Eine Stadt ohne Geburten hat auch keine Todesfälle, ihre Größe bleibt gleich.
- Die Sättigungskurve beginnt bei null mit Steigung 1 und fällt nie. Die Anfangssteigung muss also endlich und positiv sein, Kurven wie √y sind ausgeschlossen. Die Ansteckung je Infiziertem nimmt mit deren Zahl nie zu. Lean verlangt dazu eine technische Bedingung (lokal Lipschitz-stetig), die für nichtnegative Zahlen aus den übrigen folgt.

Im einfachen Modell bleiben davon nur die ersten beiden übrig.

**Sterberaten in beliebiger Ordnung.** Ein weiterer Satz lässt auch zu, dass Empfängliche schneller sterben als Infizierte oder Immune. Bei R0 ≤ 1 stirbt die Krankheit weiter aus. Bei R0 > 1 gibt es weiter genau ein festes Niveau, und es ist stabil.
Dass jeder Verlauf mit Infizierten dort endet, ist bewiesen, wenn jede Stadt eine von zwei Bedingungen erfüllt. Es genügt zum Beispiel, dass Empfängliche höchstens doppelt so schnell sterben wie die anderen und höchstens doppelt so schnell geimpft wie genesen wird.
Für die übrigen Fälle sagt der Satz das nicht.

**Ohne eine solche Zusatzbedingung kann es Verläufe geben, die nicht dort enden**, selbst wenn niemand geimpft wird und die Ansteckung nicht gesättigt ist. Das ist ein eigener Satz. Im Beweis läuft eine Welle für immer durch einen Ring aus 400 Städten.
Widerlegt ist damit, dass jeder Verlauf mit Infizierten dort endet. Ob es fast jeder tut, bleibt offen. Bewiesen ist auch nicht, dass die Welle stabil ist oder dass Starts in ihrer Nähe ebenfalls nicht zur Ruhe kommen. In einem milderen, nur numerisch gerechneten Beispiel mit 800 Städten verschwindet die Welle nach jeder gerechneten Störung.
In einem anderen Beispiel mit 600 Städten bleibt sie nach kleinen Störungen bestehen. Stimmt diese Rechnung, dann ist auch „fast jeder“ falsch. Eine zweite Sitzung hat sie mit eigenen Programmen bestätigt, bewiesen ist es nicht (`pr-154`). Auch dort sind die Raten unrealistisch, und nur Starts nahe an der Welle bleiben in ihr.
Die Raten im Beweis sind extrem: R0 ist rund 5·10¹⁴, und in der Hälfte der Städte sterben Empfängliche rund 5·10⁶⁴-mal so schnell wie die anderen. Eine solche Krankheit gibt es nicht. Dass unsere Bedingungen die bestmöglichen sind, folgt daraus nicht.

**Drei eigene Sätze mit mehreren Stadien.** Dasselbe Ergebnis, aber ohne Impfung, Sättigung und Tod durch die Krankheit:

| Modell | Einschränkung |
|---|---|
| Beliebig viele Infektionsstadien | **Gleiche Genesungsrate in allen Stadien einer Stadt** |
| Zwei Infektionsstadien nacheinander, Latenzzeit ist ein Sonderfall | Aus dem ersten genest man direkt höchstens so schnell wie aus dem zweiten |
| Zwei Immunstufen nacheinander | Keine Geburten und Todesfälle |

Die Einschränkung bei zwei Infektionsstadien liegt am Beweis, nicht am Ergebnis. Ein späterer Satz im selben Repo kommt ohne sie aus und erlaubt auch Impfung. Er gehört nicht zu diesem Eintrag (`verallgemeinerung/impfung-netz-alle-raten-lean/BEWEIS.md`).

Bei mehreren Infektionsstadien zählt als „Start mit Infektion“ nur, wenn jemand in einem Stadium ist, aus dem noch Ansteckungen möglich sind, jetzt oder in einem späteren Stadium.
Sind alle Infizierten darüber hinaus, erlischt die Infektion auch bei R0 > 1.

**Ab drei Stufen kann es scheitern. Das ist seit 1981 bekannt** (Hethcote, Stech, van den Driessche). Wir haben dafür nur ein Beispiel mit einer einzigen Stadt und R0 = 152/133 = 8/7 formal in Lean bewiesen: Das feste Niveau ist dort nicht stabil. Manche Verläufe, die beliebig nah daran
starten, entfernen sich wieder. Bewiesen ist nicht, wie weit, und auch nicht, dass sie für immer schwingen. Dieselben Gleichungen lassen sich als drei Immunstufen oder als drei Infektionsstadien lesen.

**Beweisidee.** Man findet eine Größe V, die sich wie die Höhe in einem Tal verhält: null im Gleichgewicht und positiv in jedem anderen Zustand, in dem in allen Städten alle Gruppen vorkommen.
Sofort nach einem Start mit Infektion kommen im Modell alle Gruppen überall vor. Von da an sinkt V ständig, solange das Gleichgewicht nicht erreicht ist.
Dann kann der Verlauf nur unten ankommen. V ist eine Summe, in die jede Gruppe jeder Stadt mit demselben einfachen Ausdruck eingeht, nur verschieden gewichtet. Im großen Modell kommt je Stadt
ein weiteres Glied für die drei Gruppen zusammen dazu. Die Kunst liegt in den Gewichten.

![Links und Mitte: fünf Starts in drei Städten enden auf demselben Niveau, V sinkt dabei. Rechts: bei 20 Immunstufen kommt die Infektion in Wellen wieder.](figure/figure.svg)

**Medizinisch heißt das:** Unter den Bedingungen des Hauptsatzes reichen Unterschiede zwischen Städten, Geburten, Impfung mit fester Rate, Todesfälle und Sättigung nicht aus, um dauerhafte Wellen zu erzeugen. Nach einem
Ausbruch kann es weitere Wellen geben, am Ende laufen sie aus. Kommt eine echte Infektion in gleich starken Wellen wieder, steckt etwas dahinter, das im Modell
fehlt: Jahreszeit, Verhalten, neue Varianten, Zufall oder ein regelmäßigerer Verlauf von Infektion oder Immunität.

**Was der Satz nicht sagt:** wie lange das Einpendeln dauert, wie hoch die erste Welle wird und was für eine bestimmte Krankheit gilt. Er begründet keine Maßnahme, auch keine Aussage zur Impfung.
Niemand zieht im Modell um, die Raten ändern sich nicht mit der Zeit, und es gibt keinen Zufall.

**Stand.** Alle Sätze sind in Lean bewiesen. Getrennte Sitzungen desselben KI-Modells haben sie gelesen und als bestanden beurteilt. Den letzten Satz in der Tabelle hat auch ChatGPT (Dot) geprüft, samt den gespeicherten Zahlen, aber ohne Lean laufen zu lassen (`gegenlesen-dot-3`). Einen mathematischen Fehler fand es nicht.

| Satz | Bericht | Stand am 23.12. |
|---|---|---|
| Hauptsatz | `pr-071` | auf `main` |
| Zwei Infektionsstadien | `pr-048` | auf `main` |
| Zwei Immunstufen, Beispiel mit drei | `pr-062` | auf `main` |
| Beliebig viele Stadien | `pr-054` | auf `main` |
| Beliebige Sterberaten | `pr-126` | auf `main` |
| Nicht jeder Verlauf pendelt sich ein | `pr-146` | auf `main` |

**Was bekannt war.** Für das einfache Modell haben Gatti und Como (2026) fast alles schon von Hand bewiesen. Offen war bei ihnen, ob wirklich jeder Start mit Infizierten auf dem festen Niveau endet.
**Für eine Stadt sind entsprechende Sätze bekannt**, auch die Grenze zwischen zwei und drei Immunstufen: Bei einer oder zwei Stufen ist das Gleichgewicht global stabil, ab drei sind Schwingungen möglich
(Hethcote, Stech, van den Driessche 1981; Stech, Williams 1981; Thieme, van den Driessche 1999). Wir zeigen, dass zwei Stufen auch auf jedem Netz genügen, in dem jede Stadt jede andere erreicht.
**Unseren Hauptsatz beweisen für eine Stadt zum großen Teil schon Tang, Teng und Abdurahman (2017)**, wenn nicht zu schnell geimpft wird (ν < γ(μS + μR)/(μI + μR)), und zwar für jede Ordnung der Sterberaten.

Für mehrere Städte kennen wir Beweise nur unter Zusatzbedingungen. Lin und So nannten eine solche Frage schon 1993 ein herausragendes ungelöstes Problem. Tang, Teng und Jiang fragten 2015, ob es auch ohne Zusatzbedingung an die Raten geht. Unser Hauptsatz bejaht das für
Ansteckung, die proportional zur Zahl der Empfänglichen ist, sofern die Immunität überall nachlässt und die Bedingungen oben gelten.

**Neu? Unbekannt.** Für Netze haben wir weder den Hauptsatz ohne weitere Bedingungen an das Gleichgewicht oder die Raten, wie frühere Arbeiten sie brauchen, noch den Satz mit zwei Immunstufen noch die Konvergenz bei beliebigen Sterberaten gefunden. Nicht gefunden heißt nicht neu, denn die Suche hat Lücken.

- **Luo, Zhang, Teng und Zheng (2021)** behandeln ein verwandtes Modell mit mehreren Gruppen, Latenzzeit und räumlicher Ausbreitung, ohne Impfung. Der Volltext liegt seit dem 24.12.2026 vor. Für R0 > 1 beweisen sie die Konvergenz nur bei lebenslanger Immunität und unter einer strengen Bedingung an die Ansteckung, die unsere einfache Ansteckung nicht erfüllt. Unsere Sätze verlangen, dass die Immunität nachlässt, und sind darin nicht enthalten. Bei nachlassender Immunität zeigen sie unter Bedingungen das Aussterben für R0 ≤ 1 und für R0 > 1, dass es ein Gleichgewicht mit Infektion gibt. Damit war ein Teil unseres Satzes zu zwei Infektionsstadien schon bekannt, nämlich für eine Latenzzeit mit Geburten. Die Beweise dort haben wir nicht nachgerechnet.
- Tang, Teng und Jiang (2015) fragen, ob es auf Netzen auch geht, wenn man die Ordnung der Sterberaten und zugleich ihre Zusatzbedingung weglässt. Unter unseren Bedingungen ja. Bei der einfachen Ansteckung g(I) = I, die sie selbst als Beispiel nennen, kann es sonst scheitern: Im Netz mit der umlaufenden Welle ist beides verletzt. Ihre gedruckte Voraussetzung (H) verlangt aber, dass I/g(I) streng wächst, und schließt diesen Fall wörtlich aus. Ihre Frage in dieser strengen Form bleibt damit offen. Fällt nur eines von beiden weg, sagt unser Beispiel nichts. Für eine Stadt ist hier schon mehr bekannt als wir zeigen, solange nicht zu schnell geimpft wird (Tang, Teng, Abdurahman 2017).
- Ein früheres Beispiel wie die umlaufende Welle oben haben wir in einer begrenzten Suche nicht gefunden. Das Phänomen selbst ist bekannt: Scarabel, Coldwell und Cassidy (2025) zeigen es numerisch für eine Bevölkerung, Li, Song, Zhang und Zhou (2026) beweisen dauerhafte Schwingungen in einem anderen Modell ohne Immunität.
- **Zwei Infektionsstadien in einer Stadt haben andere schon in Lean bewiesen** (R0 > 1, sogar mit Impfung). Ganz enthalten ist unser Satz für diesen Fall in [Pull Request 769](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769) vom 16.12.2026. Zwei weitere Beweise vom 15.12.2026 gelten nur für Starts, bei denen alle vier Anteile positiv sind, einer davon nur mit Geburten: Commit [51fa2e1](https://github.com/0thomas/left-to-solve-biology/commit/51fa2e1) (Aussage in [1133](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1133)) und Commit [59e1e76](https://github.com/bigdog69-lab/left-to-solve-biology/commit/59e1e76) (Aussage in [989](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/989)). Die Daten sind die der Commits (UTC). Wir haben die Aussagen und Teile des Quelltexts gelesen, die Beweise aber nicht nachgeprüft. Für unsere Sätze auf Netzen fand eine begrenzte Suche in öffentlichen Lean-Repos bis zum 24.12.2026 keinen Lean-Beweis. Einzelheiten in `literatur/2026-12-24_lean-repos.md`.
- Nyamoradi, Allali und Ahmad (2026) geben das Ergebnis für eine Stadt mit zwei Infektionsstadien ohne direkte Genesung aus dem ersten an. Ihre gedruckten Voraussetzungen erfassen die einfache Ansteckung nicht.
- Nicht gelesen haben wir außerdem Fan u. a. 2018, Muroya u. a. 2015 und Yang u. a. 2017.
