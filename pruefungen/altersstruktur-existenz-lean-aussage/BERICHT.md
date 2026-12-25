# Prüfbericht: Lean-Aussage „SIRS mit Altersstruktur, zu jedem Anfang genau ein Verlauf“

25.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweis nicht beteiligt.
Gegenstand: `lean/SIRS/AgeStructure/ExistenceStatement.lean` (sha256 beginnt mit `b3ac10b0`) und `verallgemeinerung/altersstruktur-existenz-lean/AUSSAGE.md` (`92f43023`), Zweig `claude/project-thread-adjdh7`, Kopf `0af94d1`. Verglichen mit `ConvergenceStatement.lean` und `convergence` auf demselben Stand und mit dem Verlags-PDF von Okuwa, Inaba, Kuniya 2019 (Abschnitt 2 bis Proposition 2.2, Annahme 3.3).
Geprüft ist nur die Aussage. Alle vier Aussagen bleiben „behauptet“.

## Urteil

**Bestanden. Keine nötige Änderung, der Beweis kann beginnen.** Lean und Klartext sagen dasselbe, und es ist das Gemeinte. Keine der vier Aussagen ist leer oder trivial, und ich habe keinen Grund gefunden, dass eine falsch ist. Drei kleine Vorschläge zum Text stehen unten.

**Infizierte am Anfang genügen.** Unter `Valid` stirbt keine Infektion aus, die am Anfang da ist (∫ I₀ > 0). Der Schritt vom Anfang zur Voraussetzung von `convergence` ist in Lean bewiesen (`infected_later`). Damit folgt Aussage 4 aus Aussage 1 (`settling_of_existence`).

## Antworten auf die Fragen

1. **Lösungsbegriff.** Es ist wörtlich derselbe wie in `convergence`: `Params.IsSolutionAE` wird importiert, nicht neu definiert.

2. **Entspricht er der Arbeit?** Ja, bis auf die Schreibweise.
   - Die Arbeit löst (2.13) als „mild solution“ (2.17) in C. Das ist die Gleichung, integriert entlang der Jahrgänge, für Klassen fast überall gleicher Funktionen. Lean verlangt sie entlang jedes Jahrgangs in fast jedem Alter, mit absolut stetigen Funktionen. Das ist dieselbe Integralgleichung, nur mit festgelegten Werten auf Nullmengen (Überlegung, nicht formalisiert, und der Klartext sagt das).
   - „In C“ steckt in Lean in `nonneg` und `total`. Aussage 1 behauptet also mit, dass der Verlauf in C bleibt, und eindeutig ist er unter den Verläufen in C. Proposition 2.2 sagt dasselbe.
   - Dichten statt Anteile: S = s·N mit N > 0 unter ω. Das ist gleichwertig.

3. **Zulässiger Anfang.** Richtig, weder zu eng noch zu weit. Jede Klasse aus C (2.9) hat einen Vertreter, der `IsStart` erfüllt, und jeder solche Anfang liegt in C.
   - `AEMeasurable` heißt: bis auf eine Nullmenge gleich einer messbaren Funktion. Mehr braucht ein Element von L¹ nicht.
   - Im Alter 0 ist jeder Wert erlaubt. Das betrifft nur den einen Jahrgang, der genau zur Zeit 0 geboren ist.

4. **Beginnt in.** Richtig. Der Grenzwert wird entlang jedes Jahrgangs genommen. Bei festem Alter wäre es falsch, denn der Anfang darf springen.
   - *Nicht zu eng:* Jeder Verlauf hat einen solchen Grenzwert, weil die Raten nahe der Zeit 0 entlang des Jahrgangs integrierbar sind (Überlegung, das ist Aussage 2). Konkret in Lean geprüft: Gleichgewichte beginnen in sich selbst, und Verläufe ohne Infizierte, deren Anteil Immuner im Alter springt, beginnen im passenden Anfang.
   - *Nicht zu weit:* Ein Verlauf beginnt in höchstens einem Anfang. Aus dem Grenzwert entlang der Jahrgänge folgt auch u(0) = u₀ im Sinn der Arbeit, also in L¹ (Überlegung).

5. **In welchem Sinn „genau ein“?** Überall, nicht nur fast überall: zu jeder Zeit t > 0 und in jedem Alter von 0 bis ω. Außerhalb davon dürfen die Funktionen beliebig sein, das ist ohne Bedeutung. Möglich ist die starke Fassung, weil auch der Anfang in jedem Alter unter ω festliegt. Weichen Anfänge nur auf einer Nullmenge ab, gilt „fast jedes Alter“ (Aussage 3), und mehr geht dort nicht (`null_set_visible`).
   Verglichen werden Verläufe für alle Zeiten t > 0, siehe V2.

6. **Trivial, leer oder falsch?** Nein.
   - *Nicht leer:* Zu allen zulässigen Raten gibt es zulässige Anfänge, auch mit Infizierten (`share_start`). Raten, die alle Voraussetzungen von Aussage 4 erfüllen, gibt es schon (`example_unique`).
   - *Nicht trivial:* Ohne `StartsAt` wäre die Eindeutigkeit falsch (`start_needed`). Ohne ∫ I₀ > 0 wäre Aussage 4 falsch (`infected_needed`).
   - *Wahr zu erwarten, auch ohne trennbare Kontakte* (Überlegung): Die Ansteckungskraft hängt in L¹ mit fester Konstante von I ab, weil β beschränkt ist. Damit gelten Fixpunkt und Eindeutigkeit wie in der Arbeit. Auch die heiklen Forderungen von `IsSolutionAE` sind erfüllbar. Die Ansteckungskraft ist entlang jedes Jahrgangs messbar, weil sie nur von der Klasse von I(t,·) abhängt. Und ab t = ω ist der Verlauf stetig im Alter, weil dann alle nach Beginn geboren sind und Verschieben in L¹ stetig ist.

7. **Reicht „Anfang mit Infizierten“ für `convergence`?** Ja.
   - `convergence` verlangt ∫ I(t,a) da > 0 zu irgendeiner Zeit t > 0. Das folgt aus ∫ I₀ > 0 (`infected_later`): Wäre I(t,·) zu allen Zeiten t > 0 fast überall 0, dann auch der Grenzwert I₀.
   - Danach übernimmt `convergence`. Auch wenn anfangs nur sehr alte Menschen infiziert sind, stirbt die Infektion nicht aus, wegen Annahme 3.3.1 (`oldest_infect`).
   - Es bleibt ein Sonderfall: Ist I₀ nur auf einer Nullmenge von Altern positiv, etwa in einem einzigen Alter, dann ist ∫ I₀ = 0, und Aussage 4 sagt nichts (`point_start`). Das ist richtig so. Diese Menschen haben die Gesamtzahl 0 und stecken niemanden an.

8. **Klartext und Lean.** Sie stimmen in allen vier Aussagen überein, auch in der Reihenfolge „ein Gleichgewicht für alle Anfänge“ in Aussage 4. „γ(a) ≤ 2δ(a) in fast jedem Alter“, „t > 0“, „von 0 bis ω“ und „a < t“ stehen so in Lean.

## Vorschläge, nicht nötig

**V1. Nullmenge bei Aussage 4 nennen.** Hinter „bei dem jemand infiziert ist (∫ I₀(a) da > 0)“ ergänzen: „Infizierte nur auf einer Nullmenge von Altern zählen nicht.“

**V2. Bei „Nicht enthalten“ ergänzen:** „Verläufe, die nur bis zu einer endlichen Zeit gegeben sind.“ `IsSolutionAE` verlangt alle Zeiten t > 0. Dass zwei Verläufe, die nur bis zu einer Zeit T gegeben sind, bis dahin gleich sind, steht also nicht in Aussage 1. Es ist wahr zu erwarten, und Proposition 2.2 sagt dazu auch nichts Ausdrückliches.

**V3. Aussage 3 leistet etwas weniger, als der Klartext nahelegt.** Dort steht zu Klassen und „mild solutions“: „Dass das keinen Unterschied macht, soll Aussage 3 absichern.“ Aussage 3 zeigt nur, dass der Verlauf allein von der Klasse des Anfangs abhängt. Genauer wäre: „Dass es auf Nullmengen nicht ankommt, sagt Aussage 3. Die Gleichheit mit (2.17) selbst ist nicht formalisiert.“

**Für später:** Ist Aussage 1 bewiesen, sind der Kopf von `ConvergenceStatement.lean` („not part of the statement“), die README und der Vorbehalt in `STATUS.md` zu ergänzen.

## Gegenproben in Lean

Die Aussage baut ohne Fehler und Warnung (Lean 4.37.1, lokal). `code/PrueferCheck.lean.txt` baut ebenso und benutzt nur `propext`, `Classical.choice`, `Quot.sound` (Ausgabe in `PrueferCheck.txt`).

| Satz | Inhalt |
|---|---|
| `share_start` | „In jedem Alter ist der Anteil θ infiziert“ (0 < θ ≤ 1) ist für alle zulässigen Raten ein zulässiger Anfang mit ∫ I₀ > 0 |
| `point_start` | Infizierte in einem einzigen Alter: zulässig, aber ∫ I₀ = 0 |
| `start_unique` | Ein Verlauf beginnt in höchstens einem Anfang (der zweite Teil von Aussage 2) |
| `equilibrium_starts` | Ein Gleichgewicht ist ein zulässiger Anfang, und der konstante Verlauf beginnt dort |
| `family`, `family_starts` | Bei konstantem δ und ohne Infizierte: Verläufe mit messbarem Anteil Immuner (im Alter 0 gleich 0), auch mit Sprüngen, beginnen im passenden Anfang |
| `null_set_visible` | Zwei Anfänge, die sich nur im Alter 5 unterscheiden: Die Verläufe unterscheiden sich zur Zeit 1 im Alter 6 |
| `infected_later` | Aus ∫ I₀ > 0 folgt ∫ I(t,·) > 0 zu einer Zeit t > 0 |
| `settling_of_existence` | Aussage 4 folgt aus Aussage 1 und dem bewiesenen `convergence` |
| `infected_needed` | Ohne Infizierte ist die Folgerung von Aussage 4 falsch |
| `start_needed` | Ohne `StartsAt` gibt es zu denselben Raten zwei verschiedene Verläufe |

`family` und `infected_integrable` sind aus `PrueferCheck2` des Berichts `altersstruktur-einpendeln-lean-aussage` übernommen. Eigene Numerik habe ich nicht gerechnet, sie könnte hier nichts entscheiden.

**Zur Unabhängigkeit:** Übernimmt der Verfasser `infected_later` oder `settling_of_existence` in den Beweis, dann habe ich daran mitgeschrieben und komme nach Abschnitt 4 Punkt 4 des Protokolls nicht mehr als Prüfer dieses Beweises in Frage.
