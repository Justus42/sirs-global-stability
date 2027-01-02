# Aussage: Schutz, der in zwei Schritten nachlässt, im Netz

1.1.2027, Claude Opus 5.6 (KI). Datei: `lean/SIRS/PartialProtectionNetwork/Statement.lean`. Die Aussage hat eine andere Sitzung vor dem Beweis gelesen („So beweisen“, `../../pruefungen/schutzverlauf-zwei-schritte-netz-lean-aussage/BERICHT.md`). Danach ist nur ein Kommentar ergänzt (lokale Stabilität fehlt). Fassung für eine Bevölkerung: `../schutzverlauf-zwei-schritte-lean/AUSSAGE.md`. Handbeweis: `../schutzverlauf-zwei-schritte/SATZ.md`. Neuheit wird nicht behauptet.

**Stand des Beweises.** Alle sechs Aussagen sind in Lean bewiesen: `exactlyOneCourse`, `endemicLevel`, `settling` in `Main.lean`, `onePopulation`, `constantCourse`, `exampleTheorem` in `Controls.lean`. Lean nimmt alles ohne Lücke an, verwendet werden nur die drei üblichen Axiome. Eine dritte Sitzung hat Beweis und Beweisweg geprüft und am Lean-Code nichts zu ändern gefunden (`../../pruefungen/schutzverlauf-zwei-schritte-netz-lean.md`). Status **geprüft**: Der volle GitHub-Lauf zu Pull Request 454 ist grün, gemergt als `4f77c208bf312ef7a99d21fd6b9984f05f7ac5f4`. `onePopulation`, `exampleTheorem` und die Hilfssätze `nextGen_nonneg`, `IsEndemic.F_nonneg`, `IsEndemic.pos`, `IsEndemic.exists_pos`, `single_endemic_iff` hat die Sitzung geschrieben, die die Aussage gelesen hat.

## Modell

Endlich viele Städte. In jeder Stadt gilt das Modell für eine Bevölkerung, mit **eigenen** Raten `c i`, `d i` und eigener Restempfänglichkeit `σ i` zwischen 0 und 1. Neu ist nur, wer wen ansteckt:

- **`lam i j a`** ist die mittlere Ansteckungskraft eines Menschen aus Stadt `j` auf Stadt `i`, zur Zeit `a` nach seiner Ansteckung. Jedes Paar darf seinen eigenen, beliebigen Verlauf haben, auch `i = j`.
- **Zulässig** heißt für jedes Paar dasselbe wie bei einer Bevölkerung: messbar, nicht negativ, `lam i j a ≤ C·e^(−c_j·a)`. Nur voll Geschützte stecken also andere an. Maßgeblich ist der Schutz der Stadt `j`, aus der der Ansteckende kommt.
- **Ansteckungskraft** in Stadt `i`: `F i t` = Beitrag `F₀ i t` der vor der Zeit 0 Angesteckten plus die Summe über alle Städte `j` der dort später Angesteckten.
- Niemand zieht um. Gerechnet wird mit Anteilen je Stadt, verschiedene Einwohnerzahlen stecken in `lam`.

**R0** ist der Spektralradius der Matrix `nextGen` der Integrale von `lam i j`. **Irreduzibel** heißt: Von jeder Stadt kann die Infektion auf Umwegen in jede andere gelangen. Ein **Start** ist in jeder Stadt ein zulässiger Start wie bei einer Bevölkerung (`../schutzverlauf-zwei-schritte-lean/AUSSAGE.md`, Abschnitt „Modell“). **Start mit Infektion** heißt: In mindestens einer Stadt ist `F₀` nicht fast überall 0.

## Aussagen

> **`ExactlyOneCourse`.** Zu jedem Start gibt es genau einen Verlauf für alle Zeiten t ≥ 0. Nichts wird je negativ. Das Netz muss dafür nicht irreduzibel sein.

> **`EndemicLevel`.** Ist das Netz irreduzibel und R0 > 1, gibt es genau ein Gleichgewicht mit Infektion. Dort sind in jeder Stadt die Infektion und alle drei Gruppen vorhanden.

> **`Settling` (Hauptsatz).** Ist das Netz irreduzibel und R0 > 1, läuft jeder Verlauf mit Infektion in mindestens einer Stadt in dieses Gleichgewicht, in jeder Stadt: beide geschützten Anteile und die Ansteckungskraft.

Kontrollen: **`OnePopulation`** (eine einzige Stadt ist genau das Modell für eine Bevölkerung: Voraussetzungen, R0, Verläufe, Gleichgewichte), **`ConstantCourse`** (war auch die Vergangenheit im Gleichgewicht, bleibt alles konstant), **`ExampleTheorem`** (zu allen Raten, allen σ zwischen 0 und 1 und jeder Matrix ohne negative Einträge gibt es ein zulässiges Netz, mit beliebig langer Latenz für jedes Paar).

## Unterschiede

- **Zur Fassung für eine Bevölkerung:** Im Netz gibt es für das Gleichgewicht keine Formel. Verlangt wird, dass kein Anteil negativ ist und `F` nicht überall 0. Dass `F` dann nirgends negativ ist, ist bewiesen (`IsEndemic.F_nonneg`).
- **Zum Handbeweis:** `F₀` muss hier auch integrierbar sein. Dafür muss `lam i j` nur messbar sein, `SATZ.md` verlangt ein Intervall, auf dem es positiv ist.

## Nicht enthalten

**Lokale Stabilität** (die `SATZ.md` außerdem behauptet), Geschwindigkeit des Einpendelns, R0 ≤ 1, nicht irreduzible Netze, Städte mit σ = 0 oder σ ≥ 1, Geburten und Todesfälle, Ansteckung anderer während des teilweisen Schutzes, mildere Zweitinfektionen, Umzüge, mehr als zwei Schritte, andere Verteilungen der Schutzdauer. Der volle Schutz läuft hier ab der Ansteckung, nicht ab der Genesung: Modelle, in denen er erst nach Latenz oder Krankheit zu laufen beginnt (SEIRS), sind nicht enthalten, auch wenn `lam` eine beliebig lange Latenz haben darf.
