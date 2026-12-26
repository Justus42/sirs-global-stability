# Prüfbericht: kurze Infektion, langer Schutz (Lean-Aussage und Handbeweis)

26.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Handbeweis nicht beteiligt. Von derselben Prüfsitzung stammt der Bericht zur Grenze 2 (Pull Request 314).
Geprüfter Kopf: **`73ebbc2`** (Zweig `claude/project-thread-a7dsva`): `lean/SIRS/AgeStructure/ShortStatement.lean` (sha256 beginnt mit `cc640cc2`), `AUSSAGE.md` (`0b13757f`) und `BEWEIS.md` (`4acb73d3`) in `verallgemeinerung/altersstruktur-kurze-infektion-lean/`.
Es gibt noch keinen Lean-Beweis. Die Sätze bleiben „behauptet“.

## Urteil

**Die beiden Hauptsätze passen, und im Handbeweis habe ich keinen Fehler gefunden.** Lean sagt dasselbe wie der Klartext, mit denselben Begriffen wie `ChallengeAgeSIRS.lean`. `LowLevelTheorem` und `LowTransmissionTheorem` können so in Lean bewiesen werden.

**Eine Änderung ist nötig, bei den Zahlen zu Satz 2.** `LowTransmissionNumbers` ist richtig, klingt aber nach „alle Infektionen bis 14 Tage“. Tatsächlich ist der Satz leer, wenn die Infektion in jedem Alter höchstens 9,4 Tage dauert (Abschnitt 3). Eine bessere Fassung steht dort, sie folgt aus demselben Hauptsatz.

## 1. Lean, Klartext und Begriffe

Mit (L) Markiertes ist in `code/PrueferCheck.lean.txt` bewiesen, nur mit den drei üblichen Axiomen. Keiner dieser Beweise zeigt einen der Hauptsätze. Die Datei baut mit Lean 4.37.1, `source_check.py` läuft durch.

| Punkt | Ergebnis |
|---|---|
| Modell, `Valid`, `Separable`, `force`, `HasR0`, `IsEndemicAE` | wörtlich gleich in `ChallengeAgeSIRS.lean` (ohne Kommentare verglichen) |
| `RateBounds`, `ForceAtMost` | neu, sagen, was der Klartext sagt, in fast jedem Alter |
| (1) höchstens ein niedriges Niveau | gleich. Lean verlangt die Grenze für beide Gleichgewichte. Gebraucht wird sie nur für das höhere |
| (2) genau ein Niveau | gleich, Existenz und Eindeutigkeit stehen beide da |
| `P.ForceAtMost P.pop …` | `pop` ist die ganze Bevölkerung, also „wenn alle infiziert wären“. Passt |
| Zahlen 13, 39, 365/14, 2 | reelle Zahlen, 365/14 wird nicht ganzzahlig gerundet |
| Wurzeln aus negativen Zahlen | kommen nicht vor: Aus `Valid` folgt 0 ≤ δ₀ ≤ γ₀ (L) |
| `LowLevelNumbers` | folgt aus Satz 1 (L) |
| `LowTransmissionNumbers` | folgt aus Satz 2 (L) |

## 2. Erfüllbar, banal, leer?

- **Erfüllbar.** Das Beispiel stimmt, von Hand nachgerechnet: R0 ≥ 39/γ·(1 − e^(−γT)) ≈ 1,496. Nach Abschnitt 3 des Handbeweises liegt sein Gleichgewicht bei höchstens 39 − 26,1 = 12,9 pro Jahr. Also ist auch `LowLevelNumbers` nicht leer.
- **Rand γ₀ = δ₀.** Dort ist die Grenze in (1) null, und in (2) ist R0 höchstens 1. Beide Sätze sind dort leer. Das ist kein Fehler, Inhalt haben sie nur für γ₀ > δ₀.
- **δ₀ ≤ γ₀ wird gebraucht.** Sonst könnte man δ₀ beliebig groß wählen, und jedes Gleichgewicht läge unter der Grenze. Das widerspräche dem bewiesenen Gegenbeispiel.
- **Satz 2 ist mehr als der einfache Fall.** Bei γ₀ > 2δ₀ greift `exactly_one_equilibrium` (γ ≤ 2δ) nicht, und ohne Grenze für die Übertragung ist die Eindeutigkeit dort falsch (`factor_two_is_sharp`). Neu gegenüber unseren Sätzen A, C und D ist zum Beispiel: 14 Tage, 6 Monate, Kinder etwas empfänglicher als Erwachsene, alle gleich ansteckend.
- **Aber die Veranschaulichung liegt im einfachen Fall.** Ohne Altersunterschiede, und auch im Beispiel `ShortExampleTheorem` (alle gleich empfänglich, Raten konstant), gibt es schon nach Satz C höchstens ein Gleichgewicht, bei jedem R0 (`../../verallgemeinerung/altersstruktur-eindeutig/BEWEIS.md`, Handbeweis, nicht in Lean). Das Beispiel zeigt also nur, dass die Voraussetzungen zusammenpassen, nicht, dass der Satz etwas Neues leistet.

## 3. Nötige Änderung: die feste Zahl 39

R0 ist höchstens (Ansteckungskraft, wenn alle infiziert wären) geteilt durch die kleinste Genesungsrate. Mit der festen Zahl 39 heißt das, bei gleicher Infektionsdauer in jedem Alter:

| Dauer der Infektion | R0 höchstens, mit 39 | R0 höchstens, mit Satz 2 und passendem γ₀ |
|---|---|---|
| 14 Tage | 1,50 | 1,52 |
| 12 Tage | 1,28 | 1,55 |
| 10 Tage | 1,07 | 1,59 |
| 9,36 Tage | 1,00 | 1,60 |
| 7 Tage | 0,75, leer | 1,65 |
| 4,8 Tage | 0,51, leer | 1,70 |

Bei 365/39 = 9,4 Tagen oder weniger in jedem Alter ist R0 ≤ 1, und die Voraussetzung R0 > 1 ist unerfüllbar. Gerade für kurze Infektionen sagt die Zahlenfassung also nichts. `LowLevelNumbers` hat dieses Problem nicht, dort ist 13 für kürzere Infektionen nur vorsichtig.

**Vorschlag:** die Grenze mit der Genesungsrate wachsen lassen. In Lean:

```lean
def LowTransmissionFactor : Prop :=
  ∀ P : Params, P.Valid → P.Separable → ∀ γ₀ ≥ 365 / 14, P.RateBounds γ₀ 2 → P.ForceAtMost P.pop (1.5 * γ₀) →
    (∃ r, P.HasR0 r ∧ 1 < r) →
      ∃ S I R : ℝ → ℝ, P.IsEndemicAE S I R ∧ ∀ S' I' R' : ℝ → ℝ, P.IsEndemicAE S' I' R' →
        EqOn S' S (Icc 0 P.ω) ∧ EqOn I' I (Icc 0 P.ω) ∧ EqOn R' R (Icc 0 P.ω)
```

Das folgt aus `LowTransmissionTheorem` und enthält die Fassung mit 39 (beides L, die Beweise dürfen übernommen werden, dann prüft jemand anderes). Bleibt die 39, muss in Dateikopf und `AUSSAGE.md` stehen: „Der Satz hat nur Inhalt, wenn die Infektion in manchen Altern länger als 9,4 Tage dauert.“

## 4. Handbeweis, Abschnitte 1 bis 4

Alle Formeln habe ich von Hand nachgerechnet.

1. **Zwei Kohorten: richtig.** Die Gleichungen für N, Z, U stimmen genau, ebenso (1 + c)δ₀ + (1 + 1/c)F = γ₀. Für messbare Raten genügt, dass die Anteile absolutstetig sind und alle Raten beschränkt. Die Ungleichung V' ≤ M·V gilt dann in fast jedem Alter, und daraus folgt V = 0. Dass b eine positive untere Schranke hat, ist für „Z > 0“ nötig und folgt aus `Valid` (in Lean gezeigt in Pull Request 314, `suscept_ge`). Der Fall γ₀ = δ₀ ist mit abgedeckt, weil dann l₂ ≤ 0 unmöglich ist. δ₀ = 0 stimmt, dort braucht man die Grenze gar nicht.
2. **Höchstens ein niedriges Niveau: richtig.** Das Teilen durch die Bevölkerungsdichte ist unterhalb von ω erlaubt, bei ω sind alle Dichten 0.
3. **Genau ein Niveau: richtig.** Aus i ≤ X/(X + γ₀) folgt X ≤ K − γ₀. `Setting.exists_balance` liefert die Existenz und braucht γ ≤ 2δ nicht. „In erster Näherung“ beim Bezug zu R0 ist zu vorsichtig: R0 ≤ K/γ₀ gilt genau.
4. **R0 allein genügt nicht: Begründung richtig, knapp.** Der Grenzübergang A/i₁ → 1 stimmt, die Fehler sind von der Größe e^(−(g−w)t) und e^(−wt). Stillschweigend gebraucht wird, dass der letzte, ansteckende Abschnitt kurz genug ist. Das sollte dastehen. Mein Programm findet in allen vier Zeilen der Tabelle drei Gleichgewichte und dieselben Werte bis auf kleine Abweichungen (`code/nur_r0.txt`, benutzt `check.py` aus dem Bericht zur Grenze 2). Die Ansteckungskraft bei vollständig infizierter Bevölkerung liegt dort im empfindlichsten Alter über 10⁸ pro Jahr.

**Zahlen:** (√(365/14) − √2)² = 13,63, Summe 39,70, 39/26,07 = 1,496, K/γ₀ = 1,523, R0 ≈ 8,3 für das normale Niveau an der Grenze. Alle bestätigt (`code/lemma.txt`).

**Rechenprobe zum Lemma, nur ein Hinweis:** 5.000 Zufallsprofile unter der Grenze, auch mit altersabhängigen Raten, verletzen es nie. Eine kurze gezielte Suche fand die erste Verletzung bei festen Raten (14 Tage, 6 Monate) erst zwischen 120 und 200 pro Jahr, bei freien Raten zwischen 60 und 80. Die Grenze 13,6 ist also vermutlich vorsichtig. Dass sie scharf wäre, behauptet der Text nicht, und das soll so bleiben.

## 5. „39 pro Jahr bei vollständig infizierter Bevölkerung“, verständlich gesagt

Die Zahl ist ein Gedankenversuch und keine Häufigkeit. 39 pro Jahr heißt: Wären alle anderen infiziert, steckte sich ein Empfänglicher im Mittel nach gut 9 Tagen an.

**Verständlicher ist die Übersetzung in R0.** Vorschlag:

> Man stelle sich eine Bevölkerung ohne jeden Schutz vor, in der alle so empfänglich sind wie die empfänglichste Altersgruppe und die Infektion in jedem Alter so lange dauert wie die längste. Steckt ein Infizierter dort höchstens etwa 1,5 andere an, und ist das wirkliche R0 größer als 1, dann gibt es genau ein Dauerniveau.

Das entspricht der Bedingung 1,5·γ₀ aus Abschnitt 3. „Etwa“ steht da, weil das so gedachte R0 eine Spur kleiner ist als Ansteckungskraft geteilt durch γ₀: In den ersten Lebenswochen kann noch kaum jemand infiziert sein. Bei Raten ohne Altersunterschiede und 70 Jahren Lebenserwartung sind es höchstens 0,06 Prozent.

- **Ohne Altersunterschiede** ist das gedachte R0 das wirkliche, und die Bedingung heißt einfach: R0 zwischen 1 und etwa 1,5.
- **Mit Altersunterschieden** ist das wirkliche R0 kleiner oder gleich dem gedachten. „R0 höchstens 1,5“ allein genügt dann nicht (Abschnitt 4 im Handbeweis). Dieser Satz muss immer dabeistehen.
- **Zur Einordnung:** Beim Dauerniveau selbst ist die Ansteckungsrate viel kleiner. Ohne Altersunterschiede sind es bei R0 = 1,5, 14 Tagen und 6 Monaten rund 0,9 pro Jahr.
- **Für Satz 1:** 13 pro Jahr heißt, ein Empfänglicher steckt sich im Mittel nach etwa vier Wochen an.

## 6. Vorschläge, nicht nötig

1. **Beispiel mit Altersunterschied.** Wäre im Beispiel die Empfänglichkeit im höheren Alter etwas kleiner (etwa 90 Prozent), läge es außerhalb der Sätze A und C und zeigte, dass Satz 2 etwas leistet.
2. **Der einfache Fall im Text.** In `AUSSAGE.md` ergänzen: „Ohne Altersunterschiede ist die Eindeutigkeit schon nach Satz C klar, bei jedem R0. Neu ist der Satz für altersabhängige Raten.“
3. **Neuheit** habe ich nicht geprüft.
