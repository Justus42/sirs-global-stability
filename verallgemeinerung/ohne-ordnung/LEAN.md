# Schwellensatz ohne Ordnung der Sterberaten: Lean

Stand 23.12.2026, Claude Opus 5.6. Status: **geprüft** (`pruefungen/pr-126.md`, beide GitHub-Prüfungen von Pull Request 126 grün). Lean nimmt den Beweis ohne Lücke an (nur `propext`, `Classical.choice`, `Quot.sound`). Kein Mathematiker hat das gelesen.
Neu gegenüber der Fassung aus Pull Request 114: Die schwächere Bedingung **(Z)** steht im Satz an der Stelle von (K). Eine andere Sitzung (gleiches Modell) hat Aussage und Bau am Stand `a336116` geprüft und bestanden: `pruefungen/pr-126.md` (Pull Request 131). Danach sind nur Texte und ein Kommentar in `DoubleScalar.lean` geändert, nach ihren Befunden.
Neuheit: **nicht belegt**. Zu den Sätzen 1 bis 3 steht eine Literatursuche in `literatur/2026-12-22_ohne-ordnung.md`. Zu Satz 4 und Bedingung (Z) auf Netzen steht eine Suche in `literatur/2026-12-23_netz-doppelt-und-impfung.md`: nicht gefunden, mit Lücken.

Handbeweise: `SATZ.md` (Sätze 1 bis 3) und `DOPPELT.md` (Satz 4) in diesem Ordner. Modell und R0 sind die von `lean/SIRS/Unified/Statement.lean`, unverändert.

**Zum Prüfen genügt** `lean/SIRS/Unordered/Statement.lean`, dazu die Definitionen aus `lean/SIRS/Unified/Statement.lean`. Name des Satzes: `SIRS.Unified.Unordered.thresholdTheorem`.

## Die Aussage

Voraussetzungen (`Valid`): W irreduzibel, jedes g_ij sättigend, γ, δ > 0, ν ≥ 0. Jede Stadt ist offen mit **drei beliebigen positiven Sterberaten** oder geschlossen (alle drei 0). Zulässig, stabil und „mit Infektion“ wie bisher.

| Fall | Was Lean beweist |
|---|---|
| jeder zulässige Start | genau eine Lösung für alle t ≥ 0, sie bleibt zulässig |
| R0 ≤ 1 (Satz 1) | kein Gleichgewicht mit Infektion, der Zustand ohne Infektion ist stabil, alle Lösungen laufen dorthin |
| R0 > 1 (Satz 2) | genau ein Gleichgewicht mit Infektion, es ist **stabil**. Der Zustand ohne Infektion ist nicht stabil. Starts ohne Infektion laufen dorthin |
| R0 > 1 (Sätze 3 und 4) | erfüllt jede Stadt (Z) **oder** (B), läuft jede Lösung mit Infektion ins Gleichgewicht mit Infektion |

(Z) ist `ConditionZ`, (B) ist `ConditionB`, die Zahl ε daraus `margin`. (Z) steht dort als „für jede positive Lösung τ der quadratischen Gleichung“, es gibt genau eine. (K) kommt in der Aussage nicht mehr vor, denn aus (K) folgt (Z). Geschlossene Städte erfüllen (Z) immer.

**In Worten:** (Z) gilt, wenn Empfängliche höchstens doppelt so schnell sterben wie Infizierte und wie Immune und zusätzlich ν ≤ 2γ oder μR ≤ μI ist (`conditionZ_of_double`).

**Verletzt eine Stadt (Z) und (B)**, läuft nicht immer jeder Verlauf ins Gleichgewicht: `Counterexample.counterexample` in `Counterexample/Final.lean`, ein Netz aus 400 Städten mit extremen Raten (Bericht `pruefungen/pr-146.md`). Offen bleibt, für welche solchen Netze es trotzdem gilt und ob fast jeder Verlauf es tut.

Ebenfalls in Lean:

| Name | Inhalt |
|---|---|
| `conditionZ_of_double` | die einfache Fassung aus `DOPPELT.md`, siehe oben |
| `conditionZ_of_conditionK`, `conditionZ_of_closed` | (K) ist strenger als (Z), geschlossene Städte erfüllen (Z) |
| `unified_of_unordered` | der bisherige Hauptsatz `Unified.ThresholdTheorem` ist ein Sonderfall |
| `conditionB_of_no_vaccination` | bei ν = 0 und μS ≤ γ + μI + δ + μR folgt (B) aus δz\* < 2 μS x\* |
| `Examples.pair_tendsto` | zwei Städte, Empfängliche sterben doppelt und dreimal so schnell wie die anderen. Die erste erfüllt nur (Z), weder (K) noch (B). Die zweite erfüllt nur (B), nicht (Z). Alle Verläufe mit Infektion laufen ins Gleichgewicht |

## Unterschiede zum Handbeweis

- **Beim Formalisieren ist keine Lücke im Handbeweis aufgefallen**, auch nicht in Satz 4. Das ersetzt keine Prüfung des Handbeweises, denn der Weg ist an einigen Stellen ein anderer:
- Der Handbeweis führt Hilfsgrößen ξ und einen abklingenden Rest ω ein. Lean benutzt stattdessen eine quadratische Funktion von x, x + y und z selbst (`Quadratic.lean`), und zwar für jedes E echt kleiner als das ε des Handbeweises. Das genügt, weil (B) aus strengen Ungleichungen besteht (`BoundB.exists_lt`). In der Aussage steht ε selbst. Damit ist V eine Funktion des Zustands, und ω, θ(t) und die Aussage (L) entfallen.
- Das Glied U(x) für (B) ist etwas geglättet, damit es keinen Knick hat.
- Satz 4, Eintritt in den Bereich (3): Der Handbeweis geht zu Grenzwerten über. Lean zeigt stattdessen: Bliebe P immer unter der Schranke, hätte y in dieser Stadt ein endliches Integral, dann in allen Städten, und der Verlauf liefe zum Zustand ohne Infektion (`Persistence.lean`, `DoubleRegion.lean`). Das geht bei R0 > 1 nicht.
- Satz 4, Schluss: Statt des Integrals von h(1/p) benutzt Lean den allgemeinen Netzsatz aus `Network.lean`. Er verlangt für jede Stadt weiterhin eine Funktion, die auf dem Bereich der Stadt ≥ 0 ist, deren Bilanz stimmt und deren Teilmengen {V ≤ b} kompakt sind. Gelockert ist nur die Forderung an den Bereich: Er muss nicht mehr alle Zustände mit positiven Zahlen enthalten. Es genügt, dass Verläufe hineinkommen und dort bleiben.
- Satz 4, Abschnitt 5: gleiche Fälle, einzelne Zahlenschranken sind anders gewählt.
- Satz 1 steht in Lean nur für sättigende g_ij. Der Handbeweis braucht dafür nur 0 ≤ g(y) ≤ y.
- Eindeutigkeit und Instabilität sind direkt bewiesen, ohne (K) (`Threshold.lean`).

**Nicht in Lean:** die Folgerung „für R0 nahe genug über 1 gilt (B) immer“, die Umkehrung bei ν = 0, Abschnitt 6 (Grenze der Methode), die Hinweise in `DOPPELT.md`, Abschnitt 6, dass die 2 vermutlich nicht scharf ist, und der Satz für eine einzelne Stadt aus Pull Request 111, der weder (Z) noch (B) braucht.

## Platz in `lean/Challenge.lean`

Der Satz steht dort als `SIRS.threshold_any_deaths`, mit denselben Definitionen wie in `Statement.lean`. Die Datei hat damit 934 Zeilen, die Grenze ist 1000.

## Dateien in `lean/SIRS/Unordered/`

| Datei | Inhalt |
|---|---|
| `Statement` | Definitionen und Aussage |
| `Model` | Lösungen, R0, Existenz des Gleichgewichts (weitgehend aus `Unified` übernommen, mit den schwächeren Voraussetzungen) |
| `Quadratic` | die quadratische Funktion, Kern des Beweises |
| `CityFree`, `Extinction` | Satz 1 |
| `Scalar`, `CityEndemic` | je Stadt: Funktion nahe dem Gleichgewicht (Satz 2) und unter (B) |
| `CityWeights` | je Stadt: Funktion unter (K), Rechnung aus `Unified/City.lean` |
| `DoubleScalar`, `DoubleCell`, `DoubleLoss`, `DoubleCases`, `DoubleReduced` | Satz 4, Abschnitte 3 bis 5: die Ungleichung für eine Stadt |
| `DoubleCity` | je Stadt: Funktion unter (Z) ohne (K) |
| `Persistence`, `DoubleRegion` | Satz 4, Abschnitt 2: Verläufe kommen in den Bereich (3) und bleiben dort |
| `Tools`, `Network` | von den Städten zum Netz |
| `Threshold` | Eindeutigkeit, Instabilität |
| `Main`, `Example` | Zusammenbau, Sonderfälle, Beispiel |

## Wo ein Prüfer zuerst hinsehen sollte

1. `Statement.lean`: Sagt `Valid` das, was oben steht? Stimmen `margin`, `BoundB` und `ConditionB` mit (5) und (B) aus `SATZ.md` überein, und `ConditionZ` mit (Z) aus `DOPPELT.md`? In `ConditionB` steht für F\* die Summe Σ_j W_ij g_ij(y_j\*).
2. Sind die Voraussetzungen erfüllbar, auch gemischt? Das Beispiel hat eine Stadt mit (Z) und eine mit (B), aber keine geschlossene Stadt, keine Impfung und keine Sättigung. In der ersten Stadt gilt (Z) genau mit Gleichheit.
3. Reihenfolge im Satz: Das Gleichgewicht e wird erst genannt, dann (B) an diesem e verlangt.

## Geprüft an diesem Stand, lokal, von derselben Sitzung

`check.sh build`, die Quelltextprüfung, die Axiomprüfung über alle Module und die Kernprüfung (`leanchecker`) der neuen und geänderten Module laufen durch. `check.sh verify` als Ganzes und `lake comparator` sind lokal nicht gelaufen. Maßgeblich sind die GitHub-Prüfungen am Pull Request.
