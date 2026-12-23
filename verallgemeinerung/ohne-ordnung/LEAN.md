# Schwellensatz ohne Ordnung der Sterberaten: Lean

Stand 23.12.2026, Claude Opus 5.6. Status: **behauptet**. Lean nimmt den Beweis ohne Lücke an (nur `propext`, `Classical.choice`, `Quot.sound`). Eine unabhängige Sitzung hat die Aussage noch nicht gelesen, ein Mathematiker auch nicht. Neuheit: **unbekannt**, nicht gesucht.

Handbeweis: `SATZ.md` in diesem Ordner (Pull Request 102). Modell und R0 sind die von `lean/SIRS/Unified/Statement.lean`, unverändert.

**Zum Prüfen genügt** `lean/SIRS/Unordered/Statement.lean`, dazu die Definitionen aus `lean/SIRS/Unified/Statement.lean`. Name des Satzes: `SIRS.Unified.Unordered.thresholdTheorem`.

## Die Aussage

Voraussetzungen (`Valid`): W irreduzibel, jedes g_ij sättigend, γ, δ > 0, ν ≥ 0. Jede Stadt ist offen mit **drei beliebigen positiven Sterberaten** oder geschlossen (alle drei 0). Zulässig, stabil und „mit Infektion“ wie bisher.

| Fall | Was Lean beweist |
|---|---|
| jeder zulässige Start | genau eine Lösung für alle t ≥ 0, sie bleibt zulässig |
| R0 ≤ 1 (Satz 1) | kein Gleichgewicht mit Infektion, der Zustand ohne Infektion ist stabil, alle Lösungen laufen dorthin |
| R0 > 1 (Satz 2) | genau ein Gleichgewicht mit Infektion, es ist **stabil**. Der Zustand ohne Infektion ist nicht stabil. Starts ohne Infektion laufen dorthin |
| R0 > 1 (Satz 3) | erfüllt jede Stadt (K) **oder** (B), läuft jede Lösung mit Infektion ins Gleichgewicht mit Infektion |

(K) ist `ConditionK`, (B) ist `ConditionB`, die Zahl ε daraus `margin`. (K) steht dort als „für jede positive Lösung τ der quadratischen Gleichung“, es gibt genau eine.

**Offen bleibt** auch in Lean: mehrere Städte, R0 > 1, und eine Stadt verletzt (K) und (B).

Ebenfalls in Lean:

| Name | Inhalt |
|---|---|
| `unified_of_unordered` | der bisherige Hauptsatz `Unified.ThresholdTheorem` ist ein Sonderfall, denn aus der Ordnung folgt (K) |
| `conditionK_of_closed` | geschlossene Städte erfüllen (K) immer |
| `conditionB_of_no_vaccination` | bei ν = 0 und μS ≤ γ + μI + δ + μR folgt (B) aus δz\* < 2 μS x\* |
| `Examples.pair_tendsto` | zwei Städte, Empfängliche sterben doppelt so schnell wie die anderen. Ordnung und (K) sind verletzt, (B) gilt, alle Verläufe laufen ins Gleichgewicht |

## Unterschiede zum Handbeweis

- **Eine Lücke im Handbeweis ist beim Formalisieren nicht aufgefallen.** Das ersetzt keine Prüfung, denn der Weg ist an einer Stelle ein anderer:
- Der Handbeweis führt Hilfsgrößen ξ und einen abklingenden Rest ω ein. Lean benutzt stattdessen eine quadratische Funktion von x, x + y und z selbst (`Quadratic.lean`), mit demselben ε. Damit ist V eine Funktion des Zustands, und ω, θ(t) und die Aussage (L) entfallen.
- Das Glied U(x) für (B) ist etwas geglättet, damit es keinen Knick hat.
- Satz 1 steht in Lean nur für sättigende g_ij. Der Handbeweis braucht dafür nur 0 ≤ g(y) ≤ y.
- Eindeutigkeit und Instabilität sind direkt bewiesen, ohne (K) (`Threshold.lean`).

**Nicht in Lean:** die Folgerung „für R0 nahe genug über 1 gilt (B) immer“, die Umkehrung bei ν = 0, Abschnitt 6 (Grenze der Methode) und der Satz für eine einzelne Stadt aus Pull Request 111, der weder (K) noch (B) braucht.

## Platz in `lean/Challenge.lean`

Die Datei hat 823 Zeilen, die Grenze ist 1000. Dazu kämen etwa 65 bis 80: vier Definitionen und eine Struktur mit Erklärung (rund 35), der Satz mit Erklärung (rund 30), einige Zeilen im Kopf. Es bliebe also Platz. Das ist aus `Statement.lean` abgezählt, nicht ausprobiert. `Challenge.lean` ist nicht geändert.

## Dateien in `lean/SIRS/Unordered/`

| Datei | Inhalt |
|---|---|
| `Statement` | Definitionen und Aussage |
| `Model` | Lösungen, R0, Existenz des Gleichgewichts (weitgehend aus `Unified` übernommen, mit den schwächeren Voraussetzungen) |
| `Quadratic` | die quadratische Funktion, Kern des Beweises |
| `CityFree`, `Extinction` | Satz 1 |
| `Scalar`, `CityEndemic` | je Stadt: Funktion nahe dem Gleichgewicht (Satz 2) und unter (B) |
| `CityWeights` | je Stadt: Funktion unter (K), Rechnung aus `Unified/City.lean` |
| `Tools`, `Network` | von den Städten zum Netz |
| `Threshold` | Eindeutigkeit, Instabilität |
| `Main`, `Example` | Zusammenbau, Sonderfälle, Beispiel |

## Wo ein Prüfer zuerst hinsehen sollte

1. `Statement.lean`: Sagt `Valid` das, was oben steht? Stimmen `margin`, `BoundB`, `ConditionB` und `ConditionK` mit (5), (B) und (K) überein? In `ConditionB` steht für F\* die Summe Σ_j W_ij g_ij(y_j\*).
2. Sind die Voraussetzungen erfüllbar, auch gemischt? Das Beispiel zeigt nur (B) in beiden Städten, ohne Impfung und ohne Sättigung.
3. Reihenfolge im Satz: Das Gleichgewicht e wird erst genannt, dann (B) an diesem e verlangt.

## Geprüft an diesem Stand, lokal, von derselben Sitzung

`check.sh build`, die Quelltextprüfung, die Axiomprüfung über alle Module und die Kernprüfung der 13 neuen Module laufen durch. Maßgeblich sind die GitHub-Prüfungen am Pull Request.
