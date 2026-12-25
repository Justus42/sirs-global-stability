# Netzsatz mit schwächerer Bedingung bei Todesfällen, in Lean

Stand 25.12.2026, Claude Opus 5.6 (KI). Status: **geprüft**. Lean nimmt den Beweis an, beide GitHub-Prüfungen sind grün. Eine andere Sitzung desselben KI-Modells hat ihn an Commit `b38046a` geprüft, ohne Befund am Beweis (`pruefungen/pr-252.md`, Pull Request 255). Kein Mathematiker hat ihn gelesen. Neuheit: unbekannt.

## 1. Was neu ist

Bisher durften in einer Stadt, in der die Immunität nachlässt und Empfängliche geimpft werden, Immune **gar nicht** zusätzlich sterben. Jetzt genügt: Ihre zusätzliche Sterberate ist **höchstens so hoch wie die der Infizierten, in jedem der beiden Stadien**.

| Lean (`lean/SIRS/FatalNetwork/`) | Klartext |
|---|---|
| `Params.Milder` | dZ ≤ dA und dZ ≤ dY |
| `Params.WiderB` | γ > 0, und entweder ν = 0, oder `Milder` und eine von (I₁) κ(α + κ + dA) ≤ κ(γ + dY) + αγ, (I₂⁺) κ(δ + dZ) ≤ κ(γ + dY) + αγ |
| `widerFatalTheorem` | Erfüllt jede Stadt (A), `WiderB` oder (C), dann gilt das ganze Schwellenverhalten |
| `widerExtinctionTheorem` | Ist R0 ≤ 1 und gilt in jeder Stadt ν = 0, δ = 0 oder `Milder`, dann ist der Zustand ohne Infektion stabil, und jede Lösung läuft dorthin. **Auch für γ = 0** |
| `Params.Valid.widerB_of_condB` | Die alte Bedingung (B) ist enthalten |
| `Examples.ringMilder` (`WiderExample.lean`) | Beispiel mit drei Städten und R0 > 1: Alle Voraussetzungen sind erfüllt, Stadt 2 erfüllt keine der alten Bedingungen |

Alle Raten dürfen je Stadt verschieden sein. (A): keine Todesfälle, (C): δ = 0. Die Grundannahmen sind unverändert `Params.Valid`. In den Buchstaben des Eintrags: κ = δA, γ = δI, δ = γ, dA, dY, dZ = mA, mI, mR.

`FatalTheorem` und `UnconditionalTheorem` sind unverändert.

## 2. Beweis

Eine Stadt mit ν, δ, dZ > 0 und `Milder` ist in anderen Einheiten eine Stadt mit dZ = 0. Danach gelten die alten Sätze.

**Die Zahlen f und k** (`exists_root`). (ν − f)(δ + dZ − f) ist bei f = 0 größer als δν und bei f = min(ν, dZ) kleiner. Dazwischen gibt es also f mit Gleichheit, 0 < f < dZ. Setze k = δ/(δ + dZ − f). Dann ist 0 < k < 1 und kν = ν − f.

**Umrechnen** (`Shift.lean`). Zähle die Immunen als kz. Dann gelten dieselben Gleichungen mit

| μ | ν | δ | κ | γ | dA | dY | dZ | α |
|---|---|---|---|---|---|---|---|---|
| μ + f | ν − f | δ + dZ − f | kκ | kγ | dA − f + (1 − k)κ | dY − f + (1 − k)γ | 0 | α |

Alle sind ≥ 0, denn f < dZ ≤ dA, dY. Für γ = 0 ändert sich nichts daran. Die Gesamtraten der Abgänge aus x, a, y, z bleiben gleich.

**Größe der Stadt.** Geboren werden jetzt μ(1 − p) Empfängliche und kμp Immune. Damit die Geburtenrate wieder μ + f heißt, bekommen alle Zahlen der Stadt den Faktor c = (1 + f/μ)/(1 − p + kp), und Spalte j der Ansteckungsraten wird durch c_j geteilt. Der neue Anteil geimpfter Neugeborener ist kp/(1 − p + kp). In geschlossenen Städten (μ = 0) sterben Immune nicht zusätzlich, dort ist f = 0, k = 1, c = 1.

**Was erhalten bleibt.** Die Umrechnung ist linear mit positiven Faktoren und in beide Richtungen stetig. Lösungen, erlaubte Zustände, Infektion, Gleichgewichte, Stabilität und Konvergenz übertragen sich (`Shift.conj`). Der Zustand ohne Infektion geht in den der neuen Raten über (`toShift_free`), denn das ist das einzige Gleichgewicht ohne Infektion. Die Matrix der nächsten Generation wird zu einer ähnlichen, also bleibt R0 gleich (`R0_eq`).

**Die Ungleichungen.** (I₁) und (I₂⁺) werden mit dem Faktor k zu den beiden Ungleichungen der alten Bedingung (B) für die neuen Raten.

**Unterschied zu Lemma 1** in `../todesfaelle-netz-luecken/SATZ.md`: Dort steckt der Rest in α und den Genesungsraten, hier in dA und dY. So bleiben α und die Einheit von y unverändert, und γ = 0 braucht keinen eigenen Beweis.

**Beispiel für R0 ≤ 1:** Es steht nicht im Ordner `SIRS/`, sondern im Prüfbericht (`small_ok`).

## 3. Was nicht enthalten ist

- **R0 > 1:** Städte mit Todesfällen und δ > 0, in denen (a) γ = 0 ist, oder (b) geimpft wird und dZ > dA oder dZ > dY ist, oder (c) geimpft wird und (I₁) und (I₂⁺) beide verletzt sind. Dass (b) nicht einfach wegfallen kann, zeigt `Counterexample.counterexample`, aber nur für dA = dY = 0 < dZ. Ist dZ nur größer als eine der beiden Raten, ist nichts bewiesen. Wo zwischen dZ ≤ dA, dY und dem Gegenbeispiel die Grenze liegt, ist offen.
- **R0 ≤ 1:** Städte mit ν, δ > 0 und dZ > dA oder dZ > dY. Dort ist in Lean nur bewiesen, dass es kein Gleichgewicht mit Infektion gibt.
- Die allgemeineren Bedingungen (M) und (F) und der Fall γ = 0 bei R0 > 1 aus `SATZ.md` sind nur von Hand bewiesen.

## 4. Geprüft beim Schreiben

- `#print axioms` für beide Sätze und das Beispiel: nur `propext`, `Classical.choice`, `Quot.sound`. Kein `sorry`.
- Antigravity (laut Justus mit Gemini 4 Helium) hat die Umrechnung von Hand und exakt gerechnet gegengelesen (`pruefungen/gegenlesen-antigravity-umrechnung.md`, Pull Request 250). Es bestätigt die Voraussetzung, das „+ dZ“ in (I₂⁺) mit einem Zahlenbeispiel und den Fall γ = 0. Den Lean-Beweis hat es nicht gelesen.
