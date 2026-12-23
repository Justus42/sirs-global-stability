# Vermutung 15, eine Stadt, in Lean: α > 0, γ + μ > 0, alle übrigen Raten ≥ 0

Stand 23.12.2026, Claude Opus 5.6 (KI). Status: **geprüft** nach Abschnitt 4 des Protokolls. Eine zweite Sitzung hat den Stand `5b843d3` geprüft, Urteil „bestanden“ (`pruefungen/pr-125.md`, Pull Request 130). Danach sind nur ihre Textbefunde eingearbeitet, Aussage und Beweis sind unverändert. Beide GitHub-Prüfungen sind am geprüften und am gemergten Stand grün. Kein Mathematiker hat das gelesen. Neuheit: **unbekannt**.

## Satz

`SIRS.VaccinatedStages.conjecture15` in `lean/SIRS/VaccinatedStages/Main.lean`, Wortlaut in `Statement.lean`. Eine einzige Aussage für alle Fälle, die die Voraussetzungen unten zulassen. Sie ersetzt `conjectureOfSlowSecondStage` aus Pull Request 113, das darin enthalten ist.

Modell (1) aus arXiv 2109.05122, eine Stadt, Anteile mit x + a + y + z = 1:

```
x' = μ − x(β_A a + β_I y) − (μ + ν)x + δz
a' = x(β_A a + β_I y) − (α + κ + μ)a
y' = αa − (γ + μ)y
z' = κa + γy + νx − (δ + μ)z
```

**Buchstaben im Original:** Dort heißt unser δ (Verlust der Immunität) γ, unser κ heißt δ_A und unser γ heißt δ_I.

**Voraussetzungen, mehr nicht:** α > 0, γ + μ > 0, alle übrigen Raten ≥ 0.

- **Das Original nennt für die Raten keine Vorzeichen.** „≥ 0“ ist unsere Lesart.
- α > 0 und γ + μ > 0 nehmen nichts weg, was die Vermutung meint: Bei α = 0 kommt niemand ins zweite Stadium, das Original verlangt aber I* > 0. Bei γ + μ = 0 teilt die Formel für R0 durch null.

R0 = x₀ · (β_A/(α + κ + μ) + αβ_I/((α + κ + μ)(γ + μ))) mit x₀ = (δ + μ)/(δ + μ + ν). Das ist die Formel aus dem Original.
Lean setzt x/0 = 0. Bei δ = μ = ν = 0 ist R0 dort also 0, und der Satz sagt nur etwas über Existenz und Eindeutigkeit der Lösungen.

„Zulässig“ heißt x, a, y, z ≥ 0 und x + a + y + z = 1. „Mit Infektion“ heißt a ≠ 0, oder y ≠ 0 und β_I > 0. (Bei β_I = 0 steckt das zweite Stadium niemanden an.)

**Folgerungen:**

- **Immer:** Zu jedem zulässigen Start gibt es für t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
- **R0 > 1, beliebig groß:** Es gibt genau ein zulässiges Gleichgewicht mit Infektion. Es ist stabil (`StableIn`, erklärt in `erweiterung/LEAN.md`), und jede zulässige Lösung, die mit Infektion startet, läuft dorthin.

Das Original vermutet die globale Stabilität für Starts im Inneren des zulässigen Bereichs. Hier sind auch Starts am Rand dabei, sofern jemand ansteckend ist.

**Randfall, in dem das Original ungenau ist:** Bei κ = γ = ν = 0 und μ > 0 wird niemand immun, also ist z* = 0. Das Gleichgewicht liegt dann auf dem Rand und nicht im Inneren, anders als Lemma 7 und 9 des Originals sagen. Der Satz hier gilt auch dort. Dass das Gleichgewicht sonst (κ + γ + ν > 0) im Inneren liegt, sagt `conjecture15` nicht. Es ist in der eigenen Fassung des Prüfers mitbewiesen (`pruefungen/code/pr-125/eigene_fassung.lean.txt`).

**Nicht enthalten:** mehrere Städte, und das Langzeitverhalten bei R0 ≤ 1 (dazu sagt die Vermutung nichts). Existenz und Eindeutigkeit der Lösungen gelten für jedes R0.

## Beispiele

In `Example.lean`, je eines pro Fall des Beweises. Voraussetzungen und R0 > 1 sind in Lean nachgewiesen, in allen ist β_A > γ, die hinreichende Bedingung β_A < δ_I aus Theorem 14 des Originals ist also verletzt.
Nicht jedes Beispiel ist ein neuer Fall: `fastVaccination` fällt unter Theorem 12 des Originals, und lebenslange Immunität (`lifelong`) behandelt dort Theorem 11.

| | β_A = β_I | α | κ | γ | δ | ν | μ |
|---|---|---|---|---|---|---|---|
| `fastVaccination` | 4 | 1 | 1 | 1 | 1 | 1 | 0 |
| `slowVaccination` | 10 | 1 | 2 | 1 | 1/10 | 1/10 | 1/50 |
| `quickFast` | 4 | 1 | 0 | 2 | 1 | 1 | 0 |
| `quickSlow` | 4 | 1 | 0 | 2 | 1 | 0 | 1/50 |
| `lifelong` | 4 | 1 | 1/2 | 2 | 0 | 1/100 | 1/50 |

## Beweis

Ordner `lean/SIRS/VaccinatedStages/`. κ, γ, ν sind darin schon mit den Geburten gemeint, Γ ist die mittlere Genesungsrate.

| Fall oder Schritt | Datei |
|---|---|
| Lösungen, Positivität, x fällt unter x₀ | `Dynamics.lean` |
| Gleichgewicht, Übersetzung in Verhältnisse, Fallunterscheidung `Rates.good`, Hauptsatz | `Main.lean` |
| Gemeinsames Lemma: aus zwei Ungleichungen zwischen Zahlen folgen Konvergenz und Stabilität | `Storage.lean`, `Ratios.lean`, `Passive.lean`, `Time.lean`; bequeme Einheiten: `Normal.lean` |
| δ = 0 | `Lifelong.lean` |
| δ > 0, κ ≥ γ (Pull Request 113) | `Inequality.lean`, `EndInequality.lean`, `Fast.lean`, `Slow.lean` |
| δ > 0, κ < γ, ν ≥ Γ | `Quick.lean`, `Disc.lean`, `QuickFast.lean` |
| δ > 0, κ < γ, ν < Γ | `Quick.lean`, `Disc.lean`, `QuickSlowStorage.lean`, `QuickSlowBounds.lean`, `QuickSlowSmall.lean`, `QuickSlowDisc.lean`, `QuickSlow.lean` |

Für κ < γ ist der Beweis **nicht** der aus `vermutung-15-ganz/SATZ.md`, sondern ein kürzerer Weg mit denselben Bausteinen, siehe `BEWEIS.md`. In jenem Handbeweis ist mir kein Fehler aufgefallen, ich habe ihn aber nicht Schritt für Schritt nachvollzogen. Der alte Fall κ < γ, ν ≤ κ (Pull Request 56) wird nicht gebraucht.

Die Programme aus `vermutung-15-ganz/` gehen in den Lean-Beweis nicht ein. Wo ein Polynom positiv sein muss, steht die ausmultiplizierte Form mit lauter positiven Koeffizienten im Beweis, und Lean rechnet sie nach. Gefunden habe ich diese Formen mit einem Programm, die Suche ist nicht Teil des Beweises.

## Lücken

Keine bekannt. Kein `sorry`, kein `native_decide`, Axiome nur `propext`, `Classical.choice`, `Quot.sound`. Definitionen und Sätze außerhalb dieses Ordners sind unverändert.

**Zuerst angreifen:** ob `Statement.lean` die Vermutung richtig wiedergibt. Den Beweis prüft Lean, die Aussage nicht.

Prüfen: `cd lean && lake exe cache get && scripts/check.sh`
