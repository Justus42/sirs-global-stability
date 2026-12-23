# Vermutung 15 für κ ≥ γ und δ > 0, eine Stadt, in Lean

Stand 23.12.2026, Claude Opus 5.6. Status: **behauptet**. Kein Mathematiker hat das gelesen. Neuheit: **unbekannt**.
Eine zweite Sitzung hat den Stand `5a65eb8` geprüft, Urteil „bestanden“ (`pruefungen/pr-113.md`, Pull Request 116). Die Lean-Dateien sind seitdem unverändert, in diesem Text sind die zwei Textbefunde von dort eingearbeitet.
In Lean steht die „Folgerung“ aus `SATZ.md`, Abschnitt 1, samt allem, was sie aus Pull Request 46 und 56 braucht. Der dort stehende Hinweis „nicht in Lean“ gilt für die Folgerung also nicht mehr, für Satz 2 (κ < γ) weiterhin.

## Satz

**Überholt:** Seit `verallgemeinerung/vermutung-15-ganz-lean/LEAN.md` steht an dieser Stelle `conjecture15` für α > 0, γ + μ > 0 und alle übrigen Raten ≥ 0. Der Rest dieses Textes beschreibt den Stand aus Pull Request 113.

`SIRS.VaccinatedStages.conjectureOfSlowSecondStage` in `lean/SIRS/VaccinatedStages/Main.lean`, Wortlaut in `Statement.lean`.

Modell (1) aus arXiv 2109.05122, eine Stadt, Anteile mit x + a + y + z = 1:

```
x' = μ − x(β_A a + β_I y) − (μ + ν)x + δz
a' = x(β_A a + β_I y) − (α + κ + μ)a
y' = αa − (γ + μ)y
z' = κa + γy + νx − (δ + μ)z
```

**Buchstaben im Original:** Dort heißt unser δ (Verlust der Immunität) γ, unser κ heißt δ_A und unser γ heißt δ_I.

Voraussetzungen, mehr nicht:

1. β_A, β_I, κ, γ, ν, μ ≥ 0 und α, δ, γ + μ > 0.
2. **γ ≤ κ:** Aus dem ersten Stadium genest man direkt mindestens so schnell wie aus dem zweiten.

R0 = x₀ · (β_A/(α + κ + μ) + αβ_I/((α + κ + μ)(γ + μ))) mit x₀ = (δ + μ)/(δ + μ + ν). Das ist die Formel aus dem Original.

„Zulässig“ heißt x, a, y, z ≥ 0. „Mit Infektion“ heißt a ≠ 0, oder y ≠ 0 und β_I > 0. (Bei β_I = 0 steckt das zweite Stadium niemanden an.)

Folgerungen:

- **Immer:** Zu jedem zulässigen Start gibt es für t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
- **R0 > 1, beliebig groß:** Es gibt genau ein zulässiges Gleichgewicht mit Infektion. Es ist stabil (`StableIn`, erklärt in `erweiterung/LEAN.md`), und jede zulässige Lösung, die mit Infektion startet, läuft dorthin.

Das Original vermutet die globale Stabilität für Starts im Inneren des zulässigen Bereichs. Hier sind auch Starts am Rand dabei, sofern jemand ansteckend ist.

**Nicht enthalten:**

- **κ < γ.** Vermutung 15 ist damit **nicht ganz** entschieden, auch nicht für eine Stadt.
  Dazu gehören **alle Zahlenbeispiele des Originals**: In allen sechs Bildunterschriften mit Zahlen für beide Raten ist δ_A < δ_I (0,1 und 0,15; viermal 0,125 und 0,15; 0,1 und 0,51). Über diese Beispiele sagt der Satz hier nichts.
- **δ = 0**, lebenslange Immunität.
- Mehrere Städte.
- R0 ≤ 1. Dazu sagt die Vermutung nichts, und hier steht dazu nichts.

## Beispiele

In `Example.lean`, je eines pro Fall des Beweises. Voraussetzungen und R0 > 1 sind in Lean nachgewiesen. In beiden ist β_A > γ, die hinreichende Bedingung β_A < δ_I aus Theorem 14 des Originals ist also verletzt.
**`fastVaccination` ist trotzdem kein neuer Fall:** Dort ist β_A = β_I und κ = γ, und dafür steht die globale Stabilität schon im Original, als Theorem 12, für jedes R0 > 1. `slowVaccination` fällt auch nicht unter Theorem 12, weil dort κ > γ ist.

| | β_A = β_I | α | κ | γ | δ | ν | μ | R0 |
|---|---|---|---|---|---|---|---|---|
| `fastVaccination` | 4 | 1 | 1 | 1 | 1 | 1 | 0 | 2 |
| `slowVaccination` | 10 | 1 | 2 | 1 | 1/10 | 1/10 | 1/50 | > 1 |

## Beweis

Der Weg ist der aus `SATZ.md` und `impfung/SATZ.md`. Ordner `lean/SIRS/VaccinatedStages/`:

| Schritt | Datei |
|---|---|
| Lösungen, Positivität, x fällt unter x₀ und bleibt dort | `Dynamics.lean` |
| Gleichgewicht; Übersetzung in Verhältnisse zum Gleichgewicht; Fallunterscheidung `Rates.good`; Hauptsatz | `Main.lean` |
| Gleichungen für die Verhältnisse; aus x → x* folgt der Rest | `Ratios.lean` |
| Quadratische Formen, verglichen mit dem Ruhewert | `Storage.lean` |
| Ungleichung in den Randfällen „niemand infiziert“ und „niemand immun“ | `Inequality.lean`, `EndInequality.lean` |
| Aus den Formen und der Ungleichung wird Konvergenz und Stabilität | `Passive.lean`, `Time.lean` |
| Satz 1: (α + κ)a* ≤ ν(a* + y*), das ist ν ≥ Γ, oder (γ − ν)(α + κ − ν) ≤ δ(κ − ν) | `Fast.lean` |
| Der Rest: ν < γ und δ(κ − ν) < (γ − ν)(α + κ − ν), Teil A und B aus `impfung/SATZ.md` | `Slow.lean` |

In den letzten beiden Zeilen sind die Geburten eingerechnet (κ + μ, γ + μ, ν + μ statt κ, γ, ν).

**Im Handbeweis ist beim Formalisieren kein Fehler und keine Lücke aufgefallen.** Abweichungen:

- **Teil D (Stabilität über Eigenwerte) entfällt.** Die Stabilität folgt aus derselben Funktion wie die Konvergenz.
- Statt des Satzes von LaSalle steht ein einfacheres Argument: Die Funktion fällt mindestens mit fester Geschwindigkeit, solange x von x* entfernt ist, und x ändert sich nur begrenzt schnell.
- Die Bevölkerung wird bei den Geburten nicht umgerechnet, nur die Raten.

## Platz in der Challenge-Datei

Probeweise eingesetzt in die Fassung aus Pull Request 93 (Kopf vom 23.12., 823 Zeilen), nur auf Übersetzbarkeit getestet und nicht abgelegt: Aussage samt Definitionen und kurzem Text brauchen **115 Zeilen**, zusammen **938 von 1.000**. `Solves` und `StableIn` stehen dort schon.

## Offen und Lücken

- Keine Lücke bekannt. Kein `sorry`, keine Zusatzannahme, vorhandene Definitionen und Sätze sind unverändert.

Prüfen: `cd lean && lake exe cache get && scripts/check.sh`
