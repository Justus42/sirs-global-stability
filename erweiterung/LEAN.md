# Geburten und Latenzzeit in Lean

Stand 22.12.2026, Claude Opus 5.6. Status: **geprüft**, Teil A mit Geburten in `pruefungen/pr-037.md`, Teil B mit Latenzzeit in `pruefungen/pr-037-latenzzeit.md`. Kein Mathematiker hat das gelesen. Neuheit ist nicht geprüft.
Der Handbeweis steht in `erweiterung/SATZ.md` (Pull Request 35, Status „behauptet“).

## A. SIRS mit Geburten und Todesfällen

**Satz** (`SIRS.Demography.thresholdTheorem` in `lean/SIRS/Demography/Main.lean`, Wortlaut in `Statement.lean`).

Modell, für jede Stadt i, mit x + y + z = 1:

```
x_i' = μ_i (1 − x_i) + δ_i z_i − x_i Σ_j W_ij y_j
y_i' = x_i Σ_j W_ij y_j − (γ_i + μ_i) y_i
z_i' = γ_i y_i − (δ_i + μ_i) z_i
```

μ_i ist Geburten- und Sterberate zugleich. Alle Neugeborenen sind empfänglich, die Krankheit tötet nicht.

Voraussetzungen, mehr nicht:

1. Endlich viele Städte, beliebig viele.
2. W ist nichtnegativ und irreduzibel (bei einer Stadt: W_11 > 0).
3. Alle γ_i > 0, alle δ_i > 0, alle μ_i ≥ 0. Alle Raten dürfen je Stadt verschieden sein.

R0 ist der Spektralradius der Matrix K mit **K_ij = W_ij / (γ_j + μ_j)**, über den komplexen Zahlen.
„Zulässig“ heißt x, y, z ≥ 0 in jeder Stadt. „Mit Infektion“ heißt y_i ≠ 0 in mindestens einer Stadt. „Krankheitsfrei“ heißt x = 1, y = z = 0 überall.

Folgerungen:

- **Immer:** Zu jedem zulässigen Start gibt es für t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
- **R0 ≤ 1, auch R0 = 1:** Es gibt kein zulässiges Gleichgewicht mit Infektion. Der krankheitsfreie Zustand ist stabil, und jede zulässige Lösung läuft dorthin.
- **R0 > 1:** Es gibt genau ein zulässiges Gleichgewicht e mit Infektion. Es ist stabil, und jede zulässige Lösung, die mit Infektion startet, läuft gegen e.
  Der krankheitsfreie Zustand ist nicht stabil. Zu ihm laufen nur die Lösungen, die ohne Infektion starten.

**„Stabil“** (`StableIn`): Zu jedem ε > 0 gibt es ein η > 0, sodass jede Lösung mit zulässigem Start, der näher als η an e liegt, für alle t ≥ 0 näher als ε an e
bleibt. Abstand ist die größte Abweichung eines y_i oder z_i. Unzulässige Starts sind nicht erfasst, wie in `stufe4/schwellensatz/LEAN.md`.

Die Aussage heißt in Lean `ThresholdLaw`. Sie ist einmal für ein beliebiges Modell s' = F(s) formuliert.

### Der Satz über V

`SIRS.Demography.exists_lyapunov_function`. Voraussetzungen: 1 bis 3 und ein zulässiges Gleichgewicht e = (x*, y*, z*) mit Infektion.

Es gibt c_i > 0, sodass die Matrix c_i x_i* W_ij y_j* gleiche Zeilen- und Spaltensummen hat. Für **jedes** solche c und

```
V = Σ_i { c_i [ G(x_i) + G(y_i) ] + c_i δ_i y_i*/(δ_i + μ_i) · G(z_i) } ,   G(q) = q − q* − q* ln(q/q*)
```

gilt auf allen Zuständen mit x_i, y_i, z_i > 0 in jeder Stadt: V ≥ 0, V' ≤ 0, und beide sind nur in e null. Jede zulässige Lösung, die mit Infektion startet, besteht für t > 0 aus
solchen Zuständen, und V' ist dort die Zeitableitung von V. Am Rand sagt der Satz nichts (in Lean ist `log 0 = 0`).

Die Formel für V' aus `SATZ.md`, Abschnitt 3, Teil A, steht in `Demography.Vdot_eq`.

### Kontrollen der Definitionen

- `Params.dx_eq`: x ist als 1 − y − z gespeichert, und seine Gleichung ist die oben genannte.
- `Params.field_of_μ_eq_zero`, `Params.R0_of_μ_eq_zero`: Für μ = 0 sind Gleichungen und R0 die aus `lean/SIRS/Model.lean`.
- `thresholdBehaviour_iff`: `ThresholdLaw` ist für das Modell ohne Geburten dasselbe wie `ThresholdBehaviour` aus Pull Request 34.

### Beweis

| Schritt | Lean, Ordner `lean/SIRS/Demography/` |
|---|---|
| Werkzeuge für beliebige Modelle: Existenz, V fällt ⇒ Konvergenz und Stabilität, Aussterben | `Fractions.lean` |
| Gleichgewichte und R0: gleich denen des Modells ohne Geburten mit Raten γ + μ und (γ + μ)(δ + μ)/γ | `Reduction.lean` (`Params.reduced`) |
| Existenz, Eindeutigkeit, Infektion sofort überall | `exists_unique_solution`, `inner_of_infected` (`Dynamics.lean`) |
| Formel für V', V' < 0 | `Vdot_eq`, `Vdot_neg` (`LyapunovV.lean`) |
| R0 ≤ 1 | `extinction_of_R0_le_one` (`Main.lean`) |

Abweichungen vom Handbeweis: Bei R0 ≤ 1 fällt statt der Summe L das Maximum von y_i/v_i und passenden Vielfachen von z_i, weil LaSalle in Mathlib fehlt. Das Gleichgewicht kommt nicht aus
einem Perron-Vektor, sondern aus dem vorhandenen Satz für das Modell ohne Geburten.

### Beispiele

In `Example.lean`: drei Städte im gerichteten Ring, W_12 = 2, W_23 = 4, W_31 = 6, sonst 0, δ = 1/100. Die Voraussetzungen sind in Lean nachgewiesen.

- `ringBirths`: γ = (1, 2, 3), μ = (1/2, 1/50, 0). R0 > 1, es gibt ein stabiles Gleichgewicht mit Infektion.
- `ringBirthsCritical`: γ = (1, 3, 6), μ = (1, 1, 0). R0 ist **genau 1**, jede zulässige Lösung läuft zum krankheitsfreien Zustand.

## B. SEIRS: Latenzzeit, mit oder ohne Geburten

**Satz** (`SIRS.Latency.thresholdTheorem` in `lean/SIRS/Latency/Main.lean`, Wortlaut in `Statement.lean`).

Modell, für jede Stadt i, mit x + a + y + z = 1. a heißt „latent“: angesteckt, aber noch nicht ansteckend.

```
x_i' = μ_i (1 − x_i) + δ_i z_i − x_i Σ_j W_ij y_j
a_i' = x_i Σ_j W_ij y_j − (α_i + μ_i) a_i
y_i' = α_i a_i − (γ_i + μ_i) y_i
z_i' = γ_i y_i − (δ_i + μ_i) z_i
```

Voraussetzungen, mehr nicht: 1 und 2 wie in A, alle α_i, γ_i, δ_i > 0, alle μ_i ≥ 0. Alle Raten dürfen je Stadt verschieden sein.

R0 ist der Spektralradius der Matrix K mit **K_ij = W_ij α_j / ((α_j + μ_j)(γ_j + μ_j))**, über den komplexen Zahlen.
„Zulässig“ heißt x, a, y, z ≥ 0 in jeder Stadt. „Mit Infektion“ heißt a_i ≠ 0 **oder** y_i ≠ 0 in mindestens einer Stadt. „Krankheitsfrei“ heißt x = 1, sonst alles 0.

Die Folgerungen sind Wort für Wort dieselben wie in A (`ThresholdLaw`), mit diesen Bedeutungen. Abstand ist die größte Abweichung eines a_i, y_i oder z_i.

### Der Satz über V

`SIRS.Latency.exists_lyapunov_function`. Voraussetzungen wie oben und ein zulässiges Gleichgewicht e = (x*, a*, y*, z*) mit Infektion.

Es gibt c_i > 0, sodass die Matrix c_i x_i* W_ij y_j* gleiche Zeilen- und Spaltensummen hat. Für **jedes** solche c hat

```
V = Σ_i c_i [ G(x_i) + G(a_i) + (α_i + μ_i + δ_i z_i*)/α_i · G(y_i) + δ_i (a_i* + y_i*)/(δ_i + μ_i) · G(z_i) ]
```

dieselben Eigenschaften wie in A, auf allen Zuständen mit x, a, y, z > 0 in jeder Stadt. Die Gewichte sind die aus `SATZ.md`: Wegen (γ + μ) y* = α a* ist
(B + D a*)/((γ + μ) y*) = c (α + μ + δ z*)/α. Die Formel für V' steht in `Latency.Vdot_eq`.

### Beweis

| Schritt | Lean, Ordner `lean/SIRS/Latency/` |
|---|---|
| Gleichgewichte und R0 aus dem Modell ohne Latenzzeit, über (a, y, z) ↦ (y, a + z) | `Reduction.lean` |
| Existenz, Eindeutigkeit, Infektion sofort überall | `Dynamics.lean` |
| Schritt 3 des Handbeweises, R > 0 außer im Gleichgewicht | `loss_pos`, die Abschätzung selbst ist `coupling_lt` (`LyapunovV.lean`) |
| Formel für V', V' < 0 | `Vdot_eq`, `Vdot_neg` (`LyapunovV.lean`) |
| R0 ≤ 1 | `extinction_of_R0_le_one` (`Main.lean`) |

Abweichungen vom Handbeweis: Fall 2 von Schritt 3 läuft über 2 ln ρ < ρ − 1/ρ statt über die Funktionen A und E. Bei R0 ≤ 1 fällt das Maximum von a_i(1 + a_i)/w_i, y_i/v_i und
passenden Vielfachen von z_i. Der Faktor 1 + a_i ist für R0 = 1 nötig, sonst kann das Maximum stehen bleiben.

### Beispiele

In `Example.lean`, derselbe Ring, α = (1/2, 1, 2), δ = 1/100:

- `ringLatent`: γ = (1, 2, 3), μ = (1/2, 1/50, 0). R0 > 1, es gibt ein stabiles Gleichgewicht mit Infektion.
- `ringLatentCritical`: γ = (2, 4, 6), μ = 0. R0 ist **genau 1**, jede zulässige Lösung läuft zum krankheitsfreien Zustand.

## Lücken

**Keine bekannt**, weder in A noch in B. Kein `sorry`, keine Zusatzannahme. `#print axioms` zeigt nur `propext`, `Classical.choice`, `Quot.sound`.
Vorhandene Definitionen und Sätze sind unverändert. In den Teilen A und B des Handbeweises ist beim Formalisieren kein Fehler aufgefallen. Teil C ist nicht formalisiert.

Prüfen: `cd lean && lake exe cache get && scripts/check.sh`
