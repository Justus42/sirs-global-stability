# Zwei ansteckende Stadien in Lean

Stand 22.12.2026, Claude Opus 5.6. Status: **geprüft** am Stand `f87e14c` (`pruefungen/pr-048.md`). Kein Mathematiker hat das gelesen. Neuheit ist nicht geprüft.
Danach kamen in den Lean-Dateien nur Kopfzeilen des Modulsystems dazu, keine Aussage und kein Beweis ist geändert.
Der Handbeweis für R0 > 1 steht in `verallgemeinerung/infektionsverlauf/SATZ.md`, Typ I (Pull Request 46, Status ebenfalls behauptet, Prüfbericht in `pruefungen/pr-046.md`, Pull Request 50).

## Satz

`SIRS.TwoStage.thresholdTheorem` in `lean/SIRS/TwoStage/Main.lean`, Wortlaut in `Statement.lean`.

Wer angesteckt wird, kommt in das erste Stadium a. Von dort geht es in das zweite Stadium y oder direkt in die Immunität z. **Beide Stadien dürfen anstecken**, jedes mit eigener
Stärke. Modell, für jede Stadt i, mit x + a + y + z = 1:

```
J_i  = x_i Σ_j ( WA_ij a_j + WI_ij y_j )
x_i' = μ_i (1 − x_i) + δ_i z_i − J_i
a_i' = J_i − (α_i + κ_i + μ_i) a_i
y_i' = α_i a_i − (γ_i + μ_i) y_i
z_i' = κ_i a_i + γ_i y_i − (δ_i + μ_i) z_i
```

μ_i ist Geburten- und Sterberate zugleich. Alle Neugeborenen sind empfänglich, die Krankheit tötet nicht.

**Was „zwei Stadien“ hier heißt:** **Jede** Infektion beginnt im ersten Stadium, und vom zweiten führt kein Weg zurück ins erste. Verläufe, bei denen ein Teil der Angesteckten gleich im zweiten Stadium
beginnt oder zwischen den Stadien hin und her wechselt, sind **nicht** erfasst.

Voraussetzungen, mehr nicht:

1. Endlich viele Städte, beliebig viele. Alle Raten dürfen je Stadt verschieden sein.
2. WA_ij ≥ 0 und WI_ij ≥ 0, sonst beliebig. Eines der beiden darf auch ganz null sein.
3. Die Matrix K (gleich unten) ist irreduzibel: Die Ansteckung kann aus jeder Stadt in jede andere gelangen (bei einer Stadt: K_11 > 0). Gleichbedeutend: WA + WI ist irreduzibel (`Params.nextGen_isIrreducible_iff`).
4. α_i, γ_i, δ_i > 0 und μ_i ≥ 0.
5. **0 ≤ κ_i ≤ γ_i**: Aus dem ersten Stadium genest man direkt höchstens so schnell wie aus dem zweiten.

K_ij ist die Zahl der Ansteckungen in i durch einen Neuinfizierten aus j, wenn alle empfänglich sind:

**K_ij = WA_ij / (α_j + κ_j + μ_j) + WI_ij α_j / ((α_j + κ_j + μ_j)(γ_j + μ_j))**. R0 ist der Spektralradius von K, über den komplexen Zahlen.

„Zulässig“ heißt x, a, y, z ≥ 0 in jeder Stadt. „Krankheitsfrei“ heißt x = 1, sonst alles 0.

**„Mit Infektion“** (`Params.infected`) heißt: In mindestens einer Stadt ist a_i ≠ 0, oder es ist y_i ≠ 0 und WI_ki > 0 für mindestens ein k. Es gibt also jemanden, der noch anstecken kann.
Der Zusatz ist nötig. Steckt das zweite Stadium einer Stadt niemanden an, dann erlischt ein Start, bei dem nur dort Menschen in y sind, auch bei R0 > 1.

Folgerungen (`ThresholdLaw`, Wort für Wort wie in `erweiterung/LEAN.md`):

- **Immer:** Zu jedem zulässigen Start gibt es für t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
- **R0 ≤ 1, auch R0 = 1:** Es gibt kein zulässiges Gleichgewicht mit Infektion. Der krankheitsfreie Zustand ist stabil, und jede zulässige Lösung läuft dorthin.
- **R0 > 1:** Es gibt genau ein zulässiges Gleichgewicht e mit Infektion. Es ist stabil, und jede zulässige Lösung, die mit Infektion startet, läuft gegen e.
  Der krankheitsfreie Zustand ist nicht stabil. Zu ihm laufen nur die Lösungen, die ohne Infektion starten.

„Stabil“ ist die Definition `StableIn`, erklärt in `erweiterung/LEAN.md`. Abstand ist die größte Abweichung eines a_i, y_i oder z_i.

### SEIRS ist der Sonderfall

`latencyTheorem_of_thresholdTheorem` (`Example.lean`): Der vorhandene Satz mit Latenzzeit (`Latency.ThresholdTheorem`) folgt mit WA = 0 und κ = 0. Gleichungen, R0 und „mit Infektion“ stimmen
dann überein. Das ist in Lean gezeigt.

## Der Satz über V

`SIRS.TwoStage.exists_lyapunov_function`. Voraussetzungen wie oben und ein zulässiges Gleichgewicht e = (x*, a*, y*, z*) mit Infektion. Abkürzungen je Stadt: M = a* + y*, G(q) = q − q* − q* ln(q/q*) und

```
θ = α (γ − κ)(γ + μ) / [ (α + γ + μ)(κ(γ + μ) + γα) ] ,      0 ≤ θ < 1,  θ = 0 genau bei κ = γ
```

Es gibt c_i > 0, sodass die Matrix c_i x_i* (WA_ij a_j* + WI_ij y_j*) gleiche Zeilen- und Spaltensummen hat. Für **jedes** solche c und

```
V = Σ_i { c_i [ G(x_i) + G(a_i) ]
        + [ Σ_j c_j x_j* WI_ji y_i* + c_i δ_i z_i* (θ_i M_i + η_i) ] / (α_i a_i*) · G(y_i)
        + c_i δ_i M_i/(δ_i + μ_i) · G(z_i)
        + c_i a_i*/(1 − θ_i) · [ ln( (1 − θ_i) y_i/y_i* + θ_i a_i/a_i* ) − (1 − θ_i) ln(y_i/y_i*) − θ_i ln(a_i/a_i*) ] }
```

gilt auf allen Zuständen mit x, a, y, z > 0 in jeder Stadt: V ≥ 0, V' ≤ 0, und beide sind nur in e null. Jede zulässige Lösung, die mit Infektion startet, besteht für t > 0 aus
solchen Zuständen, und V' ist dort die Zeitableitung von V. Am Rand sagt der Satz nichts (in Lean ist `log 0 = 0`).

**η_i** (`extra`) ist null, außer wenn κ_i = γ_i ist **und** das zweite Stadium der Stadt niemanden ansteckt. Dann ist η_i = a_i* M_i/64. Der Zahlenwert ist nicht optimiert, jeder kleinere positive ginge auch
(letzteres nur von Hand gesehen, nicht in Lean).

Die Formel für V' steht in `TwoStage.Vdot_eq`.

## Beweis

| Schritt | Lean, Ordner `lean/SIRS/TwoStage/` |
|---|---|
| Gleichgewichte und R0 aus dem Modell mit einem Stadium, über (a, y, z) ↦ (a, y + z) und W = WA + WI α/(γ + μ) | `Reduction.lean` |
| Existenz, Eindeutigkeit, Infektion sofort überall | `Dynamics.lean` |
| Schritt 3 des Handbeweises, die Ungleichung E > 0 | `coupling_lt`, `cityLoss_pos` (`OneCity.lean`) |
| Das Logarithmusglied gegen das Glied B h(j/ε) | `kernel_ge` (`OneCity.lean`), `infectionLoss_add_mixLoss_ge` (`LyapunovV.lean`) |
| Der Fall κ = γ ohne Ansteckung aus y | `slack_pos` (`OneCity.lean`) |
| Formel für V', V' < 0 | `Vdot_eq`, `Vdot_neg` (`LyapunovV.lean`) |
| R0 ≤ 1 | `extinction_of_R0_le_one` (`Main.lean`) |

**Bedingung (K)** aus `erweiterung/SATZ.md` kommt nirgends vor. Der Handbeweis stützte sich in Schritt 3 auf Teile jenes Beweises. In Lean ist die Ungleichung neu und ohne (K) bewiesen.

Abweichungen vom Handbeweis:

- **Positivität** ist ein eigener, vollständiger Schritt (`inner_of_infected`). Im Handbeweis ist sie nur knapp begründet (Befund 3 des Prüfberichts).
- **Kein LaSalle.** Im Handbeweis kommt y in V nicht vor, wenn κ = γ ist und das zweite Stadium niemanden ansteckt. V' kann dann auch außerhalb des Gleichgewichts null sein. Hier sorgt η dafür, dass V' < 0 ist.
- Die Abschätzung des Logarithmusglieds geht Summand für Summand, nicht über das Mittel j/ε. Die Konkavität des Logarithmus wird dort nicht gebraucht.
- Im Fall T > 0 läuft E > 0 über 2 ln(1 + t) < 1 + t − 1/(1 + t).
- **R0 ≤ 1 fehlt im Handbeweis** und ist hier dazugekommen. Es fällt das Maximum von a_i(1 + a_i)/v_i, y_i/w_i und passenden Vielfachen von z_i. Die Bedingung κ ≤ γ wird dort nicht benutzt, steht aber in den
  Voraussetzungen des Satzes.

## Beispiele

In `Example.lean`: drei Städte im gerichteten Ring, W_12 = 2, W_23 = 4, W_31 = 6, sonst 0, δ = 1/100. Die Voraussetzungen sind in Lean nachgewiesen.

- `ringBoth`: WA = WI = W, α = (1/2, 1, 2), κ = (1/2, 1, 1), γ = (1, 1, 3), μ = (1/2, 1/50, 0). R0 > 1, es gibt ein stabiles Gleichgewicht mit Infektion.
- `ringFirstOnly`: WA = W, WI = 0, α = (1, 1, 2), κ = γ = (1, 3, 4), μ = 0. R0 ist **genau 1**, jede zulässige Lösung läuft zum krankheitsfreien Zustand.

## Gegenbeispiel: Mit drei Stadien gilt der Satz nicht mehr allgemein

`lean/SIRS/TwoStage/ThreeStages.lean`, Zeile 1 der Tabelle in Abschnitt 5 von `infektionsverlauf/SATZ.md`. Eine Stadt, keine Geburten, drei Stadien nacheinander, nur das erste steckt an:

```
I₁' = β x I₁ − r₁ I₁,   I₂' = r₁ I₁ − r₂ I₂,   I₃' = r₂ I₂ − r₃ I₃,   z' = r₃ I₃ − δ z,   x = 1 − I₁ − I₂ − I₃ − z
β = 321,  r₁ = 300,  r₂ = r₃ = δ = 1,   R0 = β/r₁ = 321/300 > 1
```

- `eq_endemic`, `endemic_equilibrium`: Es gibt genau ein Gleichgewicht mit Infektion, (I₁, I₂, I₃, z) = (7, 2100, 2100, 2100)/96407.
- **`not_stable`: Es ist nicht stabil** (im Sinn von `StableIn`). Beliebig nah daran starten Lösungen, die sich bis auf einen festen Abstand entfernen.
- `not_thresholdLaw`: `ThresholdLaw` ist für diese Raten also falsch.

Beweis: Eine quadratische Form mit ganzen Zahlen wächst nahe am Gleichgewicht mindestens wie e^(t/100) (`growing_le`). Eigenwerte kommen nicht vor.

**Nicht gezeigt:** dass fast kein Verlauf ins Gleichgewicht läuft, dass überhaupt einer nicht dorthin läuft, und dass es dauerhaft schwingt. Dass viele Stadien Schwingungen erzeugen, ist bekannt, das
Gegenbeispiel ist nicht als neu anzusehen (`infektionsverlauf/SATZ.md`, Abschnitt 8).

## Lücken

**Keine bekannt.** Kein `sorry`, keine Zusatzannahme. `#print axioms` zeigt nur `propext`, `Classical.choice`, `Quot.sound`. Vorhandene Definitionen und Sätze sind unverändert.
In Schritt 1 bis 3 und 5 des Handbeweises ist für Typ I beim Formalisieren kein Fehler aufgefallen. Typ II und die Folgerung für κ > γ sind nicht formalisiert,
vom Gegenbeispiel nur die Instabilität in einem Fall.

Prüfen: `cd lean && lake exe cache get && scripts/check.sh`
