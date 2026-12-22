# Das ganze Schwellenverhalten in Lean

Stand 22.12.2026, Claude Opus 5.6. Status: **geprüft** nach Abschnitt 4 des Protokolls (`pruefungen/pr-034.md`), Verfasser und Prüfer sind Claude-Modelle.
Kein Mathematiker hat das gelesen.

## Aussage

**Satz** (`SIRS.thresholdTheorem` in `lean/SIRS/Threshold/Main.lean`, Wortlaut in `Statement.lean`).

Voraussetzungen, mehr nicht:

1. Endlich viele Städte, beliebig viele.
2. W ist nichtnegativ und irreduzibel (bei einer Stadt: W_11 > 0).
3. Alle γ_i > 0 und alle δ_i > 0.

R0 ist der Spektralradius von diag(γ)^(-1) W. „Zulässig“ heißt x, y, z ≥ 0 in jeder Stadt, mit x + y + z = 1.
„Krankheitsfrei“ heißt x = 1, y = 0, z = 0 in jeder Stadt.

Folgerungen:

- **Immer:** Zu jedem zulässigen Start gibt es für t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
- **R0 ≤ 1, auch R0 = 1:** Es gibt kein endemisches Gleichgewicht. Der krankheitsfreie Zustand ist stabil, und jede zulässige Lösung läuft dorthin.
- **R0 > 1:** Es gibt genau ein endemisches Gleichgewicht e. Es ist stabil, und jede zulässige Lösung mit y(0) ≠ 0 läuft gegen e.
  Der krankheitsfreie Zustand ist nicht stabil. Zu ihm laufen nur die Lösungen mit y(0) = 0.

**„Stabil“** (`LyapunovStable`): Zu jedem ε > 0 gibt es ein η > 0, sodass jede Lösung mit zulässigem Start, der näher als η an e liegt, für alle
t ≥ 0 näher als ε an e bleibt. Abstand ist die größte Abweichung eines y_i oder z_i. x_i weicht dann höchstens um 2ε ab.
Unzulässige Starts (negative Anteile) sind nicht erfasst. Für das endemische Gleichgewicht schränkt das nichts ein, weil dort alle Anteile positiv sind und
nahe Zustände deshalb ohnehin zulässig sind. Der krankheitsfreie Zustand liegt am Rand, dort ist die Einschränkung echt.

Stabil und anziehend zusammen heißt „global asymptotisch stabil“: bei R0 ≤ 1 auf allen zulässigen Zuständen, bei R0 > 1 auf denen mit y ≠ 0.

## Der Satz über V

`SIRS.exists_lyapunov_function` in `Stability.lean`. Voraussetzungen: 1 bis 3 und ein endemisches Gleichgewicht e = (x*, y*, z*). Dann gibt es Gewichte c_i > 0,
sodass für

```
V = Σ_i c_i [ (x_i − x_i* − x_i* ln(x_i/x_i*)) + (y_i − y_i* − y_i* ln(y_i/y_i*)) + y_i* (z_i ln(z_i/z_i*) − z_i + z_i*) ]
```

auf allen Zuständen mit x_i, y_i, z_i > 0 in jeder Stadt gilt:

- V ≥ 0, und V = 0 nur in e.
- V' ≤ 0, und V' = 0 nur in e.
- Jede zulässige Lösung mit y(0) ≠ 0 besteht für t > 0 aus solchen Zuständen, und V' ist dort die Zeitableitung von V.

Für x_i = 0 oder y_i = 0 sagt der Satz nichts: Das wahre V ist dort unendlich, in Lean ist aber `log 0 = 0`. Die Formel für V' steht in
`entropyVdot_eq` (`lean/SIRS/Global/EntropyV.lean`), die Gewichte kommen aus `exists_balancing_weights`. V selbst ist unverändert das aus `stufe2/bauform/SATZ.md`.

## Was bekannt ist

Am Original nachgesehen (Gatti und Como, arXiv 2604.21065v2):

| Teil | dort |
|---|---|
| Zu jedem zulässigen Start genau eine Lösung, sie bleibt zulässig | **Lemma 1** |
| R0 ≤ 1, kein endemisches Gleichgewicht | **Corollary 1(i)** |
| R0 ≤ 1, krankheitsfreier Zustand global asymptotisch stabil, R0 = 1 eingeschlossen | **Theorem 2**, mit V = v^T diag(γ)^(-1) y und LaSalle |
| R0 > 1, krankheitsfreier Zustand instabil, Einzugsgebiet {y = 0} | **Theorem 3(i)** |
| R0 > 1, genau ein endemisches Gleichgewicht | **Corollary 1(ii)** |
| R0 > 1, endemisches Gleichgewicht lokal asymptotisch stabil | **Theorem 3(ii)**, mit der Jacobi-Matrix |
| R0 > 1, jede Lösung mit y(0) ≠ 0 läuft dorthin, **Sonderfall** W = a bᵀ mit a, b > 0 und gleicher Genesungsrate, also auch eine Stadt | **Proposition 2** |
| dasselbe für alle W und alle Raten des Modells | dort nur vermutet, hier aus `globalStabilityConjecture` (`stufe4/vermutung/LEAN.md`) |

Dieser Satz fügt also bekannte Aussagen und die schon vorhandene allgemeine Konvergenz zusammen. Ob frühere Arbeiten Teile davon enthalten, ist hier nicht neu gesucht worden.

## Beweis

**R0 ≤ 1** (`Subinvariant.lean`, `Extinction.lean`). LaSalle fehlt in Mathlib, deshalb ein anderer Weg als bei Gatti und Como.

1. Es gibt v_i > 0 mit Σ_j W_ij v_j ≤ γ_i v_i. Mathlib hat Perron-Frobenius nicht. Für r > 1 ist nach Gelfands Formel ‖A^N‖ ≤ r^N für ein N ≥ 1, mit
   A = diag(γ)^(-1) W. Dann erfüllt v = Σ_{k<N} r^(-k) A^k 1 die Ungleichung A v ≤ r v. Kompaktheit gibt den Grenzfall r = 1, Irreduzibilität gibt v > 0.
2. Sei M = max_i y_i/v_i. In einer Stadt i, in der das Maximum liegt, ist Σ_j W_ij y_j ≤ M Σ_j W_ij v_j ≤ γ_i y_i, also
   y_i' ≤ x_i γ_i y_i − γ_i y_i = −γ_i y_i (y_i + z_i). Das ist negativ, solange M > 0 ist, auch bei R0 = 1.
3. Also bleibt jede Schranke M ≤ a bestehen, und M unterschreitet jedes a > 0. Aus z_i' = γ_i y_i − δ_i z_i folgt dasselbe für z.
4. Ein endemisches Gleichgewicht wäre eine konstante Lösung, die nach 3 gegen y = 0 liefe.

**R0 > 1, e stabil** (`Stability.lean`). Auf einer kleinen Kugelschale um e ist V mindestens m > 0. Wer so nah startet, dass V < m ist, kommt nicht über die Schale, weil V nicht wächst.

**R0 > 1, krankheitsfreier Zustand nicht stabil** (`Main.lean`). Beliebig kleine Infektion in allen Städten führt nach dem Hauptsatz zu e.

| Klartext | Lean, Ordner `lean/SIRS/Threshold/` |
|---|---|
| Gesamtaussage, „stabil“, „krankheitsfrei“ | `ThresholdTheorem`, `ThresholdBehaviour`, `LyapunovStable`, `diseaseFree` (`Statement.lean`) |
| Schritt 1, Vektor v | `exists_subinvariant_vector` |
| Schritt 2 | `dy_le_of_max`, `dy_div_neg` |
| Schritt 3 | `lyapunovStable_diseaseFree`, `tendsto_diseaseFree` |
| Schritt 4 | `not_isEndemic` |
| Start ohne Infizierte | `tendsto_diseaseFree_of_y_eq_zero` |
| e stabil | `stable_of_antitone`, `Params.IsEndemic.lyapunovStable` |
| krankheitsfrei nicht stabil bei R0 > 1 | `not_lyapunovStable_diseaseFree` |

**Lücken: keine bekannt.** Kein `sorry`, keine Zusatzannahme. `#print axioms` zeigt nur `propext`, `Classical.choice`, `Quot.sound`.
Vorhandene Definitionen und Sätze sind unverändert.

## Beispiele

In `Example.lean`, jeweils drei Städte im gerichteten Ring, W_12 = 2, W_23 = 4, W_31 = 6, sonst 0, δ = 1/100 überall. Die Voraussetzungen sind in Lean nachgewiesen.

- `ringCritical`: γ = (2, 4, 6), R0 ist **genau 1** (`ringCritical_R0`). Jede zulässige Lösung läuft zum krankheitsfreien Zustand.
- `ringSlow`: γ = (1, 2, 3), R0 > 1. Es gibt ein stabiles endemisches Gleichgewicht.

Dazu `R0_le_one_iff`: R0 ≤ 1 gilt genau dann, wenn es v_i > 0 mit Σ_j W_ij v_j ≤ γ_i v_i gibt.

Prüfen: `cd lean && lake exe cache get && scripts/check.sh`
