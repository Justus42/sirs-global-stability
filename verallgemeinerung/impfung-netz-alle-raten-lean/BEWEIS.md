# Städtenetze mit Impfung und zwei Stadien: der Netzsatz ohne Bedingung an die Raten, wie er in Lean steht

Stand 24.12.2026, Claude Opus 5.6 (KI). Lean nimmt die Beweise an. Eine zweite Sitzung desselben KI-Modells hat den Stand `f2943a0` mit Aussage und Klartext verglichen und nur kleine Textbefunde gefunden (`pruefungen/netzsatz-ohne-bedingungen-lean.md`), sie sind hier eingearbeitet. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Neuheit: siehe Abschnitt 2.
Grundlage: der Handbeweis `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md` am Stand `ab65384` (Prüfbericht `pruefungen/netz-kappa-gross.md`), hier **[K]**. Außerdem die drei Vorgänger in Lean: `impfung-netz-schwelle-lean/`, `impfung-netz-einfach-lean/` und `impfung-netz-lebenslang-lean/BEWEIS.md`.

## 1. Was bewiesen ist

Aussage: `EveryNetworkTheorem` in `lean/SIRS/VaccinatedNetwork/GeneralStatement.lean`. Beweis: `everyNetworkTheorem` in `GeneralMain.lean` im selben Ordner.

Modell je Stadt, mit x Empfänglichen, a und y Infizierten im ersten und zweiten Stadium, z Immunen und der Ansteckungskraft f aus allen Städten:

```
x' = μ(1 − x) + δz − νx − x f ,   a' = x f − (α + κ + μ) a ,   y' = α a − (γ + μ) y ,   z' = κ a + γ y + νx − (δ + μ) z .
```

α Übergang ins zweite Stadium, κ und γ Genesung aus dem ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Geburten und Sterbefälle.

Voraussetzungen (`Params.Basic`), und mehr nicht: endlich viele Städte, alle Raten je Stadt verschieden, **α > 0, γ + μ > 0, δ + μ > 0**, alle übrigen Raten ≥ 0, Netz unzerlegbar. Neugeborene werden nicht geimpft.

- **Ansteckung:** f_i = Σ_j (W^A_ij a_j + W^I_ij y_j). W^A_ij ist die Rate, mit der Infizierte im ersten Stadium aus Stadt j Menschen in Stadt i anstecken, W^I_ij dasselbe für das zweite Stadium.
- **Unzerlegbar** meint die Summe W^A + W^I: Von jeder Stadt kann die Infektion in jede andere gelangen, direkt oder über Zwischenstädte. Jede Matrix für sich muss das nicht erfüllen, es darf auch nur ein Stadium anstecken. Bei einer einzigen Stadt heißt es, dass mindestens eine der beiden Ansteckungsraten positiv ist.
- **Erlaubter Start:** In jeder Stadt sind x, a, y und z ≥ 0 mit Summe 1.
- **R0** (`Params.nextGen` und `Params.R0` in `Statement.lean`) ist der Spektralradius, also der größte Betrag eines Eigenwerts, der Matrix

```
K_ij = X_i ( W^A_ij / (α_j + κ_j + μ_j)  +  W^I_ij α_j / ((α_j + κ_j + μ_j)(γ_j + μ_j)) ) ,      X_i = (δ_i + μ_i)/(δ_i + μ_i + ν_i) .
```

  X_i ist der Anteil der Empfänglichen in Stadt i ohne Infektion. K_ij zählt, wie viele Menschen in Stadt i ein frisch Infizierter aus Stadt j im Mittel ansteckt, wenn sonst niemand infiziert ist. Die Dauer der Stadien gehört deshalb zur ansteckenden Stadt j.

> **`everyNetworkTheorem`.** Zu jedem erlaubten Start gibt es genau einen Verlauf, und:
> - Ist **R0 ≤ 1**, dann stirbt die Infektion aus: Der Zustand ohne Infektion ist stabil, und jeder Verlauf läuft dorthin.
> - Ist **R0 > 1**, dann gibt es genau ein Gleichgewicht mit Infizierten. Es ist stabil, und jeder Verlauf läuft hinein, bei dem am Anfang noch jemand andere anstecken kann. Der Zustand ohne Infektion ist nicht stabil.

Die Bedingungen κ ≤ γ, δ + ν ≤ γ, δ = 0 und `Params.CondA` der älteren Sätze sind damit für den Netzsatz überflüssig. `everyNetworkTheorem` hat dieselbe Folgerung wie `lifelongThresholdTheorem`, `coveredLifelongTheorem`, `simpleThresholdTheorem`, `coveredThresholdTheorem` und `thresholdTheorem`, mit weniger Voraussetzungen, enthält diese also. Der Prüfer hat in Lean ausgeführt, dass auch `ratesTheorem`, `networkTheorem` und `unconditionalTheorem` daraus folgen, ebenso Vermutung 15 aus arXiv 2109.05122 für eine Stadt (α > 0, γ + μ > 0, übrige Raten ≥ 0).

**Was nicht enthalten ist:**

- Städte ohne Geburten **und** ohne Immunitätsverlust (δ = μ = 0). Dort kommen nie neue Empfängliche nach.
- α = 0, also Städte, in denen niemand ins zweite Stadium kommt.
- Netze, die in getrennte oder nur einseitig verbundene Teile zerfallen.
- Zusätzliche Sterblichkeit durch die Krankheit, Impfung der Neugeborenen, Reisende, die selbst den Ort wechseln, Raten, die sich mit der Zeit ändern (Jahreszeiten).
- Wie schnell das Gleichgewicht erreicht wird. Vorher können Wellen kommen.

**Wie viel der neue Fall praktisch ausmacht:** Neu gegenüber den Vorgängern sind nur Städte mit κ > γ, δ > 0, δ(κ − ν) > Γ(ν + μ + δ) und, falls ν ≤ γ ist, δ(κ − ν) > (γ − ν)(α + κ − ν). Γ = (γ + μ)(α + κ + μ)/(α + γ + μ), und 1/Γ ist die mittlere Dauer der Infektion. Aus diesen Bedingungen folgt δ + ν > γ, die Immunität hält also nur kurz, oder es wird sehr schnell geimpft. Der Gewinn ist vor allem, dass der Satz keine Fallunterscheidung mehr braucht.

**Beispiel in Lean** (`GeneralExample.lean`): `ringEvery`, ein Ring aus drei verschiedenen Städten mit R0 > 1. In einer hält die Immunität lebenslang, in einer nur 4 Tage bei κ > γ, in einer wird schnell geimpft. Die zweite Stadt erfüllt keine der älteren Bedingungen (`ringEvery_not_covered`). Die Raten sind gewählt, damit der neue Fall vorkommt, sie beschreiben keine bestimmte Krankheit.

## 2. Was schon bekannt war

**Netze.** Dasselbe Modell mit α, κ, γ, δ **gleich in allen Gruppen** (Ansteckung, μ und ν dürfen verschieden sein) behandeln Ottaviano, Sensi, Sottile, arXiv 2202.02993v2. Diese Teile sind **nicht neu** und müssen zitiert werden:

| Dort | Aussage |
|---|---|
| Theorem 5 | R0 < 1: Aussterben, für jede Dauer der Immunität |
| Theorem 6 | R0 ≤ 1: Aussterben, ohne Impfung |
| Theorem 9 | genau ein Gleichgewicht mit Infizierten im Inneren, und zwar genau dann, wenn R0 > 1 ist |
| Theorem 14 | R0 > 1, lebenslange Immunität (δ = 0): dieses Gleichgewicht ist global stabil |
| Theorem 15 | R0 > 1, κ = γ, Immunität lässt nach: ebenso, wenn in jeder Gruppe (μ + ν)x\* ≥ δz\* und γ > ν gilt |

Darüber hinaus gehen hier: verschiedene Raten in jeder Stadt, κ ≠ γ bei nachlassender Immunität, Theorem 15 ohne die Zusatzbedingungen, R0 = 1 mit Impfung und Starts am Rand. Ob das anderswo steht, sagt `literatur/2026-12-23_vermutung-15-netz-langsame-impfung.md`, Abschnitt 8: In einer begrenzten Suche bis zum 23.12.2026 wurde kein solcher Satz gefunden. Offen ist dort, wie weit sich das mit Fan u. a. 2018 und Thieme 1983 (SEIRS in Gruppen) überschneidet, deren Bedingungen nicht nachgelesen sind.

**Zur R0-Formel dort, mit Vorsicht:** Gedruckt stehen in 2202.02993v2 (Lemma 2 und Formel für M₁) α + δ_A + μ und δ_I + μ mit dem Index i der angesteckten Gruppe. Aus der Rechnung F V⁻¹ im selben Beweis ergibt sich nach unserem Verständnis der Index j der ansteckenden Gruppe, wie oben. Bei gleichem μ in allen Gruppen ist beides dasselbe, sonst können die Werte auf verschiedenen Seiten von 1 liegen (Beispiele im Prüfbericht, Abschnitt 4). Bestätigt haben das weitere KI-Sitzungen dieses Projekts, ChatGPT (Dot) mit eigener Rechnung (`pruefungen/gegenlesen-dot-netzsatz.md`) und die fremde Lean-Datei in atlas-lean 41738, die denselben Index setzt. Von einer Prüfung durch einen Menschen wissen wir nichts. Wer die Sätze zitiert, sollte dazusagen, welches R0 gemeint ist.

**Eine Stadt.** Vermutung 15 haben andere vor diesem Repo öffentlich bewiesen, nach eigener Angabe vollständig in Lean. Im GitHub-Repo `lefttosolve-bio/left-to-solve-biology` liegen drei Beweise, alle etwa eine Woche älter als die ersten Lean-Commits hier (23.12.2026):

| Konto | Lean-Beweis vom | Fundstelle |
|---|---|---|
| 0thomas | 15.12.2026 | Commit `51fa2e1` im Fork, Aussage in Pull Request 1133 |
| bigdog69-lab | 16.12.2026 | Commit `59e1e76` im Fork, Aussage in Pull Request 989 |
| CaseyRDolan | 16.12.2026 | Pull Request 769, Commits `1efa156` und `e24d06d`, der Handbeweis dazu vom 15.12.2026 |

Die Voraussetzungen unterscheiden sich leicht. Wir haben die Dateien gelesen, aber nicht übersetzt und nicht nachgeprüft (Literaturbericht, Abschnitt 8.3). Eine Fassung für mehrere Städte wurde dort nicht gefunden.

## 3. Aufbau

Nach `impfung-netz-einfach-lean/BEWEIS.md`, Abschnitt 2, genügt für jede Stadt eine eigene Funktion (`Cert`), und `globallyStable_of_cert` setzt sie zusammen. Je Stadt gilt immer einer dieser Fälle:

| Fall | Funktion |
|---|---|
| δ = 0 | `exists_permanentCert` |
| δ > 0, κ ≤ γ | `exists_lateCert` |
| δ > 0, κ > γ, `Params.CondA` | `exists_earlyCert` |
| **δ > 0, κ > γ, `Params.CondA` gilt nicht** | **`exists_restCert`, neu** |

R0 ≤ 1, Eindeutigkeit und Existenz stehen schon in `Threshold.lean` und werden nur benutzt.

## 4. Die neue Stadt

Einheiten wie in [K], Abschnitt 3: Γ = 1, a\* + y\* = 1, Geburten in κ, γ, ν eingerechnet. Was von der Voraussetzung gebraucht wird, steht in `Units.Rest` (`RestCity.lean`):

```
ν < κ ,   1 < κ ,   (γ − ν)(1/a* − ν) < δ(κ − ν) ,        1/a* = α + κ .
```

Das folgt aus „κ > γ und nicht `Params.CondA`“ (`Params.Basic.units_rest`). Die erste Zeile von `CondA` gibt ν < κ, die zweite die letzte Ungleichung, wenn ν ≤ γ ist. Für ν > γ ist deren linke Seite negativ.

Bezeichnungen wie in [K], Abschnitt 4: Δ = κ − ν, m = γ/a\*, λ = κ − 1, b = 1 + n, θ = n/b, ζ = z/z\*, v = y/y\*, s = x/x\*, c₀ = λ/(Δℓ), h(q) = q − 1 − ln q.

1. **Wahl von η** (`exists_eta`): Zwischenwertsatz auf [0, m/(δΔ)], wie in [K], aber ohne durch E zu teilen. Dann muss man E > 0 nicht vorher für alle η wissen, es folgt am Ende aus der Gleichung für η.
2. **Speicherfunktion:** A₁S₁(ζ) + A₂S₂(M) mit M = 1 + β − c₀(v − 1) + c₀ηb(ζ − 1), beide als Stammfunktionen (`exists_primitive`), S₁ zur Steigung `slope`, S₂ zu 1 − (1 + β)/M.
3. **0 < s < M** auf dem ganzen erlaubten Gebiet, aus z > 0 und κa + γy > 0.
4. **Zerlegung** ([K], Formel (7)): Die Ungleichung der Stadt ist

```
F = 𝒦 + n Φ + c₀(ν + δ)/(E M) · Z² ,        Z = v − 1 − ηb(ζ − 1) .
```

   Das ist dieselbe Zerlegung wie dort, mit b(1 − θ) = 1 und bθ = n ausmultipliziert. Der Faktor vor dem Quadrat kommt aus der Gleichung E n c₀ − (1 + θβ)δ(ν − 1) = ν + δ (`hR` im Beweis).
5. **Kern:** 𝒦 ≥ 0, null nur für s = ζ = 1, und Φ ≥ 0 (`Kernel.lean`). F = 0 gibt also s = ζ = 1 und Z = 0, daraus v = 1. Das ist das Gleichgewicht der Stadt.

`RestCert.lean` überträgt das auf das Modell. Eine Schranke für x wird für die Ungleichung nicht gebraucht, und der Logarithmus-Term mit dem frei wählbaren w auch nicht (w = 0).

## 5. Der Kern 𝒦 ≥ 0, kürzer als im Handbeweis

β > 0, ζ > 0, 0 < s ≤ M, χ² wie in [K]. [K] wählt zuerst das ungünstigste M und untersucht dann viele Fälle. In Lean bleibt M stehen.

**ζ ≥ 1** (`KernelOne.lean`). Mit p = 1/ζ, t = s/ζ, m = M/ζ hängt der Ausdruck von p nur noch über −ln p und ein lineares Glied ab. Für m ≥ 1 + β wird p mit −ln p ≥ 1 − p beseitigt, für m ≤ 1 + β mit derselben Ungleichung für p(1 + β)/m. Übrig bleiben Ungleichungen in t und einer weiteren Zahl, die alle aus ln q ≥ 1 − 1/q, ln t ≥ 2(t − 1)/(t + 1) und ln 3 > 1 folgen.

**ζ < 1** (`KernelTwo.lean`). Setze w = M/(1 + β). Bei festem s, ζ, w ist der Ausdruck

- für β ≤ 1 **affin in β**,
- für β ≥ 1 **affin in 1/β**.

Eine affine Funktion ist zwischen zwei Stellen mit positivem Wert positiv. Es genügen also β = 1, β = 0, β = ∞ und der Rand M = s:

- **β = 0** (`zero_nonneg`) und **β = ∞** (`infinity_pos`): quadratische Ergänzung in w.
- **Rand M = s** (`boundary_small`, `boundary_large`): läuft auf Y < ln(2 + ζ) hinaus, Y = χ²ζ (`Y_lt_log`). Das ist die engste Stelle des ganzen Beweises, der Abstand wird nur etwa 0,008. Lean rechnet dort mit bewiesenen Schranken für ln 2,54, keine Gleitkommazahlen.
- **β = 1** (`one_pos_all`): Für s ≤ 2ζ direkt (`one_pos_near`). Für 2ζ ≤ s ≤ M ist der Ausdruck konkav in s, also genügen s = 2ζ und s = M.

Der **zweite Kern** Φ ≥ 0 (`vacc_small`, `vacc_large`) ist wie in [K], Abschnitt 6.

## 6. Unterschiede zum Handbeweis

| Stelle | [K] | Lean |
|---|---|---|
| Fälle je Stadt | fünf | vier, weil `Params.CondA` die Zeilen mit ν ≥ κ und mit schwacher Impfung zusammen abdeckt |
| Gleichheit δ(κ − ν) = (γ − ν)(α + κ − ν) | eigener Beweis (Abschnitt 7) | gehört schon zu `Params.CondA`, kommt hier nicht vor |
| 𝒦 ≥ 0 | zuerst das ungünstigste M, dann sieben Schritte | Abschnitt 5 |
| Schluss auf Konvergenz | Grenzverläufe | V fällt überall streng, vorhandener Satz genügt |
| Stabilität | Linearisierung | folgt aus V |

Beim Übertragen von [K] ist keine Lücke aufgefallen.

## 7. Schwache Stellen

1. Prüfer und Verfasser sind dasselbe KI-Modell. Wer selbst vergleichen will, ob Lean dasselbe sagt wie Abschnitt 1, braucht `GeneralStatement.lean`, `ThresholdLaw` (`SIRS/Demography/Statement.lean`), das Modell in `Statement.lean` und `Params.diseaseFree` in `ThresholdStatement.lean`.
2. Mit κ = γ = ν = 0 wird in einer Stadt niemand immun, dort ist z\* = 0. Das Gleichgewicht liegt dann am Rand und nicht im Inneren.
3. Dass es zu jedem Start genau einen Verlauf gibt, ist für Verläufe bewiesen, die für alle t ≥ 0 definiert sind.
