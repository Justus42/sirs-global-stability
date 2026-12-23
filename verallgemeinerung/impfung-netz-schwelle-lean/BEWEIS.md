# Städtenetze mit Impfung und zwei Stadien: die Schwelle R0 = 1, wie sie in Lean steht

Stand 23.12.2026, Claude Opus 5.6 (KI). Lean nimmt die Beweise an. Eine zweite Sitzung desselben KI-Modells hat den Stand `8406a56` mit Aussage und Klartext verglichen und nur kleine Textbefunde gefunden (`pruefungen/pr-165.md`), sie sind hier eingearbeitet. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Neuheit: nicht gesucht.
Ergänzt den Netzsatz (`verallgemeinerung/impfung-netz-langsam-lean/BEWEIS.md`), der nur R0 > 1 behandelt. Modell und Bezeichnungen von dort.

## 1. Was bewiesen ist

Zielaussagen: `lean/SIRS/VaccinatedNetwork/ThresholdStatement.lean`. Beweise: `Threshold.lean` im selben Ordner.

Voraussetzungen für beides (`Params.Valid`): endlich viele Städte, alle Raten je Stadt verschieden, α, δ, γ + μ > 0, alle übrigen Raten ≥ 0, Netz unzerlegbar. Neugeborene werden nicht geimpft.

> **`unconditionalTheorem`, für alle Raten.** Zu jedem erlaubten Start gibt es genau einen Verlauf.
> - Ist **R0 ≤ 1**, dann gibt es kein Gleichgewicht mit Infizierten, der Zustand ohne Infektion ist stabil, und **jeder** Verlauf läuft dorthin.
> - Ist **R0 > 1**, dann ist der Zustand ohne Infektion nicht stabil, Verläufe ohne Infizierte laufen dorthin, und es gibt **genau ein** Gleichgewicht mit Infizierten.

> **`thresholdTheorem`.** Erfüllt jede Stadt (d) oder (e'), dann gilt das ganze Schwellenverhalten (`ThresholdLaw`): zusätzlich ist bei R0 > 1 das Gleichgewicht mit Infizierten stabil, und jeder Verlauf läuft hinein, bei dem am Anfang noch jemand andere anstecken kann (`TwoStage.Params.infected`).

**Nicht enthalten:** Ob bei R0 > 1 auch ohne (d), (e) oder (e') jeder solche Verlauf ins Gleichgewicht läuft. Das sagt `unconditionalTheorem` ausdrücklich nicht. Es steht inzwischen in `everyNetworkTheorem`, siehe `impfung-netz-alle-raten-lean/BEWEIS.md`.

Zustand ohne Infektion heißt hier: a = y = 0, und wegen der Impfung ist der Anteil ν/(δ + μ + ν) immun (`Params.diseaseFree`).

**Beispiele in Lean** (`ThresholdExample.lean`), beides Ringe aus drei Städten: `ringRare` mit R0 ≤ 1, wo man aus dem ersten Stadium schneller genest als aus dem zweiten und keine der Bedingungen gilt. `ringSlow` mit R0 > 1 und (d).

## 2. Der Handbeweis für R0 ≤ 1

`verallgemeinerung/impfung/SATZ.md`, Teil C (Schritt 5), kritisch gelesen: **keine Lücke gefunden.** Er zeigt, dass die Infektion ausstirbt und die Empfänglichen gegen X gehen, also die ganze Konvergenz. Dass der Zustand ohne Infektion auch stabil ist, steht dort nur als Bemerkung ohne ausgeführten Beweis. Neu gegenüber dem Handbeweis ist in Lean also nur die Stabilität. Lean beweist beides, auf einem anderen Weg.

## 3. Der Beweis in Lean für R0 ≤ 1 (`Extinction.lean`)

κ, γ, ν ohne μ. X der Anteil der Empfänglichen ohne Infektion, r = α + κ + μ, g = γ + μ, A = δ + μ + ν, D = x − X, f die Ansteckungskraft. Dann kommt z nicht mehr vor:

```
D' = −A D − δ(a + y) − x f ,     a' = x f − r a ,     y' = α a − g y .
```

Wegen R0 ≤ 1 gibt es v_i > 0 mit X_i Σ_j (W^A_ij v_j + W^I_ij w_j) ≤ r_i v_i, w = αv/g (`exists_subinvariant_vector`, schon vorhanden). Setze je Stadt η = δ/A ≤ 1, c = η/2, K = 4/(ηv), dazu k > 0 mit k(δ(v + w) + rv) < A. Behauptung: Die größte der Zahlen

```
a_i(1 + c_i a_i)/v_i ,     y_i/w_i ,     K_i(D_i + η_i a_i) ,     −k_i D_i
```

fällt, solange sie positiv ist. Sei m > 0 die größte. Dann ist a ≤ vm und y ≤ wm in jeder Stadt, also X f ≤ r v m.

- **Erste am größten:** Aus K(D + ηa) ≤ m folgt D ≤ η(a(1 + ca)/4 − a) ≤ −ca. Also ist X·x·f ≤ (X − ca)·r a(1 + ca) < X·r a, denn X ≤ 1. Das heißt a' < 0.
- **Zweite:** αa(1 + ca) ≤ αvm = gy, also αa < gy (für a = 0 klar, weil y > 0 ist).
- **Dritte:** (D + ηa)' = −A(D + ηa) − δy − (1 − η)x f − ηra < 0, denn Aη = δ.
- **Vierte:** Es ist D < 0, also x f ≤ X f ≤ r v m, und −AD = Am/k ist größer als δ(v + w)m + r v m.

Alle vier sind nur dann in jeder Stadt ≤ 0, wenn a = y = D = 0 ist. Der vorhandene Satz `extinction` macht daraus Stabilität und Konvergenz. Derselbe Beweis gilt bei jedem R0 für Verläufe ohne Infizierte, denn dort ist f = 0 und bleibt es (`no_infection`).

## 4. R0 > 1, für alle Raten (`Threshold.lean`)

**Eindeutigkeit** (`isEndemic_unique`): a ist das Gleichgewicht des Modells mit einem Stadium ohne Impfung aus `Equilibrium.lean`, und dort ist es eindeutig. a bestimmt y, x und z.

**Nicht stabil** (`not_stable_diseaseFree`): Sei `*` das Gleichgewicht mit Infizierten. Wegen x_i* < X_i gibt es θ > 0 und eine Umgebung des Zustands ohne Infektion, in der (1 − θ)x_i > x_i* für alle i gilt. Sei m > 0 die kleinste der Zahlen a_i/a_i* und y_i/((1 − θ)y_i*).

- Liegt sie bei a_i, dann ist f_i ≥ m(1 − θ)f_i*, also x_i f_i > m x_i* f_i* = r a_i.
- Liegt sie bei y_i, dann ist αa_i ≥ m αa_i* = m g y_i* > g y_i.

Die kleinste Zahl wächst also, solange der Verlauf in der Umgebung bleibt, und zwar auf kompakten Mengen mit fester Mindestrate. Sie müsste jede Schranke überschreiten, aber a ≤ 1. Also verlässt jeder Verlauf, der dort mit a_i = b a_i*, y_i = b y_i* startet, die Umgebung, wie klein b > 0 auch ist.

Die Bedingungen (d), (e), (e') kommen in Abschnitt 3 und 4 nirgends vor.
