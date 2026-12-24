# Der Netzsatz mit Todesfällen, wie er in Lean steht

Stand 24.12.2026, Claude Opus 5.6 (KI). Lean nimmt die Beweise an. Die Aussage und den Lean-Beweis haben andere Sitzungen desselben KI-Modells geprüft, die an ihnen nicht beteiligt waren. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Neuheit: hier nicht untersucht.

Grundlage sind die Handbeweise

- **[T]** `verallgemeinerung/todesfaelle-netz/SATZ.md`: Bedingungen (A), (B), (C),
- **[D]** `verallgemeinerung/todesfaelle-netz-schnelle-genesung/SATZ.md`: der zweite Teil von (B) (erklärt unter der Tabelle in Abschnitt 1),
- **[P]** `verallgemeinerung/netzsatz-reisende/TODESFAELLE.md`: geimpfte Neugeborene.

## 1. Was bewiesen ist

Aussagen: `FatalTheorem` und `UnconditionalTheorem` in `lean/SIRS/FatalNetwork/Statement.lean`. Beweise: `fatalTheorem` und `unconditionalTheorem` in `Main.lean` im selben Ordner.

Modell je Stadt, F die Ansteckungskraft aus allen Städten:

```
x' = μ(1 − p) − μx + δz − νx − xF                a' = xF − (α + κ + μ + dA) a
y' = αa − (γ + μ + dY) y                         z' = μp + κa + γy + νx − (δ + μ + dZ) z
```

Neu gegenüber `everyNetworkTheorem` sind die zusätzlichen Sterberaten dA, dY, dZ und der Anteil p der geimpften Neugeborenen. Die Größe einer Stadt darf sich deshalb ändern. Gemessen wird in Einheiten der Größe, die die Stadt ohne zusätzliche Todesfälle hätte. Die Ansteckung hängt von der **Zahl** der Infizierten ab, nicht von ihrem Anteil.

Voraussetzungen (`Params.Valid`): endlich viele Städte, α > 0, γ + μ > 0, δ + μ(1 − p) > 0, übrige Raten ≥ 0, 0 ≤ p ≤ 1, Netz unzerlegbar, in Städten ohne Geburten keine zusätzlichen Todesfälle. Dazu muss **jede Stadt eine** dieser Bedingungen erfüllen, verschiedene Städte dürfen verschiedene erfüllen:

| | |
|---|---|
| (A) | dA = dY = dZ = 0 |
| (B) | γ > 0, und entweder ν = 0, oder dZ = 0 und eine der Ungleichungen κ(α + κ + dA) ≤ κ(γ + dY) + αγ, κδ ≤ κ(γ + dY) + αγ |
| (C) | δ = 0 |

Der Beweis teilt (B) nach der ersten Ungleichung, κ(α + κ + dA) ≤ κ(γ + dY) + αγ. **Erster Teil von (B):** Sie gilt. **Zweiter Teil von (B):** Sie ist verletzt. Dann ist ν = 0, oder es gilt dZ = 0 und die zweite Ungleichung.

> **`fatalTheorem`.** Zu jedem erlaubten Start gibt es genau einen Verlauf, und er bleibt erlaubt.
> - Ist R0 ≤ 1, dann ist der Zustand ohne Infektion stabil, und jeder Verlauf läuft dorthin.
> - Ist R0 > 1, dann gibt es genau ein Gleichgewicht mit Infizierten. Es ist stabil, und jeder Verlauf läuft hinein, bei dem am Anfang noch jemand andere anstecken kann. Der Zustand ohne Infektion ist nicht stabil.

**`unconditionalTheorem`** braucht (A), (B), (C) nicht: genau ein Verlauf je Start; bei R0 > 1 genau ein Gleichgewicht mit Infizierten, und der Zustand ohne Infektion ist nicht stabil; bei R0 ≤ 1 keines, und die Infektion stirbt aus, wenn in jeder Stadt ν = 0, dZ = 0 oder δ = 0 ist. Ob das Gleichgewicht bei R0 > 1 stabil ist und ob alle Verläufe mit Infektion hineinlaufen, sagt dieser Satz nicht.

**Der frühere Netzsatz ist ein Sonderfall:** `FatalTheorem.everyNetworkTheorem` in `SpecialCase.lean` leitet `EveryNetworkTheorem` allein aus der Aussage `FatalTheorem` her (dA = dY = dZ = p = 0).

**Beispiel** (`Example.lean`): `ringFatal`, ein Ring aus drei verschiedenen Städten mit R0 > 1. In jeder sterben Menschen an der Krankheit, die Hälfte der Neugeborenen ist geimpft, und die Städte erfüllen (C) und beide Teile von (B). Die Raten beschreiben keine bestimmte Krankheit.

**Nicht enthalten**, jeweils nur für Städte mit Todesfällen und nachlassender Immunität: γ = 0; Impfung nach der Geburt zusammen mit dZ > 0; Impfung nach der Geburt, wenn beide Ungleichungen in (B) verletzt sind. Außerdem fehlen Reisende, Jahreszeiten und eine Aussage zum Tempo.

## 2. Aufbau

| Teil | Dateien in `lean/SIRS/FatalNetwork/` |
|---|---|
| Aussage | `Statement` |
| Eine Stadt, Fälle (A), erster Teil von (B), (C) | `City`, `Plain*`, `End*`, `Slope`, `Envelope`, `Death*`, `CityMain` |
| Eine Stadt, zweiter Teil von (B) | `FastRecovery/` |
| Schnittstelle zwischen Stadt und Netz | `Interface` (`City.Good`) |
| Modell mit p = 0: Verläufe, Schranken, Gleichgewicht | `Net`, `NetFree`, `NetPos`, `NetEquilibrium` |
| R0 ≤ 1 | `NetExtinction` |
| R0 > 1: die Infektion bleibt | `NetPersistence` |
| R0 > 1: Funktion des Netzes, Stabilität, Konvergenz | `NetLyapunov`, `NetStable`, `NetConverge` |
| Geimpfte Neugeborene | `Transfer`, `Newborn` |
| Zusammensetzen | `Main`, `SpecialCase`, `Example` |

**`City.Good`** ist alles, was das Netz von einer Stadt wissen muss: eine Funktion U auf einem Gebiet, das jeder Verlauf irgendwann betritt, mit der Ungleichung der Stadt und einer Aussage über den Gleichheitsfall. Wer eine weitere Bedingung an die Raten ergänzen will, muss nur `City.Good` für sie beweisen.

## 3. Der Netzteil

1. **Funktion.** W = Σ c_i J_i (Anteil_i + U_i) + Σ k_i Y_i h(y_i/Y_i) mit h(q) = q − 1 − ln q und Gewichten aus der Ansteckungsmatrix. W steigt nie (`energy_decr`). Bleibt W gleich, dann gilt in jeder Stadt x = X (in geschlossenen Städten auch z = Z) oder a = A.
2. **Eintritt ins Gebiet** (`eventually_base`). Dass Immune irgendwann da sind und die Größe irgendwann höchstens 1 ist, folgt so: Sonst ginge in dieser Stadt y gegen 0, dann a, dann die Infektion im ganzen Netz. Das ist bei R0 > 1 ausgeschlossen.
3. **Die Infektion bleibt** (`exists_leaves`). Nahe am Zustand ohne Infektion wachsen untere Schranken der Form ε e^{λt} A_i und (1 − θ) ε e^{λt} Y_i. A und Y stammen aus dem Gleichgewicht mit Infektion. Das braucht keine der Bedingungen (A) bis (C) und keine wachsende gewichtete Summe.
4. **Stabilität** (`stable_ext`). W hält x und a nahe am Gleichgewicht, y, z und die Hilfsgrößen folgen über lineare Gleichungen.
5. **Konvergenz** (`tendsto_endemic`). W hält jedes a von 0 fern (`exists_a_lower`). Also bleibt der Verlauf in einem kompakten Teil des Gebiets, und es gibt einen Grenzverlauf mit konstantem W (`exists_limit_solution`). Dieser läuft ins Gleichgewicht (`tendsto_of_tight`), also kommt auch der ursprüngliche Verlauf ihm beliebig nahe. Mit der Stabilität bleibt er dort.

**R0 ≤ 1.** Eine gewichtete Summe der Infizierten plus Vielfache von Funktionen, die den Überschuss an Empfänglichen messen (`exists_excess`), steigt nie. Der Gleichheitsfall geht wieder über Grenzverläufe.

**Geimpfte Neugeborene.** Mit zm = μp/e, σ = 1 − p(μ + dZ)/e, e = δ + μ + dZ und x = σx̃, a = σã, y = σỹ, z = σz̃ + zm entsteht das Modell mit p = 0 und Ansteckungsraten W_ij σ_j. R0 bleibt gleich, weil die Matrizen ähnlich sind. Nur z̃ darf etwas kleiner als 0 starten. Deshalb rechnet der ganze Netzteil mit z ≥ −ζ statt z ≥ 0.

## 4. Unterschiede zu den Handbeweisen

| Stelle | Handbeweis | Lean |
|---|---|---|
| Nicht stabil bei R0 > 1 | nur über das Einlaufen ins Gleichgewicht begründet | eigenes Argument ohne Bedingungen, Abschnitt 3, Punkt 3 |
| Grenzverläufe | Grenzmengen | ein einzelner Grenzverlauf genügt |
| (A) | Verweis auf die früheren Netzsätze | die Stadtungleichungen von dort neu gefasst, auch für Größen nahe 1 |

Eine Lücke in den Handbeweisen hat sich beim Übertragen nicht gezeigt.
