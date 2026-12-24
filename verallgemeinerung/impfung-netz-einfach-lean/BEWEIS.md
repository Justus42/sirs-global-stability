# Städtenetze mit Impfung und zwei Stadien: der Netzsatz mit einfachen Bedingungen, wie er in Lean steht

Stand 24.12.2026, Claude Opus 5.6 (KI). Lean nimmt die Beweise an. Eine zweite Sitzung desselben KI-Modells hat den Stand `5ff6f8e` mit Aussage und Klartext verglichen und nur kleine Textbefunde gefunden (`pruefungen/netzsatz-einfach-lean.md`), sie sind hier eingearbeitet. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Neuheit: nicht gesucht.
Vorgänger: `impfung-netz-langsam-lean/BEWEIS.md` (Netzsatz unter (d) oder (e)) und `impfung-netz-schwelle-lean/BEWEIS.md` (R0 ≤ 1 und Eindeutigkeit für alle Raten). Modell und Bezeichnungen von dort: α Übergang ins zweite Stadium, κ und γ Genesung aus dem ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Geburten und Sterbefälle.

## 1. Was bewiesen ist

Aussagen: `lean/SIRS/VaccinatedNetwork/CoveredStatement.lean`. Beweise: `CoveredMain.lean` im selben Ordner.

Voraussetzungen (`Params.Valid`): endlich viele Städte, alle Raten je Stadt verschieden, α, δ, γ + μ > 0, alle übrigen Raten ≥ 0, Netz unzerlegbar. Neugeborene werden nicht geimpft. Lebenslange Immunität (δ = 0) ist also **nicht** enthalten, dafür gibt es `impfung-netz-lebenslang-lean/BEWEIS.md`.

> **`simpleThresholdTheorem`.** In jeder Stadt gelte **κ ≤ γ oder δ + ν ≤ γ**. Dann:
> - Ist R0 ≤ 1, dann stirbt die Infektion aus: Der Zustand ohne Infektion ist stabil, und jeder Verlauf läuft dorthin.
> - Ist R0 > 1, dann gibt es genau ein Gleichgewicht mit Infizierten. Es ist stabil, und jeder Verlauf läuft hinein, bei dem am Anfang noch jemand andere anstecken kann. Der Zustand ohne Infektion ist nicht stabil.

In Worten: Man genest aus dem ersten Stadium nicht schneller als aus dem zweiten, oder Immunitätsverlust und Impfung sind zusammen nicht schneller als die Genesung aus dem zweiten Stadium. Verschiedene Städte dürfen verschiedene Fälle erfüllen.

> **`coveredTheorem`, `coveredThresholdTheorem`.** Dasselbe, wenn in jeder Stadt κ ≤ γ gilt oder κ > γ und eine der beiden Bedingungen (`Params.CondA`)
> 1. δ(κ − ν) ≤ Γ(ν + μ + δ),
> 2. ν ≤ γ und δ(κ − ν) ≤ (γ − ν)(α + κ − ν).

Dabei ist Γ = (γ + μ)(α + κ + μ)/(α + γ + μ), und 1/Γ ist die mittlere Dauer der Infektion. κ, γ und ν sind in diesem Abschnitt **ohne** Geburten und Sterbefälle gemeint. Abschnitt 4 rechnet μ ein.

Bedingung 1 ist (a) aus `impfung-netz/SATZ.md`, Bedingung 2 die dritte der dort „alt“ genannten Zeilen, hier auch mit Gleichheit. Aus κ > γ und δ + ν ≤ γ folgt Bedingung 2, denn dann ist δ(κ − ν) ≤ (γ − ν)(κ − ν).

**Verhältnis zum alten Netzsatz:** (d), (e) und (e') verlangen alle κ ≤ γ und noch mehr. Der neue Satz enthält also `ratesTheorem` und `thresholdTheorem`, und von `networkTheorem` den Teil mit Bedingungen. Dessen Teil ohne Bedingungen (genau ein Verlauf zu jedem Start, bei R0 > 1 ein Gleichgewicht mit Infizierten) steht in `unconditionalTheorem`. Enthalten ist auch der ältere Satz für Netze ohne Impfung, `TwoStage.thresholdTheorem`. Das hat die Prüfung in Lean nachgewiesen.

**Nicht enthalten:** κ > γ mit so kurzer Immunität, dass weder 1 noch 2 gilt (dann ist insbesondere δ + ν > γ). Den Satz für alle Raten beschreibt `impfung-netz-alle-raten-lean/BEWEIS.md`. Für eine einzelne Stadt gab es ihn schon (`VaccinatedStages.conjecture15`).

**Beispiel in Lean** (`CoveredExample.lean`): `ringMixed`, ein Ring aus drei verschiedenen Städten mit R0 > 1. Zwei davon erfüllen weder (d) noch (e'), eine wegen κ > γ, eine wegen einer Immunität von nur 10 Tagen bei schneller Impfung.

## 2. Aufbau: eine Funktion je Stadt

Die Infektionen lassen sich wie bisher mit den Gewichten c_i über alle Städte bilanzieren. Mit B = x\*f\* (Neuinfektionen im Gleichgewicht), s = x/x\*, h(r) = r − 1 − ln r trägt eine Stadt zur Ableitung der üblichen Funktion höchstens

```
(Glieder, die sich über alle Städte aufheben) − c ( B h(1/s) + (1 − 1/s)((ν + μ)(x − x*) − δ(z − z*)) ) − c ( w x f/e + B ln(1 − w) )
```

bei, e = a/a\*, und w < 1 darf in jedem Zustand frei gewählt werden (`base_le_cut` in `Base.lean`, aus h(r) ≥ wr + ln(1 − w)).

Es genügt also, **für jede Stadt einzeln** eine Funktion E ≥ 0 zu finden, deren Ableitung höchstens so groß ist wie der Rest, mit Gleichheit nur im Gleichgewicht dieser Stadt (`Cert` in `Certificate.lean`). Dann ist das Gleichgewicht des ganzen Netzes stabil und zieht alle Verläufe an (`globallyStable_of_cert` in `Assembly.lean`). Verschiedene Städte dürfen ganz verschiedene Funktionen haben.

E darf außerdem von zwei zusätzlichen Größen t₁, t₂ je Stadt abhängen, mit t' = p(1 + σ(s − 1) − t) und Startwert 1 (`Clock.lean`). Der Beweis läuft in dem so vergrößerten Modell. Damit seine Verläufe in einer kompakten Menge bleiben, wird gezeigt: x bleibt ab t = 1 über einer festen Zahl, die nicht vom Verlauf abhängt, a bleibt wegen der fallenden Funktion von 0 weg, y und z danach auch.

## 3. Städte mit κ ≤ γ (`Reserve.lean`, `Excess.lean`, `Late.lean`, `LateCert.lean`)

Das ist der Beweis aus `impfung-netz-alle-raten/SATZ.md`, Abschnitt 4, 6 und 7, von einer anderen Sitzung geprüft (`pruefungen/pr-166.md`). Beim Übertragen ist **keine Lücke aufgefallen**. Unterschiede:

- **Schranke für s.** Der Handbeweis benutzt für ν ≤ Γ in Schritt 3, dass s ≤ R ist (R = x₀/x\*), und arbeitet auf der ω-Limesmenge. In Lean läuft der Beweis entlang der Verläufe, dort gilt s ≤ ρ erst für jedes ρ > R. Weil die Ungleichung bei s = R streng ist und dort nur Q in [0, 1] vorkommt, gilt sie aus Kompaktheit auch noch ein kleines Stück darüber (`excess_pos_slow'`).
- **Schritt 3 (ii)** ist etwas anders gerechnet: Mit j = ϑ²/(1 − ϑ) ist der Rest p/2·(ϑp − y)² + (1 − p)(y² − pϑy + p²ϑ²) + p(ϑp − y)j, und jeder Summand ist ≥ 0.
- **Q < 0** kommt aus dem alten Netzsatz (`Deficit.lean`). Dort kommt keine Bedingung an δ vor.
- t₁, t₂ werden nicht gebraucht (σ = 0), (t₁ − 1)² + (t₂ − 1)² wird addiert.

## 4. Städte mit κ > γ (`Lag.lean`, `EarlyRates.lean`, `EarlyCity.lean`, `EarlyCert.lean`)

Beide Bedingungen werden hier **mit einem gemeinsamen Beweis** behandelt. Er benutzt die Idee von `impfung-netz/SATZ.md` (Rückfluss aus der Immunität als Mittel der Vergangenheit von s), aber keine Integrale über die Vergangenheit. Der Handbeweis der dritten „alten“ Zeile (`impfung/SATZ.md`, Teil B) wird nicht benutzt. In diesem Abschnitt schließen κ, ν und g = γ + μ die Rate μ ein, und Y, Z sind die Abweichungen von y, z, geteilt durch x\*.

**Zwei Zeitskalen.** Y' = −α(X + Z) − (α + g)Y und Z' = (ν − κ)X + (g − κ)Y − (κ + δ)Z, mit X = s − 1. Für κ > g hat das zwei reelle Raten 0 < p₁ < p₂, p₁ + p₂ = α + g + κ + δ, p₁p₂ = (α + g)(Γ + δ). Folgen t₁, t₂ der Größe s mit den Raten p₁, p₂, dann ist Z = k₁(t₁ − 1) + k₂(t₂ − 1) bis auf einen Fehler, der von allein abklingt (`exists_modes`). Dieser Fehler wird durch eine quadratische Form in E aufgefangen (`quadDot_le`).

**Eine Stadt.** Zu zeigen ist eine untere Schranke für h(1/s) + (1 − 1/s)(νX − δZ)/(H(R − 1)), H = Γ(ν + δ)/(Γ + δ). Drei Bausteine (`Lag.dot_le`), jeder ist die Ableitung einer Funktion von t₁, t₂ plus etwas ≥ 0:

1. (1 − 1/s)(s − t) für ein Mittel t von s,
2. h(1/s) + (1 − 1/s)(t − 1)/(ρ − 1), solange s ≤ ρ ist,
3. (1 − 1/s)(s − t₁₂), wobei t₁₂ = (p₂t₁ − p₁t₂)/(p₂ − p₁) seinerseits t₁ mit der Rate p₂ folgt. Dahinter steckt x/y + y/z + z/x ≥ 3.

Baustein 2 darf höchstens mit Gesamtgewicht 1 benutzt werden. **Dafür braucht man die Bedingung** (`exists_lag`): Ist p₁ ≥ ν + δ, dann genügt Baustein 2 mit dem Gewicht 1 − ν/H. Bedingung 2 führt immer in diesen Fall. Sonst ist nach Bedingung 1 das nötige Gewicht höchstens δ(κ − ν)/(Hp₂) < 1, denn Hp₂ > H(Γ + δ) = Γ(ν + δ).

Ist das Gewicht kleiner als 1, bleibt Platz für ein ρ > R. Ist es genau 1, dann ist ν = 0, also x₀ = 1, und s ≤ R gilt ohnehin immer.

**Vorher numerisch geprüft:** 17.653 zufällige Ratensätze mit κ > γ zu je 50 Zuständen, keine Verletzung. Das Programm ist nicht aufgehoben, der Beweis hängt nicht davon ab.

## 5. Schwache Stellen

1. Ob Lean dasselbe sagt wie Abschnitt 1, hat noch keine andere Sitzung geprüft.
2. Die Funktion je Stadt ist nur dort definiert, wo s zwischen zwei positiven Schranken liegt. Dass jeder Verlauf irgendwann dort bleibt, steckt in `Assembly.lean` und `Clock.lean`. Das ist der ungewohnteste Teil des Beweises.
