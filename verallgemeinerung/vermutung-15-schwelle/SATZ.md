# Vermutung 15, eine Stadt: R0 bis zu einer Schwelle, auch bei langer Immunität

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand, nicht in Lean. Ein Prüfer aus einer anderen Sitzung hat den Stand `452d364` gelesen, der Beweis
bestand (Pull Request 80, `pruefungen/vermutung-15-schwelle.md`). Danach sind seine Befunde eingearbeitet, darunter die Startbedingung bei β_I = 0. Diese Änderungen hat er nicht gelesen. Kein Mathematiker hat das gelesen. Neuheit ist **nicht** gesichert.
Rechnungen in Gleitkomma sind Hinweise, keine Belege. Modell und Bezeichnungen: `verallgemeinerung/vermutung-15/SATZ.md` („Vorarbeit“), Abschnitte 2 und 3.

## 1. Antwort

A = μ + ν + δ, r = α + κ + μ, g = γ + μ, T = (α + κ + μ + δ + δα/g)/A, G = 1 + (α + κ − ν)/g. Voraussetzungen: α, δ, g > 0, alle übrigen Raten ≥ 0.

**Satz.** Ist ν < α + κ + γ + μ (gleichwertig G > 0) und

**1 < R0 ≤ 1 + T/(T + G),**

dann läuft jeder Verlauf mit Infizierten in das Gleichgewicht, und dieses ist stabil. „Mit Infizierten“ heißt a(0) + y(0) > 0, bei β_I = 0 a(0) > 0
(sonst gibt es dort keine Ansteckung, und die Infektion verschwindet). Das gilt für jede Aufteilung der Ansteckung auf β_A und β_I und in beiden Lücken.

Die Grenze liegt immer zwischen 1 und 2. Bei ausgewürfelten Raten mit oft langer Immunität lag sie in der Hälfte der Fälle über 1,52, in 5 % unter 1,29. **Sind α, κ und γ > 0 fest und gehen δ, ν und μ gegen 0
(lange Immunität, langsame Impfung, wenig Geburten), so geht T → ∞ bei beschränktem G, die Grenze also gegen 2.**

**Nachtrag:** Für κ ≥ γ ist die Vermutung inzwischen ganz behauptet, für κ < γ in weiteren Teilbereichen. Was heute offen ist, steht in `STAND.md`. Der nächste Absatz und Abschnitt 4 geben den Stand vorher wieder.

**Oberhalb der Grenze offen**, soweit die Sätze in PR 56 (`verallgemeinerung/impfung/`), in der Vorarbeit und in `vermutung-15-rest/` nicht greifen. Für κ < γ passt dort numerisch **eine einzige ausgeschriebene Funktion in allen 6.790 Ratensätzen** (Abschnitt 3).
Würde das bewiesen, wäre die Vermutung für κ < γ und ν < α + κ + γ + μ vollständig bestätigt.

## 2. Beweis

**Schritt 1, Mischen.** Sei q der Anteil des zweiten Stadiums, B = ra*, V₀ = 𝒢(a) + (qB/(αa*)) 𝒢(y) mit 𝒢(w) = w − w* − w* ln(w/w*) (in der Vorarbeit G genannt, hier ist G die Zahl aus Abschnitt 1). Nach der Vorarbeit ist V₀'/B = σε + qW = (1 − q)σε + q(σε + W). Eine quadratische Form S in û = x + a − x* − a* und ŷ = y − y* hat
längs des Modells eine Ableitung, die q nicht enthält, denn û' = −Aû + (A − r − δ)â − δŷ und ŷ' = αâ − gŷ. Es genügen also zwei Formen S₀, S₁ und ein c > 0 mit

- S₀' + Bσε ≤ −c(û² + ŷ² + â²),
- S₁' + B(σε + W) < 0 außerhalb des Gleichgewichts.

Dann ist V = V₀ + (1 − q)S₀ + qS₁ außerhalb des Gleichgewichts streng fallend. **S₀ gibt es für alle Raten:** Das ist der Satz der Vorarbeit für q = 0, (F) lautet dort Re H > 0. Die Vorarbeit verlangt β_A > 0. Hier stört β_A = 0 nicht: H enthält β_A nicht, und dann ist q = 1,
S₀ hat also Gewicht 0. Neu ist nur S₁.

**Schritt 2, die Form S₁.** Mit w = v/e − 1 > −1 ist

(1)   σε + W = σv̂ + N,   N = −σw − w²/(1 + w).

Sei τ = x*/a* und S₁ = (k/2)û² + pûŷ + (n/2)ŷ² mit

k = B/((T + G) A x* a*),   p = k(r + δ − A)/α,   n = (k/g)[A(TG + 1)g²/α² − δ(r + δ − A)/α].

Dann gilt **exakt** (`symbolic.py`)

(2)   −S₁' = B(σv̂ + Q),   Q = [ (τσ + ε − v̂)² + TG v̂² ] / (τ(T + G)).

Zu zeigen ist also N < Q außerhalb des Gleichgewichts. Aus R0 = X₀/x* mit X₀ = (μ + δ)/A und a* = A(X₀ − x*)/(r + δ + δα/g) folgt τ = T/(R0 − 1). Die Voraussetzung an R0 heißt **τ ≥ T + G**.

**Schritt 3, N < Q.** Wegen ε − v̂ = −ew ist (T + G)τQ = (τσ − ew)² + TG v̂².

- *σw ≥ 0:* N ≤ 0 ≤ Q. Gleichheit überall verlangt w = 0, dann τσ = 0 und v̂ = 0 (hier wird TG > 0 benutzt), also das Gleichgewicht.
- *σ > 0, w = −ψ < 0:* N = σψ − ψ²/(1 − ψ) < σψ − ψ² ≤ σ²/4. Andererseits (T + G)τQ ≥ (τσ + eψ)² > τ²σ², also Q > τσ²/(T + G) ≥ σ².
- *σ = −b < 0, w > 0:* Es ist 0 < b ≤ 1. Das Maximum von bw − w²/(1 + w) über w ist (1 − √(1 − b))² ≤ b² (bei b = 1 als Supremum), also N ≤ b². Andererseits (T + G)τQ ≥ (τb + ew)² > τ²b², also Q > τb²/(T + G) ≥ b².

**Schritt 4, Schluss.** Wie in der Vorarbeit, Schritt 5: Unter der Startbedingung aus Abschnitt 1 werden a und y sofort positiv. Der Zustandsraum ist beschränkt, V ist dort nach unten beschränkt und wächst bei a → 0 über alle Grenzen, bei q > 0 auch bei y → 0. Bei q = 0 hält y' = αa − gy
auch y von 0 fern. Nach LaSalle geht jeder Verlauf ins Gleichgewicht. Stabilität: Gäbe es einen anderen Zustand mit V ≤ V(x*), so fiele V von dort unter V(x*) und könnte nicht gegen V(x*) gehen. Also hat V in x* ein strenges Minimum. ∎

**Nachgerechnet** (`theorem.py`, nur der neue Teil q = 1): 20.178 Ratensätze, kein Verstoß, auch genau auf der Grenze. Kontrolle: Bei zwanzigfachem R0 − 1 scheitert dieselbe Funktion in 11.194 Fällen.

## 3. Oberhalb der Grenze: Hinweis für κ < γ

`above.py` benutzt (Geburten in die übrigen Raten eingerechnet, z der Anteil der Immunen, M = a* + y*, b = B/M, t = min(γ/r, 1), D = δz*)

V = 𝒢(x) + V₀ + (B/((1 − t)r)) [ln((1 − t)v + te) − (1 − t) ln v − t ln e] + k𝒢(z),   k = D/max(b, (δ + b)z*).

Das ist die Bauform mit eigenem Term 𝒢(x). Ergebnis für κ < γ, 0 ≤ ν < α + κ + γ und R0 ab der Grenze, für q = 0 und q = 1 und damit für jedes q: **0 Verstöße bei 6.790 Ratensätzen**, davon 3.345 mit ν > κ, je zur Hälfte mit verlängerter Immunität.
Kontrollen: k/3 scheitert in 59 %, dieselbe Funktion nahe R0 = 1 in 8 %. Die beiden Funktionen ergänzen sich also: unten die quadratische, oben die logarithmische.

**Was zum Beweis fehlt.** Der Teil ohne ρ = v/e lässt sich als Summe von Termen −h(·) mit h(t) = t − 1 − ln t schreiben (Bauform aus `verallgemeinerung/hauptsatz/`). Übrig bleibt der Rest, der entsteht, weil die beiden Stadien verschieden schnell genesen:
ein in ρ fast linearer Term, dem nur Terme mit dem Faktor B gegenüberstehen. Bei γ ≫ α und kleinem a* reicht eine einfache Abschätzung nicht, dort muss R0 über der Grenze wirklich eingehen. Eine solche Abschätzung habe ich nicht.

## 4. Was offen bleibt

Überholt, aktueller Stand in `STAND.md`. Insbesondere ist der Punkt κ > γ inzwischen behauptet (`verallgemeinerung/vermutung-15-passivitaet/SATZ.md`).

- **κ < γ:** R0 über der Grenze (siehe Abschnitt 3), und ν ≥ α + κ + γ + μ für jedes R0, soweit q nicht klein ist. Für ν ≤ κ < γ ist die Vermutung schon in PR 56 behauptet.
- **κ > γ:** R0 über der Grenze außerhalb von (B) in `vermutung-15-rest/` und außerhalb der Bedingung in PR 56 (ν < γ und δ(κ − ν) < (γ − ν)(α + κ − ν)). Dazu ν ≥ α + κ + γ + μ für jedes R0, soweit q nicht klein ist. Die Funktion aus Abschnitt 3 passt dort nicht (bei q = 0 meist Verstöße).
- Kein Gegenbeispiel gefunden (Suchen in den beiden anderen Ordnern).

**Schwachstellen.** Zuerst zu lesen: Schritt 1 (dass S₀ und S₁ gemischt werden dürfen) und Schritt 3. Der Satz stützt sich auf den Satz der Vorarbeit bei q = 0.
