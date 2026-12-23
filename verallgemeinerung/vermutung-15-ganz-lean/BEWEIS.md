# Vermutung 15, eine Stadt, δ > 0, κ < γ: der Beweisweg in Lean

Stand 23.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Wegweiser zu den Lean-Dateien, kein eigenständiger Beweis. `scheme.py` probiert den Weg mit Zufallszahlen aus.
Bezeichnungen wie in `verallgemeinerung/vermutung-15-ganz/SATZ.md`, Abschnitt 2 und Gleichung (2), dort auch der Ansatz für V. Einheiten: Γ = 1 und a* + y* = 1. B = 1 − κ > 0, A = ν + δ, P = R0 − 1, G = √R0, g = √s.
Neu: D = νx̂ − δẑ = 1 − Y, der Zustrom an Gesunden ist also 1 − D. θ = Ax̂/(1 + δ) = u/P.

Zu zeigen sind E₀ ≤ 0 und E₁ ≤ 0 mit einer Funktion ψ und Speicherfunktionen S₀, S₁ (`Rates.good_of_gain` in `Normal.lean`).

## ν ≥ 1 (`QuickFast.lean`)

Eine Speicherfunktion für alle R0, S = ẑ²/2 + bẑv̂ + b(ν − κ)v̂²/(2m) mit b = B/(A + m), w = bA:

−S' = −ẑ(νx̂ − δẑ − (1 − w)(x̂ + ẑ)) + w(ν − 1)/A · v̂².

Sei a = δ(ν − 1)/A.

1. **G ≤ a + ½:** ψ = u (`quick_neg`, `quick_pos`).
2. **Sonst, und R0 ≤ 2:** ψ = u/max(s, 1) (`quick_neg`, `quick_low`).
3. **In allen übrigen Fällen:** ψ = max(u/s, Λ((a' + b')u − 2)), nahe s = 0 passend fortgesetzt (`cap`), mit a' = (1 + a)/P ≤ 2, einem b' zwischen 0 und a', Λ = 2/(1 + a') (`gain_disc`).

## ν < 1 (`QuickSlow.lean`)

Zu D − θ und D + dθ gibt es eine Speicherfunktion mit −S' ≥ (D − θ)(D + dθ), wenn (`storesV_tilt`)

δ(m(1 − ν) + AB)² ≤ (1 + d) · A · (m(1 − ν)(m − B) + AB(m + κ + δ)).

Mit T = r(1 + δ)/A gilt diese Bedingung für d = ½ und für d = ⅓ + 2/(3T) (`QuickSlowBounds.lean`).

1. **Bedingung gilt für d = 0, P ≤ 1:** wie oben Fall 2, mit a = 0 und w = 1.
2. **Bedingung gilt für d = 0, P ≥ 1:** `gain_disc` mit a' = 1/P, b' = 0.
3. **Sonst, und P ≤ 1, oder P ≤ 7/6 und T ≤ 12, oder P ≤ 4/3 und T ≤ 6:** ψ = 0. Der Ansatz ist Abschnitt 5.2 in `SATZ.md`, die Ungleichungen (6) und (7) sind anders bewiesen (`QuickSlowSmall.lean`). Dass dort X ≥ 1 ist, folgt daraus, dass die Bedingung für d = 0 verletzt ist (`le_of_not_tiltBound`).
4. **In allen übrigen Fällen** (Bedingung für d = 0 verletzt und keiner der Bereiche aus 3): (D − θ)(D + dθ) mit Λ = P²/((1 + P)(P − d)) und d = ½ für P > 4/3, d = 4/9 für 7/6 < P ≤ 4/3, d = 7/18 für 1 < P ≤ 7/6 (`gain_tilt` in `QuickSlowDisc.lean`). Für s < 1 kommt wie in Abschnitt 5.1 das Glied v(u − sψ) dazu.

Die drei festen Werte von d statt des genauen machen aus vier Unbekannten drei (P, d, g). Danach haben die Polynome in passenden Variablen nur noch positive Koeffizienten.
