# Vermutung 15, eine Stadt, κ < γ: kürzerer Beweisweg für Lean

Stand 23.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**, Zwischenstand. Numerisch geprüft mit `scheme.py`, Lean-Beweis in Arbeit.
Bezeichnungen wie in Pull Request 117 (`verallgemeinerung/vermutung-15-ganz/SATZ.md`, Abschnitt 2). Neu: D̃ = νx̂ − δẑ = 1 − Y, M̂ = −x̂ − ẑ, v̂ = v − 1, G = √R0.

**ν ≥ 1.** Es ist ẑ' = D̃ + κM̂ + Bv̂ und v̂' = m(M̂ − v̂). Mit S = (δ/ν)ẑ²/2 + eẑv̂ + bv̂²/(2m), y = δκ + νme, C = δB/ν − e(A + m), β = C + e(ν − 1), b = β + eB gilt exakt

−S' = (1/ν)(D̃ − νx̂)(D̃ + (y/δ²)(D̃ − Ax̂)) + Cx̂v̂ + βv̂².

Sei A₀ = ν(1 + δ)/A.
- G ≤ A₀ − 1: ψ = u, Gewicht 1/ℓ. C = 0 für P ≤ 4A₀ − 1, sonst C = ½min(1, δ/ν). Für u < 0 und ρ > 1 ist M̂ ≤ v̂, für ρ ≤ 1 fällt das Glied −uω − ω²/ρ weg. Für u > 0 genügt sρ + 1/ρ ≥ 2g.
- P ≤ 1: C = 0, Gewicht 1/ℓ, ψ = u für u < 0, ψ = max(u/s, ψ_v) für u > 0.
- sonst: C = 0, Λ = 2/(1 + a), a = A₀/P, ψ = max(u/s, ψ_v).

**ν < 1.** Form (D̃ − hx̂)(D̃ + dhx̂) mit d = max(0, β̂ − 1).
- d = 0: wie oben mit a = 1/P, b = 0.
- d > 0, P ≤ min(1,3; 1 + 7/(4T)): ψ = 0 (Pull Request 117, Abschnitt 5.2). Gilt auch für ν ≤ κ.
- d > 0, sonst: Λ = 1/((1 + a)(1 − d/P)) (dort 5.1). Gilt auch für ν ≤ κ.
