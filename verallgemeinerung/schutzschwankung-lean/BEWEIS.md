# Beweisweg für Lean

Stand 27.12.2026, Claude Opus 5.6 (KI). In Lean vollständig ausgeführt (`lean/SIRS/ProtectionSpread/`). Eine andere Sitzung hat den Beweis geprüft, bestanden (`../../pruefungen/pr-395.md`). Status **geprüft**: Der volle GitHub-Lauf zu PR 410, der diesen Beweis enthält, ist grün, gemergt als `0082185`. Der Weg weicht an zwei Stellen von `../schutzverlauf-verstaerkung/SATZ.md` ab, damit er in Lean kürzer wird: Abschnitt 1 ganz, Abschnitt 2 Schritte 2 bis 5.

| Lean-Datei | Inhalt | Hier |
|---|---|---|
| `Statement.lean` | die sieben Aussagen | |
| `Variation.lean` | `second_moment`: aus der Sinusbedingung folgt E ζ² ≥ π²T²/8 | Abschnitt 1 |
| `Sharp.lean` | die Verteilung, bei der Gleichheit gilt | Abschnitt 1 |
| `Protection.lean` | Eigenschaften von Q, `exists_protected` | Abschnitt 2, Schritt 2 |
| `Transform.lean` | Schwingungen P̂_n (`tr`), Faltung ist gliedweise Multiplikation (`ev_mulOp`) | Abschnitt 2 |
| `Infectivity.lean` | `exists_kernel`: Grundverlauf ℓ und Verstellfunktion r₊ | Abschnitt 2, Schritte 2 bis 4 |
| `Sequence.lean` | der Raum V = ℓ¹(ℤ, ℂ) | Abschnitt 2, Schritt 5 |
| `Solve.lean` | `exists_wave`: Lösung der Gleichung in V, reell | Abschnitt 2, Schritt 5 |
| `Wave.lean` | `hasWave`: aus der Lösung wird eine Welle des Modells | Abschnitt 2, Schritte 1 und 6 |
| `Gamma.lean` | Mittel, zweites Moment und Sinusmittel der Gammaverteilung | Abschnitt 3 |
| `Main.lean` | alle sieben Aussagen zusammengesetzt | |

Bezeichnungen: ζ mit Verteilung μ, T = E ζ, s(ω) = E sin(ωζ), c(ω) = E cos(ωζ), Q(a) = P(ζ > a).

## 1. `LeastVariation`

Sei s(ω) ≥ 0 für alle ω > 0, L > 0, ω_n = nπ/L. Alle Summen laufen über ungerade n ≥ 1.

1. Für 0 ≤ r < 1 und jedes θ ist Σ rⁿ sin(nθ)/n = Im artanh(re^{iθ}) ≤ π/4, denn (1+z)/(1−z) hat für |z| < 1 positiven Realteil. Mit θ = πζ/L und Erwartungswert: Σ rⁿ s(ω_n)/n ≤ π/4. Alle Summanden sind ≥ 0, also gilt für jede endliche Teilsumme und r → 1 auch Σ s(ω_n)/n ≤ π/4.
2. Also Σ s(ω_n)/n³ ≤ Σ s(ω_n)/n ≤ π/4.
3. Sei C(z) = (8L²/π³) Σ sin(ω_n z)/n³. Das ist z(L−z) auf [0, L], ungerade und 2L-periodisch. Für alle z ≥ 0 ist Lz − z² ≤ C(z): auf [0, L] Gleichheit, auf [L, 2L] ist C(z) = −(z−L)(2L−z) ≥ −(z−L)z, für z ≥ 2L ist Lz − z² ≤ −2L² und |C| ≤ (8L²/π³)·Σ 1/n² ≤ 2L².
4. Erwartungswert: LT − E ζ² ≤ (8L²/π³)(π/4) = 2L²/π². Mit L = π²T/4 folgt E ζ² ≥ π²T²/8.

`LeastVariationSharp`: Dichte π(1−z)sin(πz) auf [0, 1]. Dort ist s(ω) = 2π²ω(1 + cos ω)/(π² − ω²)² ≥ 0 für ω ≠ π und s(π) = π/4, T = 4/π², E ζ² = 2/π².

## 2. `WavesExist`

Sei s(ω) < 0, F* = (R−1)/T, p = 2π/ω, P̂_n = ∫Q(a)e^{−inωa}da, also inω·P̂_n = 1 − E e^{−inωζ} für n ≠ 0 und P̂_0 = T.

**Schritt 1, Umformung.** Gesucht ist lam = R·ℓ mit ∫ℓ = 1 und J = J*(1+u), J* = F*/R. Alle Gleichungen gelten, wenn u periodisch ist und

```
u + F*·(Q∗u) − ℓ∗u + F*·(Q∗u)(ℓ∗u) = 0 .          (1)
```

Dann ist S = (1 − F*·Q∗u)/R und F = F*(1 + ℓ∗u).

**Schritt 2, Grundverlauf.** z = 1 + F*P̂_1 liegt in der offenen unteren Halbkreisscheibe, genau wegen R < `waveBound`. Sei b_t die Gleichverteilung auf [t, t+h]. b̂_t(1) = β·e^{−iωt} mit β → 1 für h → 0. Für kleines h liegt auch z/β in der offenen Halbkreisscheibe, also z/β = (1−ε) + εe^{−iωd} mit 0 < ε < 1 und 0 < d < π/ω (Sehne durch 1). Also hat ℓ₀ = (1−ε)b_0 + εb_d Masse 1 und ℓ̂₀(1) = z. Aus s(ω) < 0 folgt P(ζ > π/ω) > 0, für ein D > π/ω also Q ≥ Q(D) > 0 auf [0, D]. Mit h ≤ D − π/ω ist ℓ₀ zulässig.

**Schritt 3, Treppenfunktionen zum Verstellen.** Auf [0, h) ist ℓ₀ ≥ (1−ε)/h. Dort liegen Treppenfunktionen mit Stufenbreite k ≤ h/4. Mit x = e^{−iωk} ist die n-te Schwingung einer Treppenfunktion mit Höhen c_0, …, c_3 gleich χ_n·(c_0 + c_1xⁿ + c_2x²ⁿ + c_3x³ⁿ), χ_n die der ersten Stufe. Wähle k so, dass ωk/2π irrational ist. Dann ist χ_n ≠ 0.
- g hat das Polynom (X−1)(X−x)(X−x̄), reell. ĝ(n) = 0 für n = 0, ±1 und ≠ 0 für alle anderen n.
- r₊ mit dem Polynom (X−1)(X−x̄)/Konstante: r̂₊(0) = 0, r̂₊(−1) = 0, r̂₊(1) = 1. r₋ = konjugiert r₊.

**Schritt 4, keine Resonanz.** Λ_n = 1 + F*P̂_n − ℓ̂₀(n) − τĝ(n). Für n ≠ 0, ±1 verbietet Λ_n ≠ 0 höchstens einen Wert τ, zusammen also abzählbar viele. Ein kleines τ > 0 bleibt übrig. Ersetze ℓ₀ durch ℓ₀ + τg. Λ_1 = Λ_{−1} = 0, Λ_0 = F*T > 0, und Λ_n → 1, weil P̂_n und die Schwingungen von Treppenfunktionen höchstens wie 1/|n| sind.

**Schritt 5, Lösung.** Raum V = ℓ¹(ℤ, ℂ), x ∈ V steht für die Funktion Σ x_n e^{inωt}. Faltung mit Q oder ℓ ist gliedweise Multiplikation, das Produkt zweier Funktionen eine stetige bilineare Abbildung V × V → V. Eine einzige Unbekannte x ∈ V: x_{±1} verstellen den Ansteckungsverlauf, ℓ = ℓ₀ + x_1r₊ + x_{−1}r₋, die übrigen x_n sind die Oberschwingungen, u = a(cos ωt + Σ_{n≠±1} x_n e^{inωt}). (1) geteilt durch a ist eine Gleichung E(a, x) = 0 in V mit E(0, 0) = 0. E ist ein Polynom in (a, x), und die Ableitung nach x in (0, 0) ist diagonal: Λ_n für n ≠ ±1 und −1/2 für n = ±1. Sie ist also umkehrbar. Der Satz über implizite Funktionen gibt für kleines a genau ein kleines x mit E = 0.
*Reell:* Mit x löst auch (conj x_{−n})_n die Gleichung und ist gleich klein, also sind beide gleich. Damit sind ℓ und u reell. Für kleines x bleibt ℓ ≥ 0, denn r_± lebt dort, wo ℓ₀ nach unten positiv beschränkt ist.

**Schritt 6, Welle.** Für kleines a und x sind J, F > 0 und 0 < S < 1. S und F sind nicht konstant: Ihre Grundschwingungen haben die Faktoren P̂_1 ≠ 0 und nahezu z ≠ 0 (Im z < 0). Eine nicht konstante periodische Funktion hat keinen Grenzwert.

**Kein schwerer Satz nötig:** Der Satz über implizite Funktionen in Banachräumen steht in Mathlib. Kompakte Operatoren entfallen, weil im Raum V alles diagonal ist. Λ_n → 1 folgt in Lean aus dem Satz von Riemann-Lebesgue, der auch in Mathlib steht.

## 3. Folgerungen

- `LittleVariationGivesWaves`: Wäre s(ω) ≥ 0 für alle ω > 0, wäre die Schwankung nach `LeastVariation` größer als 0,4834. Also ist s(ω) < 0 für ein ω, dann `WavesExist` mit R₁ = `waveBound μ ω`.
- `GammaWaves`: E e^{iωζ} = (1 − iω/r)^{−k}. Für ω = r·tan φ ist s(ω) = cos^k φ·sin(kφ). Wegen k > 2 gibt es φ < π/2 mit π < kφ < 2π, dort ist s < 0.
