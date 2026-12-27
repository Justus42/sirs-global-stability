# Beweis: Dauerwellen bei fester Schutzdauer

Stand 27.12.2026, Claude Opus 5.6 (KI). In Lean vollständig ausgeführt (`lean/SIRS/FixedProtection/`). Eine andere Sitzung hat den Beweis geprüft, bestanden (`pruefungen/pr-393.md`). Status **geprüft**: Der volle GitHub-Lauf zu PR 410, der diesen Beweis enthält, ist grün, gemergt als `0082185`. Die Formeln sind zusätzlich numerisch geprüft (`code/check_formula.py`, Abweichung höchstens rund 10⁻¹⁴).

## 1. Worauf es hinausläuft

Gesucht ist eine positive, nicht konstante, p-periodische Funktion U mit p > 2 und

```
U(t) = ∫_t^{t+1} U(s) U(s−1) ds   für alle t.                                  (1)
```

Dann sei M = ∫_0^p U(s)U(s−1) ds, n ≥ 1, **R0 = nM**, **r = np − 1**, und

```
S(t) = U(t)/R0,   F(t) = U(t−1),   J(t) = S(t)F(t) = U(t)U(t−1)/R0.
```

- F(t) = ∫_{t−1}^t U(s)U(s−1) ds = R0 ∫_{t−1}^t J. Das ist die Gleichung für F: ansteckend genau eine Zeiteinheit, Rate R0.
- ∫ J über n Perioden ist 1. Weil r + 1 = np ist, gilt ∫_{t−r}^t J = 1 − ∫_t^{t+1} J = 1 − U(t)/R0 = 1 − S(t). Das ist die Gleichung für S.

S < 1, weil J > 0. R0 > 1, weil max F ≤ R0·max S·max F und max S < 1. Als Vergangenheit dient J auf (−r, 0), und ∫_{−r}^0 J = 1 − S(0) < 1.

## 2. Die Formel für U

Die Formel ist nicht neu: Die letzte Gleichung dieses Abschnitts ist die Gleichung für wandernde Wellen des Volterra-Gitters, ihre Lösung mit elliptischen Funktionen ist bekannt (`../../literatur/2026-12-27_feste-schutzdauer-wellen.md`, Abschnitt 2). Benutzt wird hier davon nichts, alles wird aus dem Additionssatz hergeleitet.

Sei 0 < m < 1, Δ(θ) = √(1 − m sin²θ), φ ∈ (0, π/2), und

```
β = ∫_0^φ dθ/Δ,   s = sin φ, c = cos φ, d = Δ(φ),   sn die Jacobische elliptische Funktion zu m, also s = sn β,
x = sn(β(t − ½)),  y = sn(β(t + ½)),
U(t) = β/(2scd) · (1 − m s² x²)(1 − m s² y²).
```

U ist positiv und hat die Periode p = 2K/β > 2, K = ∫_0^{π/2} dθ/Δ. Aus dem Additionssatz

```
x² + y² = s² + 2cd·xy + m s² x² y²,     s·x' = y(1 − m s² x²) − cd·x,   s·y' = −x(1 − m s² y²) + cd·y         (2)
```

(Strich: Ableitung nach βt) folgen durch reines Ausmultiplizieren

```
U = α − β m s·xy,  α = β(1 − m s⁴)/(2scd),         U(t)U(t−1) = α² − β² m x²,         U' = U(t)(U(t+1) − U(t−1)).
```

Die letzte Gleichung sagt: Die beiden Seiten von (1) unterscheiden sich um eine Konstante C. Bei t = ½ ist x = 0, also

```
C(φ, m) = α − α² + β ∫_0^φ m sin²θ/Δ dθ.                                       (3)
```

## 3. C = 0 durch Zwischenwertsatz

Sei φ ∈ [1, π/2) fest. C ist stetig in m ∈ [0, 1], auch bei m = 1, weil φ < π/2 ist.

- m = 0: α = φ/sin 2φ > 1, also C = α − α² < 0.
- m = 1: d = c, β = artanh s, und (3) wird zu C = w − w² mit w = β(1 − s²)/(2s). Aus artanh s ≤ s/(1 − s²) folgt 0 < w ≤ ½, also C > 0.

Also gibt es m ∈ (0, 1) mit C = 0. Damit ist (1) erfüllt, zu jedem φ ∈ [1, π/2).

## 4. Beliebig große Ausschläge

Es ist U(0) = β(d + c − cd)²/(2scd) und U(K/β) = β(d − c + cd)²/(2scd), der Quotient also ((d + c − cd)/(d − c + cd))². Insbesondere ist U nicht konstant.

Bei C = 0 ist α² − α = β·∫_0^φ m sin²θ/Δ ≤ β², also α ≤ β + 1. Mit 1 − m s⁴ = c² + d² − c²d² heißt das (d − c)² ≤ 2cd/β + c²d². Jetzt zu d ≤ 4c. Aus α ≤ β + 1, s ≤ 1 und β ≥ 1 folgt c² + d² − c²d² ≤ 2cd(1 + 1/β) ≤ 4cd. Weil auch d ≤ 1 ist, gilt c² − c²d² = c²(1 − d²) ≥ 0, also d² ≤ 4cd und d ≤ 4c. (Der Lesebericht in PR 385 merkt an, dass c ≤ d und β ≥ 1 allein dafür nicht genügen. Das stimmt, d ≤ 1 fehlte hier. Der Weg stammt nicht aus dem Bericht.) Damit folgt Δ(θ) ≤ cos θ + 4c und β ≥ ln((π/2 + 4δ)/(5δ)) mit δ = π/2 − φ. Für φ → π/2 gehen also β → ∞ und (d − c)/d → 0, c → 0, und der Quotient wächst über jede Grenze. In Lean wird statt U(0) der Wert U(½) = α mit dem kleinsten Wert verglichen, das genügt.

## 5. Die Zahlen

φ = π/3, also s² = 3/4, c = 1/2. Bei m = 0,5632 ist C < 0, bei m = 7/12 ist C > 0, also liegt eine Nullstelle dazwischen (gerechnet m ≈ 0,57603). Dazu wird 1/Δ zwischen Polynomen vom Grad 6 und 7 in m sin²θ eingeschlossen. Ihre Integrale sind Kombinationen von π und √3. Dann werden r = 2K/β − 1 und R0 = pα² − 2β∫_0^{π/2} m sin²θ/Δ dθ abgeschätzt. Lean liefert r zwischen 2,28 und 2,34, R0 zwischen 3,2 und 3,6.

## 6. Die übrigen Aussagen

- `OnlyTheDistributionMatters`: `oneUnit R` ist beschränkt und nach der Zeit 1 gleich 0, erfüllt also `lam_le`. Weil die Vergangenheit nur auf (−r, 0) lebt und `stillProtected` ≤ 1 ist, bleibt sie zulässig. Existenz aus `exactlyOneCourse` und `OrdinaryCase`, Konvergenz aus `settling` und `UniqueCourse`.
- `OrdinaryCase`: `ProtectedFraction` aus `SIRS.InfectionAge`, dazu stillProtected(t + a) = e^(−ca)·stillProtected(t) + (stillProtected(a) − e^(−ca))·e^(−dt).
- `UniqueCourse`: Gronwall für die Differenz zweier Verläufe.

## 7. Wo es in Lean steht

`sn` fehlt in Mathlib (Suche nach „Jacobi elliptic“ in Mathlib v4.37.1 ohne Treffer) und ist hier als sin der Umkehrfunktion von φ ↦ ∫_0^φ dθ/Δ gebaut.

| Datei | Inhalt | Abschnitt hier |
|---|---|---|
| `Elliptic.lean` | `sn`, Ableitungen, Additionssatz `sn_add`, halbe Periode `sn_add_half` | 2 |
| `Profile.lean` | U = `profile`, C = `gap`, Produkt `profile_mul`, Ableitung `profile_deriv`, Gleichung bis auf C `profile_integral` | 2 |
| `Root.lean` | C = 0 `exists_gap_eq_zero`, große Ausschläge `exists_large_swing` | 3, 4 |
| `Numbers.lean` | φ = π/3: `numbers` | 5 |
| `WaveFacts.lean` | Folgerungen aus (1), R0 = nM, S < 1 < R0 | 1 |
| `Main.lean` | **`wavesExist`**, **`waveInNumbers`** | 1 |
| `Compare.lean` | **`uniqueCourse`**, **`ordinaryCase`**, **`onlyTheDistributionMatters`** | 6 |

Aus den Lean-Proben des Leseberichts (PR 385, `PrueferCheck.lean.txt`) ist nichts übernommen.
