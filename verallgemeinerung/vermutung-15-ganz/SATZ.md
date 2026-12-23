# Vermutung 15, eine Stadt: der offene Rest und die Gesamtaussage

Stand 23.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Beweis von Hand, nicht in Lean. Eine zweite Sitzung hat den Stand `a5500f2` geprüft und keine Beweislücke gefunden (`pruefungen/pr-117.md`, Pull Request 119), danach sind nur ihre sechs Befunde eingearbeitet. Kein Mathematiker hat das gelesen. Neuheit: **unbekannt**, nicht gesucht.
Vier Ungleichungen in zwei oder drei Variablen beweist ein Programm mit rationalen Zahlen (`certify.py`), alles andere steht hier.
Modell und Vermutung: `verallgemeinerung/vermutung-15/SATZ.md`, Abschnitt 2. Vorgänger, hier **[P]**: `verallgemeinerung/vermutung-15-passivitaet/SATZ.md`. Bezeichnungen von dort.

## 1. Antwort

Eine Gruppe, α Übergang ins zweite Stadium, κ und γ Genesung im ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Geburten. (Im Original heißt δ γ, κ δ_A und γ δ_I.)

**Gesamtaussage (Vermutung 15). Seien α > 0, γ + μ > 0, alle übrigen Raten ≥ 0 und R0 > 1. Dann gibt es genau ein zulässiges Gleichgewicht mit Infizierten, es ist stabil, und jeder zulässige Verlauf mit Infizierten läuft dorthin.**

„Zulässig“ heißt x, a, y ≥ 0 und x + a + y ≤ 1. „Mit Infizierten“ heißt a(0) + y(0) > 0, bei β_I = 0 a(0) > 0. Lebenslange Immunität (δ = 0) ist dabei. Eine Bedingung an δ + μ braucht man nicht eigens: Bei δ + μ = 0 wäre R0 = 0 oder, falls auch ν = 0 ist, nicht definiert.
Die beiden Voraussetzungen schließen nichts aus, was die Vermutung meint: Bei α = 0 ist I* = 0, das Original verlangt aber I* > 0 (dort Lemma 9). Bei γ + μ = 0 ist R0 nicht definiert.

Die Fälle sind vollständig und überschneiden sich nicht. Γ = (γ + μ)(α + κ + μ)/(α + γ + μ):

| Fall | Beweis | Stand |
|---|---|---|
| δ = 0 | Abschnitt 6 (Satz 4), im Original Theorem 11 | **neu hier**, gegengelesen |
| δ > 0, κ ≥ γ | [P], Folgerung aus Satz 1 | gegengelesen; in Lean in Pull Request 113 |
| δ > 0, κ < γ, ν ≤ κ | Pull Request 56 (`impfung/SATZ.md`, Teil B, stützt sich auf Pull Request 46) | gegengelesen |
| δ > 0, κ < γ, ν > κ, ν + μ ≥ Γ | Abschnitt 4 (Satz 3) | **neu hier**, gegengelesen |
| δ > 0, κ < γ, ν > κ, ν + μ < Γ | Abschnitt 5 (Satz 3) | **neu hier**, gegengelesen |

**Satz 3.** Bei α, δ, γ + μ > 0, übrigen Raten ≥ 0, **κ < γ, ν > κ** und **jedem R0 > 1** gilt die Gesamtaussage, für jede Aufteilung der Ansteckung auf die beiden Stadien.
**Satz 4.** Bei **δ = 0**, α, γ + μ > 0, übrigen Raten ≥ 0 und R0 > 1 gilt sie auch.

Die Gesamtaussage ist nur so sicher wie ihr schwächster Teil. **Der Status bleibt „behauptet“:** Prüfer und Verfasser sind dasselbe Modell, und Satz 3 und 4 stehen nicht in Lean.

Aus älteren Texten benutzt der Beweis von Satz 3 nur [P]: Abschnitt 3 bis 6, Satz 2 (a), (b), und `impfung/SATZ.md`, Teil D (Stabilität gegen kleine Störungen, alle Raten). Satz 4 benutzt nichts davon.
Dass es bei δ > 0 genau ein Gleichgewicht mit Infizierten gibt, steht in `impfung/SATZ.md`, Abschnitt 5, und im Original als Lemma 9. Für δ = 0 steht es in Abschnitt 6.

## 2. Bezeichnungen (für Satz 3, δ > 0)

Geburten sind weggerechnet, Γ = 1, a* + y* = 1 ([P], Abschnitt 3). m = α + γ, r = α + κ, rγ = m, a* = γ/m, y* = α/m, ra* = 1, ℓ = x*, Σ = m + κ, A = ν + δ,
D₁ = Σ + δ, D₀ = m(1 + δ), h = A/(1 + δ), Z₀ = h − 1 = (ν − 1)/(1 + δ), θ = ν/A, **P = R0 − 1 = 1/(hℓ)**, R = 1 + P.
s = x/ℓ, u = s − 1, g = √s, e = a/a*, v = y/y*, ρ = v/e, ω = ρ − 1, M = a + y. Dach heißt Abweichung vom Gleichgewicht. Ab einem Zeitpunkt ist 0 < s ≤ R, also u ≤ P.

**Neu:** B = 1 − κ, f = Σ − 1 = m − B, k = ν − κ. **κ < γ heißt B > 0.** Dann ist γ > 1, r > 1, α = r − κ > B und √m ≥ 1 + √B ([P], Abschnitt 4), also m ≥ 4B, f ≥ 3B, f ≥ 1 + 2√B, m/f ≤ 4/3, Σ ≥ 2 + 2√B.

ξ löst ξ'' + D₁ξ' + D₀ξ = x̂. Bis auf exponentiell abklingende Glieder ist ẑ = kξ' + m(ν − 1)ξ, p := ẑ − Z₀x̂ = −Z₀ξ'' + b₁ξ', v − M = ξ'' + Aξ', −â = ξ'' + (A + γ)ξ' + γAξ, mit

(1)  (1 + δ)b₁ = B(1 + δ) − (ν − 1)f,  c₁ := b₁D₁ + Z₀D₀ = BN/(1 + δ) + mb₁,  N := AD₁ − D₀ = m(ν − 1) + A(κ + δ).

Mit **Y := 1 + δẑ − νx̂** ist Y − 1 = δp − u/P und p = 1 − u/P − M, also δM = (1 + δ)(1 − u/P) − Y.

**Ansatz.** V = 𝒢(a) + (q/(αa*))𝒢(y) + ℓ∫₁^{x/ℓ}ψ ds + (1 − q)S₀ + qS₁, q der Anteil des zweiten Stadiums, S₀ und S₁ quadratische Formen in (ξ, ξ'), als Funktionen der Zeit, **ψ dieselbe Funktion für alle q**. Dann ist V' = (1 − q)E₀ + qE₁ + (abklingend) mit

(2)  E₀ = e(u − sψ) − u + ψY + S₀',  E₁ = v(u − sψ) + 2 − sρ − 1/ρ + ψY + S₁'.

Zu zeigen ist jeweils E₀, E₁ ≤ 0 im Bereich s ≤ R, a, y, z ≥ 0, und < 0 für u ≠ 0, a, y, x, z > 0.

**Schluss, für alle Fälle gleich** wie in [P], Abschnitt 6: V bleibt nach oben beschränkt, also bleiben a (und für q > 0 auch y) über einer positiven Schranke, denn ∫ψ und S sind nach unten beschränkt. Auf der Menge der Häufungspunkte ist E = 0, also u = 0, x = x*. Dann lösen (ẑ, ŷ) das lineare System mit x̂ = 0 für alle Zeiten beschränkt, also ẑ = ŷ = 0.
Nur für ψ = 0 (Abschnitt 5) steht dort ξ ≡ 0 oder direkt das Gleichgewicht statt u = 0. Die Stabilität gegen kleine Störungen ist `impfung/SATZ.md`, Teil D. ∎

## 3. Drei Bausteine

**Baustein „Scheibe“.** Sei Λ > 0 und S' ≤ −Λ(Y − 1 + au)(Y − 1 + bu). Ist u − sψ ≤ 0, so darf man das erste Glied in (2) weglassen. Wegen sρ + 1/ρ ≥ 2g und −u ≤ 2 − 2g haben dann E₀ und E₁ dieselbe Schranke 2 − 2g + ψY − Λ(Y − 1 + au)(Y − 1 + bu).
Das Maximum über Y ist quadratisch in ψ und am kleinsten bei **ψ_v = Λ((a + b)u − 2)**. Dort ist es 2 − 2g − Λ(1 − au)(1 − bu). Bei ψ = u/s ist es genau dann ≤ 0, wenn

(C2)  1/(4Λs) + Λ(a − b)²s/4 ≤ (a + b)/2 + Φ(g),  Φ(g) = (2g + 1)/(g + 1)².

Wir nehmen immer **ψ = max(u/s, ψ_v)**. Gilt (C2) bei s, so ist dort E₀, E₁ ≤ 0. Gilt (C2) nicht, so braucht man ψ_v ≥ u/s und eine Zusatzrechnung.

Gilt (C2) mit „<“, so ist E₀, E₁ < 0 für u ≠ 0. Das braucht der Schluss, und so gilt (C2) an jeder Stelle unten: in 4.1 lassen die Zahlen Abstand, in 5.1 bei d > 0 beweist `certify.py` es mit Rand 1/1000, bei d = 0 sind die Abschätzungen streng.

*Welche a, b gibt es?*

- **ν ≥ 1:** a = A₀/P, b = B₀/P mit A₀ = θ(1 + δ), B₀ = A₀(1 − δL₂/ν), L₂ = max(k²/(kD₁ − m(ν − 1)), Z₀). Denn Y − 1 + au = δẑ, Y − 1 + bu = δ(ẑ − L₂x̂), und −ẑ(ẑ − L₂x̂) ist eine Ableitung plus [L₂(kD₁ − m(ν − 1)) − k²]ξ'² + m(ν − 1)[L₂D₀ − m(ν − 1)]ξ².
  Dabei ist kD₁ − m(ν − 1) = k(κ + δ) + mB > 0. **Es ist 0 ≤ B₀ ≤ 1 ≤ A₀ ≤ min(ν, 1 + δ):** Für L₂ = Z₀ ist B₀ = 1, und ν(k(κ + δ) + mB) − δk² = kκA + νmB > 0.
- **κ < ν < 1:** a = 1/P, b = −d/P für jedes d ≥ 0 mit 1 + d ≥ β̂, β̂ = (δ/A)·max(1 − ν, (1 + δ)b₁²/c₁). Denn Y − 1 + au = δp, Y − 1 + bu = δp − (1 + d)hx̂, und das Produkt mit Minus ist eine Ableitung plus nichtnegative Vielfache von ξ''² und ξ'². Hier ist b₁ > 0 und c₁ = B(D₁ + ν − 1) + (1 − ν)f²/(1 + δ) > 0.

**Baustein „β“** (nur ν ≥ 1). ψ = ψ_P := [δu + 2(g − 1)]/(1 + δ) wie in [P], und S₁ = (δ/ℓ)S mit S' = −x̂[p − j(v − M)] − (Z₀ + j)ξ''² − (jN − c₁)ξ'², j = max(0, c₁/N). Diese Form gibt es immer. Sei **C := (1 + δ)j**.

**Lemma 1.** E₁ ≤ 0, wenn **C²(1 + θ/P) ≤ 4 und (C − 1)(1 − θ) ≤ P**.

*Beweis.* Ohne die beiden Quadrate ist E₁ bei festem s und ρ affin in M. Bei M = 0 fehlt das Glied mit j, und E₁ < 0 für g ≠ 1 nach [P], (6) mit μ = 0. Bei M = T (niemand immun) kommt zu [P], (8) mit μ = 0 das Glied CXu(v/T − 1) hinzu, X = 1 − (1 − θ)u/P + θ/P.
Für (g − 1)(ρ − 1) ≤ 0 ist es ≤ 0, und [P], Abschnitt 6 genügt. Sei k₀ = 1/|g − 1|.

- *g > 1, ρ > 1.* Wie dort beim Typ (∗) genügt 2√X·k₀g(g + 1) ≥ CXk₀(g + 1), also C√X ≤ 2g. Es ist X ≤ 1 + θ/P.
- *g < 1, ρ < 1.* Sei ε = 1 − ρ, q₀ = 1 + g, X = X₁ + X₂ mit X₁ = 1 + θ/P, X₂ = (1 − θ)(1 − g²)/P. Wie dort genügt nach Malnehmen mit 1 − ε
  k₀q₀ε + k₀²g²ε² + (1 − ε)²Xq₀² + (1 − ε)β ≥ CXk₀q₀ε(1 − ε), mit β ≥ (1 − θ)q₀²/P.
  Es ist k₀q₀ε + k₀²g²ε² = k₀²ε² + k₀q₀ε(1 − ε). Aus C√X₁ ≤ 2 folgt k₀²ε² + (1 − ε)²X₁q₀² ≥ CX₁k₀q₀ε(1 − ε). Wegen X₂k₀q₀ = (1 − θ)q₀²/P bleibt k₀q₀ε ≥ (C − 1)(1 − θ)q₀²ε/P, und das gilt, weil (1 − g)q₀ ≤ 1 ist. ∎

**Lemma 2 (q = 0).** Für ν ≥ 1 ist E₀ ≤ 0 mit der Scheibe von oben und Λ = P/A₀, wenn ψ = ψ_P und P ≥ 1/4 ist, und für jedes P, wenn ψ = u ist.
*Beweis.* Es ist ψ_P = k₁u mit k₁ − 1 = −(g − 1)/((g + 1)(1 + δ)), und u − sψ < 0 für u ≠ 0 in beiden Fällen. Das Maximum über Y, geteilt durch u², ist (1/P)[A₀(k₁ − 1)²/4 − B₀/2 − k₁B₀/2 + B₀²/(4A₀)] − 1/((1 + δ)(g + 1)²), bei ψ = u ist k₁ = 1 und das letzte Glied fehlt.
Wegen B₀ ≤ A₀ ist es für ψ = u ≤ 0. Für ψ_P genügt wegen A₀ ≤ 1 + δ, dass (g − 1)² ≤ 4P ist. Für g < 1 ist das P ≥ 1/4, für g ≥ 1 ist (g − 1)² ≤ (√R − 1)² ≤ P. ∎

## 4. Fall ν ≥ 1

Sei x₀ = Σ/δ. **Es ist C ≤ 1 + x₀**, denn c₁ ≤ B(ν − 1 + D₁) nach [P], Lemma 1 (iv), und (Σ + δ)N − δ(1 + δ)(ν − 1 + D₁) ≥ (ν − 1)[(Σ + δ)(m + δ) − δ(1 + δ)] ≥ 0. Auch C − 1 ≤ x₀.

### 4.1 1 ≤ ν ≤ 4Σ

Hier gilt (N) aus [P]. **P ≤ 4x₀(1 + x₀)** heißt √R0 ≤ 1 + 2Σ/δ und ist [P], Satz 2 (b). Sei P > 4x₀(1 + x₀).

**C ≤ 1,85.** S₁ = β, S₀ = Form (δ/A) aus [P], Lemma 1 (v), dafür ist E₀ ≤ 0 in [P], Abschnitt 5. Zu Lemma 1: θ ≤ 4x₀/(1 + 4x₀), also C²θ/P ≤ C²/((1 + x₀)(1 + 4x₀)).
Für x₀ ≤ 0,85 ist C²(1 + θ/P) ≤ (1 + x₀)² + (1 + x₀)/(1 + 4x₀). Das ist konvex in x₀, an den Enden 2 und < 3,85. Für x₀ > 0,85 ist es ≤ 1,85²·(1 + 1/8,14) < 3,85. Und C − 1 ≤ x₀ ≤ P.

**C > 1,85.** Dann ist x₀ > 0,85, P > 6,29. Aus (1 + δ)c₁ > 1,85 N folgt mit (1 + δ)c₁ = (ν − 1)(B(1 + δ) − f²) + B(1 + δ)D₁
(ν − 1)[1,85(Σ + δ) + f² − B(1 + δ)] < (1 + δ)[Bm − 0,85(κ + δ)], und die Klammer links ist ≥ 1,85m + 0,85δ + f² − B.
**Also ν ≤ 3/2:** Zu zeigen ist (1 + δ)(Bm − 0,85δ) ≤ ½(1,85m + 0,85δ + f² − B).
Für m ≥ 4 ersetze B durch 1. Das Maximum über δ gibt m + (m − 1,275)²/3,4 ≤ ½(m² − 0,15m), also 0,2058m² − 0,325m − 0,479 ≥ 0. Für m = w² < 4 ist B ≤ (w − 1)², f² − B ≥ (2w − 1)² − (w − 1)², also rechts ohne δ mindestens ½(4,85w² − 2w).
Links nach Abzug von 0,425δ höchstens c + max(0, c − 1,275)²/3,4 mit c = w²(w − 1)²: für w ≤ 1,5 ist das ≤ 0,57 gegen ≥ 1,42, für w ≤ 1,9 ist es ≤ 3,8 gegen ≥ 3,9, für w ≤ 2 ist es ≤ 6,2 gegen ≥ 6,8.

Nimm für alle q die Scheibe mit Λ = 2/((1 + a)(1 + b)). Es ist A₀ ≤ 3/2, 0 ≤ B₀ ≤ 1, also 0 ≤ b ≤ a < 1/4, b < 0,16, 1/(4Λ) < 0,18 und Λ(a − b)²s/4 ≤ a²s/2.

- *s ≥ 1, as ≤ 1:* a²s/2 ≤ a/2, und 0,18 < sΦ, weil sΦ in s wächst und bei 1 gleich 3/4 ist. (C2) gilt.
- *s ≥ 1, as > 1:* s > 4, sΦ ≥ 20/9. as ≤ A₀R/P < 1,74, also a²s/2 − a/2 < 0,37a < 0,65/s. (C2) gilt.
- *1/5 ≤ s ≤ 1:* a²s/2 ≤ a/8. Mit c = a + b < 0,4 genügt (1 + c + c²/4)/8 ≤ sΦ + 3cs/8. Rechts wächst es in s, bei s = 1/5 ist es ≥ 0,1808 + 0,075c, und das reicht.
- *s < 1/5:* Mit w = 1 − s ist w/s > 4 ≥ Λ(2 + (a + b)w), also ψ_v > u/s. Und Λ(1 + aw)(1 + bw) ≥ 2(1 − s/5)(1 − s/7) > 2(1 − g). Also ist auch bei ψ = ψ_v alles < 0. ∎

### 4.2 ν > 4Σ

**Ist C > 1, so ist δ > 10Σ, also C < 1,1.** Denn (1 + δ)c₁ > N gibt (ν − 1)f(f + 1) < (1 + δ)Bm, und mit ν − 1 > 4Σ − 1, f ≥ 3B, f + 1 = Σ ≥ m folgt 1 + δ > 12Σ − 3, und Σ ≥ 2.

**(N) gilt.** P ≤ 4(ν/δ)(1 + ν/δ) ist [P], Satz 2 (a). Darüber S₁ = β, S₀ = Form (δ/A): θ/P < δ²/(4A²) ≤ 1/4, also C²(1 + θ/P) < 1,6, und C − 1 ≤ x₀ < ν/(4δ) < P. Lemma 1 greift.

**(N) verletzt („Ecke“).** Das heißt ν[B − f²/(1 + δ)] > m(2√ν − 1) + κ(Σ + δ). Sei **η = h/ν = 1/(1 + δ) + δ/((1 + δ)ν)**.

(E1) (1 + δ)B > f² ≥ (1 + 2√B)², also **δ > 8**.
(E2) νB > m(2√ν − 1) und ν > 1, also √ν > (m/B)(1 + √(1 − B/m)) ≥ 1,866m/B, **ν > 55, η < 0,13**.
(E3) ηm/B < m/f² + B/(3,48m) ≤ 1. Mit b₀ = √B ist nämlich m/f² ≤ (1 + b₀)²/(1 + 2b₀)² (fällt in m) = 1 − (2b₀ + 3b₀²)/(1 + 2b₀)², und (2b₀ + 3b₀²)/(1 + 2b₀)² ≥ ¾b₀²/(1 + b₀)² ≥ B/(3,48m).
Weil 1/a* = m/γ ≤ m/B und 1/y* = m/α ≤ m/B ist, gilt **ηe ≤ M, ηv ≤ M**, und η < B/m ≤ B.
(E4) **C < 1,03.** Nach (1) ist C = B + mb₁(1 + δ)/N und N/(1 + δ) = hD₁ − m ≥ δ. Ist b₁ ≤ 0, so C ≤ 1. Sonst ist (1 + δ)B > (ν − 1)f, δ > 54f/B − 1 > 53f/B, und C ≤ 1 + mB/δ ≤ 1 + (m/f)/53 < 1,03.

*P ≥ 2/5:* S₁ = β, S₀ aus Lemma 2, ψ = ψ_P. C²(1 + θ/P) < 1,07·3,5 < 4 und C − 1 < P. Lemma 1 greift.

*P < 2/5:* **ψ = u, S₁ = (δ/(2νℓ))ẑ²**, S₀ aus Lemma 2. Es bleibt E₁. Sei χ = κ/r, F = χe + (1 − χ)v, F̂ = F − 1, M̂ = M − 1, D = Y − 1. Ausgerechnet ist H := −E₁

(3)  H = uω + ω²/ρ − uF̂ + vu² + ηPD(D − F̂)
(4)    = uω + ω²/ρ + vu² + (δ/ν)uF̂ + ηP(D² + δM̂F̂),  D = −(1 + δ)u/P − δM̂,  F̂ = M̂ + (a* − χ)(v − e).

**Lemma 3.** H > 0 für u ≠ 0, a, y > 0, −1 < u ≤ P ≤ 2/5 in der Ecke.

*Vorab.* Sei τ₁ = |v − e|, ω²/ρ = τ₁²/(ev). „Verlust“ heißt −ηPD(D − F̂), falls positiv. Das ist nur möglich, wenn D echt zwischen 0 und F̂ liegt, und dann ist er ≤ ηPF̂²/4. Es ist |a* − χ| ≤ 1. M, F liegen zwischen e und v, auch 1 ≤ max(e, v) für M ≥ 1.
(i) uω + ω²/ρ ≥ −(g − 1)², und für u ≥ 0 ist (g − 1)² ≤ u²/4. Negativ ist es bei u > 0 nur für 1/s < ρ < 1.
(ii) Für u = −w < 0 ist −wω + ω²/ρ ≥ −(1 − g)² > −w².

**A. F ≥ 1, u > 0.**
*M ≥ 1:* Dann ist D < 0, kein Verlust, und in (4) sind die Glieder mit F̂ ≥ 0. Ist uω + ω²/ρ < 0, so ist ρ > 1/1,4 und v ≥ ρ > 1/4 (weil v = Mρ/(a* + y*ρ)). Also H > 0.
*M < 1:* e und v liegen auf verschiedenen Seiten von 1, oder es ist v = 1 > e.
Ist v ≥ 1 > e (v = 1 kommt nur bei κ = 0 vor), so ist ω ≥ v − e ≥ F̂, also uω ≥ uF̂. Der Verlust ist ≤ ηPτ₁²/4 ≤ ω²/ρ, weil ηv ≤ 1, e < 1.
Ist e > 1 > v, so ist ω = −τ₁/e, F̂ ≤ χ(e − 1) ≤ χτ₁, also H ≥ vu² − uτ₁(1/e + χ) + τ₁²[1/(ev) − ηPχ²/4]. Das ist > 0, wenn (1 + χe)² < 4e − ηPχ²e²v. Aus a*e < 1 folgt e < r, χe < κ. Links steht < (2 − B)² = 4 − 4B + B², rechts > 4 − ηP ≥ 4 − B.

**B. F < 1, u > 0.** Dann ist −uF̂ = u|F̂|.
*Ohne Verlust:* Für v ≥ 1/4 fertig nach (i) (bei v = 1/4 trägt u|F̂|). Sonst ist im einzigen kritischen Fall e < 1,4v < 0,35, |F̂| > 0,65, und 0,65u > u²/4.
*Mit Verlust:* F̂ < D < 0, also δM̂ + (1 + δ)u/P < |F̂| ≤ 1, M < 9/8, und |F̂| ≤ (9/8)u/P + τ₁. Ist (9/8)u/P ≥ 0,4|F̂|, so ist der Verlust ≤ 0,71ηu|F̂| ≤ 0,1u|F̂|, und 0,9·0,65u > u²/4 (für v > 1/4 reicht vu²).
Sonst ist τ₁ ≥ 0,6|F̂|, der Verlust ≤ (ηPev/1,44)ω²/ρ ≤ 0,36ω²/ρ, denn ηev ≤ M². Es ist uω + 0,64ω²/ρ ≥ −0,391u², negativ nur für 0,61 < ρ < 1. Für v > 0,391 fertig. Sonst ist e < 0,65, |F̂| > 0,35 > 0,391u. Fertig.

**C. F ≥ 1, u = −w < 0.** H = −wω + ω²/ρ + wF̂ + vw² − Verlust.
*Ohne Verlust:* Für ω ≤ 0 klar. Für ω > 0 ist v ≥ F ≥ 1, fertig nach (ii).
*Mit Verlust:* D > 0, also M̂ < (9/8)w/P. Der Verlust ist ≤ ηPF̂²/4 ≤ (P/4)MF̂, weil ηF̂ ≤ ηF ≤ M.
Ist w > 0,35P, so ist er ≤ (F̂/4)(P + 9w/8) < wF̂, der Rest wie ohne Verlust. Sei w ≤ 0,35P ≤ 0,14, M < 1,4. Ist M̂ > 0,4F̂, so ist er ≤ 0,71ηwF̂ < wF̂, Rest wie eben. Sei also τ₁ ≥ 0,6F̂.
Für ω ≤ 0 ist er ≤ (ηPev/1,44)ω²/ρ < 0,55ω²/ρ. Fertig. Sei ω > 0, also v ≥ 1.
Für e ≥ 1/3 ist −wω + vw² + ω²/ρ ≥ (1 − 1/(4e))ω²/ρ. Bei e ≥ 1 ist das ≥ 0,75ω²/ρ gegen < 0,55ω²/ρ. Bei 1/3 ≤ e < 1 ist es ≥ ¼ω²/ρ, und F̂ ≤ v − 1 ≤ τ₁ gibt den Verlust ≤ (ηPev/4)ω²/ρ ≤ 0,14ω²/ρ. Weil ω > 0 ist, bleibt H > 0.
Für e < 1/3 ist ρ > 3, −wω + ω²/ρ ≥ 0,86ρ + 1/ρ − 2, und der Verlust ≤ (P/4)Mv ≤ 0,14ρe < 0,047ρ. Es bleibt > 0,4.

**D. F < 1, u = −w < 0.** H = −wω + ω²/ρ − w|F̂| + vw² + ηPD(D + |F̂|).
*M ≤ 1:* Dann ist D ≥ (1 + δ)w/P. Nach (4) ist H ≥ −wω + ω²/ρ + ηPD², und wegen η(1 + δ) ≥ 1 ist ηPD² ≥ (1 + δ)w²/P > 22w². Für ρ ≤ 88 ist ω²/(88ω²/ρ) ≤ 1, fertig. Für ρ > 88 ist die Summe > 88(1 − w) − 2 + 22w² > 0.
*M > 1, D ≥ 0:* Schreibe M̂ = t(1 + 1/δ)w/P, 0 < t ≤ 1. Dann ist D = (1 − t)(1 + δ)w/P, M ≥ 1 + 2,5tw, und
H ≥ −wω + ω²/ρ − tw|F̂| + vw² + 22(1 − t)²w².
Für ρ ≤ 1 ist e ≥ M > 1 > v und w|ω| = w(1 − v/e) ≥ w(1 − v) ≥ w|F̂|. Fertig.
Für ρ > 1 ist v ≥ M, e ≤ F < 1. Die rechte Seite ist ≥ F_t(v) := v(1 − w)/e + e/v − 2 + w − tw(1 − e) + vw² + 22(1 − t)²w², konvex in v mit Minimum bei v₁ = e/√(1 − w + ew²).
Ist v₁ ≤ v₀ := 1 + 2,5tw, so genügt **F_t(v₀) > 0 für 0 < w ≤ 1, 0 < e ≤ 1, 0 ≤ t ≤ 1 (`certify.py`)**.
Ist v₁ > v₀, so ist v₀²(1 − w + ew²) < e². Für t ≥ 0,7 ist das unmöglich: e² − (1 + 1,75w)²(1 − w + ew²) ist konvex in e, bei e = 0 nicht positiv und bei e = 1 negativ. Für t < 0,7 ist 1 − e < 1 − √(1 − w) ≤ w und F_t ≥ 2√(1 − w) − 2 + w − tw² + 22·0,09w² ≥ (−1 − 0,7 + 1,98)w² > 0.
*M > 1, D < 0:* Der Verlust ist ≤ 0,013F̂², und M ≥ 1 + 2,5w. Für ρ ≤ 1 wie eben, denn ω²/ρ = e(1 − v/e)²/v ≥ (1 − v)² ≥ F̂². Für ρ > 1 dieselbe Rechnung mit t = 1 und **F₁(1 + 2,5w) − 0,013(1 − e)² > 0 (`certify.py`)**. ∎

## 5. Fall κ < ν < 1

Sei **d = max(0, β̂ − 1)** aus Abschnitt 3 und **T = r(1 + δ)/A**. Mit G = 1 + (r − ν)/γ ist T − G = [(γ − ν)(r − ν) + δ(ν − κ)]/(Aγ) > 0, also T > G > 1.

**Lemma 4.** d ≤ 1/2 und d ≤ 5/13 + 35/(52T).
*Beweis.* (δ/A)(1 − ν) ≤ 1. Sonst ist 1 + d = (δ/A)E²/p₁ mit E = (1 + δ)b₁ = m(1 − ν) + AB, p₁ = (1 + δ)c₁ = D₁E − m(1 − ν)(1 + δ). E/A fällt in ν, (1 − ν)/E auch, also fällt 1 + d. T fällt auch. Es genügt ν = κ.
Dort ist 1 + d = [δB/(κ + δ)]·1/(1 − q₁) ≤ 1/(1 − q₁), q₁ = m(1 + δ)/D₁². Mit e₁ = B/f ∈ (0, 1/3] und t₁ = (1 + δ)/D₁ (D₁ = f + 1 + δ) ist q₁ = (1 + e₁)t₁(1 − t₁) ≤ 1/3, also d ≤ 1/2.
Es ist r < m − B = f, denn m − r = rB/(r − 1). Also 1/T = (κ + δ)/(r(1 + δ)) ≥ (1/f)(1 − B/(1 + δ)) ≥ e₁(1 − e₁(1 − t₁)/t₁).
Bleibt **q₁/(1 − q₁) ≤ 5/13 + (35/52)e₁(1 − e₁(1 − t₁)/t₁) (`certify.py`)**. Die Klammer ist 1 − B/(1 + δ), also immer positiv. ∎

Sei **P₁ = min(1,3; 1 + 7/(4T))**. Nach Lemma 4 ist 2,6d ≤ P₁. Ist d = 0, so nimm für jedes P die Scheibe (5.1). Ist d > 0, so nimm sie für P ≥ P₁, dann ist P ≥ 1 und P ≥ 2,6d, und für P ≤ P₁ die Funktion mit ψ = 0 (5.2).

### 5.1 Scheibe

a = 1/P, b = −d/P, **Λ = 1/((1 + a)(1 + b)) = P²/(R(P − d))**, ψ = max(u/s, ψ_v), S₀ = S₁. Λ ist hier halb so groß wie in 4.1. Deshalb braucht s < 1 eine Zusatzrechnung mit dem Glied v(u − sψ).

Sei s < 1, w = 1 − s, ψ = ψ_v ≥ u/s, A₁ = 1 − au = (P + w)/P, B₁ = 1 − bu, c = sψ − u = w − sΛ(A₁ + B₁) ≥ 0. Dann ist ψY − Λ(Y − A₁)(Y − B₁) = −ΛA₁B₁ − ΛY².
ΛA₁B₁ = (1 − s/R)(1 + ds/(P − d)) ist konkav in s, 1 bei s = 0 und > 0 bei s = 1, also **ΛA₁B₁ > w**. Damit ist E₀ ≤ w − ΛA₁B₁ < 0.
Für E₁: v ≥ M·min(1, ρ), also cv + sρ + 1/ρ ≥ min(cM + 2g, 2). Beim Wert 2 ist E₁ ≤ −ΛA₁B₁ < 0. Sonst ist E₁ ≤ 2 − 2g − cM − ΛA₁B₁ − ΛY².
Ist Y ≥ A₁, so ist ΛY² ≥ ΛA₁² ≥ (1 − s/R)² > (1 − g)², und 2 − 2g − w = (1 − g)². Ist Y < A₁, so ist M = A₁ + (A₁ − Y)/δ > A₁. Es genügt also

(G)  cA₁ + ΛA₁B₁ − w > (1 − g)², zusammen mit c ≥ 0.

**Zu zeigen: Für jedes s ≤ R gilt (C2), oder es ist s < 1, c ≥ 0 und (G).**

*d > 0, also P ≥ max(1; 2,6d), d ≤ 1/2:* **`certify.py`** beweist das für s ≤ 1 und s ≥ 1, mit etwas Luft.

*d = 0, jedes P > 0.* Hier ist (C2) gleichwertig zu (R − s)² ≤ 4sΦPR. Für s ≥ 1 ist links ≤ P² und 4sΦ ≥ 3. Sei s < 1 und η₁ = 3s − 1. Es ist cR = w² − η₁P, und (G) mal PR heißt f₁(P) := (w² − η₁P)(P + w) + sP² − (1 − g)²PR > 0.

- *2g > 3s und c ≥ 0:* Wegen A₁ ≥ 1 folgt (G) aus c + ΛA₁B₁ − w − (1 − g)² = 2g − 3s + s²/R > 0. Für s ≤ 1/3 ist beides erfüllt.
- *2g ≤ 3s und c ≥ 0, also P ≤ w²/η₁:* f₁ ist in P konkav (höchster Koeffizient 2g − 3s), bei 0 gleich w³ > 0, bei P = w²/η₁ gleich einem positiven Vielfachen von (1 + g)² − 1 − s = 2g > 0. Also (G), und c ≥ 0.
- *c < 0, also s > 1/3 und P > w²/η₁:* 4sΦPR − (P + w)² ist ein Polynom zweiten Grades in P, bei P = 0 negativ, höchster Koeffizient 4sΦ − 1 > 0,15, bei P = w²/η₁ gleich 8g³s²w²/((g + 1)²η₁²) > 0. Also ist es dort und darüber positiv, (C2) gilt. ∎

### 5.2 ψ = 0, P ≤ P₁

**q = 0:** S₀' = −(r/ℓ)[…], so dass E₀ = u(e − 1) + S₀' = −(r/ℓ)[ξ''² + c₂ξ'² + γAD₀ξ²] mit c₂ = ν(r + δ) + δ(κ + δ) + γκ + m(γ − 1) > 0. (−x̂â ist diese Summe plus eine Ableitung.) Das geht für alle Raten.

**q = 1:** Sei τ = T/P, v̂ = v − 1, U = τu + e − 1 = −r(ẑ + ŷ). Es ist [U + (G − 1)v̂]' = −A[U + (T − 1)v̂] und v̂' = γ(e − v). Mit X = 1 + T − G ≥ 1, y₁ = G − 1 ≥ 0 (also T = X + y₁) und
S₁ = [U + y₁v̂]²/(2τAX) + v̂²/(2τγ) ist S₁' = −uv̂ − Q, XτQ = U² + (2y₁ − 1)Uv̂ + Kv̂², K = T + (T − 2)y₁, und

E₁ = −uω − ω²/ρ − Q.  Sei J = 4K − (2y₁ − 1)² = 4X(1 + y₁) − 1 ≥ 3. Q ist positiv definit.

Setze b₂ = 1 − 1/ρ < 1 und t = −u ∈ [−P, 1). Dann ist −uω − ω²/ρ = b₂(t − b₂)/(1 − b₂) und U = −(b₂ + τt) + (1 − b₂)v̂. Das Minimum von XτQ über v̂ ist (b₂ + τt)²J/(4K₂), K₂ = K + (1 − b₂)(2y₁ − b₂). Zu zeigen ist

(5)  (b₂ + τt)²J(1 − b₂) > 4τXK₂b₂(t − b₂),  wo die rechte Seite positiv ist, also 0 < b₂ < t < 1 oder −P ≤ t < b₂ < 0.

(b₂ + τt)²/(t − b₂) hat in |t| > |b₂| sein Minimum 4τ(1 + τ)b₂ (dem Betrag nach) bei t = b₂(2 + 1/τ) und fällt davor. Für b₂ ≤ b* := τ/(2τ + 1) < 1/2 genügt daher

(6)  (1 + τ)J > X[K/(1 − b₂) + 2y₁ − b₂],  −P ≤ b₂ ≤ 1/2, und für b* < b₂ < 1 (t = 1)  (7)  (b₂ + τ)²J > 4τXb₂K₂.

*(6).* Rechts konvex in b₂, es genügen die Enden: 2K + 2y₁ − ½ = 2T + (2T − 2)y₁ − ½ und K/(1 + P) + 2y₁ + P ≤ T + Ty₁ + 1,3.
Das zweite ist für T ≥ 2 klar. Für T < 2 ist K/(1 + P) + 2y₁ = T + Ty₁ + [(2 − T)y₁ − T]P/(1 + P), und wegen y₁ ≤ T − 1 ist (2 − T)y₁ ≤ ¼ < T. In (6) steht links J/X ≥ 3 + 4y₁ und τ ≥ T/1,3, also ≥ (1 + 0,76T)(3 + 4y₁) ≥ 3 + 2,2T + 4y₁ + 3Ty₁. Das ist größer.

*(7) für T ≤ 4.* Es ist τ > 0,76, b* > 0,3, also K₂ ≤ K + max(0; 1,4y₁ − 0,21). Außerdem X = T − y₁, J/X = 4 + 4y₁ − 1/X.
T ≤ 3: (b₂ + τ)² ≥ 4τb₂. Es genügt J/X > K₂, und J/X ≥ 3 + 4y₁. Für y₁ ≥ 0,15 ist K₂ ≤ 2,79 + 2,4y₁. Für y₁ < 0,15 ist K₂ ≤ T + max(0, T − 2)y₁ ≤ 3 + y₁, und J/X > K₂, weil bei T > 2 auch X > 1,8 ist und bei T ≤ 2 K₂ ≤ 2.
3 < T ≤ 4: τ > 2,3, also (b₂ + τ)²/(4τb₂) ≥ (1 + τ)²/(4τ) > 1,18. Es genügt 1,18(4 + 4y₁ − 1/X) > K₂. Für y₁ ≥ 0,19 ist links ≥ 3,54 + 4,72y₁, rechts ≤ 3,79 + 3,4y₁. Für y₁ < 0,19 ist X > 2,8, links > 4,29 + 4,7y₁, rechts ≤ 4 + 2y₁ + max(0; 1,4y₁ − 0,21).

*(7) für T > 4.* Zuerst: b₂ = 1 ist der schlimmste Wert. Es ist (b₂ + τ)²K − b₂(1 + τ)²K₂ = (1 − b₂)[K(τ² − b₂) − b₂(1 + τ)²(2y₁ − b₂)]. Das ist ≥ 0, wenn K(τ − 1) ≥ (1 + τ)·max{b₂(2y₁ − b₂)}.
Das Maximum ist 2y₁ − 1 für y₁ ≥ 1, sonst höchstens 1. Es ist (τ + 1)/(τ − 1) ≤ (T + 1,3)/(T − 1,3) < 1,97. Für y₁ ≥ 1 fällt K/(2y₁ − 1) in y₁, am Ende y₁ = T − 1 ist es (T² − 2T + 2)/(2T − 3) ≥ 2 für T ≥ 4. Für y₁ < 1 ist K ≥ T > 4.
Es bleibt (1 + τ)²/τ > 4XK/J. Es ist 4XK = TJ + T − 8Xy₁ und J ≥ 4T − 1, also 4XK/J ≤ T + T/(4T − 1) = T + ¼ + 1/(16T − 4).
Aus P ≤ 1 + 7/(4T) folgt τ ≥ T²/(T + 7/4) = T − 7/4 + 49/(16T + 28), also (1 + τ)²/τ > τ + 2 ≥ T + ¼ + 49/(16T + 28) > T + ¼ + 1/(16T − 4). ∎

E₁ = 0 heißt also ω = 0 und Q = 0, das ist das Gleichgewicht. Damit ist Satz 3 bewiesen. ∎

## 6. Lebenslange Immunität, δ = 0

**Schließt die Vermutung das ein?** Der Wortlaut: „The endemic equilibrium x* is globally asymptotically stable in Γ̄° for system (1) if R0 > 1.“ System (1) enthält δ = 0, ausgeschlossen wird es nicht. Gemeint ist wohl der Rest: Das Original nennt δ ≠ 0 „SAIRS“ und δ = 0 „SAIR“
(Abschnitt 1.1), stellt die Vermutung im SAIRS-Teil auf und hat δ = 0 vorher als Theorem 11. Für „ganz entschieden“ braucht man den Fall also in jeder Lesart, als Teil der Vermutung oder als Theorem 11.

**Trägt Theorem 11?** Ich habe den Beweis (PDF, Seite 11 bis 13) Zeile für Zeile nachgerechnet und **keinen Fehler gefunden**, mit zwei Einschränkungen: Er setzt c₁ = c₂ = αA*/(β_I I*S*), braucht also **β_I > 0**, was nicht dasteht. Und er spricht nur über Starts im Inneren.
Der folgende Beweis ist dieselbe Funktion, mit anderen Gewichten, und deckt beides ab.

*Beweis von Satz 4.* Sei g₀ = γ + μ, r₀ = α + κ + μ, A₀ = ν + μ. Aus R0 > 1 folgt μ > 0, also A₀ > 0. Das Modell ist

x' = μ − A₀x − J,  a' = J − r₀a,  y' = αa − g₀y,  J = x(β_A a + β_I y).

*Gleichgewicht.* Bei a > 0 ist y = αa/g₀, x* = r₀/(β_A + αβ_I/g₀) = (μ/A₀)/R0 und r₀a* = μ − A₀x* > 0. Es gibt also genau eines, mit J* = r₀a*. Der Anteil der Immunen (γy* + κa* + νx*)/μ ist ≥ 0. Sei q = β_I x*y*/J* der Anteil des zweiten Stadiums, s = x/x*, u = s − 1, e = a/a*, v = y/y*, ρ = v/e, 𝒢(w) = w − w* − w* ln(w/w*) und

**V = 𝒢(x) + 𝒢(a) + (q r₀/α) 𝒢(y).**  Dann ist J = J*s[(1 − q)e + qv], und ausgerechnet (`symbolic.py`, letzte Formel)

**V' = −A₀x*u²/s − J*[ (1 − q)u²/s + q(1/s + sρ + 1/ρ − 3) ] ≤ 0,**

denn die drei Glieder in der letzten Klammer haben das Produkt 1.

*Verlauf.* Bei einem Start mit Infizierten sind für t > 0 alle x, a, y > 0: x' = μ > 0 bei x = 0. Ist a(0) = 0, so sind y(0), β_I > 0 und a wird sofort positiv. Aus a > 0 folgt y > 0. Ab dann fällt V. Also bleiben x und a, bei q > 0 auch y, über einer positiven Schranke.
Nach LaSalle liegen die Häufungspunkte in der größten invarianten Menge mit V' = 0. Dort ist s = 1, weil A₀x* > 0 ist, also x' = 0 und J = J*, das heißt (1 − q)e + qv = 1. Bei q = 0 ist e = 1. Bei q > 0 ist zusätzlich ρ = 1, also e = v = 1.
Bei q = 0 löst y dort y' = g₀(y* − y) und ist für alle Zeiten beschränkt, also y = y*. Der Verlauf geht ins Gleichgewicht.

*Stabil.* Bei q > 0 ist V dort ein strenges Minimum und fällt. Bei q = 0 gilt das für (x, a), und y folgt a über y' = αa − g₀y. ∎

**Dieselbe Bauart.** Mit P = J*/(A₀x*) = R0 − 1 und J* = 1 ist das der Ansatz aus Abschnitt 2 mit **ψ = u/s, S₀ = S₁ = 0** und Y = 1 − u/P: (2) wird zu E₀ = −u²/s − u²/(sP) und E₁ = 3 − 1/s − sρ − 1/ρ − u²/(sP). Für δ = 0 steckt in Y nämlich kein ẑ mehr.

## 7. Für Lean: eine einzige Aussage

Wortlaut im Stil von Pull Request 113 (`VaccinatedStages/Statement.lean`): In `Params.Valid` wird **`δ_pos : 0 < δ` zu `δ_nonneg : 0 ≤ δ`**, und die Voraussetzung **`P.γ ≤ P.κ` entfällt**. Alles andere bleibt, auch `EndemicGloballyStable` und `infected`:

```
def Conjecture15 : Prop :=
  ∀ P : Params, P.Valid → P.HasSolutions ∧ (1 < P.R0 → P.EndemicGloballyStable)
```

Bei δ = μ = 0 ist x₀ = 0 (auch bei ν = 0, weil Lean 0/0 = 0 setzt), also R0 = 0, und der Teil zu R0 > 1 ist dort leer. Eine Zusatzbedingung ist nicht nötig. Das ist kürzer als die jetzige Aussage und braucht in der Challenge-Datei nicht mehr Platz.

Der Beweis teilt sich nach der Tabelle in Abschnitt 1. Schnittstelle ist `Rates.Good`, dort sind die Geburten schon eingerechnet: x' = A(X₀ − x) − δ(a + y) − J. Das deckt δ = 0 ohne Umbau ab, sobald `Rates.Valid` δ ≥ 0 erlaubt.

| Baustein | vorhanden? | Aufwand, geschätzt |
|---|---|---|
| κ ≥ γ | ja, Pull Request 113 | nur Voraussetzungen anpassen |
| δ = 0 | nein | klein, eine Identität und das Mittel dreier Zahlen mit Produkt 1 |
| ν ≤ κ < γ | `Slow.lean` behandelt κ ≥ γ. Hier braucht es Typ I aus Pull Request 46 | mittel |
| Abschnitt 5 | nein | mittel. (6), (7) sind Polynome in T, y₁, τ, b₂ |
| Abschnitt 4 | Satz 2 (a), (b) aus [P] fehlen, die Formen sind da (`Storage.lean`) | groß, vor allem Lemma 3 |
| `certify.py`: vier Aussagen in 2 oder 3 Variablen | nein | mittel bis groß. Die Bernstein-Koeffizienten sind ein Beweis, die Schlussweise muss aber in Lean nachgebaut oder durch andere Zerlegungen ersetzt werden |
| Stabilität | Pull Request 113 leitet sie aus V her. Ob das mit den Formen hier geht, ist nicht geprüft. Sonst Teil D | offen |

Gemeinsam ist den Fällen mit κ ≥ γ (Satz 1), Satz 3 und Satz 4 dieselbe Funktion V = 𝒢(a) + (q/(αa*))𝒢(y) + ℓ∫ψ + (1 − q)S₀ + qS₁, nur ψ, S₀, S₁ wechseln. Ein gemeinsames Lemma „E₀, E₁ ≤ 0 mit Gleichheit nur für u = 0 ⇒ `Rates.Good`“ spart also Arbeit. Auch 5.2 passt hinein: E₀ = 0 heißt dort ξ = ξ' = ξ'' = 0, E₁ = 0 heißt Gleichgewicht, beides gibt u = 0.

## 8. Nachgerechnet

`sh run_all.sh`, rund zwei Minuten, Ausgaben in `results/`. Programme vom selben Verfasser wie der Beweis.

| Lauf | Ergebnis | Kontrolle |
|---|---|---|
| `symbolic.py`, exakt | alle Formeln, auch (2) und (3) aus dem Vektorfeld und V' für δ = 0 | eine falsche Formel fällt auf |
| `certify.py`, **Teil des Beweises**: rationale Zahlen, Bernstein-Koeffizienten auf halbierten Kästen | die fett markierten Ungleichungen in 4.2, Lemma 4 und 5.1 | dieselbe Aussage für P ≥ 2d, und (G) ohne (C2): nicht beweisbar |
| `hand.py`, Gleitkomma | die von Hand bewiesenen Ungleichungen, je bis 1,5 Millionen Stichproben, keine verletzt | Lemma 3 mit P bis 4.000 statt 2/5 ist verletzt |
| `theorem.py`, Gleitkomma: V' aus dem ursprünglichen Modell mit Geburten, x ≤ X₀, R0 − 1 von 10⁻³ bis 10⁴, Suche mit Bergsteigen, auch dicht am Rand | **0 Verstöße in 23.979 Fällen.** Nicht mitgezählt sind die Bereiche von [P], Satz 2, die das Programm nur zieht und nicht rechnet | mit der Funktion des Nachbarfalls steigt V in 1.780 von 7.215 Fällen |

**Schwachstellen, zuerst angreifen:** Lemma 3 mit seinen vielen Fällen. Der Übergang von ψ_v zu (G) in 5.1. In 5.2 die Rückführung von (5) auf (6) und (7). Dass E₀ und E₁ in 4.1 und 5.1 mit derselben Funktion ψ und derselben Form auskommen. Ob `certify.py` wirklich die Ungleichungen aus dem Text prüft. Ob die Fälle in der Tabelle in Abschnitt 1 lückenlos sind und die älteren Teile genau das liefern, was dort steht.
