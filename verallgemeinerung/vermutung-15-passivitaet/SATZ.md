# Vermutung 15, eine Stadt: κ ≥ γ ganz, κ < γ zum Teil

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand, nicht in Lean, von einer zweiten Sitzung am Commit 72b7abd geprüft und bestanden (`pruefungen/pr-105.md`, Pull Request 106), danach nur die fünf Textbefunde dort eingearbeitet. Kein Mathematiker hat das gelesen. Neuheit: **unbekannt**, nicht gesucht.
Modell und Vermutung: `verallgemeinerung/vermutung-15/SATZ.md`, Abschnitt 2. Idee aus Pull Request 102 (dort `verallgemeinerung/ohne-ordnung/SATZ.md`, bei Abgabe noch nicht auf `main`; der Beweis hier braucht die Datei nicht): Passivität statt einer Funktion, die Glied für Glied fällt.

## 1. Antwort

Modell (1) aus arXiv 2109.05122, eine Gruppe, in unseren Buchstaben (α Übergang ins zweite Stadium, κ und γ Genesung im ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Geburten). Voraussetzung überall: **α, δ, γ + μ > 0, übrige Raten ≥ 0, R0 > 1**, jede Aufteilung der Ansteckung auf β_A und β_I, auch β_A = 0.
**Buchstaben im Original:** Dort heißt γ der Verlust der Immunität (hier δ), δ_A ist unser κ und δ_I unser γ. **κ ≥ γ heißt dort also δ_A ≥ δ_I:** Aus dem ersten Stadium genest man direkt mindestens so schnell wie aus dem zweiten.
„Ja“ heißt: Jeder Verlauf mit a(0) + y(0) > 0 (bei β_I = 0: a(0) > 0) läuft ins endemische Gleichgewicht, und dieses ist stabil. Sei

Γ = (γ + μ)(α + κ + μ)/(α + γ + μ),  Σ = α + κ + γ + 2μ  (1/Γ ist die mittlere Dauer der Ansteckungsfähigkeit, Γ < Σ).

**Satz 1 (κ ≥ γ). Ja**, wenn ν + μ ≥ Γ oder (γ − ν)(α + κ − ν) ≤ δ(κ − ν).

**Folgerung. Für κ ≥ γ gilt Vermutung 15 bei allen Raten mit α, δ, γ + μ > 0 und jedem R0 > 1.** Ist nämlich ν + μ < Γ und (γ − ν)(α + κ − ν) > δ(κ − ν), dann ist ν < γ, und das ist genau der Fall aus Pull Request 56 (`impfung/SATZ.md`, Teil B, für κ = γ Teil A).
Die Folgerung stützt sich dort also auf PR 56 und PR 46 (Status behauptet, beide gegengelesen). Satz 1 selbst braucht daraus nur die Stabilität gegen kleine Störungen (Teil D).
**Nicht enthalten ist δ = 0, lebenslange Immunität.** Das Original behandelt diesen Fall als Theorem 11, dessen Beweis ist hier nicht geprüft. Die beiden anderen Voraussetzungen schließen nichts aus: Bei α = 0 ist I* = 0, bei γ + μ = 0 ist R0 nicht definiert.

**Satz 2 (κ < γ). Ja**, wenn eine der Zeilen gilt:

| | Bedingung |
|---|---|
| (a) | (N) und √R0 ≤ 1 + 2(ν + μ)/δ |
| (b) | (N), ν + μ ≥ Γ und √R0 ≤ 1 + 2Σ/δ |
| (c) | ν + μ ≥ Γ und (Γ − κ − μ)(Γ + δ)(Σ + δ + ν + μ − Γ) ≤ (ν + μ − Γ)(Σ − Γ)². Dann **jedes R0 > 1** |

(N)  (ν + μ)[ (Σ − Γ)²/(Γ + δ) − (Γ − κ − μ) ] + (κ + μ)(Σ + δ) ≥ (α + γ + μ)(Γ − 2√(Γ(ν + μ))).  **(N) gilt immer für 0,3 Γ ≤ ν + μ ≤ 4Σ.**

**Offen bleibt** κ < γ mit ν > κ, soweit weder Satz 2 noch die älteren Teilsätze greifen (Abschnitt 7). SEIRS mit Impfung (κ = 0) gehört dazu. **Die Vermutung ist also nicht ganz entschieden.** Ein Gegenbeispiel gibt es weiterhin nicht.

## 2. Was an der Passivität trägt und was nicht

*Direkt übertragen reicht es nicht.* In PR 102 ist die Antwort von −x auf die Zahl der Ansteckungen J bei allen Raten passiv. Hier ist der Zähler des Realteils der Übertragungsfunktion (`frequency.py`, exakt, Geburten eingerechnet, r = α + κ)

ν ω⁴ + [ν(r² + γ²) + δ(κ(r + ν + δ) − αγ)] ω² + (positiv).

Bei ν = 0 und κ(r + δ) < αγ ist er für große ω negativ, bei ν = κ = 0 also immer. Mit ν ≥ Γ war er in der Stichprobe immer positiv.

*Was trägt:* nicht nur das Vorzeichen, sondern der Vergleich mit dem **Ruhewert**. Hält man x fest, stellen sich z und y auf einen Ruhewert ein. Gemessen von dort hat die Antwort das richtige Vorzeichen, und die quadratische Form dazu steht explizit da (Abschnitt 4).
Danach ist die ganze Ungleichung bei festem x und festem Verhältnis y/a **linear** in der Zahl der Infizierten. Es genügen also zwei Randfälle: niemand infiziert, oder niemand immun.

## 3. Vereinfachen

**Geburten.** Mit λ = δ/(δ + μ) erfüllen λx, λa, λy das Modell ohne Geburten mit κ + μ, γ + μ, ν + μ statt κ, γ, ν und β/λ statt β (`vermutung-15-lange-immunitaet/`, Schritt 0). z = 1 − x − a − y bleibt ≥ 0, R0 und Γ bleiben gleich, die Bedingungen oben ebenso. Ab jetzt μ = 0.

**Einheiten.** Zeit so, dass Γ = 1. Bevölkerung so, dass a* + y* = 1. Mit m = α + γ, r = α + κ, ℓ = x*:

a* = γ/m, y* = α/m, ra* = 1, rγ = m, κ − 1 = α(κ − γ)/m, δz* = 1 + νℓ. **κ ≥ γ heißt κ ≥ 1.** Σ ist m + κ. Weiter

A = ν + δ, D₁ = m + κ + δ, D₀ = m(1 + δ), **h = A/(1 + δ), Z₀ = (ν − 1)/(1 + δ) = h − 1**, θ = ν/A, **P = R0 − 1 = 1/(hℓ)**.

s = x/ℓ, u = s − 1, **g = √s**, e = a/a*, v = y/y*, ρ = v/e. Dach heißt Abweichung vom Gleichgewicht, x̂ = ℓu.

**Bereich.** x' ≤ A(X₀ − x) mit X₀ = R0·ℓ, also ist {x ≤ X₀} vorwärts invariant. Jeder Verlauf mit Infizierten erreicht es: Sonst wäre immer x > X₀, und L = a + (X₀β_I/γ)y erfüllte L' ≥ r(R0 − 1)a ≥ 0. L ist beschränkt, also ∫a < ∞, a → 0, y → 0, L → 0, aber L wächst und ist nach kurzer Zeit positiv.
Ab einem t₀ gilt also x ≤ X₀, das heißt **u ≤ P**, und a, y > 0.

## 4. Die quadratischen Formen

Exakt linear in x̂ ist

(1)  ŷ' = −α(x̂ + ẑ) − mŷ,  ẑ' = (γ − κ)ŷ + (ν − κ)x̂ − (κ + δ)ẑ,

mit charakteristischem Polynom D(λ) = λ² + D₁λ + D₀. Sei ξ die Lösung von ξ'' + D₁ξ' + D₀ξ = x̂ mit ξ = ξ' = 0 bei t₀. Dann ist

(2)  ẑ = (ν − κ)ξ' + m(ν − 1)ξ + ω₁,  ŷ = −α(ξ' + Aξ) + ω₂,

und ω löst (1) mit x̂ = 0, klingt also exponentiell ab. Die Ruhewerte bei festem x̂ sind ẑ = Z₀x̂ und ŷ = −y*hx̂. Abweichungen davon: **p = ẑ − Z₀x̂, w = ŷ + y*hx̂.** Bis auf Glieder mit ω ist

(3)  p = −Z₀ξ'' + b₁ξ', b₁ = ν − κ − Z₀D₁;  (1 + Z₀)p + Z₀w/y* = b₂ξ', b₂ = [m(1 − ν) − (κ − ν)A]/(1 + δ).

**Identitäten** (ausmultiplizieren, x̂ = ξ'' + D₁ξ' + D₀ξ): Mit S_ab = −½(b + aD₁)ξ'² − aD₀ξξ' − ½bD₀ξ² und F = D₁ξ'² + D₁D₀ξ² gilt

(4)  S_ab' = −x̂(aξ'' + bξ') + aξ''² + (bD₁ − aD₀)ξ'²,   F' = x̂² − (ξ'' + D₀ξ)² − D₁²ξ'².

Wir sagen: **Form (μ)** gibt es, wenn für eine quadratische Form S in (ξ, ξ') gilt: S' = −x̂p + (μh/δ)x̂² − Q mit Q ≥ 0. **Form (∗)**, wenn S' = −x̂[(1 + Z₀)p + Z₀w/y*] − Q mit Q ≥ 0. (Hier ist μ eine Zahl, nicht mehr die Geburtenrate.)

**Lemma 1.** Sei c₁ = b₁D₁ + Z₀D₀ = −(ν − 1)[(κ − 1) + f²/(1 + δ)] − (κ − 1)D₁ mit f = m + κ − 1.

- (i) ν ≥ 1 und c₁ ≤ 0: Form (0). **c₁ ≤ 0 gilt für κ ≥ 1, ν ≥ 1 immer.** Für κ < 1 ist es die Bedingung (c).
- (ii) κ ≥ 1, ν < 1: Form (μ̂) mit **μ̂ = δ(1 − ν)/A**.
- (iii) b₂ ≤ 0: Form (∗). Das ist die Bedingung (γ − ν)(α + κ − ν) ≤ δ(κ − ν), denn (γ − ν)(r − ν) = m(1 − ν) − ν(κ − ν).
- (iv) ν ≥ 1, c₁ > 0: Form (μ₁) mit μ₁ = δ(1 + δ)c₁/(AD₁²). Für κ < 1 ist μ₁ ≤ δ(1 − κ)/D₁.
- (v) ν > 0 und (N): Form (δ/A).

*Beweis.* (i) (4) mit a = −Z₀, b = b₁, denn bD₁ − aD₀ = c₁.
(ii) −x̂p + (μ̂h/δ)x̂² = −x̂ẑ, denn μ̂h/δ = −Z₀. Mit P₀ = κ − ν > 0 und q₀ = m(1 − ν) > 0 ist nach (2) −x̂ẑ = [½P₀ξ'² + q₀ξξ' + ½(D₁q₀ + D₀P₀)ξ²]' + (D₁P₀ − q₀)ξ'² + D₀q₀ξ², und D₁P₀ ≥ m(1 − ν) = q₀.
(iii) (4) mit a = 0, b = b₂.
(iv) S = S_ab + (c₁/D₁²)F mit a, b wie in (i), Q = Z₀ξ''² + (c₁/D₁²)(ξ'' + D₀ξ)². Schranke: c₁ ≤ (1 − κ)(ν − 1 + D₁), und (1 + δ)(ν − 1 + D₁)/(ν + δ) ≤ D₁, weil die linke Seite wegen D₁ ≥ 1 + δ in ν fällt und bei ν = 1 Gleichheit gilt.
(v) S = S_ab + F/(1 + δ) + 2m(1 − √ν)ξξ', Q = (√ν ξ'' + D₀ξ)²/(1 + δ) + Cξ'², C = [D₁² − 2D₀(1 − √ν)]/(1 + δ) − c₁. C ≥ 0 ist (N). ∎

**Größe von m.** Für κ < 1 ist mit b₀² = 1 − κ = α(γ − κ)/m: (m − κ)² = (α + γ − κ)² ≥ 4mb₀², also √m ≥ 1 + b₀. Insbesondere m ≥ 1, D₁ ≥ 1 + δ.

**(N) für 0,3 ≤ ν ≤ 4(m + κ), κ < 1.** Es genügt φ(w) = b₀²w² − 2mw + m − κ(m + κ) ≤ 0 für w = √ν. φ ist konvex, es genügen die Enden. Bei w = √0,3 ist φ ≤ 0,3b₀² − 0,095m < 0, weil m ≥ 4b₀².
Bei w = 2√(m + κ) ist wegen m + κ ≥ 2 + 2b₀: φ ≤ 4b₀²κ − m[4√(2 + 2b₀) − 1 − 4b₀²]. Die Klammer ist konkav in b₀, an den Enden 4,65 und 3, also ≥ 3, und 4b₀²κ ≤ 1 ≤ m. ∎

## 5. Die Funktion und die zwei Randfälle

Sei q der Anteil des zweiten Stadiums an den Ansteckungen im Gleichgewicht, 𝒢(w) = w − w* − w* ln(w/w*) und

**ψ(s) = [δ(s − 1) + 2(√s − 1)]/(1 + δ),  V = 𝒢(a) + (q/(αa*))𝒢(y) + ℓ∫₁^{x/ℓ} ψ ds + (δ/ℓ)[(1 − q)S₀ + qS₁].**

S₀ ist eine Form (μ₀), S₁ eine Form (μ₁) oder (∗), nach dieser Wahl:

| Fall | S₀ | S₁ |
|---|---|---|
| κ ≥ 1, ν ≥ 1; κ < 1 mit (c) | (0) | (0) |
| κ ≥ 1, ν < 1, √R0 ≤ 2/μ̂ − 1 | (μ̂) | (μ̂) |
| κ ≥ 1, ν < 1, √R0 > 2/μ̂ − 1, b₂ ≤ 0 | (μ̂) | (∗) |
| κ < 1, (a), ebenso (b) mit ν ≥ m + κ | (δ/A) | (δ/A) |
| κ < 1, (b) mit 1 ≤ ν < m + κ und nicht (c) | (δ/A) | (μ₁) aus Lemma 1 (iv) |

Ab hier heißt der Wert μ zu S₁ einfach μ. In jeder Zeile gilt

(5)  μ₀ ≤ δ/A = 1 − θ;  bei S₁ vom Typ (μ): **μ(√R0 + 1) ≤ 2** und **4(1 − μ) ≥ θ**;  bei S₁ vom Typ (∗): **P ≥ 4θ**.

*Nachweis.* μ̂ = (1 − θ)(1 − ν) ≤ 1 − θ. Zeile 3: P > (2/μ̂ − 1)² − 1 = 4(1 − μ̂)/μ̂² ≥ 4θ. Zeile 4: 2A/δ − 1 = 1 + 2ν/δ, und (b) gibt bei ν ≥ m + κ dasselbe oder weniger. Zeile 5: 2/μ − 1 ≥ 2D₁/δ − 1 = 1 + 2(m + κ)/δ,
und 1 − μ ≥ (m + κ)/D₁, also 4(1 − μ) ≥ θ wegen ν(m + κ + δ) ≤ 4(m + κ)(ν + δ). ∎

**Ableitung.** Mit ζ = δẑ, n = νℓ und τ = p beziehungsweise (1 + Z₀)p + Z₀w/y* ist V' ≤ (1 − q)E₀ + qE₁ + η(t), |η(t)| ≤ Ce^{−ct} (die Glieder mit ω), wobei

E₀ = e(u − sψ) + ψ − u + ψ(ζ − nu) − δup + μ₀u²/P,
E₁ = v(u − sψ) + 2 + ψ − sρ − 1/ρ + ψ(ζ − nu) − δuτ + μu²/P   (bei Typ (∗) ohne das letzte Glied).

**Bei festem x und festem ρ sind E₀ und E₁ affin in M = a + y** (e, v und z = Gesamtzahl − x − M sind affin in M). M läuft in [0, T], T = Gesamtzahl − x. Es genügt also E₀, E₁ ≤ 0 für M = 0 und M = T.

**Randfall M = 0, niemand infiziert.** Mit σ = 1 − u/P ist p = σ, w = −y*σ, τ = σ und 1 + ζ − nu = (1 + δ)σ. Also

(6)  E₁ = −(√(sρ) − 1/√ρ)² − (g − 1)²(g + 1)[2 − μ(g + 1)]/P,   E₀ = −(g − 1)²[P + 2(g + 1) − μ₀(g + 1)²]/P.

E₁ ≤ 0 nach (5), weil g ≤ √R0. E₀ ≤ 0, weil μ₀ ≤ 1 und (g + 1)² − 2(g + 1) = u ≤ P ist.

**Randfall M = T, niemand immun.** Hier ist ζ = −1 − n. Setze

H = (g + 1)² − g²/(1 + δ) ≥ 2g + 1,  β = [(g + 1)²(1 − μ) − θg²]/P,  X = 1 − (1 − θ)u/P + θ/P.

Es ist T = (1 + δ)X/δ, also **TH ≥ X(g + 1)²**, und L = (gρ − 1)²/ρ. Ausgerechnet:

(7)  E₀ = −(g − 1)²{ eH + [(g + 1)²(1 − μ₀) − θg²]/P } ≤ 0, denn 1 − μ₀ ≥ θ.
(8)  E₁ = −(g − 1)²(vH + β − 1) − L,  bei Typ (∗) (dort μ = 0) zusätzlich + δ|Z₀|u(v − T).

Zu zeigen ist E₁ ≤ 0. Bei M = T ist v = Tρ/(a* + y*ρ), also v ≥ T für ρ ≥ 1 und Tρ ≤ v ≤ T für ρ ≤ 1. Für g = 1 ist E₁ = −L. Sonst teile durch (g − 1)².

## 6. Beweis von E₁ ≤ 0 bei M = T, und Schluss

**Lemma 2.** Es ist 1 − β ≤ X, für g > 1 bei μ(√R0 + 1) ≤ 2, für g < 1 bei jedem μ ≤ 1.
*Beweis.* X − (1 − β) = (1 − μ)(g + 1)²/P − u/P. Für g < 1 ist das ≥ 0. Für g > 1 ist mit G = √R0: 1 − μ ≥ (G − 1)/(G + 1), also (1 − μ)/P ≥ 1/(G + 1)², und ((g + 1)/(G + 1))² ≥ (g + 1)(g − 1)/((G + 1)(G − 1)) = u/P wegen g ≤ G. ∎

**Typ (μ).** Zu zeigen: K := vH + β − 1 + L/(g − 1)² ≥ 0.

- *g > 1, ρ ≥ 1:* L ≥ (g − 1)², denn (gρ − 1)²/ρ wächst für ρ ≥ 1/g. Und vH + β ≥ X(g + 1)² + 1 − X > 0.
- *g < 1, ρ ≥ 1:* X ≥ 1 und vH ≥ X(g + 1)² ≥ X ≥ 1 − β.
- *g < 1, ρ < 1:* L ≥ (1 − g)², weil 1 − gρ ≥ 1 − g ist. Und β ≥ 0, denn nach (5) ist (1 + g)²(1 − μ) ≥ θ(1 + g)²/4 ≥ θg².
- *g > 1, ρ < 1:* K ≥ ρX(g + 1)² + (gρ − 1)²/(ρ(g − 1)²) − X. Mal ρ(g − 1)² ist das ein quadratisches Polynom in ρ mit positivem höchstem Koeffizienten und Diskriminante −X(g − 1)²[4(g + 1)² − 4g − X(g − 1)²].
  Für T > 0 ist X > 0 und sie ist negativ, denn X ≤ 1 + 1/P und (g − 1)²/P ≤ (g − 1)/(g + 1) < 1, also X(g − 1)² < (g − 1)² + 1 < 4(g + 1)² − 4g. Also K > 0. (Für T = 0 ist X = 0 und K ≥ 0.)

In allen vier Fällen ist E₁ < 0 für g ≠ 1 und T > 0.

**Typ (∗).** Hier ist μ = 0, ν < 1, P ≥ 4θ, also X ≤ 5/4 für g > 1. Mit k = 1/|g − 1| und δ|Z₀|T = (1 − ν)X ≤ X ist zu zeigen

K ≥ δ|Z₀|(g + 1)(v − T)/(g − 1).

- *(g − 1)(ρ − 1) ≤ 0:* Die rechte Seite ist ≤ 0, und K ≥ 0 steht oben (dort mit μ = 0).
- *g > 1, ρ > 1:* Sei v = T(1 + ε'), dann ist 0 ≤ ε' ≤ ε := ρ − 1, denn ρ/(a* + y*ρ) ≤ ρ. Es ist L/(g − 1)² − 1 = [k(g + 1)ε + k²g²ε²]/(1 + ε), das wächst in ε, wir dürfen also ε' einsetzen. Mit β ≥ 0, mal 1 + ε', genügt
  k²g²ε'² + X(g + 1)²(1 + ε')² ≥ Xk(g + 1)ε'(1 + ε'). Die linke Seite ist ≥ 2√X kg(g + 1)ε'(1 + ε'), und 2g ≥ √X.
- *g < 1, ρ < 1:* Sei ε = 1 − ρ. Dann ist T − v ≤ Tε, vH ≥ (1 − ε)X(1 + g)² und L/(1 − g)² − 1 = [k(1 + g)ε + k²g²ε²]/(1 − ε). Zu zeigen ist
  [k(1 + g)ε + k²g²ε²]/(1 − ε) + (1 − ε)X(1 + g)² + β ≥ Xk(1 + g)ε. Rechts ist X = 1 + (1 − θ)(1 − g²)/P + θ/P. Der mittlere Teil gibt (1 − θ)(1 + g)²ε/P ≤ β. Der letzte ist ≤ ¼k(1 + g)ε. Es bleibt
  k(1 + g)ε²/(1 − ε) + k²g²ε²/(1 − ε) + (1 − ε)(1 + g)² ≥ ¼k(1 + g)ε. Für g ≥ 1/8 geben die letzten beiden Glieder links zusammen ≥ 2kg(1 + g)ε. Für g < 1/8 ist k < 8/7, und das erste und dritte geben ≥ 2(1 + g)ε√k ≥ ¼k(1 + g)ε. ∎

**Schluss.** Ab t₀ ist V endlich und V' ≤ (1 − q)E₀ + qE₁ + η ≤ η mit ∫|η| < ∞. V ist also beschränkt. ξ, ξ' sind beschränkt, 𝒢 und ∫ψ sind ≥ 0. Also bleibt a über einer positiven Schranke, bei q > 0 auch y.
Dort ist E := (1 − q)E₀ + qE₁ stetig, E ≤ 0 hat endliches Integral, und der Verlauf hat beschränkte Ableitung. Also E → 0. Auf der Menge Ω der Häufungspunkte ist E = 0. Ω besteht aus Verläufen für alle t ∈ ℝ, darauf sind a, y > 0 und auch z > 0 (z' > 0 bei z = 0), also 0 < M < T.
Weil E affin in M und an beiden Enden ≤ 0 ist, verschwinden dort beide Enden.

*Daraus folgt g = 1.* Ist q < 1, so ist E₀ = 0 bei M = 0 nach (6) nur für g = 1 oder für u = P. Im zweiten Fall ist E₀ < 0 bei M = T nach (7), weil dort e > 0 ist (auf Ω ist T > M > 0). Ist q = 1, so ist E₁ = 0 bei M = 0 nur für g = 1 oder für μ(g + 1) = 2. Im zweiten Fall ist der Typ (μ), und E₁ < 0 bei M = T.

Auf Ω ist also x = x*, und (ẑ, ŷ) löst (1) mit x̂ = 0. Beschränkt für alle t ∈ ℝ ist nur ẑ = ŷ = 0. Jeder Verlauf geht ins Gleichgewicht. Stabil gegen kleine Störungen ist es nach `impfung/SATZ.md`, Teil D (Schritt 6 dort, für alle Raten). ∎

## 7. Nachgerechnet, und was offen bleibt

`sh run_all.sh`, eine knappe Minute, Ausgaben in `results/`. Programme vom selben Verfasser wie der Beweis. Die Prüfung hat mit eigenen Programmen nachgerechnet (`pruefungen/pr-105.md`).

| Lauf | Ergebnis | Kontrolle |
|---|---|---|
| `symbolic.py`, exakt | alle Formeln in Abschnitt 3 bis 6, auch die beiden Randfälle direkt aus dem Modell | eine falsche Formel fällt auf |
| `theorem.py`, Gleitkomma: V' aus dem ursprünglichen Modell mit Geburten, x ≤ X₀, R0 − 1 von 10⁻³ bis 10⁴, Suche mit Bergsteigen | **0 Verstöße in rund 15.000 Fällen**, Satz 1 und jede Zeile von Satz 2 je mehr als 1.000-mal | im Bereich von PR 56 versagt dieselbe Funktion in 2.219 von 2.222 Fällen, bei Satz 2 mit dreißigfachem R0 in 680 von 1.441 |
| `coverage.py`, κ < γ, vorher offene Raten | bei ν + μ ≥ Γ deckt Satz 2 davon 87 bis 90 % ab, bei κ < ν < Γ 19 bis 41 % | hängt vom Ziehen ab |

`theorem.py` rechnet V als Funktion des Zustands, das geht nur für m(1 − ν) ≠ (κ − ν)A (sonst ist (2) nicht umkehrbar). Der Beweis braucht das nicht.

**Offen** (nur κ < γ und ν > κ, soweit ältere Teilsätze nicht greifen):

1. **κ < ν und ν + μ < Γ, R0 über (a).** Hier hat die Antwort bei schnellen Schwankungen das falsche Vorzeichen (Z₀ < 0, b₂ > 0).
2. **ν + μ ≥ Γ, R0 über (a) und (b), und (c) verletzt.** Numerisch genügt dort für q = 1 eine Mischung aus den Typen (μ) und (∗). Eine Formel und ein Beweis fehlen.
3. **(N) verletzt**, etwa κ = 0 bei extrem schneller Impfung und sehr kurzer Immunität zugleich, oder ν + μ klein gegen Γ.

**Schwachstellen, zuerst angreifen:** (6), (7), (8) und dass E₀, E₁ affin in M sind. Lemma 2 und der Fall g > 1, ρ < 1. Typ (∗), g < 1, ρ < 1. Lemma 1 (iii) und (v). Dass der Bereich, den Satz 1 auslässt, wirklich genau der aus PR 56 ist.
