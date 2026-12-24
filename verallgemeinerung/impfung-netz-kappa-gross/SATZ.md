# Zwei Infektionsstadien mit Impfung auf mehreren Städten: der Fall κ > γ, und damit alle Raten

Stand 24.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Beweis von Hand, nicht in Lean. Eine zweite Sitzung desselben KI-Modells hat ihn am Stand `ab65384` geprüft und keine Lücke gefunden (`pruefungen/netz-kappa-gross.md`, Änderungen seither in Abschnitt 12), kein Mathematiker. Neuheit: **unbekannt**, nicht neu gesucht.
Vorgänger: **[A]** = `verallgemeinerung/impfung-netz-alle-raten/SATZ.md`, **[N]** = `verallgemeinerung/impfung-netz/SATZ.md`, **[I]** = `verallgemeinerung/impfung/SATZ.md`.

## 1. Antwort

Gefragt war: Läuft im Netz aus n Städten mit Impfung und zwei ansteckenden Stadien (SAIRS) bei R0 > 1 jeder Verlauf mit Infizierten ins Gleichgewicht, für alle Raten?

**Ja, ohne Bedingung an die Raten.** [A] beweist das für κ ≤ γ und für δ = 0. Hier kommt der Rest dazu: κ > γ (man genest eher aus dem ersten Stadium) mit nachlassender Immunität. Je Stadt gilt immer einer dieser Fälle:

| Fall | Beweis |
|---|---|
| κ ≤ γ | [A] |
| δ = 0 | [A] |
| κ > γ, δ > 0, ν ≥ κ | [N], Zeile (a) |
| κ > γ, δ > 0, ν < κ und δ(κ − ν) < (γ − ν)(α + κ − ν) (dann ist ν < γ) | [I], Teil B |
| **κ > γ, δ > 0, ν < κ, sonst** | **neu hier** |

α Übergang ins zweite Stadium, κ und γ Genesung im ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Geburten und Sterbefälle, Γ = (γ + μ)(α + κ + μ)/(α + γ + μ), 1/Γ ist die mittlere Dauer der Infektion.

**Idee.** Nach [I] bleibt je Stadt eine Ungleichung für die Empfänglichen, die Immunen und das zweite Stadium. Die Speicherfunktion ist eine Summe von zwei Gliedern, im Wesentlichen vom Typ q − 1 − ln q, eines für die Immunen, eines für eine Mischung aus Immunen und zweitem Stadium.
In passenden Koordinaten zerfällt die Ungleichung in ein gewichtetes Mittel aus zwei Ungleichungen, die beide nur noch von einer Zahl β abhängen. Die eine (𝒦, Abschnitt 5) gehört zur Stadt ohne Impfung, die andere (Φ, Abschnitt 6) zum Rückfluss durch die Impfung und folgt aus der Ungleichung zwischen arithmetischem und geometrischem Mittel.

## 2. Satz

Modell und Voraussetzungen wie [A], Abschnitt 2: jede Stadt mit eigenen Raten, α > 0, γ + μ > 0, alle übrigen Raten ≥ 0, W^A + W^I irreduzibel, und ohne Infektion gibt es Empfängliche (X > 0).

> **Satz.** Sei R0 > 1. Dann läuft jeder Verlauf, der mit Infizierten startet, in das eine Gleichgewicht mit Infizierten, und dieses ist stabil gegen kleine Störungen.

R0 ≤ 1 ist [I], Teil C (dort für δ > 0 formuliert).

**Neu zu zeigen** ist nach der Tabelle nur der Fall (Geburten hier und ab jetzt in κ, γ, ν eingerechnet, das ändert nichts an diesen Ungleichungen)

```
κ > γ ,   δ > 0 ,   ν < κ ,   δ(κ − ν) ≥ (γ − ν)(α + κ − ν) .                                                (0)
```

## 3. Bezeichnungen

Wie [A], Abschnitt 3, mit eingerechneten Geburten. Zeit so, dass Γ = 1, Menge so, dass a* + y* = 1. Dann ist

```
r = α + κ ,  m = α + γ = rγ ,  a* = 1/r ,  y* = α/m ,  κa* + γy* = 1 ,   H = (ν+δ)/(1+δ) ,  P = 1/x* − 1 in alten Einheiten ,  ℓ = x* = 1/(HP)
n = νℓ ,  b = 1 + n ,  s = x/x* ,  u = s − 1 ,  v = y/y* ,  N = a + y = 1 − ℓu − Q ,  z* = b/δ ,  Q = z − z* ,  D = nu − δQ ,  h(q) = q − 1 − ln q ≥ 0
z' = κa + γy + νx − δz = N − 1 + D + λ(N − v) ,       v' = m(N − v) ,        λ := κ − 1 = (κ − γ)y* .              (1)
```

Aus κ > γ und κa* + γy* = 1 folgt **γ < 1 < κ**, also λ > 0. Sei Δ := κ − ν > 0. Benutzt werden nur Zustände mit a, y ≥ 0, a + y > 0, s > 0 und z > 0.

**Je Stadt zu zeigen** ist ([A], (2), ohne die Reserve h(j/e) ≥ 0): Es gibt S ≥ 0, Funktion von z und y, mit

```
F := h(1/s) + (u/s) D − S' ≥ 0 .                                                                              (2)
```

## 4. Koordinaten und Speicherfunktion

Sei ζ = z/z* > 0 und θ = n/b ∈ [0, 1). Sei zuerst in (0) ganz rechts „>“ (Gleichheit: Abschnitt 7). Setze c₀ = λ/(Δℓ) > 0 und für 0 ≤ η ≤ η₁ := m/(δΔ)

```
E(η) = ν + δ + (ν − 1)ηδ ,     G(η) = ℓδΔ(m − ηδΔ)/(m b E) ,     β(η) = b[ (κ + δ)/(δΔℓ) + c₀η ] .              (3)
```

E ist affin, E(0) > 0 und ΔE(η₁) = δΔ − (γ − ν)(r − ν) > 0. Also ist E > 0 auf [0, η₁], und G ist stetig, positiv für η < η₁ und bei η₁ null.

**Wahl von η.** Sei g(η) = Gβ für β ≥ 1 und g(η) = G(1 + θβ)/(1 + θ) für β ≤ 1. Das ist stetig (bei β = 1 ist beides G) und bei η₁ null. Bei η = 0 ist Gβ = (κ + δ)/(ν + δ) > 1, und für β ≤ 1 auch G ≥ Gβ > 1, also g(0) > 1. **Wähle η in (0, η₁) mit g(η) = 1.** Ab hier ist η fest. Mit q := max(1, β) heißt das

```
β ≥ 1:   G = 1/β ,          β ≤ 1:   G = (1 + θ)/(1 + θβ) .
```

Setze Z = v − 1 − ηδQ, d = 1 + β, M = d − c₀Z, B = s − M + βζ. Einsetzen von (1) gibt (`identities.py`)

```
ζ' = −(δΔℓ/b) B ,          Z' = −(mE/(δΔ)) [ b( GB − ζ + 1 ) − (ν − 1)(δ/E) Z ] ,                              (4)
h(1/s) + (u/s)D = b[ h(ζ/s) − h(ζ) ] + n h(s) = b{ (1 − θ)[ h(ζ/s) − h(ζ) ] + θ[ ζ/s − ζ + s − 1 ] } .           (5)
```

(Im letzten Schritt heben sich die Logarithmen weg: h(ζ/s) − h(ζ) + h(s) = ζ/s − ζ + s − 1.)

**M ≥ s > 0.** Es ist (bζ − ns)/(Δℓ) − B = (κa + γy)/(Δℓ) ≥ 0 und β ≥ b(κ + δ)/(δΔℓ) > b/(Δℓ). Also ist B < βζ, das heißt s < M.

**Speicherfunktion.** Sei χ(ζ) = ζ^(−1/2) für ζ ≥ 1 und χ(ζ) = 1 − ½ ln ζ für ζ ≤ 1. Setze

```
σ_K = (1 − χ²)/q ,   σ_Φ = (1 − 1/ζ)/q ,   σ = (1 − θ)σ_K + θσ_Φ ,   W = d/M − 1 ,
S = (b²/(δΔℓ)) ∫₁^ζ σ  +  (1 + θβ)(δΔ/(mE)) ∫₀^Z W dZ .                                                      (6)
```

Ausgerechnet: ∫₁^ζ qσ_Φ = h(ζ), ∫₁^ζ qσ_K ist h(ζ) für ζ ≥ 1 und (3/2)(ζ ln ζ − ζ + 1) − ¼ζ ln²ζ für ζ ≤ 1, und ∫₀^Z W dZ = (d/c₀) h(M/d). σ hat das Vorzeichen von ζ − 1 (denn χ ist fallend, χ(1) = 1) und W das von Z.
Also ist S stetig differenzierbar, S ≥ 0, und S = 0 nur für ζ = 1, Z = 0, das heißt z = z*, y = y*.

**Zerlegung.** Setze

```
𝒦 = h(ζ/s) − h(ζ) + σ_K B + W[ B/q − (ζ − 1) ] ,
Φ = ζ/s − ζ + s − 1 + σ_Φ B + W T ,       T = 2s − (1 − β)ζ − M  (β ≤ 1) ,     T = (1 + 1/β)s − M/β  (β ≥ 1) .
```

Dann ist

```
F/b = (1 − θ)𝒦 + θΦ + ρ (d − M)²/M ,        ρ = ℓ(ν + δ)Δ/(λbE) > 0 .                                          (7)
```

*Beweis.* Sei g₁ = (ν − 1)δ/(E b c₀) (darf negativ sein). Wegen c₀Z = d − M trägt das zweite Glied von S zu F/b nach (4) genau (1 + θβ)W[ GB − (ζ − 1) − g₁(d − M) ] bei. Mit der Wahl von G ist, in beiden Fällen,

```
(1 + θβ)[ GB − (ζ − 1) − g₁(d − M) ] = θT + (1 − θ)[ B/q − (ζ − 1) ] + ( θ − (1 + θβ)g₁ )(d − M) ,
```

und θ − (1 + θβ)g₁ = ρ. Beides ist Ausmultiplizieren (`identities.py`). Es bleibt W(d − M) = (d − M)²/M. ∎

> **Kern.** Für alle β > 0, ζ > 0 und 0 < s ≤ M gilt: **𝒦 ≥ 0**, mit Gleichheit nur für s = ζ = 1, M = d, und **Φ ≥ 0**.

Wegen θ < 1 ist damit F ≥ 0, und F = 0 nur für s = 1, z = z*, y = y*, also (N = 1) auch a = a*.

## 5. Der Kern, erster Teil: 𝒦 ≥ 0

Sei Y = χ²ζ, und es sei e = s + 1 − (1 − β)ζ für β ≤ 1, e = s + β für β ≥ 1. (Bei β = 1 ist beides gleich. e ist hier nicht a/a*.) Ferner sei t = s/ζ. Es ist h(1/t) = ln t + 1/t − 1. Für ζ ≥ 1 ist Y = 1.
Für ζ < 1 ist dY/dζ = χ² − χ > 0, also Y < 1.

**Schritt 1: M weg.** σ_K = (1 − χ²)/q eingesetzt und ausmultipliziert ist

```
𝒦 = ln s + ζ/s − 1 − (1/q)[ d + χ²(s + βζ) ] + (1/q)[ χ²M + d e/M ] .                                          (8)
```

In M ≥ s wird (8) kleinstmöglich entweder bei M = √(de)/χ, falls e > 0 und

```
de ≥ χ²s² ,                                                                                                   (9)
```

oder sonst bei M = s. Die Werte sind

```
K  := ln s + ζ/s − 1 − (1/q)[ d + χ²(s + βζ) − 2χ√(de) ]        (falls (9) gilt),                                (10)
K₀ := ln s + (d + β²ζ)/s − 1 − βY  (β ≤ 1) ,        K₀ := ln s + (d + ζ)/s − 1 − Y  (β ≥ 1) .                     (11)
```

Bei Gleichheit in (9) ist K = K₀.

**Schritt 2: K₀ > 0.** Wegen ln s + A/s ≥ 1 + ln A ist K₀ ≥ ln(1 + β + β²ζ) − βY beziehungsweise K₀ ≥ ln(1 + β + ζ) − Y.

- *ζ ≥ 1:* Y = 1. Es ist ln(1 + β + β²) − β > 0 auf (0, 1], denn die Ableitung ist (β − β²)/(1 + β + β²) ≥ 0. Und ln(2 + β) − 1 ≥ ln 3 − 1 > 0 für β ≥ 1.
- *ζ < 1, β = 1:* g(ζ) := ln(2 + ζ) − Y hat g' = 1/(2 + ζ) − χ(χ − 1) und g'' = −1/(2 + ζ)² + (2χ − 1)/(2ζ) > −1/4 + 1/2 > 0. g ist also konvex und liegt über der Tangente in 0,54: g(0,54) = 0,00816…, g'(0,54) = −0,00931…. Die Tangente fällt, ihr Wert bei ζ = 1 ist 0,0038… > 0. Also g > 0.
- *ζ < 1, β ≥ 1:* ln(1 + β + ζ) − Y ≥ g(ζ) > 0.
- *ζ < 1, 0 < β < 1:* f(β) := ln(1 + β + β²ζ) − βY hat f(0) = 0, f'(0) = 1 − Y > 0, f(1) = g(ζ) > 0. f'' hat das Vorzeichen von 2ζ(1 + β + β²ζ) − (1 + 2βζ)² = 2ζ − 1 − 2βζ − 2β²ζ², das fällt in β. Also steigt f' erst und fällt dann (oder fällt nur), f steigt daher erst und fällt dann höchstens noch. Also f > 0 auf (0, 1].

Ab hier gilt (9), und zu zeigen ist K ≥ 0.

**Schritt 3: ζ ≥ 1, β ≤ 1.** Hier ist χ² = 1/ζ, χ²s = t. Mit R := √(d(t + 1/ζ − 1 + β)) = √(de/ζ) ist

```
K = ln ζ + ln t + 1/t − t − 2d + 2R ,      (9) ⟺ R ≥ t ,      ∂K/∂ζ (t fest) hat das Vorzeichen von ζ²(t − 1 + β) + ζ − d .
```

(Denn ∂K/∂ζ = 1/ζ − d/(ζ²R), und ζR ≥ d ⟺ ζ²R² ≥ d².)

*t ≥ 1:* Für ζ ≥ 1 ist ζ²(t − 1 + β) + ζ ≥ β + 1 = d. K wächst also in ζ, es genügt ζ = 1. R wird dabei nicht kleiner, R ≥ t bleibt. Bei ζ = 1 ist R² = d(t + β), R − d = d(t − 1)/(R + d), also
K = h(1/t) − (t − 1) + 2(R − d) = h(1/t) − (t − 1)²d/(R + d)². Aus ln t ≥ 2(t − 1)/(t + 1) folgt h(1/t) ≥ (t − 1)²/(t(t + 1)). Und (R + d)² = d(t + 2β + 1 + 2R).
Es genügt also t² + t ≤ t + 2β + 1 + 2R. Das stimmt: t² ≤ R² = t + β + βt + β² ≤ 2t + 2β ≤ 2R + 2β. Also K ≥ 0, null nur für t = 1 (und ζ = 1).

*t < 1:* R fällt in ζ, (9) gilt also auf einem Intervall [1, ζ_e] (oder [1, ∞), dann K → ∞ für ζ → ∞). Bei ζ = 1 ist ∂K/∂ζ < 0. Am Ende ζ_e ist K = K₀ > 0. Bleiben Stellen ζ > 1 mit ∂K/∂ζ = 0, also R = dp mit p := 1/ζ, η̃ := 1 − p ∈ (0, 1).
Dort ist t = dp² − p + 1 − β, und mit ln s ≥ 1 − 1/s = 1 − p/t wird

```
K ≥ η̃/t − dη̃² − η̃ = η̃[ 1/t − 1 − dη̃ ] ,          t(1 + dη̃) = 1 − βη̃ − 2βdη̃² + d²η̃³ .
```

R ≥ t heißt dη̃² ≤ β + βη̃, also dη̃ ≤ ½(β + √(β² + 4βd)) < β + √(βd). Das ist gerade die Bedingung für d²η̃² < β + 2βdη̃ (β² + β = βd). Also t(1 + dη̃) < 1 und K > 0.

**Schritt 4: ζ ≥ 1, β ≥ 1.** Mit R := √(d(t + β/ζ)) = √(de/ζ) ist

```
K = ln ζ + ln t + 1/t − 3 − (1 + t)/β + 2R/β ,    (9) ⟺ R ≥ t ,    ∂K/∂ζ (t fest) hat das Vorzeichen von ζ²t + βζ − d .
```

*t ≥ 1:* K wächst in ζ, es genügt ζ = 1, und R ≥ t bleibt. Wie eben ist dort K = h(1/t) − (t − 1)²d/(β(R + d)²), und es genügt t² + t ≤ β(t + 2β + 1 + 2R). Die rechte Seite ist ≥ 3βt + 2β² + β, die linke wegen t² ≤ d(t + β) höchstens (2 + β)t + β + β². Das genügt für β ≥ 1. Also K ≥ 0, null nur für t = 1, ζ = 1.

*t < 1:* K fällt in ζ, bis ζ²t + βζ = d ist, und wächst dann. Diese Stelle liegt bei ζ > 1. Mit p = 1/ζ, η̃ = 1 − p ist dort R = dp, t = p(dp − β) = (1 − η̃)(1 − dη̃), s = 1 − dη̃ > 0, und mit ln s ≥ 1 − 1/s wird K ≥ η̃[ 1/t − 1 − dη̃/β ].
Es ist (1 − dη̃)(1 + dη̃/β) ≤ 1 wegen β ≥ 1, also t(1 + dη̃/β) < 1 und K > 0. ((9) wird hier nicht gebraucht.)

**Schritt 5: ζ < 1, zurück auf β ∈ {0, 1, ∞}.** Halte s und ζ fest.

- *β ≤ 1:* K = ln s + ζ/s − 1 − d − χ²(s + βζ) + 2χ√((1 + β)(1 + s − ζ + βζ)). Das ist **konkav in β**, denn das geometrische Mittel zweier affiner positiver Funktionen ist konkav. (Die Formel ist auch für β = 0 sinnvoll.) (9) ist (1 + β)(1 + s − ζ + βζ) ≥ χ²s², die linke Seite wächst in β. (9) gilt also für kein β ≤ 1 (dann ist nichts zu zeigen) oder auf einem Intervall [β₀, 1], mit β₀ = 0, oder β₀ > 0 und Gleichheit in (9), also K = K₀ > 0 bei β₀.
  K > 0 für alle β ∈ (0, 1] mit (9) folgt damit aus **K ≥ 0 bei β = 0** (falls (9) dort gilt) und **K > 0 bei β = 1**.
- *β ≥ 1:* Mit a₁ := 1/β ∈ (0, 1] ist K = ln s + ζ/s − 2 − a₁ − a₁χ²s − Y + 2χ√((1 + a₁)(1 + a₁s)), wieder **konkav in a₁**. (9) ist (1 + 1/a₁)(1/a₁ + s) ≥ χ²s², das gilt für alle kleinen a₁, also auf einem Intervall (0, a₂] mit a₂ = 1 oder Gleichheit in (9) bei a₂, dann K = K₀ > 0.
  Bei a₁ → 0 ist K → ln s + ζ/s − 2 − Y + 2χ = h(1/t) + 1 − Y > 0, denn ln s = ln t + ln ζ = ln t − 2(χ − 1). Es bleibt wieder **K > 0 bei β = 1**.

**Schritt 6: ζ < 1, β = 0.** Mit k = √(1 + s − ζ) ist K = h(1/s) − (k − χs)²/s, und (9) heißt k ≥ χs.
Dann ist s ≤ 1: Für s > 1 wäre s(χ²s − 1) > χ² − 1 ≥ 2(χ − 1) = −ln ζ ≥ 1 − ζ, gegen (9).
Bei festem s ≤ 1 betrachte k(ζ) − χ(ζ)s auf 0 < ζ ≤ 1. Die Ableitung ½(s/ζ − 1/k) fällt in ζ und ist null bei ζ = s, denn dort ist k = 1. Das Maximum ist also 1 − sχ(s), und das ist ≥ 0, weil sχ(s) ≤ Y(s) ≤ 1 ist. Mit ln s = 2 − 2χ(s) folgt

```
K ≥ h(1/s) − (1 − sχ(s))²/s = 1 − sχ(s)² = 1 − Y(s) ≥ 0 .
```

**Schritt 7: ζ < 1, β = 1.** Hier ist K = ln s + ζ/s − 3 − χ²s − Y + 2χ√(2(1 + s)), und (9) heißt χs ≤ √(2(1 + s)), also s ≤ s₁ für ein s₁ = s₁(ζ). Schreibe χ = 1 + w, also ζ = e^(−2w), w > 0, und setze ρ = √s, y₁ = √Y = (1 + w)e^(−w) < 1. Wegen √(2(1 + s)) ≥ 1 + √s ist

```
K ≥ J := 2 ln ρ + ζ/ρ² − 3 + 2χ − y₁² − χ²ρ² + 2χρ = h(1/t) + 1 − y₁² − (y₁√t − 1)² .                           (12)
```

*(i) t ≤ 1.* Bei festem t ist (12) in y₁ streng konkav. Bei y₁ = 0 ist der Wert h(1/t) ≥ 0. Bei y₁ = 1 ist er h(1/t) − (1 − √t)² ≥ 0, denn aus ln t ≥ ½(t − 1/t) folgt h(1/t) ≥ (1 − t)²/(2t) = (1 − √t)²(1 + √t)²/(2t). Also J > 0 für 0 < y₁ < 1.

*(ii) t ≥ 1, s ≤ 1,* also e^(−w) ≤ ρ ≤ min(1, √s₁). Bei festem w ist dJ/dρ = 2/ρ − 2ζ/ρ³ − 2χ²ρ + 2χ, bei ρ = e^(−w) also 2χ(1 − y₁) > 0. Und ρ⁴ d²J/dρ² = 6ζ − 2ρ² − 2χ²ρ⁴ fällt in ρ. dJ/dρ steigt also erst und fällt dann und wechselt höchstens einmal das Vorzeichen, von + nach −. Es genügen die Enden des Intervalls.
Links ist J = 1 − y₁² − (1 − y₁)² = 2y₁(1 − y₁) > 0. Rechts:

- w ≤ 1: Rechts ist ρ = 1 (denn χ ≤ 2 heißt s₁ ≥ 1), und J = 2w − w² − (2w + w²)e^(−2w). Das ist > 0, denn e^(2w) > (2 + w)/(2 − w) auf (0, 1]: Beide Seiten sind bei 0 gleich 1, und die Logarithmen haben die Ableitungen 2 und 4/(4 − w²) ≤ 4/3.
- w > 1: Rechts ist ρ² = s₁ < 1 und χρ² = √(2(1 + ρ²)) ≥ 1 + ρ. Also χ²ρ² = 2/ρ² + 2 und 2χ(1 + ρ) ≥ 2(1 + ρ)²/ρ² = 2/ρ² + 4/ρ + 2, zusammen J > 2 ln ρ + 4/ρ − 3 − y₁² ≥ 2(1 − 1/ρ) + 4/ρ − 4 = 2/ρ − 2 > 0.

*(iii) s > 1.* Dann ist s₁ > 1, also w < 1 (streng, weil χ < 2 sein muss). K selbst als Funktion von s auf [1, s₁] hat

```
K' = 1/s − ζ/s² − χ² + 2χ/√(2(1 + s)) ,        s³K'' = −s + 2ζ − 2χ( s/√(2(1 + s)) )³ ,
```

und die rechte Seite fällt in s. K' steigt also erst und fällt dann. An den Enden ist K > 0: bei s = 1 nach (ii), bei s₁ ist K = K₀ > 0. Ist K'(1) ≥ 0, dann wechselt K' höchstens einmal das Vorzeichen, von + nach −, und das Minimum liegt an einem Ende.
Ist K'(1) = 1 − ζ − w − w² < 0, dann ist ζ ≤ 5/8. (Sonst wäre w < ½ ln 1,6 < 0,24 und 1 − e^(−2w) ≥ 2w − 2w² ≥ w + w², weil w ≤ 1/3 ist.) Also ist K''(1) = −1 + 2ζ − χ/4 ≤ −1 + 5/4 − 1/4 = 0, K' fällt ab s = 1 und bleibt negativ, das Minimum liegt bei s₁. In beiden Fällen ist K > 0. ∎

*Gleichheit.* Nach Schritt 2 bis 7 ist 𝒦 = 0 nur für ζ = 1, t = 1 und M = √(de)/χ = d.

## 6. Der Kern, zweiter Teil: Φ ≥ 0

*β ≥ 1.* Sei k = 1/β ≤ 1, p = ds/M ∈ (0, d] und ϱ = M/(dζ) > 0. Ausmultipliziert ist, mit kd = 1 + k,

```
Φ = 1/(pϱ) + k(d − p)ϱ + (1 + k)p − 3 − k ≥ 2y₂ + (1 + k)p − 3 − k ,       y₂ := √( k(d − p)/p ) ≥ 0 ,
```

nach der Ungleichung zwischen arithmetischem und geometrischem Mittel in ϱ. Aus y₂² = (1 + k)/p − k folgt p = (1 + k)/(y₂² + k). Die rechte Seite ist also (y₂ − 1)²(2y₂ + 1 − k)/(y₂² + k) ≥ 0, weil k ≤ 1 ist.

*β ≤ 1.* Sei p = s/M ∈ (0, 1] und ϱ = M/ζ > 0. Ausmultipliziert ist

```
Φ = (1 − p)ϱ + (1/p − 1 + β²)/ϱ − 2d(1 − p) ≥ 2√( (1 − p)(1/p − 1 + β²) ) − 2d(1 − p) .
```

Das ist ≥ 0, denn 1/p − 1 + β² − d²(1 − p) = 1/p − 2d + d²p = (1 − dp)²/p ≥ 0. ∎

## 7. Gleichheit in (0)

Sei δΔ = (γ − ν)(r − ν) > 0. Dann ist ν < γ < 1. Nimm η = η₁. Dann ist E(η₁) = 0, und aus (1) folgt Z' = −(m(1 − ν)/Δ) Z, ohne weitere Glieder. Auf einem beschränkten Verlauf, der für alle Zeiten von −∞ bis ∞ besteht, ist also **Z = 0**, das heißt M = d mit β = β(η₁).
Mit S = (b²/(δΔℓ)) ∫₁^ζ σ gilt auf solchen Verläufen F/b = (1 − θ)𝒦 + θΦ ≥ 0, denn W = 0 für M = d, und M ≥ s gilt wie in Abschnitt 4. F = 0 nur für s = 1, z = z* und dann (Z = 0) y = y*.

## 8. Konvergenz

Wie [A], Abschnitt 8, auf der ω-Limesmenge Ω. V ist dieselbe Funktion, für Städte mit (0) mit **U_i = S_i/Γ_i**, wobei S_i mit z_i/(a_i* + y_i*), y_i/y_i* und den durch Γ_i geteilten Raten gebildet ist. Für die übrigen Städte ist U_i das aus [A], [N] oder [I]. Zu prüfen ist nur, was sich ändert:

1. Punkt 1 und 2 dort gelten wörtlich: Durch einen Punkt von Ω mit Infizierten läuft ein Verlauf von −∞ bis ∞ mit a, y, J > 0 und z > 0, auf dem x nach unten durch eine positive Zahl beschränkt ist.
2. S ist dort endlich, stetig differenzierbar und ≥ 0, denn z > 0 und M ≥ s > 0.
3. V fällt nach (2) und Abschnitt 4 bis 7 und hält a_i von 0 fern (Glied 𝒢(a_i)), damit y_i und z_i. Punkt 3 und 4 dort gelten also.
4. Auf dem Grenzverlauf ist in jeder Stadt mit (0) immer F = 0, also s = 1, z = z*, y = y*, a = a*. Die übrigen Städte sind nach [A], Punkt 5, im Gleichgewicht. Also liegt das Gleichgewicht in Ω.
5. **Stabil** nach [I], Teil D (dort für alle Raten von SAIRS; für δ = 0 siehe [A], Punkt 6). Der Verlauf kommt dem Gleichgewicht beliebig nahe und bleibt dann dort. ∎

## 9. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, etwa 30 Sekunden, Ausgaben in `results/`. Bis auf `identities.py` Gleitkommarechnung, also Prüfung und kein Beweis.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identities.py` | (1), (3), (4), (5), (7), M ≥ s, (8), (11), die kritischen Punkte in Schritt 3 und 4, Schritt 6, die Stammfunktionen, Abschnitt 6 und 7, exakt. Die Tangente in Schritt 2 mit 8 Stellen | stimmt | falsches Vorzeichen bei (ν − 1) fällt auf |
| `kernel.py` | 𝒦 ≥ 0 und Φ ≥ 0 in je 24 Millionen Zuständen, β bis e^±8, ζ von e^(−14) bis e^10 | nie verletzt | je Ungleichung drei bis fünf falsche Fassungen (unter anderem q = 1 und M < s erlaubt): jedes Mal verletzt |
| `network.py` | V' ≤ 0, aus dem Modell und den Ableitungen von V in den alten Raten, 800 Netze, 1 bis 4 Städte, alle mit (0), ν von 0 bis fast κ | nie positiv | ohne das erste Glied von S: 184 von 800 Netzen positiv. Ohne das zweite: 32. Ohne den Faktor 1 + θβ: 19 |
| `network.py` | 120 simulierte Netze | alle am Ende im Gleichgewicht | keine |

## 10. Was offen bleibt

Für dieses Modell bei R0 > 1 nichts, falls der Beweis hält. Nicht erfasst sind mehr als zwei Stadien, mehr als eine Immunstufe, eine Latenzzeit davor und Todesfälle durch die Krankheit.

## 11. Schwache Stellen

1. **Nur eine zweite Sitzung desselben KI-Modells hat den Beweis geprüft**, kein Mathematiker. Am heikelsten: (7), in Abschnitt 5 Schritt 5 (Konkavität und die Enden der Intervalle), Schritt 7 (ii) und (iii), und in Schritt 2 der knappe Abstand (ln(2 + ζ) − Y wird nur etwa 0,008 groß).
2. Der Satz ohne Bedingungen setzt fünf Beweise zusammen: diesen, [A], [N] (a) und [I], Teil B und D. Fällt einer, fehlt sein Fall.
3. In `network.py` erfüllen alle Städte (0). Gemischte Netze hat der Prüfer gerechnet (`pruefungen/netz-kappa-gross.md`, Abschnitt 5), ohne Verstoß. Netze mit einer Stadt nach [N], Zeile (a), oder mit Gleichheit in (0) sind nur simuliert, V' ist dort nicht gerechnet.

## 12. Änderungen

**Seit dem geprüften Stand `ab65384`** (Befunde aus `pruefungen/netz-kappa-gross.md`, Abschnitt 2). Satz, Beweis und Programme sind gleich geblieben.

- Befund 1, Abschnitt 1: Der Name der Ungleichung für Φ ist berichtigt.
- Befund 2, Abschnitt 5, Schritt 5: Halbsatz für den Fall, dass (9) für kein β ≤ 1 gilt.
- Befund 3: Kopf und Abschnitt 11, Prüfstand und gemischte Netze.
- Befund 4: Hinweis auf diesen Satz in [A], [N] und [I], dazu in `verallgemeinerung/impfung-netz-langsam/SATZ.md`.
