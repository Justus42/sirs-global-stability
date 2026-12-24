# Impfung und zwei Infektionsstadien auf mehreren Städten

Stand 23.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Beweis von Hand, nicht in Lean. Eine zweite Sitzung desselben KI-Modells hat den Stand `0835909` geprüft und keine Beweislücke gefunden (`pruefungen/pr-123.md`, Pull Request 127). Danach sind nur ihre vier Textbefunde eingearbeitet, der Beweis ist unverändert. Kein Mathematiker hat das gelesen. Neuheit: **unbekannt**, nicht gesucht.
Vorgänger, hier **[I]**: `verallgemeinerung/impfung/SATZ.md` (Modell in Abschnitt 3 und 4, Schritt 1 und 4, Teil D). Alles, was der Beweis daraus benutzt, steht in Abschnitt 6 bis 8 mit Fundstelle.

## 1. Antwort

Gefragt war: SAIRS mit Impfung auf mehreren verbundenen Städten, jede mit eigenen Raten. Läuft bei R0 > 1 jeder Verlauf mit Infizierten in dasselbe Gleichgewicht?
**Teilweise beantwortet: Ja in den Fällen der Tabelle, sonst offen. Ein Gegenbeispiel wurde nicht gefunden.**
**Nachtrag 24.12.2026:** Inzwischen für alle Raten mit Ja beantwortet, siehe `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md` (behauptet). Der Beweis dort benutzt Zeile (a) von hier.

α Übergang ins zweite Stadium, κ und γ Genesung im ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Geburten und Sterbefälle. Γ = (γ + μ)(α + κ + μ)/(α + γ + μ), 1/Γ ist die mittlere Dauer der Infektion.
Jede Stadt muss **eine** der Zeilen erfüllen, verschiedene Städte dürfen verschiedene Zeilen erfüllen.

| | Bedingung an die Stadt | Beweis |
|---|---|---|
| alt | κ = γ, jede Impfrate | [I], Teil A, auch in (a) enthalten |
| alt | ν ≤ κ ≤ γ und ν < γ | [I], Teil B |
| alt | ν < γ < κ und δ(κ − ν) < (γ − ν)(α + κ − ν) | [I], Teil B |
| **(a)** | κ ≥ γ und δ(κ − ν) ≤ Γ(ν + μ + δ). Enthält κ ≥ γ mit ν ≥ κ | **neu hier** |
| **(b)** | κ < γ, κ ≤ ν, κ + δ ≤ α + γ, dazu **entweder** 5δ ≤ 6(ν + μ) **oder** (δ ≤ 2(ν + μ) und 50δ ≤ α + γ + μ) | **neu hier** |
| (c) | Bedingung (M) aus Abschnitt 4, für gegebene Raten numerisch prüfbar | **neu hier** |

R0 darf beliebig groß sein, die Ansteckung beliebig auf die beiden Stadien und die Städte verteilt. SEIRS (κ = 0, erstes Stadium nicht ansteckend) fällt bei γ > 0 unter (b), **wenn auch die übrigen Bedingungen von (b) gelten**. Von selbst gelten dort nur κ ≤ ν und κ < γ. SEIRS ist damit also nicht ganz erledigt. (Bei γ = 0 < μ gehört es zu (a).)

**Medizinisch gelesen:** (b) ist der übliche Fall, dass man eher aus dem zweiten Stadium genest. Hält die Immunität deutlich länger als die Infektion, wird im Wesentlichen nur noch verlangt, dass **mindestens halb so schnell geimpft wird, wie die Immunität verloren geht**
(Geburten zählen mit). Dazu kommt κ + δ ≤ α + γ. Das schließt bei langer Immunität nur Raten aus, bei denen κ fast so groß wie γ und α sehr klein ist, oder extrem viele Geburten.
Beispiel: Latenz 5 Tage, ansteckend 7 Tage, Immunität im Mittel 1 Jahr, Impfung im Mittel alle 2 Jahre. Das ist gerade noch abgedeckt, **es liegt ohne Geburten genau auf der Grenze** δ = 2ν von (b). Impfung alle 5 Jahre ist nicht mehr abgedeckt. Das heißt nicht, dass die Aussage dort falsch ist.

**Der Grund:** Die Infektionen lassen sich mit der bekannten Funktion über alle Städte bilanzieren. Übrig bleibt je Stadt eine Aussage, in der nur der Verlauf der Empfänglichen dieser Stadt vorkommt. Der Rückfluss aus der Immunität ist ein gewichtetes Mittel
ihrer Vergangenheit. Unter (M) dämpft er stark genug.

## 2. Was schon bekannt war

**Ottaviano, Sensi, Sottile, arXiv 2202.02993v2**, im Volltext gelesen: Viele Gruppen, aber α, δ, κ, γ in allen Gruppen gleich, nur μ_i, ν_i und die Ansteckungsraten verschieden. Global bewiesen sind δ = 0 (Theorem 14) und κ = γ
unter (μ_i + ν_i)S_i* ≥ δR_i* und γ > ν_i (Theorem 15), lokale Stabilität unter technischen Bedingungen (Theorem 10). In den Bezeichnungen der Arbeit:

> We leave as open problem the study of the global asymptotic stability of the endemic equilibrium for the SAIRS model with vaccination, in the case β_A ≠ β_I and δ_A ≠ δ_I.

**Dieses Repo:** Für Netze die Zeilen „alt“, dazu R0 ≤ 1 und die lokale Stabilität für alle Raten ([I], Teil C und D). Für **eine** Stadt ist die Frage ganz beantwortet (`verallgemeinerung/vermutung-15-ganz/SATZ.md`, behauptet).
Der Beweis dort überträgt sich nicht einfach auf Netze: Seine Funktion ist auf eine einzige Ansteckungsgleichung zugeschnitten.

## 3. Modell und Bezeichnungen

Das Modell ist (1) aus [I], Abschnitt 4: alle Größen einer Stadt durch X geteilt, den Anteil der Empfänglichen ohne Infektion. x Empfängliche, a und y die beiden Stadien. Der Stadtindex fehlt, wo nur eine Stadt vorkommt.

**Ab hier sind Geburten eingerechnet:** κ, ν stehen für κ + μ, ν + μ, und g = γ + μ. δ und α bleiben. Die Bedingungen lauten damit: (a) κ ≥ g, δ(κ − ν) ≤ Γ(ν + δ). (b) κ < g, κ ≤ ν, κ + δ ≤ m, dazu 5δ ≤ 6ν oder (δ ≤ 2ν und 50δ ≤ m), m = α + g.
(κ + δ ≤ m ist dasselbe wie κ + δ ≤ α + γ in den alten Raten, μ steht auf beiden Seiten.)

```
x' = A(1 − x) − δ(a + y) − J ,   a' = J − r a ,   y' = α a − g y ,     J_i = x_i Σ_j (W^A_ij a_j + W^I_ij y_j)
A = ν + δ ,  r = α + κ ,  m = α + g ,  Γ = r g/m ,  k = ν − κ
D₁ = m + κ + δ ,  D₀ = m(Γ + δ) ,  H = Γ(ν + δ)/(Γ + δ)
P = 1/x* − 1 ,  R = 1/x* = 1 + P ,  s = x/x* ,  u = s − 1 ,  h(q) = q − 1 − ln q ≥ 0
```

`*` ist das Gleichgewicht mit Infizierten (bei R0 > 1 genau eines, positiv, [I], Abschnitt 5), ein Dach die Abweichung davon. Es ist a* + y* = J*/Γ, also **J* = H P x***. Zweimal gebraucht: m(Γ − κ) = α(g − κ).

**Der Rückfluss.** Setze ẑ = −(x̂ + â + ŷ). Dann fällt J aus zwei der drei Gleichungen heraus:

```
x̂' = −ν x̂ + δ ẑ − Ĵ ,     ẑ' = k x̂ + (g − κ) ŷ − (κ + δ) ẑ ,     ŷ' = −α(x̂ + ẑ) − m ŷ .            (1)
```

Auf einem beschränkten Verlauf, der für alle Zeiten von −∞ an gegeben ist, ist deshalb

```
ẑ(t) = ∫₀^∞ K(τ) x̂(t − τ) dτ ,     K̂(λ) = [ k(λ + m) − m(Γ − κ) ] / (λ² + D₁λ + D₀)     (Laplace),     H = ν − δK̂(0) .       (2)
```

D₁, D₀ > 0, K klingt also exponentiell ab. Die Diskriminante ist D₁² − 4D₀ = (m − κ − δ)² − 4α(g − κ). −p₁, −p₂ sind die Nullstellen des Nenners, G und φ die Funktionen mit Ĝ = 1/Nenner und φ̂ = (λ + m)/Nenner. Also

```
K = kφ − m(Γ − κ)G ,     ∫G = 1/D₀ ,     ∫φ = m/D₀ = 1/(Γ + δ) .                                          (3)
```

## 4. Satz

**(M)** Es gibt endlich viele c_i ≥ 0, p_i > 0 und ein stetiges, exponentiell abklingendes D ≥ 0 mit

```
−δK(t) ≤ H [ C(t) + D(t) ]  für alle t ≥ 0 ,   C(t) = Σ c_i p_i e^{−p_i t} ,     und     c + 2d ≤ 1 ,   c = Σ c_i ,  d = ∫D .
```

**Satz.** Seien in jeder Stadt α, δ, γ + μ > 0 und alle übrigen Raten ≥ 0, W^A + W^I irreduzibel (bei einer Stadt: positiv) und R0 > 1. Erfüllt jede Stadt eine der drei alten Bedingungen oder (a) oder (b) oder (M),
dann läuft jeder Verlauf, der mit Infizierten startet, in das eine Gleichgewicht mit Infizierten. Es ist auch stabil gegen kleine Störungen.

„Mit Infizierten“ heißt wie in [I]: Jemand ist in einem Stadium, aus dem man noch anstecken kann oder dorthin gelangt.

## 5. (a) und (b) erfüllen (M)

**(a).** κ ≥ g heißt m(Γ − κ) = α(g − κ) ≤ 0. Die Nullstellen sind also reell, und bei λ = −m hat der Nenner den Wert α(g − κ) ≤ 0, also p₁ ≤ m ≤ p₂. Damit ist φ = [(m − p₁)e^{−p₁t} + (p₂ − m)e^{−p₂t}]/(p₂ − p₁) eine Summe mit Gewichten ≥ 0
(bei p₁ = p₂ = m ist φ = e^{−mt}), und G ≥ 0. In (3) ist der zweite Summand ≥ 0.

- ν ≥ κ: K ≥ 0, es genügt C = D = 0.
- ν < κ: −δK ≤ δ(κ − ν)φ. Wähle C = (δ/H)(κ − ν)φ und D = 0. Dann ist c = (δ/H)(κ − ν)/(Γ + δ) = δ(κ − ν)/(Γ(ν + δ)) ≤ 1. Das ist gerade (a). ∎

**(b), Vorbereitung.** Jetzt ist k ≥ 0 und Γ > κ. Der Nenner hat bei −m den Wert m(Γ − κ) > 0, und wegen κ + δ ≤ m ist D₁/2 ≤ m. Setze

```
B₀ = (δ/H) m(Γ − κ) ,     p' = D₀/D₁ ,     C(t) = B₀ M e^{−p't}  mit  M = sup_{t ≥ 0} e^{p't}G(t) ,     ϱ = c D₀/B₀ = M D₁ .
```

Dann ist B₀G ≤ C, nach (3) also −δK/H = B₀G − (δ/H)kφ ≤ C + D mit D = (δ/H)k φ⁻, φ⁻ = max(−φ, 0). Aus B₀/D₀ = δ(Γ − κ)/(Γ(ν + δ)) folgt

```
c + 2d = ϱ δ(Γ − κ)/(Γ(ν + δ)) + 2(δ/H)k ∫φ⁻ .                                                            (4)
```

**(b), reelle Nullstellen.** Dann ist p₁ ≤ p₂ < m, also φ = [(m − p₁)e^{−p₁t} − (m − p₂)e^{−p₂t}]/(p₂ − p₁) ≥ 0, ebenso bei p₁ = p₂. Der zweite Summand in (4) ist 0.
Mit a_i = p_i − p' = p_i²/(p₁ + p₂) ist e^{p't}G = (e^{−a₁t} − e^{−a₂t})/(a₂ − a₁). Das Maximum davon ist (a₂/a₁)^{−a₁/(a₂−a₁)}/a₂, mit x = p₁/p₂ ≤ 1 also

```
ϱ = (1 + x)² x^{2x²/(1−x²)} ≤ 4/e < 3/2          (x = 1 als Grenzwert) .
```

*Beweis der Schranke.* Zu zeigen ist −x² ln x/(1 − x²) − ln((1 + x)/2) ≥ 1/2. Wegen −ln x ≥ 2(1 − x)/(1 + x) ist das erste Glied mindestens 2x²/(1 + x)². Mit v = 2/(1 + x) ∈ [1, 2) ist die Summe also mindestens (2 − v)²/2 + ln v.
Das ist 1/2 bei v = 1 und hat die Ableitung (v − 1)²/v ≥ 0.

Also ist c + 2d ≤ (3/2)δ/(ν + δ) ≤ 1, falls δ ≤ 2ν ist. Beide Fälle von (b) enthalten das. ∎

**(b), komplexe Nullstellen.** Zeiteinheit so, dass Γ = 1. Sei b = √(1 − κ) ∈ (0, 1], p = D₁/2, ω = √(D₀ − p²) > 0, T = p/ω, q = e^{−πT}, X = m − κ − δ ≥ 0. Dann ist 4ω² = 4D₀ − D₁² = 4mb² − X².

*Vorab.* Aus α(g − κ) = mb² und α + (g − κ) = m − κ folgt (m − κ)² ≥ 4mb². Also ist m ≥ 2b√m + 1 − b², also (√m − b)² ≥ 1, also √m ≥ 1 + b.

*T² ≥ 3.* Mit 1 + δ = m + b² − X ist

```
1/(1 + T²) = 1 − p²/D₀ = (4mb² − X²) / (4m(m + b² − X)) ≤ b²/m ≤ b²/(1 + b)² ≤ 1/4 ,
```

denn die erste Ungleichung ist (X − 2b²)² ≥ 0.

*T² ≥ δ.* T² = D₁²/(4D₀ − D₁²), D₁² ≥ (m + δ)² ≥ 4mδ und 4D₀ − D₁² ≤ 4m.

*T² ≥ m/(2δ).* 4D₀ − D₁² = 4mb² − X² ≤ (m − κ)² − (m − κ − δ)² ≤ 2δ(m − κ) ≤ 2δm und D₁² ≥ m².

*Der Teil mit G.* Es ist G = e^{−pt} sin(ωt)/ω. Sei η = arctan(1/T) ∈ (0, π/6] und a = p − p'. Aus p' = (p² + ω²)/(2p) folgt a² + ω² = p'² und ω/a = 2T/(T² − 1) = tan 2η. Das Maximum von e^{−at} sin(ωt)/ω ist
e^{−(a/ω)arctan(ω/a)}/√(a² + ω²) = e^{−2η cot 2η}/p'. Mit D₁²/D₀ = 4T²/(1 + T²) = 4cos²η folgt

```
ϱ = 4 cos²η · e^{−2η cot 2η} ,     (ln ϱ)' = 2(2η − sin 2η)/sin²(2η) ≥ 0 .
```

ϱ wächst also mit η. Bei T = √3, η = π/6 ist ϱ = 3e^{−π/(3√3)} < 1,64. Bei T = 5 ist ϱ < 1,4915.

*Der Teil mit φ.* Sei tan χ = (m − p)/ω ≥ 0. Dann ist φ = e^{−pt} cos(ωt − χ)/cos χ, die erste Nullstelle ist t₁ = (χ + π/2)/ω, und

```
∫φ⁻ = e^{−T(χ + π/2)}/cos χ · ω/(D₀(1 − q)) ≤ e^{−πT/2} ω/(D₀(1 − q)) ,
```

weil m ≤ D₁ = 2p, also tan χ ≤ T ist und e^{−Tχ}/cos χ deshalb auf [0, χ] fällt. Mit H = (ν + δ)/(1 + δ), D₀ = m(1 + δ), ω = p/T ≤ m/T und δ ≤ T² folgt

```
2(δ/H)k∫φ⁻ ≤ k/(ν + δ) · 2δe^{−πT/2}/(T(1 − q)) ≤ ε(T) (ν − κ)/(ν + δ) ,     ε(T) = 2Te^{−πT/2}/(1 − q) .
```

ε fällt für T ≥ √3, und es ist ε(√3) < 0,2291, ε(5) < 0,0039.

*Zusammen.* Nach (4) ist c + 2d ≤ [ϱδ + εν]/(ν + δ), und das ist ≤ 1, sobald (ϱ − 1)δ ≤ (1 − ε)ν ist.
- 5δ ≤ 6ν: 0,64 · 1,2 = 0,768 < 0,7709.
- δ ≤ 2ν und 50δ ≤ m: Dann ist T² ≥ 25, und 0,4915 · 2 = 0,983 < 0,9961. ∎

## 6. Zwei Ungleichungen

**Lemma 1.** Für s ∈ (0, R] und t ∈ (0, R) sei ρ = (R − t)/P und θ(t) = −(P/R) ln ρ. Dann ist

```
P h(1/s) + (1 − 1/s)(t − 1) ≥ θ(t)(s − t) ,     mit Gleichheit nur für s = t = 1.
```

*Beweis.* Sei β = 1/R ∈ (0, 1), also t − 1 = P(1 − ρ) und P/R = 1 − β. Linke minus rechte Seite ist P·Φ mit Φ = ln s + ρ/s − ρ + ln ρ · (βs + (1 − β)ρ − 1). Φ ist affin in β, und s ≤ R heißt β ≤ 1/s. Es genügen also die Enden von 0 ≤ β ≤ min(1, 1/s).
- β = 0: Φ = h(ρ/s) + ρh(1/ρ) ≥ 0, null nur für s = ρ = 1.
- β = 1/s, s ≥ 1: Φ = ln s − (1 − 1/s)ρ(1 − ln ρ) ≥ ln s − 1 + 1/s = h(1/s) ≥ 0, weil ρ(1 − ln ρ) ≤ 1 ist.
- β = 1, s ≤ 1: ∂Φ/∂ρ = (1 − s)(1/s − 1/ρ), das Minimum liegt bei ρ = s und ist 1 − s + s ln s ≥ 0.

Gleichheit: Wegen β > 0 ist sie nur möglich, wenn Φ an beiden Enden null ist oder β das obere Ende ist. Im ersten Fall ist s = ρ = 1. Das obere Ende kann wegen β < 1 nur β = 1/s mit s = R > 1 sein, dort ist Φ ≥ h(1/s) > 0. ∎

Eine Stammfunktion von θ ist Θ(t) = (P²/R)(ρ ln ρ − ρ + 1) ≥ 0, stetig bis t = R.

**Lemma 2.** Für s, s₁ ∈ (0, R], u = s − 1, u₁ = s₁ − 1 und E(s) = u²/(2s) ist

```
2P h(1/s) + u²/s + (1 − 1/s)u₁ ≥ E(s) − E(s₁) ,     mit Gleichheit nur für s = s₁ = 1.
```

*Beweis.* Wegen 1 − 1/s = u/s ist zu zeigen: 2P h(1/s) + u²/(2s) + uu₁/s + u₁²/(2s₁) ≥ 0. Haben u und u₁ gleiches Vorzeichen oder ist eines null, ist jedes Glied ≥ 0. Ist u₁ < 0 < u, dann ist 1/s₁ > 1/s, und die letzten drei Glieder sind mindestens (u + u₁)²/(2s).
Bleibt u = −w < 0 < u₁ = q ≤ P. Ersetze im ersten Glied P durch q. Es bleibt

```
f(q) = qk₁ + w²/(2s) + q²/(2(1 + q)) ,     k₁ = 1/s − 1 + 2 ln s .
```

Für k₁ ≥ 0 ist f > 0. Sonst ist 0 < a := −k₁ ≤ 2 ln 2 − 1 < 1/2, denn k₁ ist bei s = 1/2 am kleinsten. Das Minimum von f über q ≥ 0 liegt bei 1 + q = 1/√(1 − 2a) und ist √(1 − 2a) − 1 + a + F mit F = w²/(2s).
Ist a + F ≥ 1, ist das positiv. Sonst ist es genau dann positiv, wenn 1 − 2a > (1 − a − F)² ist, also (a + F)² < 2F, also a + F < w/√s. Mit y = √s < 1 ist w = 1 − y², und ln(1/s) < 1/y − y gibt a < (1 − y²)(2y − 1)/y². Also

```
a + F − (1 − y²)/y < (1 − y²)/y² · [ 2y − 1 + (1 − y²)/2 − y ] = −(1 − y²)(1 − y)²/(2y²) < 0 .     ∎
```

## 7. Die Funktion

**Der Infektionsteil.** [I], Formel (3), gilt für jeden Verlauf und jede Art, wie x zurückkommt. Mit den Gewichten c_i > 0 von dort (hier γ_i genannt, damit sie nicht mit (M) kollidieren) und B = γ_iJ_i* folgt: Für

```
V = Σ_i { γ_i 𝒢(x_i) + (v_a/F_a)𝒢(a_i) + (v_y/F_y)𝒢(y_i) + B_i U_i } ,     𝒢(q) = q − q* − q* ln(q/q*) ,  v_a = B > 0 ,  v_y ≥ 0
```

fällt V, sobald in jeder Stadt γ(1 − 1/s)(x' + J) − B ln s + BU' ≤ 0 ist. Nach (1) ist x' + J = J* − (νx̂ − δẑ). Durch B geteilt bleibt je Stadt zu zeigen:

```
(Z)     U' ≤ h(1/s) + (1 − 1/s)(νx̂ − δẑ)/J* .
```

**Zerlegung.** Sei (M) erfüllt und Q = H(C + D) + δK ≥ 0. Aus H = ν − δK̂(0) folgt ν = H(1 − c − d) + ∫Q. Sei t_i(t) = ∫₀^∞ p_ie^{−p_iτ}s(t − τ)dτ, also t_i' = p_i(s − t_i). Mit (2) und J* = HPx* wird, u_τ = u(t − τ), s_τ = s(t − τ),

```
(νx̂ − δẑ)/J* = (1/P)[ (1 − c − d)u + Σc_i(t_i − 1) + ∫D(τ)u_τ dτ ] + (1/(HP)) ∫Q(τ)(s − s_τ)dτ .                       (5)
```

**Die Funktion U**, E und Θ aus Abschnitt 6:

```
U = (1/(HP)) ∫₀^∞Q(τ)∫_{t−τ}^t h(s) + Σ_i (c_i/(P p_i)) Θ(t_i) + (1/P) ∫₀^∞D(τ)∫_{t−τ}^t E(s)   ≥ 0 .
```

**(Z) gilt.** Setze (5) ein und teile h(1/s) in die Anteile (1 − c − 2d) + c + 2d, u²/s in (1 − c − 2d) + d.
- *Q:* h ist konvex mit h'(s) = 1 − 1/s, also (1 − 1/s)(s − s_τ) ≥ h(s) − h(s_τ). Das ist die Ableitung des ersten Glieds.
- *c_i:* Nach Lemma 1 ist h(1/s) + (1 − 1/s)(t_i − 1)/P ≥ θ(t_i)(s − t_i)/P = θ(t_i)t_i'/(Pp_i). Das ist die Ableitung des zweiten Glieds.
- *D:* Nach Lemma 2 ist 2h(1/s) + [u²/s + (1 − 1/s)u_τ]/P ≥ [E(s) − E(s_τ)]/P. Das ist die Ableitung des dritten Glieds.
- *Rest:* (1 − c − 2d)[h(1/s) + u²/(sP)] ≥ 0.

**Gleichheit in (Z) nur bei s = 1:** Ist c + 2d < 1, folgt es aus dem Rest. Sonst ist ein c_i > 0 (Lemma 1) oder d > 0 (Lemma 2). ∎

## 8. Konvergenz

(2) enthält auf einem gewöhnlichen Verlauf noch abklingende Fehler vom Start. Deshalb wird V nicht dort, sondern auf der Limesmenge benutzt.

1. **Ω** sei die ω-Limesmenge eines Verlaufs mit Infizierten. Sie ist kompakt und invariant, durch jeden Punkt geht ein Verlauf in Ω für alle Zeiten von −∞ bis ∞. Auf Ω ist x ≤ 1, also s ≤ R (denn x' ≤ A(1 − x)), und x ≥ x₀ > 0
   ([I], Schritt 4, „Positivität“). Ω enthält einen Punkt mit Infizierten ([I], Schritt 4, „Beliebige Starts“, dort nur mit R0 > 1 begründet).
2. **Auf dem Verlauf durch diesen Punkt** gab es zu jeder früheren Zeit Infizierte, sonst gäbe es sie jetzt nicht. Also sind zu allen Zeiten alle a_i, y_i, J_i > 0 ([I], Schritt 4). Es ist t_i < R: Sonst wäre x = 1 in der ganzen Vergangenheit,
   dann x' = 0 und a = y = 0. (2) gilt, also ist V endlich und fällt.
3. **V hält die Infektion am Leben.** U ≥ 0, und 𝒢(a_i) hat positives Gewicht. Also bleibt jedes a_i für t ≥ 0 über einer positiven Schranke, y_i damit auch.
4. **Grenzverlauf.** V fällt und ist ≥ 0, hat also einen Grenzwert. Verschiebt man den Verlauf um t_n → ∞, konvergiert eine Teilfolge auf jedem beschränkten Zeitraum gleichmäßig gegen einen Verlauf in Ω für alle Zeiten, mit Infizierten. U ist dabei stetig,
   weil Q und D exponentiell abklingen und s in einem festen Intervall [s₀, R] liegt. Auf dem Grenzverlauf ist V konstant.
5. **Dort ist s = 1 in jeder Stadt zu jeder Zeit** (Abschnitt 7). Also ist x̂ = 0, nach (2) ẑ = 0, dann ŷ' = −mŷ für alle Zeiten beschränkt, also ŷ = 0 und â = 0. Der Grenzverlauf ist das Gleichgewicht, es liegt in Ω.
6. **Schluss.** Nach [I], Teil D, ist das Gleichgewicht für alle Raten lokal asymptotisch stabil. Ein Verlauf, der ihm beliebig nahe kommt, läuft hinein. ∎

**Gemischt mit den alten Fällen.** V ist eine Summe über Städte, in einer Stadt der zweiten oder dritten Zeile der Tabelle nimmt man als U_i die Funktion aus [I], Teil B. Sie braucht z = 1 − x − a − y > 0 (bei der dritten Zeile stattdessen ℓ_l > 0).
Auf Ω gilt z ≥ 0 wie in [I], Schritt 4. Auf einem Verlauf mit Infizierten für alle Zeiten ist z sogar positiv, denn z' = (κ − ν)a + (g − ν)y − Az hat einen positiven Zufluss, ebenso ℓ_l. Diese Funktionen halten z oder ℓ_l
in Punkt 3 von 0 fern. Bei ν ≤ κ < γ reicht das Kriterium „je Stadt ≤ 0“ aus Abschnitt 7 allein nicht: Die Funktion aus [I], Teil B, braucht dort zusätzlich das Glied −B h(j/e) aus dem Infektionsteil (`infektionsverlauf/SATZ.md`, Schritt 3).
Es steht in [I], Formel (3), zur Verfügung, denn N ist dort eine Summe über Städte aus Gliedern ≥ 0, und jede Stadt verbraucht nur ihre eigenen. Auch V' = 0 gibt dort wieder s = 1 und Gleichgewicht der Stadt. ∎

## 9. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, etwa 25 Sekunden, Ausgaben in `results/`. Bis auf `symbolic.py` ist alles Gleitkommarechnung, also Prüfung und kein Beweis.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `symbolic.py` | (1), (2), H, Diskriminante, die Umformungen in Lemma 1 und 2 und in (b), exakt | stimmt | falsches Vorzeichen fällt auf |
| `lemmas.py` | Lemma 1 und 2 auf Gittern, P von 0,001 bis 8.000 | nie verletzt | halbes θ: 65 von 65 Werten P verletzt. 1,5 statt 2 in Lemma 2: 49 von 65 |
| `lemmas.py` | c + 2d ≤ 1, je 2.100 Städte, dazu je 3.000 an den beiden Rändern von (b) | (a) höchstens 0,99998, (b) höchstens 0,9935 | außerhalb von (a) und (b): 460 von 740 über 1 |
| `lemmas.py` | Schranken für ϱ, ε und T in (b) | stimmen (1,6389, 1,4912, 4/e, 0,2290, 0,0039) | keine |
| `network.py` | (Z) für 750 beliebige Verläufe von x | nie verletzt | ohne U: 690 verletzt |
| `network.py` | dasselbe im Modell, 75 Städte mit Ansteckung von außen | nie verletzt, (2) stimmt auf 2,7·10⁻⁶ | ohne U: 7 verletzt |
| `network.py` | V auf 75 Netzen, 1 bis 3 Städte | steigt nie | gleiche Gewichte γ_i: nur 2 verletzt, **schwache Kontrolle** |
| `coverage.py` | Wie viel ist abgedeckt? Zufällige Raten, Faktor bis e³ um 1 | κ < γ: alt 20 %, jetzt 62 %. κ > γ: alt 17 %, jetzt 73 % | keine. Die Anteile hängen von der Auswahl ab |

**Suche nach Gegenbeispielen** (Programme nicht abgelegt, also nicht nachprüfbar): Kann eine einzelne Stadt eine von außen kommende Ansteckungswelle verstärken? Eine bekannte instabile Kette mit drei Stadien wurde erkannt, im offenen Bereich gab es bei rund
280 zufälligen Städten keinen Treffer. Ein Teil dieser Läufe hatte einen Fehler im Suchverfahren (falscher Gradient). **Das ist ein Hinweis, kein Beleg.**

## 10. Was offen bleibt

Für mehrere Städte, in den Raten aus Abschnitt 1:

1. **κ < γ und κ < ν, wenn die Impfung zu langsam ist** oder κ + δ > α + γ, soweit (M) nicht greift. (Nachtrag 23.12.2026: Für κ ≤ γ erledigt durch `verallgemeinerung/impfung-netz-alle-raten/SATZ.md` (behauptet).) Der realistische Fall ist eine Latenzzeit mit einer Impfung, die **weniger als halb so schnell** läuft wie der Verlust der Immunität.
   Mit (M) kommt man numerisch noch etwas weiter, bei langer Immunität und gleich langen Stadien bis etwa ν = 0,36 δ, aber nicht bis 0. Für den Rest fehlt weiter die „Offene Ungleichung“ aus [I], Abschnitt 7.
2. **κ > γ, wenn (a) und die alte Bedingung verletzt sind, soweit (M) nicht greift.** (Nachtrag 24.12.2026: erledigt durch `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md` (behauptet).) (a) kann nur verletzt sein, wenn κ > ν + Γ ist. Kurze Immunität oder langsame Impfung sind dafür nicht nötig.
   Beispiel des Prüfers: α = 10, κ = 100, γ = ν = 1, δ = 0,12, μ = 0 verletzt beide Bedingungen, obwohl die Immunität 83-mal so lange hält wie die Infektion. (M) ist dort numerisch erfüllt.
3. Mehr als zwei Stadien, mehr als eine Immunstufe, Todesfälle durch die Krankheit.

δ = 0 ist hier ausgelassen, dafür gibt es Theorem 14 der Originalarbeit bei gleichen Raten (Nachtrag: bei verschiedenen Raten `verallgemeinerung/impfung-netz-alle-raten/SATZ.md` (behauptet)). Ansätze für den Rest stehen in `versuche/impfung-netz.md`.

## 11. Schwache Stellen

1. **Nur eine zweite Sitzung desselben KI-Modells hat den Beweis geprüft**, kein Mathematiker. Am heikelsten: Lemma 1 (Affinität in β und die Enden), die Zerlegung (5) mit den Anteilen von h(1/s) und u²/s, in Abschnitt 5 der Fall komplexer Nullstellen mit seinen Konstanten.
2. Abschnitt 8 stützt sich auf [I], Schritt 1, Schritt 4 und Teil D, bei gemischten Netzen auch auf Teil B und damit auf `infektionsverlauf/SATZ.md`. Diese Texte haben nur Sitzungen desselben KI-Modells geprüft.
3. (M) wird für andere Raten als (a) und (b) nur numerisch geprüft. Ein solcher Befund ist für sich kein Beweis.
4. Ob das Ergebnis neu ist, wurde nicht gesucht. Fan, Hao, Sun, Wei 2018 (SEIRS mit Impfung in mehreren Gruppen, [I], Abschnitt 9) konnte in diesem Projekt noch niemand lesen.
