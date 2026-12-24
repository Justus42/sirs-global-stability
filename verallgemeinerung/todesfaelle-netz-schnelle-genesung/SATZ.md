# Netzsatz mit Todesfällen: schnelle Genesung im ersten Stadium

Stand 24.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Beweis von Hand, nicht in Lean, von einer zweiten Sitzung desselben KI-Modells nachgeleitet und nachgerechnet (Fassung sha256 5f7d2ac0…, Bericht folgt in `pruefungen/`; danach nur Wortlaut geändert, siehe Abschnitt 11), von keinem Mathematiker geprüft. Neuheit: **unbekannt**, hier nicht gesucht.
Vorgänger: **[T]** = `verallgemeinerung/todesfaelle-netz/SATZ.md`, Netzsatz mit Todesfällen, Bedingung (B) (gleichzeitig entstandener Handbeweis, Verweise gelten für die Fassung mit sha256 22bc01d6… aus Pull Request 189, Prüfstand siehe dort, Kopf und Abschnitt 12), **[K]** = `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md`, **[E]** = `verallgemeinerung/todesfaelle-zwei-stadien/BERICHT.md` (Pull Request 184).

## 1. Antwort

[T] ließ offen: Läuft im Netz jeder Verlauf mit Infizierten ins Gleichgewicht, wenn Menschen an der Krankheit sterben **und** man aus dem ersten Stadium schneller genest, genau: κ(α + κ + d_a) > κ(γ + d_y) + αγ?

**Ja bei R0 > 1, ohne Impfung immer. Mit Impfung (und η = 0) auch, außer wenn die Immunität kürzer hält als das zweite Krankheitsstadium.** Zusammen mit [T], immer bei R0 > 1:

| Stadt | Ergebnis |
|---|---|
| ν = 0 (keine Impfung) | **alle Raten** |
| ν > 0, η = 0 | alle Raten, außer wenn zugleich κ(α + κ + d_a) > κ(γ + d_y) + αγ, κ(δ − γ − d_y) > αγ und jemand an der Krankheit stirbt. Das geht nur mit δ > γ + d_y |
| ν > 0, η > 0 | offen (wie in [T]), außer δ = 0 |

Verschiedene Städte dürfen verschiedene Zeilen erfüllen. Vorausgesetzt ist α > 0 überall, und γ > 0 in Städten, in denen es zusätzliche Todesfälle gibt und die Immunität nachlässt (δ > 0).

α Übergang ins zweite Stadium, κ und γ Genesung im ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Sterberate ohne Krankheit, d_a, d_y, η zusätzliche Sterberaten im ersten Stadium, im zweiten, bei Immunen.

**Ideen.** Die Ungleichung, die je Stadt zu zeigen ist, ist linear in der Beziehung zwischen Ansteckungen und Empfänglichen. Man darf diese Beziehung also in Summanden zerlegen und jeden für sich behandeln.
Hält die Immunität lange (Fall II, Abschnitt 5), zerlegen wir die Stadt in zwei Städte ohne Impfung, für die der Kern aus [K] schon reicht, und einen Rest von der Impfung, der von selbst hilft. Hält sie sehr kurz (Fall I, Abschnitt 6), genügt eine exakte Umformung und eine Abschätzung von einer Zeile.

## 2. Satz

Modell und Voraussetzungen wie [T], Abschnitt 2. In jeder Stadt

```
x' = Λ − (μ + ν)x + δz − J ,   a' = J − ra ,   y' = αa − ρy ,   z' = κa + γy + νx − e_z z ,
r = r̂ + μ ,  ρ = ρ̂ + μ ,  e_z = ê + μ ,      r̂ = α + κ + d_a ,   ρ̂ = γ + d_y ,   ê = δ + η ,
```

Λ, μ, α, γ > 0 in Städten nach (D), übrige Raten ≥ 0 (andere Städte wie in [T], auch geschlossene), J_i = x_i Σ_j(W^A_ij a_j + W^I_ij y_j), W^A + W^I irreduzibel.

> **Satz.** Sei R0 > 1, und jede Stadt erfülle (A), (B) oder (C) aus [T] oder
>
> **(D)** κ(r̂ − ρ̂) > αγ, und dazu: ν = 0, oder η = 0 und κ(δ − ρ̂) ≤ αγ.
>
> Dann läuft jeder Verlauf, der mit Infizierten startet (irgendwo a_i > 0, oder y_i > 0 in einer Stadt, deren zweites Stadium irgendwo ansteckt), in das eine Gleichgewicht mit Infizierten, und dieses ist stabil gegen kleine Störungen.

κ(r̂ − ρ̂) > αγ ist genau die Verneinung von (B). Aus (D) folgt κ > 0 und r̂ > ρ̂. Wir dürfen d_a + d_y + η > 0 (sonst (A)) und δ > 0 (sonst (C)) annehmen.

**Aus [T], Abschnitt 2a:** Es genügt je Stadt eine Funktion U mit

```
U' ≤ h(1/s) + (1 − 1/s)D + h(j/e) ,      x' + J = J*(1 − D) ,      h(q) = q − 1 − ln q .                       (1)
```

Dabei ist s = x/x*, e = a/a*, v = y/y*, j = J/J*. Anders als in [T] darf U hier von der Vergangenheit abhängen und negativ werden. Was stattdessen gebraucht wird, steht in Abschnitt 7.

## 3. Umformen

**Verläufe.** Wir betrachten nur Verläufe in der ω-Grenzmenge Ω: Sie bestehen für alle Zeiten von −∞ bis ∞, sind beschränkt, a, y, z, J, x > 0, und x ≥ x_min > 0 ([T], Abschnitt 9, Punkt 1 bis 3, z > 0 wie dort für (B), denn aus (D) folgt κ > 0; x_min gibt es, weil Ω kompakt ist).

**Filter.** Für λ > 0 und eine beschränkte Funktion q sei (f_λ q)(t) = ∫₀^∞ λe^{−λτ} q(t − τ)dτ. Das ist die einzige für alle Zeiten beschränkte Lösung X von X' = λ(q − X). Es ist ein Mittel, erhält also Vorzeichen und Konstanten. Mit D_t = d/dt ist f_λ = λ/(λ + D_t).
Lineare Gleichungen mit konstanten Raten rechnet man auf solchen Verläufen also wie rationale Funktionen von D_t. Wir schreiben **p = D_t + μ**. Eine konstante Abweichung c gehört zu p = μ.

**Einheiten.** Menge so, dass J* = 1 ist. ℓ := x*. Dann ist a* = 1/r und x'  = ℓs'.

**Die rechte Seite.** Wegen 1 − D = ℓs' + j ist die rechte Seite von (1)

```
T := h(1/s) + (1 − 1/s)D + h(j/e) = [ ln s + j/s − j ] − ℓ h(s)' + h(j/e) .                                   (2)
```

**Empfängliche aus Ansteckungen.** Sei g = 1 − s. Elimination von a, y, z gibt, falls ν = 0 oder η = 0 ist, mit E := ê + ν

```
j − 1 = ℓ G g ,     G = (p + r̂)(p + ρ̂) p (p + E)/N ,     N(p) = (p + ê)(p + r̂)(p + ρ̂) − δ( κ(p + ρ̂) + αγ ) .     (3)
```

**Nullstellen von N.** Es ist N(0) = ηr̂ρ̂ + δ(d_aρ̂ + αd_y) > 0, N(−ρ̂) = −δαγ < 0 und N(−r̂) = δ(κ(r̂ − ρ̂) − αγ) > 0 nach (D). Also hat N drei Nullstellen −l₁, −l₂, −l₃ mit

```
0 < l₁ < ρ̂ < l₂ < r̂ < l₃ ,        l₁ + l₂ + l₃ = ê + r̂ + ρ̂ .                                                 (4)
```

**Fallunterscheidung.** N(−ê) = δ( κ(ê − ρ̂) − αγ ).

- **Fall II: κ(ê − ρ̂) ≤ αγ.** Dann ist **l₁ < ê ≤ l₂**. (N(−ê) ≤ 0 lässt nur das oder ê ≥ l₃ zu, und ê ≥ l₃ > r̂ gäbe κ(ê − ρ̂) > κ(r̂ − ρ̂) > αγ.) Hier ist ν = 0 oder η = 0.
- **Fall I: κ(ê − ρ̂) > αγ.** Dann ist ν = 0 nach (D), denn für η = 0 ist ê = δ.

## 4. Zwei Hilfsmittel

**Lemma 1 (Filter helfen).** Sei H auf (0, ∞) stetig und nicht steigend, 𝓗' = H, q > 0 beschränkt und von 0 fern, X = f_λ q. Dann ist (X − q)H(q) ≥ −(1/λ) 𝓗(X)'.

*Beweis.* (X − q)H(q) = (X − q)(H(q) − H(X)) + (X − q)H(X). Das Erste ist ≥ 0, das Zweite ist −(1/λ)X'H(X). ∎

**Lemma 2 (Kern, [K], Abschnitt 5).** Für β, ξ > 0, 0 < s ≤ M, d = 1 + β, q = max(1, β), B = s − M + βξ, W = d/M − 1 und ω(ξ) = (1 − χ(ξ)²)/q, χ = ξ^(−1/2) für ξ ≥ 1, χ = 1 − ½ ln ξ für ξ ≤ 1, ist

```
ln s + ξ/s − ξ + ωB + W[ B/q − (ξ − 1) ] ≥ 0 ,        Gleichheit nur für s = ξ = 1 , M = d .
```

(In [K] steht ζ statt ξ und σ statt ω, und h(ζ/s) − h(ζ) = ln s + ζ/s − ζ. Der Beweis dort benutzt nur die hier genannten Voraussetzungen.)

## 5. Fall II

### 5a. Zerlegen

Es ist G = G₀ + νG₁ mit G₀ = (p + r̂)(p + ρ̂)p(p + ê)/N und G₁ = (p + r̂)(p + ρ̂)p/N. Partialbruchzerlegung gibt mit

```
b_i = l_i (r̂ − l_i)(ρ̂ − l_i)/Π_{k≠i}(l_k − l_i) > 0        (Vorzeichen nach (4))
```

G₁ = 1 − Σ b_i/(p + l_i), und für i = 2, 3 mit c_i = b_i(l_i − ê)(l_i − l₁)/l_i ≥ 0 (c₃ > 0)

```
G₀ = p [ 1 + c₂/((p + l₁)(p + l₂)) + c₃/((p + l₁)(p + l₃)) ] .                                                (5)
```

Sei A₀ := δ(κρ̂ + αγ) = r̂ρ̂ê − N(0), also 0 < A₀ < r̂ρ̂ê. Der Vergleich in p = 0 gibt c₂l₃ + c₃l₂ = A₀. Setze l₂' = l₃, l₃' = l₂ und

```
w_i = c_i l_i'/A₀ ,    w₂ + w₃ = 1 ,        k_i = ℓc_i/w_i = ℓA₀/l_i' ,        also    ℓG₀ = Σ w_i { ℓp + k_i p/((p + l₁)(p + l_i)) } .
```

### 5b. Die Impfung hilft

Sei λ_i = l_i + μ und X_i = f_{λ_i}s. Dann ist G₁g = G₁(μ)(1 − s) + Σ (b_i/λ_i)(X_i − s), und G₁(μ) > 0. Lemma 1 mit H(q) = 1/q − 1 gibt

```
νℓ(G₁g)(1/s − 1) ≥ ( νℓ Σ (b_i/λ_i²) h(X_i) )' .                                                              (6)
```

### 5c. Ein Paar

Sei i = 2 oder 3 mit w_i > 0. Schreibe l = l_i, m = l₁, l' = l_i', k = k_i. Sei Y_l = (l f_{l+μ}s + μ)/(l + μ), das heißt Y_l' = l(s − Y_l) + μ(1 − Y_l), ebenso Y_m. Setze

```
ξ = 1 + k(Y_m − Y_l)/(l − m) ,     M₀ = (lY_l − mY_m)/(l − m) ,     β = l/k  für k ≤ l ,     β = (l + m − lm/k)/k  für k ≥ l ,
M = M₀ + βξ ,   d = 1 + β ,   q = max(1, β) ,   B = s − M + βξ = s − M₀ .
```

Es ist ξ − 1 = k p/((p + l)(p + m)) g. Also ist der Beitrag des Paares zu j − 1 gleich ℓp g + ξ − 1 = −ℓs' + μℓ(1 − s) + ξ − 1, und

```
h(1/s) + (1/s − 1)(ℓpg + ξ − 1) = [ ln s + ξ/s − ξ ] + μℓ(1 − s)²/s + ℓh(s)' .                                (7)
```

**Bewegung.** Nachrechnen gibt ξ' = −kB − μ(ξ − 1) und M₀' = (l + m)B − (lm/k)(ξ − 1) − μ(M₀ − 1). Es ist β ≥ 1 genau für k ≤ l: Für k > l ist (β − 1)k = −(k − l)(k − m)/k < 0, und β > 0. In beiden Fällen ist (l + m − βk)k/(lm) = 1/q. Also

```
M' = (lm/k)[ B/q − (ξ − 1) ] − μ(M − d) .
```

**Speicher.** Für S = (1/k)∫₁^ξ ω + (k/(lm)) d h(M/d) ≥ 0 ist damit

```
−S' = ωB + W[ B/q − (ξ − 1) ] + μω(ξ − 1)/k + μ(k/(lm))(M − d)²/M .
```

Die beiden letzten Glieder sind ≥ 0. Mit Lemma 2 und (7) folgt h(1/s) + (1/s − 1)(ℓpg + ξ − 1) ≥ ℓh(s)' + S', **falls ξ > 0 und M ≥ s ist**.

**ξ > 0 und M > s.** Nach (3) ist g = (1/ℓ)N/((p + r̂)(p + ρ̂)p(p + E)) (j − 1) und N = (p + m)(p + l)(p + l'). Also

```
ξ = 1 + (k/ℓ) K₁(j − 1) ,      K₁ = (p + l')/((p + r̂)(p + ρ̂)(p + E)) ,
M − s = β + (1/ℓ) K₂(j − 1) ,    K₂ = (p + l')(p + βk)/((p + r̂)(p + ρ̂)(p + E)) .
```

(Das zweite, weil M₀ − s = p²/((p + l)(p + m)) g ist.) K₁ und K₂ sind Mittelungen über die Vergangenheit mit Gewichten ≥ 0: Es ist 1/(p + c) für c > 0 so eine, ebenso (p + c')/(p + c) = 1 + (c' − c)/(p + c) für c' ≥ c, und Produkte und Summen davon. Für K₁ genügt l' > ρ̂.
Für K₂ ist βk ≥ l (für k ≤ l gleich, für k ≥ l wegen m ≥ lm/k), und (p + l')(p + βk) = (p + l')(p + l) + (βk − l)(p + l') mit {l, l'} = {l₂, l₃}, l₂ > ρ̂, l₃ > r̂.
Wegen j > 0 genügt, dass die Konstanten 1 − (k/ℓ)K₁(μ) und β − K₂(μ)/ℓ positiv sind. K₁(p) und K₂(p) fallen in p ≥ 0 (Laplace-Transformierte von Gewichten ≥ 0). Also ist wegen k = ℓA₀/l' und E ≥ ê

```
(k/ℓ)K₁(μ) ≤ A₀/(r̂ρ̂E) < 1 ,        K₂(μ)/ℓ ≤ l'βk/(ℓr̂ρ̂E) = βA₀/(r̂ρ̂E) < β .        ∎
```

### 5d. Zusammen

j − 1 = Σ w_i(Beitrag des Paares i) + νℓG₁g. Weil ln s + j/s − j = h(1/s) + (1/s − 1)(j − 1) linear in j − 1 ist, geben 5b, 5c und (2) die Ungleichung (1) mit

```
U = w₂S₂ + w₃S₃ + νℓ Σ (b_i/λ_i²) h(X_i) ≥ 0 .
```

Gleichheit in (1) gibt s = 1 (wegen Lemma 2 für das Paar i = 3, w₃ > 0).

## 6. Fall I

Hier ist ν = 0 und κ(ê − ρ̂) > αγ. Sei ε = 1/(rℓ) und

```
σ := s + εe      ( = (x + a)/x* ,  im Gleichgewicht σ* = 1 + ε ) .
```

**σ sieht die Ansteckungen nicht.** Es ist ℓσ' = ξ − e mit ξ := Λ − μx + δz > 0, im Gleichgewicht ξ = 1. (Denn Q := Λ/μ − x − a − y − z erfüllt Q' = −μQ + d_aa + d_yy + ηz, ist also ≥ 0, und Λ − μx = μ(Q + a + y + z).)

**Exakte Umformung.** Mit e' = r(j − e) gilt

```
ln s + j/s − j + h(j/e) = h( j/(se) ) + (e − 1)(1/s − 1) + (e'/r)(1/s − 1)(1 − 1/e) .                          (8)
```

(Beide h einsetzen: Die Logarithmen heben sich weg, es bleibt j(1/s − 1)(1 − 1/e) = (e − 1)(1/s − 1) + (j − e)(1/s − 1)(1 − 1/e).)

**Das letzte Glied** ist bis auf σ' eine Ableitung. Sei vorläufig σ > ε, und s₁ := σ − ε = s + ε(e − 1) > 0. Setze

```
P(σ, e) = ∫₁^e ( 1/(σ − εη̃) − 1 )( 1 − 1/η̃ ) dη̃ ,        Θ = −∂P/∂σ = ∫₁^e (1 − 1/η̃)/(σ − εη̃)² dη̃ ≥ 0 .
```

(Zwischen 1 und e liegt σ − εη̃ zwischen s₁ und s, ist also positiv.) Dann ist (e'/r)(1/s − 1)(1 − 1/e) = P'/r + Θσ'/r = P'/r + εΘ(ξ − e) ≥ P'/r − εeΘ.

**Das mittlere Glied.** Wegen 1/s − 1/s₁ = ε(e − 1)/(ss₁) ist (e − 1)(1/s − 1) = (e − 1)H(σ) + ε(e − 1)²/(ss₁) mit H(σ) = 1/(σ − ε) − 1. Es bleiben zwei Dinge.

**(i) eΘ ≤ (e − 1)²/(ss₁), mit Gleichheit nur für e = 1.** Zwischen 1 und e ist |1 − 1/η̃| ≤ |e − 1|/e, denn für e > 1 wächst 1 − 1/η̃, und für e < 1 fällt 1/η̃ − 1. Und |∫₁^e dη̃/(σ − εη̃)²| = |1/s − 1/s₁|/ε = |e − 1|/(ss₁). ∎

**(ii) (e − 1)H(σ) ist mindestens eine Ableitung.** Elimination von y und z aus (x + a)' = Λ − μx + δz − ra gibt

```
r̂ε(e − 1) = p(p + ρ̂)(p + ê)/((p + n₁)(p + n₂)) (σ* − σ) ,       r̂(p + n₁)(p + n₂) = r̂(p + ρ̂)(p + ê) − δ( κ(p + ρ̂) + αγ ) =: q̃(p) .
```

Es ist q̃(0) = N(0) > 0, q̃(−ρ̂) = −δαγ < 0 und q̃(−ê) = N(−ê) > 0, dazu ê > ρ̂. Also **0 < n₁ < ρ̂ < n₂ < ê**. Partialbruchzerlegung:

```
p(p + ρ̂)(p + ê)/((p + n₁)(p + n₂)) = p + Σ m_i/n_i − Σ m_i/(p + n_i) ,
m₁ = n₁(ρ̂ − n₁)(ê − n₁)/(n₂ − n₁) > 0 ,       m₂ = n₂(ρ̂ − n₂)(ê − n₂)/(n₁ − n₂) > 0 .
```

Mit μ_i = μ + n_i, X_i = f_{μ_i}σ und g₀ = μ + Σ(m_i/n_i − m_i/μ_i) > 0 heißt das

```
r̂ε(e − 1) = −σ' + g₀(σ* − σ) + Σ (m_i/μ_i)(X_i − σ) .                                                         (9)
```

H fällt, und H(σ*) = 0. Also ist (σ* − σ)H(σ) ≥ 0. Mit 𝓗' = H, 𝓗(σ*) = 0 (dann ist 𝓗 ≤ 0) und Lemma 1 folgt

```
(e − 1)H(σ) ≥ −(1/(r̂ε)) [ 𝓗(σ) + Σ (m_i/μ_i²) 𝓗(X_i) ]' .
```

**Wenn σ ≤ ε oder nahe daran ist.** Das kommt nur vor, wenn sehr wenige empfänglich und wenige infiziert sind. Wähle fest

```
0 < ϖ < min( 1 , s_min/(1 + ε) ) ,       s_min = x_min/x* ,       und ersetze σ in P und in H durch τ := max(σ, ε + ϖ) .
```

H bleibt stetig, nicht steigend, H(σ*) = 0, und (ii) gilt unverändert für alle σ > 0. Sei σ < ε + ϖ. Dann ist s + ε(e − 1) < ϖ < s, also e < 1. Setze t = 1 − e ∈ (0, 1) und s° = τ − εe = ϖ + εt > s. Dort ist ∂P/∂σ = 0 und P'/r = (e'/r)(1/s° − 1)(1 − 1/e).
Mit u = j/(se) und e'/r = j − e wird aus (8)

```
ln s + j/s − j + h(j/e) − P'/r − (e − 1)H = h(u) − cu + t( 1/ϖ − 1/s° ) ,        c := t(1 − s/s°) ∈ (0, 1) .
```

Es ist h(u) − cu ≥ ln(1 − c) ≥ −c/(1 − c). Aus ϖ < s folgt c < εt²/s°, und 1 − c ≥ s/s°, also c/(1 − c) < εt²/s. Andererseits ist t(1/ϖ − 1/s°) = εt²/(ϖs°), und ϖs° < ϖ(1 + ε) < s_min ≤ s. Die Summe ist also **positiv**. ∎

**Zusammen** gilt (1) nach (2) mit

```
U = P/r − ℓh(s) − (1/(r̂ε)) [ 𝓗(σ) + Σ (m_i/μ_i²) 𝓗(X_i) ] ,                                                  (10)
```

und Gleichheit in (1) gibt e = 1. (P ist in σ nur stückweise glatt, aber lokal Lipschitz, das genügt für Ableitungen fast überall.)

## 7. Konvergenz

Wie [T], Abschnitt 9, mit V = V_inf + Σ c_iJ_i*U_i auf dem vollen Verlauf aus Punkt 3 dort. Zu prüfen ist, was sich ändert.

1. **V ist nach unten beschränkt und hält die a_i von 0 fern.** In Fall II ist U ≥ 0. In Fall I kann U negativ sein, aber V_inf enthält für diese Stadt, durch c_iJ_i* geteilt, ℓh(s) + (1/r)h(e). Zusammen mit U ist das

   ```
   (1/r)( h(e) + P ) − (1/(r̂ε))[ … ] ≥ (1/r) ∫₁^e (1 − 1/η̃)/(τ − εη̃) dη̃ ≥ 0 .
   ```

   Für e < 1 ist das Integral mindestens h(e)/τ, und τ ist beschränkt. V beschränkt hält also e von 0 fern, damit a_i, y_i und z_i.
2. **V fällt** nach [T], 2a, und (1), und hat daher für t → ∞ einen Grenzwert.
3. **Grenzwert.** Für t_k → ∞ konvergiert eine Teilfolge der verschobenen Verläufe, gleichmäßig auf beschränkten Zeiträumen, gegen einen Verlauf in Ω mit a, y, z, J > 0. Die Filter X_i konvergieren mit (das Gewicht der fernen Vergangenheit ist gleichmäßig klein, alles ist beschränkt), also auch V. Auf dem Grenzverlauf ist V konstant, in (1) steht dort fast immer Gleichheit.
4. **Gleichheit heißt Gleichgewicht.** *Fall II:* s = 1 immer, also j = 1 nach (3), und a, y, z sind als beschränkte Lösungen für alle Zeiten konstant. *Fall I:* e = 1 immer, also j = 1 aus der Gleichung für a, dann y = y*, z = z*, und x' = Λ − μx + δz* − J* hat nur eine für alle Zeiten beschränkte Lösung, x = x*.
5. Das Gleichgewicht liegt also in Ω und ist lokal asymptotisch stabil ([E], Aussage L, für alle Raten). Der Verlauf läuft hinein. ∎

## 8. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, etwa eine Minute, Ausgaben in `results/`. Bis auf `identities.py` Gleitkommarechnung, also Prüfung und kein Beweis.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identities.py` | exakt: (3), (5), Gewichte, G₁, ξ, M₀, ihre Bewegung, β, S', (8), P, Θ, Zerlegung in 6 (ii) | stimmt | absichtlich falsche fällt auf |
| `city.py` | (1) aus dem Modell in den ursprünglichen Raten, 5.000 Städte, 12,3 Millionen Zustände auf echten Verläufen mit zufällig wechselnder Ansteckung, auch mit dem ungünstigsten J, mit Impfung (2,6 Millionen) und im Bereich σ < ε + ϖ (28.000) | nie verletzt; Reihenfolge der Nullstellen, ξ > 0, M > s immer erfüllt | je ein Glied weggelassen (P, 𝓗, ω, M, Impfung): jedes Mal verletzt |
| `network.py` | V' ≤ 0 auf 1.400 Netzen mit 1 bis 4 Städten, Fall I, II und δ = 0 gemischt | nie positiv, V ≥ 0 | ohne U: 253 von 700 Netzen positiv |
| `network.py` | 80 simulierte Netze, auch mit Städten, für die kein Satz gilt | alle im Gleichgewicht | keine |

Ein Gegenbeispiel wurde in einer Stadt auch gezielt gesucht (periodische Verläufe, 800 Raten-Sätze, keins gefunden). Diese Suche hatte keine Kontrolle, die anschlägt, und zählt deshalb nicht.

## 9. Was offen bleibt

1. **Impfung, wenn die Immunität sehr kurz hält:** ν > 0, η = 0, (B) verletzt, κ(δ − ρ̂) > αγ und Todesfälle. In Abschnitt 6 kommt dann −εΘνℓs dazu, siehe `versuche/todesfaelle-schnelle-genesung-impfung.md`. Ein Gegenbeispiel ist nicht bekannt.
2. **ν > 0 und η > 0 in derselben Stadt**, wie in [T]. Dann gilt (3) nicht in dieser Form.
3. Mehr als zwei Stadien, mehr als eine Immunstufe, Ansteckung nach Anteilen ([E]).

## 10. Schwache Stellen

1. **Kein Mathematiker hat den Beweis gelesen**, nur eine zweite Sitzung desselben KI-Modells. Am heikelsten: die Vorzeichen in 5c (ξ > 0, M > s), die Übertragung des Kerns aus [K] mit ξ statt ζ, in Abschnitt 6 der Bereich σ < ε + ϖ, und in Abschnitt 7, dass U von der Vergangenheit abhängt.
2. Der Satz stützt sich auf [T], Abschnitt 2, 2a, 2b und 9 (Prüfstand siehe dort; 2b, geschlossene Städte, ist dort als noch nicht nachgelesen vermerkt), auf den Kern in [K], Abschnitt 5, und auf [E], Aussage L. Netze mit Städten nach (A) oder (B) brauchen zusätzlich deren Beweise.
3. In `network.py` ist V' nur für Städte nach (D) und (C) gerechnet.

## 11. Änderungen

24.12.2026, nach den Befunden der Prüfung, nur Wortlaut: In Abschnitt 1 stehen R0 > 1 und die Voraussetzungen α > 0, γ > 0 jetzt genau. Die Funktion im Kern heißt ω statt σ, damit σ nur noch die Größe aus Abschnitt 6 ist. Abschnittsnummern in den Kommentaren von `identities.py` und `storage.py` berichtigt.

Danach an die zuletzt geänderte Fassung von [T] (geschlossene Städte) angepasst: Prüfsumme im Kopf, und in Abschnitt 3 der Grund für z > 0, weil Punkt 3 dort jetzt nur noch Städte nach (B) nennt.
