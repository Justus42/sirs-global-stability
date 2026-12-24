# Netzsatz mit Todesfällen durch die Krankheit

Stand 24.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Berichtigt am 24.12.2026 (Liste in Abschnitt 13). Beweis von Hand, nicht in Lean. Von einer unabhängigen KI-Sitzung nachgeleitet und nachgerechnet (Bericht `pruefungen/netzsatz-todesfaelle.md`), von keinem Mathematiker geprüft. Neuheit: **unbekannt**, hier nicht gesucht.
Vorgänger: **[R]** = `verallgemeinerung/impfung-netz-alle-raten/SATZ.md`, **[K]** = `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md`, **[N]** = `verallgemeinerung/impfung-netz/SATZ.md`, **[E]** = `verallgemeinerung/todesfaelle-zwei-stadien/BERICHT.md` (Abschnitt 4 dort, Prüfung in Pull Request 187).

## 1. Antwort

Gefragt war: Läuft im Netz aus n Städten mit zwei ansteckenden Stadien, nachlassender Immunität und Impfung auch dann jeder Verlauf mit Infizierten ins Gleichgewicht, wenn Menschen an der Krankheit sterben?

**Ja, wenn in jeder Stadt eine von drei Bedingungen gilt. Verschiedene Städte dürfen verschiedene erfüllen.**

| | Bedingung an die Stadt |
|---|---|
| **(A)** | keine zusätzlichen Todesfälle: d_a = d_y = η = 0, sonst beliebige Raten (bisheriger Netzsatz) |
| **(B)** | **κ(α + κ + d_a) ≤ κ(γ + d_y) + αγ**, und ν = 0 oder η = 0 |
| **(C)** | lebenslange Immunität: δ = 0, sonst beliebige Raten |

**(B) gilt insbesondere, wenn κ ≤ γ und d_a ≤ d_y ist:** Im ersten Stadium genest man nicht schneller und stirbt nicht häufiger als im zweiten. Auch κ = 0 genügt, wenn γ > 0 ist (aus dem ersten Stadium geht jeder ins zweite oder stirbt). Wie hoch die Sterblichkeit ist, spielt keine Rolle.

α Übergang ins zweite Stadium, κ und γ Genesung im ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Sterberate ohne Krankheit, d_a, d_y und η zusätzliche Sterberaten im ersten Stadium, im zweiten und bei Immunen.

**Hier offen:** (1) Todesfälle, wenn (B) verletzt ist. Das ist inzwischen zum größten Teil erledigt, durch die weitere Bedingung **(D)** in `verallgemeinerung/todesfaelle-netz-schnelle-genesung/SATZ.md` (Pull Request 195, Status behauptet). (2) Impfung und zusätzliche Todesfälle bei Immunen in derselben Stadt. Alle Bedingungen zusammen stehen in `verallgemeinerung/todesfaelle-netz-gesamt/SATZ.md`.

**Was die Idee ist.** Erstens lässt sich jede Stadt so umrechnen, dass alle Todesfälle in einer einzigen Zahl ψ stecken, der Wahrscheinlichkeit, nach einer Ansteckung an der Krankheit zu sterben, statt wieder empfänglich zu werden (Abschnitt 3).
Zweitens macht eine Umskalierung aus einer Hilfsfunktion U für die Stadt ohne Todesfälle eine für die Stadt mit Todesfällen (Abschnitt 5). Drittens ist die Ungleichung, die dann bleibt, in der natürlichen Sterberate μ linear, sodass man nur die Enden prüfen muss.

## 2. Modell und Satz

Fester Zustrom, Ansteckung nach Anzahl. In jeder Stadt i (Index meist weggelassen)

```
x' = Λ − (μ + ν)x + δz − J ,   a' = J − r₀a ,   y' = αa − ρ₀y ,   z' = κa + γy + νx − e₀z ,
r₀ = α + κ + μ + d_a ,   ρ₀ = γ + μ + d_y ,   e₀ = δ + μ + η ,        J_i = x_i Σ_j ( W^A_ij a_j + W^I_ij y_j ) .
```

Voraussetzungen: In jeder Stadt α > 0 und γ + μ > 0, alle übrigen Raten ≥ 0, in Städten nach (B) außerdem γ > 0. W^A und W^I ≥ 0, W^A + W^I irreduzibel (bei einer Stadt: positiv). R0 wie in [E], Abschnitt 4, für geschlossene Städte mit X_i = δK/(δ + ν) (siehe (1a), die Formel dort wäre 0/0). Jede Stadt ist von einer der beiden Arten, beide dürfen im selben Netz vorkommen:

- **offen:** Λ > 0 und μ > 0,
- **geschlossen:** Λ = μ = d_a = d_y = η = 0 und δ > 0. Dann ist x + a + y + z = K konstant, und K > 0 ist vorgegeben. Eine geschlossene Stadt erfüllt immer (A).

> **Satz.** Sei R0 > 1, und jede Stadt erfülle (A), (B) oder (C). Dann läuft jeder Verlauf, der mit Infizierten startet, in das eine Gleichgewicht mit Infizierten, und dieses ist stabil gegen kleine Störungen.
>
> **Bei R0 ≤ 1** stirbt die Infektion aus, wenn in jeder Stadt ν = 0, η = 0 oder δ = 0 ist. Das umfasst alle Städte nach (A), (B) und (C). Die Ungleichung in (B) wird dafür nicht gebraucht.

**„Mit Infizierten“** heißt: Irgendwo ist a_i > 0, oder es ist y_i > 0 in einer Stadt i, deren zweites Stadium irgendwo ansteckt (W^I_ki > 0 für ein k). Bloß irgendwo y_i > 0 reicht nicht: Steckt das zweite Stadium niemanden an und ist überall a_i = 0, dann bleibt a = 0, und die Infektion stirbt aus.

**Aus [E] übernommen:** Bei R0 > 1 gibt es genau ein Gleichgewicht mit Infizierten, und es ist für alle Raten lokal asymptotisch stabil (Aussage L). R0 ≤ 1 ist Aussage A dort für η = 0 samt dem letzten Satz dort: Auf Dauer ist x_i höchstens so groß wie ohne Infektion, für η = 0 wegen der Rechnung dort, für ν = 0 wegen x ≤ x + a + y + z ≤ Λ/μ im Grenzwert, für δ = 0 wegen x' ≤ Λ − (μ + ν)x. [E] setzt überall Λ > 0 voraus. Warum L und A auch mit geschlossenen Städten gelten, steht in 2b.
Zu zeigen ist hier nur, dass jeder Verlauf dem Gleichgewicht beliebig nahe kommt.

`*` ist das Gleichgewicht mit Infizierten, und h(q) = q − 1 − ln q ≥ 0.

### 2a. Der Infektionsteil

Setze s = x/x*, e = a/a*, v = y/y*, j = J/J* und D durch x' + J = J*(1 − D), 𝒢(q) = q − q* − q* ln(q/q*). Sei β^A_ki = x_k*W^A_ki a_i*, β^I_ki = x_k*W^I_ki y_i*. Es gibt c_i > 0 mit c_iJ_i* = Σ_k c_k(β^A_ki + β^I_ki) (Perron, denn Σ_i(β^A_ki + β^I_ki) = J_k*). Setze q_i = Σ_k c_kβ^I_ki. Dann gilt für

```
V_inf = Σ_i { c_i𝒢(x_i) + c_i𝒢(a_i) + q_i/(ρ₀y_i*) 𝒢(y_i) } :      V_inf' ≤ −Σ_i c_iJ_i* [ h(1/s) + (1 − 1/s)D + h(j/e) ]_i .
```

*Beweis.* Ausrechnen, mit f_i = j_i/s_i. Die Glieder, die in e und v linear sind, heben sich wegen Σ_k c_kJ_k*f_k = Σ_i{(c_iJ_i* − q_i)e_i + q_iv_i} weg. Es bleibt Σ{c_iJ_i*[(1 − 1/s)(1 − D) + 1 − j/e] + q_i[1 − e/v]}. Mit 1 − X = −h(X) − ln X wird das zu
−Σ c_iJ_i*[h(1/s) + (1 − 1/s)D + h(j/e)] − Σ q_ih(e/v) + Σ{(c_iJ_i* − q_i) ln e_i + q_i ln v_i − c_iJ_i* ln f_i}, und die letzte Summe ist ≤ 0, weil ln konkav ist. ∎

**Je Stadt genügt also eine Funktion U ≥ 0 mit**

```
U' ≤ h(1/s) + (1 − 1/s) D + h(j/e) .                                                                          (1)
```

- **(C), δ = 0:** Hier ist D = (μ + ν)(x − x*)/J*, also (1 − 1/s)D ≥ 0, und U = 0 genügt.
- **(A):** Die Funktion steht in [R] und [K]. Sie gilt, sobald x + a + y + z = Λ/μ (geschlossene Stadt: K) ist (Abschnitt 9).
- **(B):** Abschnitt 3 bis 8. Ohne zusätzliche Todesfälle ist das Fall (A), also darf man d_a + d_y + η > 0 annehmen, und δ > 0 (sonst (C)).

### 2b. Geschlossene Städte

In einer geschlossenen Stadt ist ρ₀ = γ, r₀ = α + κ, e₀ = δ. Setze B₀ := δ + ν > 0. Mit z = K − x − a − y ist

```
x' = δK − B₀x − δ(a + y) − J ,          Wert ohne Infektion:  X = δK/B₀ > 0 .                                (1a)
```

**Aussage L.** *Eindeutigkeit:* Im Gleichgewicht ist a = J/r₀, y = αa/γ, also x = X − G₀J mit G₀ = (r₀ + δ + δα/γ)/(r₀B₀) > 0. Mehr als X > 0 und G₀ > 0 benutzt [E] von einer Stadt nicht: J = Xf/(1 + G₀f) ist streng wachsend und streng konkav in f. (z ≥ 0 folgt aus δz = κa + γy + νx.)
*Stabilität:* Störungen erhalten K, für sie ist also x̂ + â + ŷ + ẑ = 0. Für eine Störung e^{λt} folgt aus (1a), â = Ĵ/(λ + r₀) und ŷ = αâ/(λ + γ), dass x̂ = −G(λ)Ĵ ist mit

```
P(λ) := (λ + r₀)G(λ) = [ λ + r₀ + δ + δα/(λ + γ) ]/(λ + B₀) .
```

P geht für große λ gegen 1 und hat für Re λ ≥ 0 keinen Pol. Für λ = iω ist

```
|iω + B₀|²·Re P = B₀(r₀ + δ) + ω² + δα(B₀γ − ω²)/(γ² + ω²) ≥ B₀(r₀ + δ) + ω² − δα ≥ B₀δ + ω² > 0 ,
```

weil B₀r₀ ≥ δα ist. Das ist Schritt 2 des Beweises in [E], und Schritt 1, 3 und 4 gelten unverändert, auch wenn offene und geschlossene Städte gemischt sind, denn sie benutzen von jeder Stadt nur Re P > 0. (In Schritt 4 steht λ + B₀ ≠ 0 statt D(λ) ≠ 0.) „Lokal asymptotisch stabil“ meint hier wie im ganzen Text: unter den Startwerten mit demselben K_i in jeder geschlossenen Stadt i.

**Aussage A.** Aus (1a) folgt x' ≤ δK − B₀x, also auf Dauer x ≤ X, und auf der ω-Grenzmenge x ≤ X immer. Bei x = X ist x' = −δ(a + y) − J ≤ −J. Genau das benutzt [E] bei R0 < 1 und bei R0 = 1 von einer Stadt. ∎

## 3. Alle Todesfälle in einer Zahl

Sei **ρ = δ/(δ + η)**, **φ_y = ργ/(γ + d_y)** und **φ = (ρκ + αφ_y)/(α + κ + d_a)**. Das sind die Wahrscheinlichkeiten, von z, von y, von a aus wieder empfänglich zu werden, wenn man die Sterberate μ nicht mitzählt. Es ist 0 < φ < 1. Setze **ψ = 1 − φ** und rechne mit φx, φa, φ_y y, ρz statt x, a, y, z. Dann ist (exakt nachgerechnet)

```
(φa)'   = φJ − r₀·(φa) ,                                 α̂ = αφ_y/φ ,   κ̂ = ρκ/φ ,   γ̂ = γ + d_y ,   δ̂ = δ + η ,   α̂ + κ̂ = α + κ + d_a
(φ_y y)' = α̂·(φa) − (γ̂ + μ)(φ_y y) ,
(ρz)'   = κ̂·(φa) + γ̂·(φ_y y) + ρνx − (δ̂ + μ)(ρz) .
```

Für **S = φx + φa + φ_y y + ρz** gilt, **falls ν = 0 oder η = 0 ist** (dann ist ρν = ν),

```
S' = φΛ − μS − ψ( δ̂·(ρz) − νx ) .                                                                            (2)
```

**(B) heißt genau κ̂ ≤ γ̂.** (Einsetzen, ρ kürzt sich.)

**Einheiten.** Ab hier stehen a, y, z für φa, φ_y y, ρz, und κ, γ für κ̂ + μ, γ̂ + μ, α für α̂, δ für δ̂. Also r = α + κ. Zeit so, dass Γ := rγ/(α + γ) = 1 ist, Menge so, dass a* + y* = 1 ist. Dann ist φJ* = 1, a* = 1/r, κa* + γy* = 1, r > 1, r(γ − 1) = γ − κ, und **κ ≤ γ gibt κ ≤ 1 ≤ γ**. Setze

```
ℓ = φx* ,   n = (Zufluss νx* nach z in diesen Einheiten) ,   b = 1 + n ,   u = s − 1 ,   ζ = z/z* ,   T = e/v − 1 ,   N = a + y ,   S* = 1 + ℓ + z*
Y = δz − ns − 1 + μ(1 + z*) ,            δz* = b − μ(1 + z*) ≥ 0 .
```

(Die letzte Gleichung ist z' = 0 im Gleichgewicht. Y ist im Gleichgewicht null.) Dann ist

```
N = S − ℓs − z ,     D = μℓu − φY ,     S' = −μ(S − S*) − ψY ,     z' = κa + γy + ns − δz − μ(S − ℓs) .             (3)
```

Es ist **μ ≤ κ und μ < 1** (μ = 1 hieße κ = γ = 1 = μ, also γ̂ = 0). Weil δ > 0 ist, ist auch μ < b/(1 + z*).

**Zu zeigen, durch φ geteilt:** Ist U = φ(Φ + L), dann folgt (1) aus

```
h(1/s) + (1 − 1/s)( μℓu/φ − Y ) + h(j/e) − Φ' − L' ≥ 0 ,                                                     (4)
```

denn h(1/s) und h(j/e) stehen in (1) sogar mit dem Gewicht 1/φ ≥ 1. (In der alten Zeit ist U = φ(Φ + L)/Γ.)

## 4. Die Reserve L

L ist die Funktion von e/v aus [R], Abschnitt 4: L = (1/r)∫₁^{e/v} w(θ(ρ' − 1))dρ'/ρ' mit θ = γ/r, w(τ) = τ/(1 + τ) für τ ≥ −1 + ε und konstant darunter. Lemma 1 dort benutzt nur e' = r(j − e) und v' = γ(e − v), gilt hier also unverändert: **h(j/e) − L' ≥ E(θT)**, wobei E(τ) = τ − ln(1 + τ) für τ ≥ −1 + ε ist, darunter die Tangente. ε > 0 wird je Stadt klein genug gewählt (siehe Beweis).

Sei φ₁(X) = X − ln(1 + X), also 0 ≤ φ₁(X) ≤ X²/2 und 0 ≤ φ₁' < 1.

**Lemma 1.** Sei G eine Zahl und X = |G|N. Dann ist

```
G > 0:   −G(κa + γy) + E(θT) ≥ −GN − φ₁(√(1 − κ)·X) ,                    falls G < 1 und N ≤ 1 + ℓ ist,
G < 0:   −G(κa + γy) + E(θT) ≥  X − (1 − κ)φ₁(X) .                                                           (5)
```

*Beweis.* Es ist N = v(1 + a*T) und κa + γy = N − (1 − κ)a*vT ([R], (1)).

*G > 0.* Für T ≥ 0 klar. Sei T < 0, Θ = −θT ∈ (0, θ). Wie in [R], Lemma 2, ist a*v|T| = NΘ/(γ − Θ), also der Verlust XΘ·(1 − κ)/(γ − Θ).
Für Θ ≤ 1 ist (1 − κ)/(γ − Θ) ≤ √(1 − κ) =: k. Denn für r − 1 ≤ k ist γ − Θ ≥ γ − 1 = (1 − κ)/(r − 1) ≥ k, und für r − 1 ≥ k ist γ − Θ ≥ γ − γ/r = 1 − κ/r ≥ 1 − κ/(1 + k) = k. (γ = (r − κ)/(r − 1), und κ = 1 − k².)
E(−Θ) − kXΘ ≥ −φ₁(kX) wie in [R], Lemma 2, falls ε ≤ 1/(1 + X). Damit ist (5) für Θ ≤ 1 gezeigt.
Für 1 < Θ < θ wächst der Verlust in Θ höchstens mit der Steigung X(1 − κ)γ/(γ − θ)², das ist durch eine Zahl beschränkt, die nur von der Stadt abhängt (X ≤ 1 + ℓ, γ − θ > 0). E(−Θ) hat dort die Steigung (1 − ε)/ε. Ist ε klein genug, wächst also E schneller als der Verlust, und (5) gilt auch dort.

*G < 0.* Für T ≤ 0 ist κa + γy ≥ N und E ≥ 0. Für T > 0 sei τ = a*T. Wegen θ = γa* ≥ a* ist E(θT) ≥ τ − ln(1 + τ). Die linke Seite ist mindestens X − (1 − κ)Xτ/(1 + τ) + τ − ln(1 + τ) ≥ X − (1 − κ)[Xτ/(1 + τ) − τ + ln(1 + τ)], und die eckige Klammer ist höchstens φ₁(X) (mit τ' = 1/(1 + τ) ≤ 1 ist sie X − Xτ' − h(1/τ') ≤ X − Xτ' − h(τ'), und Xτ' + h(τ') ≥ ln(1 + X)). ∎

## 5. Umskalieren

Sei g eine stetige Funktion von ζ > 0 mit dem Vorzeichen von ζ − 1 und

```
|g(ζ)| ≤ |1 − 1/ζ| ,                                                                                        (6)
```

und U₀(z) = ∫ von z* bis z über g(z'/z*)dz' ≥ 0. Setze

```
Φ(S, z) = sup_{A>0} { (1 − A)S/ψ + (S*/ψ) ln A + U₀(Az) } .
```

**Lemma 2.** Für 0 < z < S wird das Supremum angenommen. Φ ist stetig, lokal Lipschitz, Φ ≥ 0, und Φ = 0 nur für S = S*, z = z*. An jeder Stelle A des Maximums ist

```
A·S = S* + ψẑ g(ẑ/z*) ,   ẑ := Az .                                                                          (7)
```

Entlang eines Verlaufs ist fast überall Φ' = (1 − A)S'/ψ + A g(ẑ/z*) z'.

*Beweis.* Für A → ∞ ist U₀(Az) ≤ Az < AS und ψ < 1, der Ausdruck geht also gegen −∞. Für A → 0 ist U₀(Az) ≤ z* ln(1/A) + const nach (6), und S*/ψ > z*, also auch −∞. Auf kompakten Mengen von (S, z) liegen die Maximalstellen in einem kompakten Bereich, daher stetig und lokal Lipschitz. (7) ist die Ableitung nach A.
A = 1 gibt Φ ≥ U₀(z) ≥ 0. Ist Φ = 0, dann ist z = z*, und A = 1 ist Maximalstelle, also S = S* nach (7). Wo t ↦ Φ differenzierbar ist, ist die Ableitung die partielle Ableitung bei jeder Maximalstelle A. ∎

**Lemma 3.** Sei A wie in (7), ŝ = As, ζ̂ = Aζ, N̂ = AN, g = g(ζ̂), X = |g|N̂. Dann ist die linke Seite von (4) mindestens

```
ℰ(μ) := h(A) + h(1/ŝ) + (1/ŝ − 1)Ŷ + g(1 + Ŷ − N̂) − Kosten + μ𝒦 ,        Ŷ := b(ζ̂ − 1) − n(ŝ − 1) ,                 (8)

𝒦 = (1 + z*)(1/ŝ − 1)(A − ζ̂) + ℓ(ŝ − A)²/(ŝA) + S*(1 − A)²/(ψA) + (1/A − 1)z*ζ̂g + g(N̂ − ζ̂) ,
N̂ = 1 − ℓ(ŝ − 1) − z*[ (ζ̂ − 1) − ψζ̂g ] ,
Kosten = φ₁(√(1 − κ)X)  für g > 0 ,      Kosten = (1 − κ)φ₁(X)  für g < 0 .
```

*Beweis.* Einsetzen von (3), (7) und Φ' in (4) mit u²/(φs) ≥ u²/s, exakt nachgerechnet in `identities.py`. Das Glied mit κa + γy ist −Ag(κa + γy), dafür steht (5) mit G = Ag, also X = Ag N = gN̂. Dabei ändert sich L nicht, weil L nur von e/v abhängt.
(Voraussetzungen in Lemma 1 bei g > 0: N̂ ≤ 1 + ℓ nach (6), g < 1. Lemma 1 wird mit den umskalierten Größen Aa, Ay benutzt, T bleibt gleich.) ∎

**Ab hier stehen s, ζ, N, Y ohne Dach für die umskalierten Größen**, u = s − 1. Alles, was bleibt, sind Ungleichungen zwischen Zahlen.

**Wie es weitergeht.** Halte s, ζ, A, ℓ, n, z*, ψ, κ und damit g und N fest. Bis auf die Kosten ist ℰ linear in μ. Die Kosten schätzen wir durch einen in μ linearen Ausdruck ab. Wegen μ ≤ κ ist

```
g < 0:   Kosten ≤ (1 − μ)φ₁(X) ,
g > 0:   Kosten ≤ (1 − μ)X²/2   (quadratisch)     und auch     Kosten ≤ φ₁(X) − μX²/(2(1 + X))   (Tangente).           (9)
```

(Die Tangente: m ↦ φ₁(√m X) ist konkav, Ableitung X²/(2(1 + √m X)), Tangente bei m = 1.) Nach dieser Abschätzung ist ℰ linear in μ, und es genügt:

- **Abschnitt 7:** ℰ(0) ≥ h(A) + F mit F ≥ 0, und F = 0 nur für s = 1, ζ = 1.
- **Abschnitt 8a, falls z* ≥ n:** ℰ ≥ 0 bei μ = b/(1 + z*) ≤ 1, das ist das Ende δ = 0.
- **Abschnitt 8b, falls z* < n:** ℰ ≥ 0 bei μ = 1.

Das wahre μ liegt echt unter dem oberen Ende. Also ist ℰ(μ) ≥ (1 − λ)(h(A) + F) mit λ < 1. **Gleichheit in (4) gibt also A = 1, s = 1, ζ = 1**, damit S = S* nach (7), N = 1, und weil dann g = 0 ist, auch E(θT) = 0, also T = 0: Die Stadt ist im Gleichgewicht.

**Zu N.** Nach (6) hat (ζ − 1) − ψζg das Vorzeichen von ζ − 1. Mit N₀ := 1 − ℓu ist also N ≤ N₀ für ζ > 1 und N ≥ max(N₀, 0) für ζ < 1. In (8) steht N mit g(1 − μ)(1 − N) − Kosten. Das fällt in N für g > 0 und wächst für g < 0 (alle drei Schranken in (9), solange μ ≤ 1 ist; für die Tangente ist die Ableitung der Kosten nach X mindestens X²/(2(1 + X)²) ≥ 0).
**Man darf N also durch N₀ beziehungsweise max(N₀, 0) ersetzen.** Für ζ > 1 folgt aus N ≥ 0 außerdem ℓu ≤ 1. Weiter darf ψ in S*(1 − A)²/(ψA) durch 1 ersetzt werden.

## 6. Die Steigung g

Setze ν := n/ℓ, p := 1/(1 + ℓ) und

```
ζ > 1:   ξ := ζ − 1 ,  m := bξ ,          ζ < 1:   ϱ := 1 − ζ .
```

| | ν ≥ 1 | ν < 1 |
|---|---|---|
| ζ > 1 | g = 1 − 1/ζ | g = p·f(m) mit f = m/(1 + m), falls ℓ ≤ 1/2 oder m ≤ 1, und f = 1 − 1/(2m) sonst |
| ζ < 1 | g = 1 − 1/ζ | g = −a/ζ mit a = max( bϱ/(1 + ℓ), (bϱ − 1)/n ) |

(Für n = 0 ist a = bϱ/(1 + ℓ).) g ist stetig. **(6) gilt:** Für ν ≥ 1 klar. Für ζ < 1 heißt (6) a ≤ ϱ, und das stimmt, weil b ≤ 1 + ℓ und bϱ − 1 ≤ nϱ ist. Für ζ > 1 und f = m/(1 + m) ist pf ≤ ξ/(1 + ξ) wegen b(1 + ξ) ≤ (1 + ℓ)(1 + bξ).
Für f = 1 − 1/(2m), m ≥ 1, ℓ ≥ 1/2 ist p f ≤ ξ/(1 + ξ) gleichwertig zu (1 + n)(1 − 1/(2m)) − 1/2 ≤ ℓm. Wegen n ≤ ℓ genügt ℓ(m − 1 + 1/(2m)) ≥ 1/2 − 1/(2m), also ℓ ≥ (m − 1)/(2m² − 2m + 1), und die rechte Seite ist höchstens (√2 − 1)/2 < 0,21.

Für ζ < 1 setze β := −g = a/ζ. Aus a ≤ ϱ folgt **1 + β ≥ 1/(1 − a)** (denn ζ ≤ 1 − a). Bei ν ≥ 1 ist a = ϱ und 1 + β = 1/ζ. Für ζ > 1 folgt aus (6) **1 + gζ ≥ 1/(1 − g)**, und gζ ≤ ξ.

## 7. Das Ende μ = 0

Nach Abschnitt 5 ist zu zeigen, dass

```
F = h(1/s) − (u/s)Y + g(1 + Y − N₀) − c(X)   (ζ > 1) ,      F = h(1/s) + (u/s)D − β(1 − D) + ln(1 + βN₀⁺)   (ζ < 1)              (10)
```

positiv ist, außer für s = ζ = 1. Dabei ist D := −Y = nu + bϱ und N₀⁺ = max(N₀, 0). c ist die quadratische Schranke X²/2, außer für ν ≥ 1, ℓ > 1, u < 0, dort c = φ₁. (Bei μ = 0 geben beide Schranken in (9) c(X) = X²/2 oder φ₁(X). Für ζ < 1: βN − φ₁(βN) = ln(1 + βN).) Für ζ = 1 ist F = h(1/s) + nu²/s.

### 7a. ζ > 1, ν ≥ 1

Mit X₁ = ζ/s ist wie in [R], (6), F = h(X₁) + n(X₁ − 1)²/X₁ − ln(1 − g) − gN₀ − c(gN₀).
*u ≥ 0:* N₀ ≤ 1 und −ln(1 − g) − g − g²/2 > 0.
*u = −w < 0:* n(X₁ − 1)²/X₁ ≥ 4ngw/s ≥ 4ℓgw wie dort. Für c = φ₁ ist die Klammer gN₀ + φ₁(gN₀) um höchstens 2gℓw größer als bei N₀ = 1, und −ln(1 − g) + ln(1 + g) − 2g > 0. Für ℓ ≤ 1 und c = X²/2 ist sie um höchstens gℓw + g²ℓw + g²ℓ²w²/2 ≤ 2,5gℓw größer. ∎

### 7b. ζ > 1, ν < 1

Hier ist c = X²/2, g ≤ pm (weil f ≤ m) und g ≤ ξ/(1 + ξ).

*u = −w ≤ 0.* Sei V = w/s ≥ w. Ausgerechnet ist F = h(1/s) + ξV + gξ − gℓw + n(ξ + w)(g + V) − ½g²(1 + ℓw)². Wegen g ≤ pm ist gℓw ≤ ℓp·bξw = (1 − p)bξw. Es ist ξV + nξV ≥ bξw, also bleibt davon mindestens pbξw ≥ gw übrig. Wegen gℓ ≤ 1 ist ½g²(1 + ℓw)² ≤ ½(g + w)² = ½g² + gw + ½w². Mit h(1/s) ≥ w²/2 und gξ ≥ g² ist F ≥ ½g² > 0.

*u ≥ 0.* Hier ist 0 ≤ ℓu ≤ 1, N₀ ≤ 1. Sei y := u/s (kein Infektionsstadium), also u = y/(1 − y) und 0 ≤ y ≤ p. Es ist

```
F ≥ h(1/s) + ξ(g − y) + gℓu + n(ξ − u)(g − y) − ½g² =: F₁(g) .                                                (11)
```

F₁ ist konkav in g. Es genügt also F₁ > 0 für zwei Werte, zwischen denen g liegt: für g = pm/(1 + m) =: pθ, und (nur für m ≥ 1 gebraucht) für g₂ = min(p, ξ/(1 + ξ)). Nach Abschnitt 6 ist pθ ≤ g ≤ g₂.

- **g = pθ.** Wie in [R], Abschnitt 7, Schritt 3, Fall u > 0, hier ausgeschrieben: θ ∈ (0, 1), m = θ/(1 − θ) > θ, n ≤ ℓ = (1 − p)/p, und (11) ist

  ```
  F₁ = h(1/s) + nu(y − θp) + θ(p − y)(m − u) − ½p²θ² .
  ```

  *(i) y ≥ θp.* Das Glied mit n ist ≥ 0, der Rest konkav in p auf y ≤ p ≤ 1. Für p = y bleibt h(1/s) − ½y²θ² > 0 (falls y > 0; y = 0 geht hier nicht), denn h(1/s) = −y − ln(1 − y) > y²/2. Für p = 1 bleibt −y − ln(1 − y) + (1 − y)θ²/(1 − θ) − yθ − ½θ², Minimum bei y = θ, Wert −ln(1 − θ) − θ − ½θ² > 0.
  *(ii) y < θp.* Das Glied mit n ist negativ, der schlimmste Wert ist n = (1 − p)/p. Mit h(1/s) ≥ y²/2, u ≥ y und y = pη, 0 ≤ η < θ, bleibt mindestens p·K mit K = η²(1 − p/2) − θη + (1 − η)θ²/(1 − θ) − ½pθ². K ist linear in p. Bei p = 1 fällt K in η auf [0, θ] und ist null bei η = θ. Bei p = 0 ist K ≥ η² − θη + θ² > 0. Also K > 0 für p < 1.
- **g = p ≤ ξ/(1 + ξ).** Dann ist ξ ≥ 1/ℓ ≥ u, das Glied mit n ist ≥ 0, und ξ ≥ p/(1 − p) ≥ p. Mit u ≥ y ist F₁ ≥ y²/2 + p(p − y) + (1 − p)y − ½p² = ½y² + (1 − 2p)y + ½p². Für p ≤ 1/2 ist das > 0. Für p > 1/2 liegt das Minimum bei y = 2p − 1 und ist ½(1 − p)(3p − 1) > 0.
- **g = ξ/(1 + ξ).** Dann ist (ξ − u)(g − y) ≥ 0 und ξ = g/(1 − g). F₁ ≥ −y − ln(1 − y) + g(g − y)/(1 − g) − ½g², Minimum bei y = g, Wert −ln(1 − g) − g − ½g² > 0. ∎

### 7c. ζ < 1, ν ≥ 1

Hier ist β = 1/ζ − 1. Es ist 1/s − 1 + (u/s)D − β(1 − D) = ζ/s − 1 + n(ϱ + u)²/(ζs).

*u ≤ 0.* N₀ ≥ 1, also F ≥ ζ/s − 1 + ln s + ln(1 + βN₀) ≥ ζ/s − 1 + ln s − ln ζ = h(ζ/s) ≥ 0. Gleichheit hieße s = ζ < 1, dann ist aber N₀ > 1 und die zweite Ungleichung streng.

*u > 0.* Sei Z = s(1 + βN₀⁺), M₁ = (ζ/s)Z, M₂ = 1 + uD − sβ(1 − D). Aus ln Z ≥ 1 − 1/Z folgt

```
F ≥ [ M₂ − ζ/M₁ ]/s ,    streng für Z ≠ 1 ,                                                                  (12)
```

es genügt also M₁M₂ ≥ ζ. Hier ist M₁ ≥ ζ, M₁ ≥ 1 − ℓϱu und M₂ = ζ + n(u + ϱ)²/ζ. Mit X' = 1 − M₁, Z' = M₂ − ζ ≥ 0 ist M₁M₂ − ζ = −X'ζ + M₁Z' ≥ ζ(Z' − X'), und Z' − X' ≥ n(u + ϱ)² − ℓϱu ≥ (4ν − 1)ℓϱu > 0. ∎

### 7d. ζ < 1, ν < 1, erster Zweig: a = bϱ/(1 + ℓ) ≥ (bϱ − 1)/n

Sei c = b/(1 + ℓ), also a = cϱ, g₀ = 1 − c = (ℓ − n)/(1 + ℓ), ϕ = ℓ/(1 + ℓ). Es ist 0 < g₀ ≤ ϕ. Sei λ = ℓ − n. **Der erste Zweig gilt genau für a(1 + λ) ≤ 1**, denn (bϱ − 1)/n ≤ a heißt a(1 + ℓ) − 1 ≤ na. Daraus folgt

```
n g₀ϱ ≤ ζ .                                                                                                 (13)
```

(bϱ ≤ (b + λ)/(1 + λ), also bζ ≥ nλ/(1 + λ), und ng₀ϱ = nλϱ/(b + λ) ≤ nλ/(b(1 + λ)) ≤ ζ.) Mit w = −u und ε = ϱ − w = s − ζ gilt exakt, solange N₀ ≥ 0 ist,

```
M₁ = 1 − g₀ϱ + bϕϱw ,        M₂ = ζ(1 + g₀ϱ) + g₀(1 − n)ϱε + nε²(1 + cϱ/ζ) .                                       (14)
```

**(i) w ≥ ϱ, also s ≤ ζ.** Dann ist F = h(ζ/s) + g₀ϱ + n(w − ϱ)(w/s − cϱ/ζ) + ln M₁, und w/s ≥ ϱ/ζ. Also F ≥ g₀ϱ + ln(1 − X₀) mit X₀ = g₀ϱ − bϕϱw ≤ g₀ϱ − ϕϱ². Für X₀ ≤ 0 ist F > 0. Für X₀ > 0 ist −ln(1 − X₀) < X₀/(1 − X₀) ≤ g₀ϱ. Das Letzte heißt X₀ + g₀ϱX₀ ≤ g₀ϱ und folgt aus g₀X₀ ≤ g₀²ϱ ≤ ϕϱ.

**(ii) 0 ≤ w < ϱ.** Sei X = g₀ϱs ≤ ϱ, s = 1 − w. Wegen ζ + ε = s und bϕ ≥ g₀(1 + n) ist

```
M₁ ≥ 1 − X + ng₀ϱw > 0 ,         M₂ ≥ ζ + X + nε(ε − g₀ϱ) .
```

*Fall ε ≥ g₀ϱ:* M₁M₂ − ζ ≥ (1 − X)(ζ + X) − ζ = X(ϱ − X) > 0 für w > 0 (dann ist g₀s < 1). Für w = 0 ist Z = 1 + β > 1, also (12) streng.

*Fall ε < g₀ϱ:* Schreibe ε = f₀g₀ϱ mit 0 < f₀ < 1, ω := f₀g₀ ≤ g₀, also w = ϱ(1 − ω) > 0, und κ₀ := ng₀ϱ/ζ ≤ 1 nach (13). Dann ist nε = κ₀f₀ζ ≤ ζ, die Schranke für M₂ also ≥ 0, und man darf multiplizieren:

```
M₁M₂ − ζ ≥ X(ϱ − X) + κ₀ζw(ζ + X) − κ₀ζ f₀(1 − f₀)g₀ϱ(1 − X) − κ₀²ζ²w f₀(1 − f₀)g₀ϱ
         ≥ X(ϱ − X) + κ₀ζϱ(1 − ω){ ζ(1 − g₀ϱ/4) + X − ω(1 − X) } .
```

(f₀(1 − f₀)g₀ = ω(1 − f₀) ≤ ω(1 − ω), f₀(1 − f₀) ≤ 1/4, κ₀ ≤ 1.) Es ist X(ϱ − X) = g₀ϱ²s(1 − g₀s) ≥ g₀ϱ³s(1 − ω), denn 1 − g₀s = 1 − g₀ + g₀ϱ(1 − ω) ≥ ϱ(1 − ω). Das ist > 0. Ist die geschweifte Klammer ≥ 0, sind wir fertig. Sonst ist κ₀ = 1 der schlimmste Fall, und nach Teilen durch ϱ(1 − ω) bleibt zu zeigen

```
g₀ϱ²s + ζ²(1 − g₀ϱ/4) + ζg₀ϱs − ζω + ζωg₀ϱs > 0 ,        s = ζ + ϱω .
```

Das wächst in g₀ (ζϱs ≥ ζ²ϱ > ζ²ϱ/4), es genügt g₀ = ω. Ausmultipliziert, mit ϱ + ζ = 1, ist es dann mindestens ζ²(1 − ω) − ¼ζ²ωϱ + ω²ϱ(ϱ² + ϱζ + ζ²), und ϱ² + ϱζ + ζ² ≥ 3/4. Für ω ≤ 3/4 ist ζ²(1 − ω) ≥ ζ²/4 > ¼ζ²ωϱ. Für ω > 3/4 ist ¾ω²ϱ > ¼ζ²ωϱ.

**(iii) u > 0.** Dann ist M₁ ≥ ζ. Sei X' = 1 − M₁ ≤ g₀ϱ + bϕϱu (auch falls N₀ < 0) und Z' = M₂ − ζ. Mit ε = u + ϱ, ζ + ε = 1 + u und nε(ε − g₀ϱ) ≥ nu(u + ϱ) ist Z' ≥ g₀ϱ(1 + u) + nu(u + ϱ), also Z' − X' ≥ ϱu(g₀ + n − bϕ) + nu² = nu² ≥ 0, denn g₀ + n = bϕ. Wie in 7c ist M₁M₂ ≥ ζ. Streng wegen (12): Z = s(1 + βN₀⁺) ≥ s > 1. ∎

### 7e. ζ < 1, ν < 1, zweiter Zweig: a = (bϱ − 1)/n > bϱ/(1 + ℓ)

Hier ist bϱ > 1. *u > 0:* D > 1, alle Glieder in (10) sind ≥ 0 und h(1/s) > 0. *u ≤ 0:* Es ist ζ = n(1 − a)/b. Mit σ := s/(1 − a) wird exakt

```
F = n(σ − 1)²/σ + a(σ − 1) + ln σ + ln I ,      I = (1 − a)(1 + βN₀) = 1 − a + a(b/n)(1 + ℓ(1 − s)) .
```

Es ist I ≥ 1 + aℓ(1 − s) ≥ 1. **σ ≥ 1:** F ≥ 0, und F = 0 hieße σ = 1, dann ist aber s = 1 − a < 1 und I > 1.
**σ = 1 − τ < 1:** Weil der zweite Zweig gilt, ist a(1 + ℓ − n) > 1, also aℓ > 1 − a + na. Mit 1 − s = a + (1 − a)τ folgt I ≥ 1 + a + (1 − a)τ + A₁/n mit **A₁ = a(2 − a) + (1 − a)²τ** (das Glied mit n wird weggelassen).
Wegen eᵗ ≥ 1 + t genügt I·P > 1 mit P = σ(1 − aτ) + nτ². Nun ist mit A₂ := 1 + a + (1 − a)τ

```
I·P ≥ A₂σ(1 − aτ) + τ²A₁ + nτ²A₂ + σ(1 − aτ)A₁/n ≥ A₂σ(1 − aτ) + τ²A₁ + 2τ√(A₁A₂σ(1 − aτ)) .
```

Ausgerechnet ist A₂σ(1 − aτ) + τ²A₁ − 1 = σ[a − a(2 + a)τ − (1 − a)τ²] ≥ −στA₃ mit A₃ = a + a² + (1 − a)τ. Es genügt also 4A₁A₂(1 − aτ) > σA₃². Es ist 1 − aτ ≥ σ und A₂ ≥ A₃, es bleibt 4A₁ > A₃.
4A₁ − A₃ = 7a − 5a² + (1 − a)(3 − 4a)τ. Für a ≤ 3/4 ist das > 0. Für a > 3/4 ist es mindestens 7a − 5a² − (1 − a) > 0. Also F > 0. ∎

## 8. Das obere Ende

**ζ = 1** kommt unten nicht eigens vor. Dort ist g = 0, und alle Ungleichungen „≥ 0“ dieses Abschnitts folgen aus dem Fall ζ ≠ 1, weil g und damit ℰ stetig in ζ ist. (Dass ℰ > 0 außerhalb des Gleichgewichts ist, kommt allein aus Abschnitt 7.)

**Zwei Hilfsungleichungen.** Setze q := 1/√s. Für jede Zahl g < 1 gilt nach der Ungleichung zwischen arithmetischem und geometrischem Mittel

```
(1 − g)/q² + 2q/√(1 − g) ≥ 3 ,             1/q² − 3 + 2q ≥ 0 .                                                (15)
```

Für q ≥ 1, w = 1 − s = 1 − 1/q² ist **2(1 − q)²/q ≥ w²/2**, denn (1 − q)²/q geteilt durch w² ist q³/(q + 1)² ≥ 1/4.

### 8a. z* ≥ n, das Ende δ = 0

Hier ist μ(1 + z*) = b, μ ≤ 1. Bis auf h(A) ≥ 0, das wir weglassen, hängt ℰ von A nur über A·M/s + (M + G)/A ab, mit **M = b + μℓ(1 + s)** und **G = g(b − μ)ζ** (> −M). Das Minimum über A ist 2qM√(1 + G/M). Es ergibt sich (exakt in `identities.py`), mit h(1/s) − (1 − q)² = 2h(q) und s = 1/q²,

```
ℰ ≥ 2h(q) + n(1/q² − 3 + 2q) + 2μℓ(1 − q)²/q + 2q[ √(M(M + G)) − M ] − g(b − μ) − gnu + (1 − μ)g(1 − N) − Kosten .             (16)
```

z* und ψ kommen nur noch in N vor. Ersetzt man N durch N₀ (oder max(N₀, 0)), dann ist die rechte Seite **konkav in μ** auf [0, 1] (das geometrische Mittel zweier in μ linearer Größen ist konkav, der Rest linear). **Es genügen dann μ = 0 und μ = 1.** Die Klammer 2q[√(M(M + G)) − M] wächst in M.

**Das Ende μ = 1, allgemein.** G = gnζ. Lässt man 2h(q), das Glied mit ℓ und alles in M außer n weg, so bleibt ohne Kosten n[(1 − g)/q² − 3 + 2q√(1 + gζ)] ≥ 0. Für g > 0 ist das (15) mit 1 + gζ ≥ 1/(1 − g). Für g = −β ist 1 − g = 1 + β und 1 − βζ = 1 − a ≥ 1/(1 + β), und (15) gilt genauso. Kosten gibt es bei μ = 1 nur, wenn man mit der Tangente rechnet.

**Fall 1: ζ > 1, u ≥ 0.** Quadratische Kosten, N₀ ≤ 1, also Kosten ≤ (1 − μ)g²/2, und (1 − μ)g(1 − N₀) = (1 − μ)gℓu. μ = 1 ist erledigt. Bei μ = 0 ist M = b. Mit R = √(1 + gζ) ist die rechte Seite von (16) mindestens

```
[ 2h(q) + 2q(R − 1) − g − ½g² ] + n[ (1 − g)/q² − 3 + 2qR ] + gℓu .
```

Die erste Klammer hat ihr Minimum bei q = 1/R, Wert 2 ln R − g − ½g² ≥ −ln(1 − g) − g − ½g² ≥ 0. Die zweite ist ≥ 0 nach (15).

**Fall 2: ζ > 1, u = −w < 0, ν ≥ 1.** Hier ist 1 + gζ = 1/(1 − g). Die Klammer mit n heißt jetzt B₀ := (1 − g)(1 − w) − 3 + 2q/√(1 − g), und aus (1 − t)^(−1/2) ≥ 1 + t/2 + 3t²/8, einzeln für t = w und t = g benutzt, folgt B₀ ≥ ¾(w² + g²) + (3/2)wg ≥ 3wg.
- *ℓ ≤ 1, quadratische Kosten.* μ = 1 ist erledigt. Bei μ = 0 bleibt nach der ersten Klammer (wie in Fall 1, ≥ 0) nB₀ − gℓw − g²ℓw − ½g²ℓ²w². Wegen n ≥ ℓ, ℓ ≤ 1 ist das mindestens ℓ(3wg − 2,5wg) ≥ 0.
- *ℓ > 1, Tangente, μ = 0.* Kosten φ₁(g(1 + ℓw)) ≤ φ₁(g) + gℓw. Die erste Klammer ist jetzt ≥ −ln(1 − g) − g − φ₁(g) = −ln(1 − g) + ln(1 + g) − 2g ≥ 0, und nB₀ ≥ 3ℓwg deckt gℓw + gℓw.
- *ℓ > 1, Tangente, μ = 1.* Kosten φ₁(X) − X²/(2(1 + X)) ≤ X³/(2(1 + X)(2 + X)) mit X = g + gℓw (denn ln(1 + X) ≥ 2X/(2 + X), und der Ausdruck wächst in X). Wegen X/((1 + X)(2 + X)) ≤ 3 − 2√2 < 0,172 und X²/((1 + X)(2 + X)) ≤ 1 ist das höchstens 0,086g² + 0,086g²ℓw + ½gℓw. Das ist kleiner als ℓ(¾g² + (3/2)gw) ≤ nB₀.

**Fall 3: ζ > 1, u = −w ≤ 0, ν < 1.** Quadratische Kosten. Hier darf man N nicht durch N₀ ersetzen. Es ist N ≤ 1 + ℓw − D₀ mit D₀ = z*(ξ − ζg) und z* = (b − μ)/μ ≥ b(1 − μ)/μ. Wegen q ≥ 1, M ≥ b − μ ist

```
2q[√(M(M + G)) − M] − g(b − μ) ≥ (b − μ)P ≥ (1 − μ)bP ,      P := 2√(1 + gζ) − 2 − g ≥ g(√(1 + ξ) − 1) ≥ 0 .
```

(2√(1 + t) − 2 ≥ t/√(1 + t) mit t = gζ ≤ ξ.) Also bP ≥ gm/(√(1 + ξ) + 1). Das Glied −gnu = gnw ist ≥ (1 − μ)gνℓw. Nach Teilen durch 1 − μ, mit **k := μℓ/(1 − μ)**, also (1 − μ)/μ = ℓ/k, bleibt zu zeigen

```
kw²/2 + bP + gνℓw + g(1 − N) − ½g²N² ≥ 0 .                                                                    (17)
```

*N ≤ 1:* bP ≥ ½g² genügt. Das zeigen die Zeilen unten in beiden Unterfällen. *N > 1:* Dann ist N² ≤ (1 + ℓw)² und 1 − N ≥ D₀ − ℓw, also genügt

```
kw²/2 + gD₀ + bP ≥ gℓw(1 − ν) + ½g² + g²ℓw + ½g²ℓ²w² .                                                         (18)
```

- *f = m/(1 + m) =: θ.* Hier ist b(ξ − ζg) = gℓ(1 − ν + m) ≥ gℓ(1 − ν + θ), also gD₀ ≥ (g²ℓ²/k)(1 − ν + θ). Mit dem Glied kw²/2 gibt das mindestens gℓw√(2(1 − ν + θ)) ≥ gℓw(1 − ν + θ), denn 1 − ν + θ ≤ 2. Wegen gℓ ≤ θ ist ½g²ℓ²w² ≤ ½gℓwθ, es bleibt noch ½gℓwθ.
  Weiter ist √(1 + ξ) + 1 ≤ 2 + ξ/2 ≤ 2(1 + m), also **bP ≥ gθ/2 = ½g²(1 + ℓ)**. Zu decken sind noch ½g² und g²ℓw. Es genügt ½wθ + ½g ≥ gw, und das stimmt wegen θ ≥ g und w ≤ 1.
- *f = 1 − 1/(2m), m > 1, ℓ > 1/2.* Hier ist b(ξ − ζg) = p[(1 + ℓ)m − f(1 + n + m)] = p[ℓm + ½ − f − nf] = gℓ·J₁ mit J₁ = m/f − ν − (f − ½)/(fℓ) ≥ 1 − ν + (m + 1)/f − 3 (wegen 1/ℓ ≤ 2). Mit t = 2m − 1 ist (m + 1)/f = t/2 + 2 + 3/(2t) ≥ 2 + √3. Also J₁ ≥ 1 − ν + 0,732.
  Wie eben geben kw²/2 und gD₀ zusammen mindestens gℓw√(2J₁), und √(2c' + 1,464) − c' ist für 0 ≤ c' ≤ 1 mindestens 0,86 (konkav, kleinster Wert an den Enden). Übrig sind also 0,86gℓw gegen g²ℓw + ½g²ℓ²w² ≤ gℓw(g + ½gℓ) ≤ gℓw·(1 + ℓ/2)/(1 + ℓ) ≤ 0,834gℓw.
  Schließlich ist bP ≥ gm/(√(1 + m) + 1) = g(√(1 + m) − 1) ≥ 0,41g, und ½g² ≤ ½pg ≤ g/3.

**Fall 4: ζ < 1, u ≤ 0, oder ν ≥ 1, oder zweiter Zweig.** Kosten (1 − μ)φ₁(βN), und β(N − 1) − φ₁(βN) = ln(1 + βN) − β. μ = 1 ist erledigt. Bei μ = 0 ist M = b, und mit R := √(1 − a) ist die rechte Seite von (16)

```
2h(q) + 2q(R − 1) + ln(1 + βN₀⁺) + n[ (1 + β)/q² − 3 + 2qR ] .                                                 (19)
```

Die Klammer mit n ist ≥ 0 nach (15).
- *u ≤ 0:* N₀ ≥ 1, und 2h(q) + 2q(R − 1) ≥ 2 ln R ≥ −ln(1 + β). Summe ≥ 0.
- *u > 0, ν < 1, zweiter Zweig.* Lass ln(1 + βN₀⁺) ≥ 0 weg. Es bleibt 2h(q) + n(1/q² − 3 + 2q) + nβ/q² − 2qb(1 − R). Hier ist ζ = n(1 − a)/b, also nβ = ba/(1 − a), und 2(1 − R) ≤ 1/R² − 1 = a/(1 − a). Wegen q ≤ 1 ist alles ≥ 0.
- *u > 0, ν ≥ 1.* Hier ist R² = ζ, 1 + β = 1/ζ. Mit ρ₁ := qR = q√ζ ist (19) gleich 2h(ρ₁) + n(1/ρ₁² − 3 + 2ρ₁) + ln max(1 − X', ζ), wobei X' = ℓu(1 − ζ) ≤ n(ζ/ρ₁² − 1)(1 − ζ) ≤ n(1 − ρ₁²)²/(4ρ₁²) ist (Maximum über ζ).
  Sei Z₁ := n(1/ρ₁² − 3 + 2ρ₁) = n(1 − ρ₁)²(1 + 2ρ₁)/ρ₁². Dann ist X' ≤ Z₁(1 + ρ₁)²/(4(1 + 2ρ₁)) ≤ Z₁/3. Für X' ≤ 2/3 ist −ln(1 − X') ≤ X'/(1 − X') ≤ 3X' ≤ Z₁. Für X' > 2/3 ist Z₁ ≥ 2, und wegen ζ ≥ ρ₁² ist 2h(ρ₁) + ln ζ ≥ 2ρ₁ − 2 ≥ −2.

**Fall 5: ζ < 1, u > 0, ν < 1, erster Zweig.** Auch hier darf man N nicht durch N₀ ersetzen. Sei a = bϱ/(1 + ℓ), λ = ℓ − n, also **a(1 + λ) ≤ 1**, t := 1 − q ∈ (0, 1), δ₀ := 2 − 2√(1 − a) ∈ (0, 2), also **a = δ₀(1 − δ₀/4)**. (Der Name δ kommt hier nicht vor, das Ende ist δ = 0.) Wegen M ≥ b − μ und b − μ = n + (1 − μ) ist die rechte Seite von (16) mindestens

```
𝒯 = 2h(q) + 2μℓt²/q + (1 − μ)[ ln(1 + βN) − qδ₀ ] + n[ β/q² − qδ₀ + 1/q² − 3 + 2q ] .
```

Aus 1 + β ≥ 1/(1 − a) folgt β ≥ δ₀ und ln(1 + β) ≥ δ₀. Für N ≥ 1 ist also 𝒯 ≥ 0. Sei 0 ≤ N < 1. Dann ist ln(1 + βN) ≥ Nδ₀ (konkav), und β/q² − qδ₀ ≥ δ₀u. Also

```
𝒯 ≥ 2h(q) + 2μℓt²/q + (1 − μ)δ₀(N − q) + nδ₀u .
```

Für N gilt N ≥ max(0, 1 − ℓu + (1 − μ)aλ/μ), denn z*[ϱ − ψζβ] ≥ (b(1 − μ)/μ)(ϱ − a), und b(ϱ − a) = aλ. *Darf man annehmen, dass 1 − ℓu + (1 − μ)aλ/μ ≥ 0 ist?* Ja: Ist es < 0, dann verkleinere ℓ bei festem n, a, δ₀, q, μ (dabei gilt weiter a(1 + λ) ≤ 1). Das verkleinert die Schranke.
Entweder wird der Ausdruck für ein ℓ ≥ n gleich null, oder er ist noch bei ℓ = n negativ. Dann ist nu > 1, und nδ₀u deckt (1 − μ)δ₀q. Mit n ≥ (1 − μ)n genügt also

```
𝒯₁ := 2h(q) + 2μλt²/q + (1 − μ)δ₀[ t − λu + (1 − μ)aλ/μ ] ≥ 0 ,       sofern  1 − λu + (1 − μ)aλ/μ ≥ 0 .               (20)
```

Setze **e₁ := 1 − δ₀/4 ∈ (1/2, 1)** und **Z₂ := (1 − μ)δ₀/μ**, also (1 − μ)a/μ = e₁Z₂ und 1/μ = 1 + Z₂/δ₀.

*Fall δ₀ ≤ 1.* 𝒯₁ ist linear in λ. Bei λ = 0 ist es > 0. Ist die Steigung negativ, dann ist u > e₁Z₂, und der größte erlaubte Wert ist λ = 1/(u − e₁Z₂). Dort ist 𝒯₁ = 2h(q) + 2μλt²/q − (1 − μ)δ₀q. Setze Z₂ = tz/q² und W := 1 + q − e₁z > 0 (es ist u = t(1 + q)/q²). Multiplikation mit q³/(μλt²) und 2h(q) ≥ t² geben: Es genügt

```
2q² + W[ qt + t²z/(qδ₀) − z ] ≥ 0 .
```

Ist die eckige Klammer negativ, so wird die linke Seite mit wachsendem δ₀ kleiner (e₁ fällt, W wächst, die Klammer fällt). Es genügt also δ₀ = 1, e₁ = 3/4. Sei κ₁ = 1 − t²/q. Für κ₁ ≤ 0 klar. Sonst ist Wzκ₁ ≤ κ₁(1 + q)²/3, und es genügt κ₁(1 + q)² ≤ 6q², also (3q − 1 − q²)(1 + q)² ≤ 6q³.
Das heißt q⁴ + 5q³ − 4q² − q + 1 ≥ 0. Aus q(q − 0,6)² ≥ 0 folgt 5q³ ≥ 6q² − 1,8q, aus (q² − 0,32)² ≥ 0 folgt q⁴ ≥ 0,64q² − 0,1024. Die Summe ist mindestens 2,64q² − 2,8q + 0,8976, und das hat die Diskriminante 7,84 − 9,48 < 0.

*Fall δ₀ > 1.* Dann ist a > 3/4, λ ≤ (1 − a)/a = (1 − δ₀/2)²/a, also δ₀λ ≤ (1 − δ₀/2)²/(1 − δ₀/4) ≤ 1/3. Für q ≤ 1/e genügt in (20) die Schranke 𝒯₁ ≥ 2h(q) − (1 − μ)δ₀q ≥ 2h(q) − 2q = 2(−1 − ln q) ≥ 0. Sei q > 1/e und π := (1 − μ)/μ, also 1 − μ = π/(1 + π). Für u > aπ (sonst klar) ist

```
𝒯₁ ≥ 2h(q) − (π/(1 + π))·[ A₄ − π/4 ] ,        A₄ := u/3 − t = t( (1 + q)/(3q²) − 1 ) .
```

Für A₄ ≤ π/4 klar. Sonst ist π/(1 + π) ≤ 0,36 + 0,16π (Tangente), also das Produkt höchstens (4A₄ + 2,25)²/100. Auf [1/e; 0,77] fallen (4A₄ + 2,25)² (solange A₄ ≥ 0) und 2h(q) in q, und ab 0,77 ist A₄ < 0. Es genügt also der Vergleich in jedem Teilintervall, linkes Ende gegen rechtes Ende:

| Intervall | (4A₄ + 2,25)²/100 links | 2h(q) rechts |
|---|---|---|
| [1/e; 0,375] | 0,680 | 0,711 |
| [0,375; 0,39] | 0,624 | 0,663 |
| [0,39; 0,42] | 0,525 | 0,575 |
| [0,42; 0,5] | 0,379 | 0,386 |
| [0,5; 0,6] | 0,181 | 0,221 |
| [0,6; 0,7] | 0,0912 | 0,113 |
| [0,7; 0,77] | 0,0594 | 0,0627 |

Damit ist 8a gezeigt. ∎

### 8b. z* < n, das Ende μ = 1

Insbesondere ist n > 0. Bei μ = 1 fällt N aus (8) heraus, Kosten gibt es nur mit der Tangente (ζ > 1, ν ≥ 1, ℓ > 1, u < 0). Ohne Kosten ist ℰ bei μ = 1 und festen s, ζ, A linear in z*, es genügen also z* = n und z* = 0. **z* = n** ist das Ende μ = 1 in 8a. **z* = 0:** Nach Minimieren der Glieder mit A (wie in 8a, einzeln) ist

```
ℰ ≥ T₀ := 2h(q) + 2ℓ(1 − q)²/q + n(ζ − s)(g − u/s) .
```

- *ν ≥ 1:* g − u/s = 1/s − 1/ζ, also T₀ ≥ 0. Mit der Tangente (u = −w): Die Kosten sind höchstens 0,086g² + 0,086g²ℓw + ½gℓw wie in 8a, Fall 2 (für beide z* mit N ≤ 1 + ℓw), und n(ξ + w)(g + w/s) ≥ n(g² + gw) deckt sie, weil ξ ≥ g und n ≥ ℓ > 1 ist.
- *ν < 1, ζ > 1.* Ist (ξ − u)(g − u/s) ≥ 0, klar. Sonst ist g < u/s, und wegen g ≤ ξ/(1 + ξ) ist dann 0 < u < ξ. Sei y = u/s = pV. Wegen ℓu ≤ 1 ist y ≤ p, also V ≤ 1. Der Verlust ist n(ξ − u)(y − g) ≤ nξp(V − f) ≤ ℓp²m(V − f), denn nξ = mn/b ≤ mℓp.
  Der Gewinn ist mindestens (ℓ/2 + 1/4)y² = (ℓ/2 + 1/4)p²V², denn 1 − q = 1 − √(1 − y) ≥ y/2 und 2h(q) ≥ (1 − q)².
  *ℓ ≤ 1/2:* f = m/(1 + m). m(V − f) ≤ V², denn V² − mV + m²/(1 + m) hat für m < 3 negative Diskriminante, und für m ≥ 3 ist der kleinste Wert auf [0, 1] der bei V = 1, nämlich 1/(1 + m). Und ℓ ≤ ℓ/2 + 1/4.
  *ℓ > 1/2:* m(V − f) ≤ V²/2, denn V − V²/(2m) ist auf [0, 1] höchstens m/2 ≤ f für m ≤ 1 und höchstens 1 − 1/(2m) = f für m > 1.
- *ν < 1, ζ < 1.* Das letzte Glied ist n(ϱ + u)(β + u/s). Für u ≥ 0 klar. Sei u = −w. Es ist n(ϱ − w)(β − w/s). Mit v₁ := w/s kann es nur für w < ϱ und β < v₁ negativ sein, denn aus w > ϱ folgt v₁ > ϱ/ζ ≥ β. Sei V₁ = ϱ/ζ > v₁ und C = b/(1 + ℓ) < 1, also β ≥ CV₁. Mit ϱ = V₁/(1 + V₁) und w = v₁/(1 + v₁) ist der Verlust höchstens
  n(V₁ − v₁)(v₁ − CV₁)/((1 + V₁)(1 + v₁)) ≤ n·v₁²(1 − C)²/(4C(1 + v₁)²) = nw²(ℓ − n)²/(4(1 + ℓ)(1 + n)) ≤ ℓw²/4. Der Gewinn ist 2ℓ(1 − q)²/q ≥ ℓw²/2. ∎

Damit ist (4) gezeigt, also (1) für jede Stadt mit (B), mit Gleichheit nur im Gleichgewicht der Stadt.

## 9. Konvergenz

Sei ein Verlauf mit Infizierten gegeben und Ω seine ω-Grenzmenge.

1. *Beschränkt, Ω kompakt und invariant.* In offenen Städten ist (x + a + y + z)' ≤ Λ − μ(x + a + y + z), in geschlossenen ist x + a + y + z = K. Auf Ω ist in offenen Städten mit (A) immer x + a + y + z = Λ/μ. In allen Städten mit (A) ist die Summe auf Ω also konstant. **Für geschlossene Städte steht K statt Λ/μ.**
2. *Ω enthält einen Punkt mit Infizierten.* Sonst gehen alle a_i gegen 0 (und mit ihnen alle y_i, denn y' = αa − ρ₀y), also x_i gegen den Wert X_i ohne Infektion. Wegen R0 > 1 wächst dann eine gewichtete Summe der a_i und y_i schließlich exponentiell, Widerspruch. (Wie [N], Abschnitt 8, Punkt 1.) Das Gewicht von a_i ist immer positiv, das von y_i genau dann, wenn das zweite Stadium von Stadt i irgendwo ansteckt.
   Die Summe ist positiv, denn sie ist es beim Start und bleibt es, weil die Infektion durch a_i' ≥ −r₀a_i und y_i' ≥ −ρ₀y_i nie ganz verschwindet. Es geht also nicht jedes a_i gegen 0, und Ω enthält einen Punkt mit a_i > 0 für ein i.
3. *Der volle Verlauf durch diesen Punkt.* Er existiert für alle Zeiten t ∈ ℝ, bleibt in Ω und ist beschränkt. Dort sind alle x_i > 0. In einer offenen Stadt wäre bei x_i = 0 sonst x_i' > 0, also x_i vorher negativ. In einer geschlossenen Stadt ist bei x_i = 0 sonst x_i' = δz_i ≤ 0, also z_i = 0, wegen z_i' ≥ −δz_i dann z_i = 0 in der ganzen Vergangenheit, also dort auch γy_i = 0, y_i = 0 und wegen α > 0 auch a_i = 0. Dann wäre x_i = K in der Vergangenheit und aus Stetigkeit auch jetzt, Widerspruch. Wäre ein a_i zu einer Zeit null, dann wegen a_i' ≥ −r₀a_i zu allen früheren Zeiten, also dort auch J_i = 0. Damit sind dort alle a_j und y_j null, die Stadt i anstecken, und ist y_j in der ganzen Vergangenheit null, dann wegen y_j' = αa_j − ρ₀y_j auch a_j.
   Weil W^A + W^I irreduzibel ist, sind dann in der ganzen Vergangenheit alle a_j null, und ein y_j wäre rückwärts unbeschränkt, wenn es nicht null ist. Also wären alle Infizierten null, auch jetzt, Widerspruch. Somit sind alle a_i > 0 zu allen Zeiten, und y_i > 0 und in Städten nach (B) auch z_i > 0, weil y_i(t) = ∫₀^∞ e^{−ρ₀τ}αa(t − τ)dτ und z_i(t) = ∫₀^∞ e^{−e₀τ}(κa + γy + νx)(t − τ)dτ ist.
4. *V.* Auf diesem Verlauf ist V = V_inf + Σ c_iJ_i*U_i endlich und ≥ 0, mit U_i = φ_i(Φ_i + L_i)/Γ_i für (B), U_i = 0 für (C) und U_i nach [R], Abschnitt 8, oder [K], Abschnitt 8, für (A). V ist lokal Lipschitz und fällt nach 2a und (1). (Für (A) sind das wegen Punkt 1 genau die Gleichungen von dort, bis auf den Maßstab Λ/μ oder K, und x ≤ X gilt auf Ω wie dort. [R] und [K] verlangen nur γ + μ > 0 und X > 0, lassen μ = 0 also zu.)
   V hält für t ≥ 0 alle a_i von 0 fern, damit auch y_i und in Städten nach (B) z_i. (Für Städte nach (A) steht die entsprechende Aussage in [R] und [K], jeweils Abschnitt 8, für das z von dort, in dem die Geburten eingerechnet sind.)
   (Fällt eine Stadt nach (A) unter [N], Zeile (a), dann hängt ihr U von der Vergangenheit des Verlaufs ab und ist keine Funktion des Zustands. Dass U entlang der verschobenen Verläufe trotzdem konvergiert, steht in [N], Abschnitt 8, Punkt 4.)
5. *Grenzwert.* Für eine Folge t_k → ∞ konvergieren die verschobenen Verläufe gegen einen Verlauf in Ω, auf dem V konstant ist (V ist auf kompakten Mengen im Inneren stetig, für (B) nach Lemma 2, für (A) siehe Punkt 4). Dort ist in (1) in jeder Stadt fast immer Gleichheit.
   *(B):* Die Stadt ist im Gleichgewicht, erst fast immer, dann aus Stetigkeit immer. *(C):* s = 1 immer, also J = J* aus der Gleichung für x, und a, y, z sind beschränkte Lösungen linearer Gleichungen für alle Zeiten, also konstant. *(A):* [R] und [K], jeweils Abschnitt 8.
   Das Gleichgewicht liegt also in Ω.
6. Es ist lokal asymptotisch stabil ([E], Aussage L, und 2b). Der Verlauf kommt ihm beliebig nahe und läuft also hinein. ∎

## 10. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, etwa zwei Minuten, Ausgaben in `results/`. Bis auf `identities.py` alles Gleitkommarechnung, also Prüfung und kein Beweis.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identities.py` | exakt: Abschnitt 3, (2), Lemma 3, (14), (16), die Formeln in 2b, 7, 8a Fall 3 und 8b | stimmt | absichtlich falsche fallen auf |
| `steps.py` | (6), 7, 8a, 8b und die einzelnen Abschätzungen, je bis 1,5 Millionen Parametersätze, zwei Startwerte | nie verletzt | vier falsche Varianten: alle verletzt |
| `attack.py` | gezielte Suche nach dem kleinsten Wert von (8), alle neun Größen frei, dazu die zwei bekannten heiklen Stellen | immer positiv | zwei verworfene Fassungen von g: verletzt |
| `city.py` | (1) direkt aus dem Modell in den ursprünglichen Raten, für 6,6 Millionen Zustände, auch mit dem ungünstigsten J | nie verletzt, Φ ≥ 0 | g = 0 und halbes g: verletzt |
| `network.py` | V' ≤ 0 auf 1.000 Netzen, 1 bis 4 Städte mit (B) oder (C) | nie positiv | ohne U: 155 von 500 Netzen positiv |
| `network.py` | 120 simulierte Netze, auch mit Städten nach (A) | alle im Gleichgewicht | keine |

**Warnung aus der Entstehung:** Zwei frühere Fassungen von g bestanden Zufallstests mit mehreren Millionen Zuständen und waren trotzdem falsch. Die Verletzungen liegen in schmalen Bereichen (ψ nahe 1, ℓ groß, s knapp über 1, N nahe 0). Aufgefallen sind sie erst beim Ausschreiben. `attack.py` prüft diese Stellen jetzt ausdrücklich.

## 11. Was offen bleibt

1. **Todesfälle, wenn (B) verletzt ist**, also im Wesentlichen schnellere Genesung im ersten Stadium zusammen mit Todesfällen. Dieser Text benutzt κ̂ ≤ γ̂ in Lemma 1. **Nicht mehr offen** ist das für γ > 0, wenn ν = 0 ist, und ebenso, wenn η = 0 und κ(δ − γ − d_y) ≤ αγ ist: Das ist Bedingung (D) in `verallgemeinerung/todesfaelle-netz-schnelle-genesung/SATZ.md` (Pull Request 195, behauptet). Offen bleiben, jeweils nur für δ > 0, der Fall γ = 0, und ν > 0 mit η = 0, wenn auch diese Ungleichung verletzt ist. Ein Gegenbeispiel ist nicht bekannt. Siehe auch `versuche/todesfaelle-netz-schnelle-erste-genesung.md`.
2. **ν > 0 und η > 0 in derselben Stadt.** Dann hat (2) ein weiteres Glied. Eine frühere Fassung dieser Funktion war dort bei sehr starker Impfung verletzt.
3. Modelle mit Ansteckung nach Anteilen. Dafür gibt es Gegenbeispiele oder andere Bedingungen, siehe [E].
4. Mehr als zwei Stadien, mehr als eine Immunstufe.

## 12. Schwache Stellen

1. **Kein Mathematiker hat den Beweis gelesen**, nur eine weitere KI-Sitzung. Am heikelsten: Lemma 3 (die Umskalierung), der Schluss „linear in μ, also genügen die Enden“ samt (9), 8a Fall 3 und Fall 5 und 7d (ii).
2. Der Satz stützt sich für (A) auf [R] und [K] und für Eindeutigkeit, lokale Stabilität und R0 ≤ 1 auf [E]. [E] ist ebenfalls „behauptet“.
3. In `network.py` ist V' nur für Städte mit (B) und (C) gerechnet. Netze mit Städten nach (A) sind nur simuliert.

## 13. Berichtigungen

24.12.2026, nach Hinweisen des unabhängigen Lesers. An den Abschnitten 3 bis 7 ist nichts geändert.

- **Abschnitt 2 (Aussage):** „Mit Infizierten“ war zu weit gefasst (irgendwo y_i > 0). Gegenbeispiel dazu: eine Stadt, W^I = 0, W^A = 6, Λ = μ = α = κ = γ = δ = d_y = 1, ν = d_a = η = 0. Dann gilt (B), R0 = 2, und der Start (x, a, y, z) = (1, 0, 1, 0) stirbt aus.
- **Abschnitt 9, Punkte 2 und 3:** Gewichte der y_i dürfen null sein, Schluss auf a_i > 0 entsprechend ausgeschrieben. **Punkte 4 und 5:** Hinweis auf [N] für Städte, deren U von der Vergangenheit abhängt.
- **Abschnitt 8:** ζ = 1 erwähnt, zwei gerundete Tabellenwerte berichtigt.
- **Abschnitt 2, R0 ≤ 1:** Städte mit δ = 0 ergänzt. Kopf und Abschnitt 12: Hinweis auf die Prüfung.
- **Abschnitte 2, 2b (neu) und 9, Punkte 1, 3, 4 und 6:** Geschlossene Städte (Λ = μ = 0) sind jetzt zugelassen, auch neben Städten mit Todesfällen, nach einem Hinweis des Lesers der Lean-Aussage. Außerdem genügt außerhalb von (B) γ + μ > 0 statt γ > 0. Vom selben Prüfer nachgelesen (Bericht, Abschnitt 8), danach nur noch X_i für geschlossene Städte bei R0 dazugeschrieben und z_i > 0 in Abschnitt 9 auf Städte nach (B) beschränkt.
- **Kopf, Abschnitte 1, 11 und 12:** Verweis auf Bedingung (D) und auf den Gesamttext, veraltete Angabe zu [E] entfernt. An Satz und Beweis ist nichts geändert.
