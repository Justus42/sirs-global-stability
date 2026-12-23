# Empfängliche dürfen doppelt so schnell sterben

Stand 23.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand, **von einer anderen Sitzung nachgerechnet** (`pruefungen/pr-121.md`). ChatGPT (Dot) hat ihn danach ebenfalls nachgerechnet und die fehlende Schranke für x_j in Abschnitt 2 gemeldet, sie ist ergänzt (`pruefungen/gegenlesen-dot-2.md`). Satz 4 und die Folgerung stehen auch in Lean (`LEAN.md`). Kein Mathematiker hat das gelesen. Neuheit: **unbekannt**. Eine Suche mit Lücken fand für Netze keinen solchen Satz (`literatur/2026-12-23_netz-doppelt-und-impfung.md`).
Fortsetzung von `SATZ.md` (hier **[O]**, Sätze 1 bis 3) und `../hauptsatz/SATZ.md` (**[H]**). Modell und Bezeichnungen wie dort.

## 1. Ergebnis

Offen war: mehrere Städte, R0 > 1, beliebige Sterberaten. Der Fall ist **nicht ganz entschieden**, aber die Bedingung ist jetzt viel schwächer und in Worten einfach.

**Folgerung (einfache Fassung).** In jeder offenen Stadt seien alle Sterberaten positiv,

```
μS ≤ 2·μI   und   μS ≤ 2·μR ,      und zusätzlich   ν ≤ 2γ   oder   μR ≤ μI .
```

Dann gilt der Hauptsatz ganz: Bei R0 ≤ 1 stirbt die Infektion aus. Bei R0 > 1 läuft jede Lösung, die mit Infektion startet, in das eine Gleichgewicht mit Infektion, und es ist stabil. Geschlossene Städte dürfen dabei sein.

Empfängliche dürfen also **bis zu doppelt so schnell** sterben wie Infizierte und Immune. [H] verlangt μS ≤ μI, μS ≤ μR und bei ν > γ auch μR ≤ μI. Die Zusatzbedingung betrifft nur Städte mit sehr schneller Impfung (ν > 2γ).

**Genaue Fassung.** a = μS + ν, r = γ + μI, e = δ + μR, τ > 0 die positive Lösung von γτ² − (r − e)τ − δ = 0 (wie in [H]) und

```
q₁ = r − γτ = μI + γ(1 − τ) = μR + δ(1 − 1/τ) > 0 ,         q₂ = e + γτ ,        q₁ + q₂ = r + e ,   q₁q₂ = re − γδ .
(Z)     a − τν  ≤  2 q₁ .
```

q₁ ist die Rate, mit der eine Gruppe aus Infizierten und Immunen auf Dauer schrumpft, wenn jeder, der seine Immunität verliert, **sofort wieder angesteckt** wird und sonst niemand dazukommt: Aus y' = −ry + δz, z' = γy − ez folgt (y + τz)' = −q₁(y + τz). (K) aus [H] ist genau a − τν ≤ q₁. (Z) erlaubt also das Doppelte.

**Satz 4.** Sei R0 > 1. Jede Stadt sei geschlossen, oder offen (alle Sterberaten > 0) mit (K), (B) oder (Z). Dann läuft jede Lösung, die mit Infektion startet, ins Gleichgewicht mit Infektion.

*Aus Satz 4 folgt die einfache Fassung.* R0 ≤ 1 ist Satz 1 in [O], die Stabilität Satz 2 in [O]. Dass es genau ein Gleichgewicht mit Infektion gibt, steht in [H] (Schritt 5 und Abschnitt 5). Starts ohne Infektion laufen nach (x0, 0, z0) ([H], Ende von Abschnitt 4), und dieser Zustand ist bei R0 > 1 nicht stabil (aus Satz 4 wie in [H], Schritt 4). Es bleibt (Z). In t = 1 ist γt² − (r − e)t − δ = μR − μI. Also ist τ ≥ 1 genau dann, wenn μR ≤ μI ist.
- τ ≥ 1: q₁ ≥ μR und a − τν ≤ μS ≤ 2μR ≤ 2q₁.
- τ < 1: Dann ist μR > μI, also ν ≤ 2γ, und a − τν = μS + ν(1 − τ) ≤ 2μI + 2γ(1 − τ) = 2q₁. ∎

**Was offen bleibt.** Städte mit a − τν > 2q₁, die auch (B) verletzen. Die 2 ist vermutlich nicht scharf (nur numerische Hinweise, nicht nachprüfbar, Abschnitt 6). Ganz ohne Schranke kann dieser Weg nicht gehen ([O], Abschnitt 6).

## 2. Die Funktion für eine Stadt

Offene Stadt mit (Z), ohne (K). Es ist a − τν = k q₁ mit **1 < k ≤ 2**. Sterne sind das Gleichgewicht, P = x + y + τz, G und h wie in [H], D = δz\*. Setze

```
T = q₂z*/γ ,   g = (1 − ν/γ) x*/T ,   g_x = x*/T ,   κ = (k − 1) g_x ,   Y = 1 + g = P*/T ,   y₀ = Y − g_x = 1 − (ν/γ) g_x ,
p = x/x* ,   u = z/z* ,   ω = (P − P*)/T ,   M = 1 + ω ,   N = Y + ω = P/T ,   α = k g_x/(y₀ + k g_x) ,   ε = q₁/q₂ < 1 .
```

P\*/T = 1 + g folgt aus q₂z\* = γP\* − (γ − ν)x\* (die Gleichung für z im Gleichgewicht). Es ist 0 < y₀ ≤ 1. Es gilt

```
ω' = − q₁ Q ,   Q = ω + κ(p − 1) ;            u' = − q₂ (u − m) ,   m = N − gp .                                        (1)
```

```
V_i = G(x) + G(y) + (D/q₁)·αω²/(2κ) + (D/q₂)·Ψ ,         Ψ = M²/(M + max(g, 0)) · h(u/M) .                              (2)
```

M ist der Wert, zu dem u strebt, solange x = x\* ist und P sich nicht ändert. Neu gegenüber [H] ist, dass z mit diesem **wandernden** Wert verglichen wird statt mit z\*.

**Bereich.** Wegen 0 ≤ x ≤ P und P' = μS − q₁P − (k − 1)q₁x ist μS − kq₁P ≤ P' ≤ μS − q₁P. Das Intervall μS/(kq₁) ≤ P ≤ μS/q₁ wird also nicht mehr verlassen. Mit μS = q₁T(Y + κ) heißt es

```
− (1 − 1/k) y₀ ≤ ω ≤ κ .          Außerdem  g_x p ≤ N  (das ist x ≤ P) .                                                (3)
```

*Der Verlauf kommt in endlicher Zeit hinein.* Der Verlauf ist beschränkt und die rechte Seite lokal Lipschitz, also sind auch die Ableitungen gleichmäßig stetig: Konvergiert eine Größe, geht ihre Ableitung gegen 0. Bliebe P immer darüber, dann fiele P monoton gegen μS/q₁, also P' → 0 und x → 0. Aber x' ≥ μS − (a + F)x mit beschränktem F hält x über einer positiven Schranke.
Bliebe P immer darunter, dann stiege P monoton gegen μS/(kq₁), also P' → 0, x → P und y, z → 0. Dann geht auch z' → 0, also νx → 0, also ν = 0 und a = kq₁. Auch x' → 0, also xF → μS − ax → 0 und F_i → 0.
Weil g_ij(v) > 0 für v > 0 ist und g_ij nicht fällt, gehen damit alle y_j mit W_ij > 0 gegen 0, also auch y_j' → 0 und x_jF_j = y_j' + r_jy_j → 0.
**Auch x_j bleibt über einer positiven Schranke:** F_j ist beschränkt. In einer offenen Stadt ist x_j' ≥ μS_j − (a_j + F_j)x_j. In einer geschlossenen ist x_j' = δ_j(1 − y_j) − (δ_j + ν_j + F_j)x_j, und wegen y_j → 0 ist der erste Summand schließlich mindestens δ_j/2. Also F_j → 0. Weil W irreduzibel ist, gehen so alle y gegen 0 und alle Städte gegen (x0, 0, z0). Mit c aus Satz 1 in [O] ist aber (Σ c_j y_j)' = Σ_j y_j [Σ_i c_i x_i W_ij g_ij(y_j)/y_j − c_j r_j], und die Klammern gehen gegen (R0 − 1)c_j r_j > 0. Die Summe würde also wachsen, Widerspruch.

**Der Verlust.** Mit der Netzbilanz (8) aus [O] ist Σ c_i V_i' ≤ −Σ c_i E_i, E = J\* ln p + J(1/p − 1) − G(x)' − (die zwei letzten Glieder von V_i)'. Setze θ = q₁q₂/(γδ). Aus (1) und dem Gleichgewicht folgt (`doppelt/symbolic.py`, exakt)

```
E/D = (1 + θ(Y + κ)) h(1/p) + (a x*/D) h(p) − (u − 1)(1 − 1/p) + (αω/κ) Q + Ψ_u (u − m) + ε Ψ_ω Q ,
a x*/D = (g_x − g) + kθ g_x + νrτ g_x/(γδ)  ≥  (g_x − g) + kθ g_x .                                                       (4)
```

**θ ist nie klein gegen ε:** (q₂ − q₁)² = (r − e)² + 4γδ ≥ 4γδ, also **θ ≥ 4ε/(1 − ε)²**.

## 3. Zwei Vereinfachungen

Sei E[ε, θ] die rechte Seite von (4) mit (g_x − g) + kθg_x statt a x\*/D. Zu zeigen ist E[ε, θ] ≥ 0 im Bereich (3), für alle p, u > 0.

**(a) Nur g ≥ 0.** Sei g = −s < 0, also Y = 1 − s > 0. Dann ist M ≥ s + g_x p > 0. Teile g_x, y₀, κ, ω durch Y und lasse k, α, ε, θ, p und u/M gleich. Das ergibt eine Stadt mit g = 0 im Bereich (3), und (exakt, `symbolic.py`)

```
E[ε, θ]  =  s·( b + 1/b − 2 )  +  Y·E[ε, θ] der neuen Stadt .          mit b = u/(Mp), die Klammer ist ≥ 0
```

**(b) Nur drei Stellen.** E[ε, θ] ist linear in (ε, θ) und wächst in θ. Es genügt E ≥ 0 bei **(0, 0)**, **A = (¼, 1)** und **B = (1, 10)**. Denn für ε ≤ ¼ ist (ε, 4ε) = (1 − 4ε)(0, 0) + 4ε A, und θ > 4ε.
Für ¼ ≤ ε < 1 ist (ε, 12ε − 2) = (4/3)(1 − ε) A + (1/3)(4ε − 1) B, und θ > 12ε − 2, weil 4ε/(1 − ε)² über seiner Tangente bei ¼ liegt, 16/9 + (320/27)(ε − ¼), und die ist dort größer als 12ε − 2.
θ ist jedes Mal **echt** größer, um einen Betrag η > 0. Also folgt sogar

```
E/D ≥ η Y h(1/p) .                                                                                                        (5)
```

**Ab hier g ≥ 0.** Schreibe q = √p, v = 1/q, ξ = g/N, K = M/N = 1 − ξ, u = Mq·e^λ, r̂ = m/q, c̃ = α/κ = k/((k − 1)(y₀ + kg_x)), ĉ = 1 + ξ − ξq, B₀ = ξ(q − 1) − (1 + ξ) ln q. Dann ist (exakt)

```
F = 2h(1/q) + 2ω(1/q − 1) + Mξ(q − 1)² + (g_x − g) h(p) + αω(p − 1) + c̃ω² ,                                               (6)
E[ε, θ] = F + θ[(Y + κ) h(1/p) + k g_x h(p)] + K{ 2r̂(cosh λ − 1) + εQ[ B₀ + ξq(e^λ − 1 − λ) − ĉλ ] } .                    (7)
```

**Ständig benutzt:** Y ≥ 1. κ ≤ g_x ≤ Y und κ ≤ ½k g_x. N ≥ (y₀ + kg_x)/k ≥ g_x ≥ κ. ξp ≤ 1 (das ist m ≥ 0). κp ≤ N. −m ≤ Q ≤ N. 1/N ≤ c̃ und 1/Y ≤ c̃. Für ω < 0: |ω| ≤ ½y₀ ≤ ½ ≤ M. Für ω ≥ 0: M ≤ Y + κ. Aus κp ≤ N folgt für p ≥ 1

```
Kκ(p − 1) ≤ M(1 − 1/p) ≤ (Y + κ)(1 − 1/p) ,          κ²(p − 1)²/N ≤ κ(p − 1)²/p .
```

(−Q ≤ m: Q + (k − 1)(N − g_x p) = (k − 1)y₀ + kω ≥ 0 nach (3), und (k − 1)(N − g_x p) ≤ N − gp. Q ≤ N: Q ≤ ω − κ + (k − 1)N.)

**Zu h:** (h1) h(v) ≥ ½(1 − 1/v)² und h(v) ≥ (v − 1)²/(2v) für v ≥ 1, h(v) ≥ ½(1 − v)² für v ≤ 1. (h2) (1 − 1/p)·½ ln p ≤ h(1/p) für p ≥ 1, und (1 − p)·½ ln(1/p) ≤ h(1/p) für p ≤ 1. (h3) h(v²) = (v − 1)² + 2h(v). (h4) h(e^t) ≥ t²/2 für t ≥ 0.

## 4. Die Stelle (0, 0): F ≥ 0

Bei ε = θ = 0 ist E ≥ F, denn cosh λ ≥ 1 und m ≥ 0.

**ω ≥ 0, q ≤ 1.** 2ω(v − 1) − αω(1 − v⁻²) ≥ 0, weil 1 − v⁻² ≤ 2(v − 1). Also F ≥ c̃ω².

**ω ≥ 0, q ≥ 1.** 2ω(v − 1) + αω(p − 1) = αω(q − 1)²(q + 2)/q − 2(1 − α)ω(1 − v). Mit b = y₀ + kg_x ist 1 − α = y₀/b und c̃ ≥ 2/b, also c̃ω² − 2(y₀/b)ω(1 − v) ≥ −(y₀²/2b)(1 − v)² ≥ −½(1 − v)² ≥ −h(v). Also F ≥ h(v).

**ω = −ψ < 0, q ≥ 1.** Aus (3) ist g_x(p − 1) ≤ N − g_x = y₀ − ψ ≤ y₀. Also ist α(p − 1) = k(p − 1)/(k + y₀/g_x) ≤ k(p − 1)/(k + p − 1) ≤ 2(p − 1)/(p + 1), und

```
2ψ(1 − 1/q) − αψ(p − 1)  ≥  − 2ψ(q − 1)²/(q(q² + 1))  ≥  − ψ(1 − 1/q)²  ≥  − h(1/q) .        Also  F ≥ h(1/q) + c̃ψ² .
```

**ω = −ψ < 0, q ≤ 1.** Sei ϱ = ψ/y₀ ≤ 1 − 1/k ≤ ½. Dann ist c̃ψ² ≥ 2ϱ²y₀(1 − α).
*Hilfssatz:* Mξ + (1 − y₀) ≥ αψ. Denn Mξ = Mg/(M + g) ≥ ψg/(ψ + g) ≥ ψg_x/(ψ + g_x) − (g_x − g), weil M ≥ ψ ist und ψg/(ψ + g) in g höchstens mit Steigung 1 wächst. Es ist g_x − g = 1 − y₀. Und ψ ≤ (1 − 1/k)y₀ ≤ y₀/k gibt α = g_x/(y₀/k + g_x) ≤ g_x/(ψ + g_x).
Teile 2h(v) = y₀·2h(v) + (1 − y₀)·2h(v) mit 2h(v) ≥ (1 − q)². Mit dem Hilfssatz und (1 − q²) + (1 − q)² = 2(1 − q) ist

```
F ≥ y₀(1 − α)·2[ h(v) − ϱ(v − 1) + ϱ² ]  +  y₀α·[ 2h(v) − 2ϱ(v − 1)²/v ] .                                                (8)
```

Die zweite Klammer ist ≥ 0 nach (h1) und ϱ ≤ ½. Die erste auch: Für v ≤ 2 ist 4h(v) ≥ 2(v − 1)²/v ≥ (v − 1)². Für v ≥ 2 ist ϱ = ½ am schlechtesten, und ½(v − 1) + ¼ − ln v ist bei v = 2 positiv (0,057) und wächst. ∎

## 5. Die Stellen A = (¼, 1) und B = (1, 10)

In (7) stehen zwei möglicherweise negative Beiträge: **εKQB₀** und der **λ-Verlust**, das ist minus das Minimum über λ von K{2r̂(cosh λ − 1) + εQ[ξq(e^λ − 1 − λ) − ĉλ]}. Das Guthaben ist F + θ[(Y + κ)h(1/p) + kg_x h(p)].

### Fall 1: q ≤ 1

Hier ist m ≥ M, r̂ ≥ Mv ≥ M, 1 ≤ ĉ ≤ 2 und 0 ≤ B₀ ≤ (1 + ξ) ln v.

**1a, ω ≥ 0 und Q ≥ 0.** QB₀ ≥ 0. λ-Verlust ≤ Kε²Q²/r̂ ≤ ε²ω²/N ≤ c̃ω² ≤ F.

**1b, Q = −w < 0** (für jedes ω). Der erste Beitrag ist ≥ −ε(1 − ξ²)w ln v ≥ −εw ln v. Weil w ≤ m und ξq ≤ 1 ist, ist wξq ≤ r̂, und die λ-Glieder sind ≥ r̂h(e^{−λ}) + εwĉλ. Nur λ < 0 kostet etwas, dort ist h(e^{−λ}) ≥ λ²/2. **λ-Verlust ≤ Kε²w²ĉ²/(2r̂).**

- *ω ≥ 0:* w ≤ κ(1 − p). Der erste Beitrag ist ≥ −εκh(1/p) nach (h2). λ-Verlust ≤ 2ε²κ²(1 − p)²/N ≤ 2ε²κ(1 − p)² ≤ 4ε²κh(1/p). Zusammen (ε + 4ε²)κh(1/p), das ist ½κh bei A und 5κh bei B. Beides ist gedeckt.
- *ω = −ψ < 0:* w = ψ + κ(1 − p). Setze x̂ = v − 1, ψ̂ = ψ/Y ≤ ½. Es ist ĉ ≤ 2 − 1/v, und (2 − 1/v)²/v ≤ 32/27. Also λ-Verlust ≤ 0,6·ε²w²/N. Aus F bleiben −2ψx̂ + c̃ψ² (siehe (6), der Rest ist ≥ 0). ψ ln v ≤ ψx̂.
  - **A:** Mit w² ≤ 2ψ² + 2κ²(1 − p)² kostet der κ-Teil höchstens (0,15 + 0,25)κh(1/p) ≤ κh(1/p). Übrig ist mindestens Y·[h(v²) + 0,9ψ̂² − 2,25ψ̂x̂].
    Für x̂ ≤ 0,4 ist h(v²) ≥ x̂²(1 + 1/v²) ≥ 1,51x̂², und 2,25²/3,6 < 1,41. Für x̂ ≥ 0,4 ist ψ̂ = ½ am schlechtesten, und h(v²) + 0,225 − 1,125x̂ ist bei x̂ = 0,4 positiv (0,062) und wächst.
  - **B:** Mit w² ≤ 1,4ψ² + 3,5κ²(1 − p)² kostet der κ-Teil höchstens (4,2 + 1)κh(1/p) ≤ 10κh(1/p). Übrig ist mindestens Y·[10h(v²) + 0,16ψ̂² − 3ψ̂x̂].
    Für x̂ ≤ 0,1 ist 10h(v²) ≥ 18x̂², und 9/0,64 < 15. Für x̂ ≥ 0,1 ist 10h(v²) ≥ 10x̂²(1 + 1/v²) ≥ 1,5x̂ ≥ 3ψ̂x̂.

### Fall 2: q ≥ 1, Q > 0

Hier ist −ln q ≤ B₀ ≤ 0 und 0 ≤ ĉ ≤ 1 (wegen ξ ≤ 1/p). Nur λ > 0 kostet etwas. **Drei Schranken für den λ-Verlust:**

```
(i)  Kε²Q²/(4r̂) ,  für m ≥ M/2 also höchstens ε²Q²q/(2N) ;       (ii)  ½KεQq ;       (iii)  KεQ ln(1 + q) .
```

*(ii) und (iii):* 2(cosh λ − 1) ≥ e^λ − 1 − λ für λ ≥ 0. Sei b̂ = r̂ + εQξq. Wegen r̂ = N(1 − ξp)/q und εQ ≤ N ist b̂ ≥ εQ/q. Das Minimum von b̂(e^λ − 1 − λ) − Cλ mit C = εQ ist −[(b̂ + C) ln(1 + C/b̂) − C], und das ist ≥ −C²/(2b̂) und ≥ −C ln(1 + C/b̂).

**2a, ω < 0.** Q ≤ κ(p − 1), M ≤ 1 ≤ Y. Erster Beitrag: höchstens εM(1 − 1/p)·½ ln p ≤ εYh(1/p). F ≥ 0 wird nicht gebraucht.
- *q ≥ 2:* ln(1 + q) ≤ 1,6 ln q. Mit (iii) zusammen höchstens 2,6εYh(1/p). Bei A sind das 0,65, bei B 2,6.
- *q ≤ 2, m ≥ M/2:* (i) gibt höchstens ε²qκh(p). *q ≤ 2, m < M/2:* Dann ist g(p − 1) ≥ M/2, und (ii) gibt höchstens ½qεMκ(p − 1)/N ≤ qεgκ(p − 1)²/N ≤ εqκ(p − 1)²/p ≤ 2εqκh(p). Bei A höchstens κh(p), bei B höchstens 4κh(p), gedeckt durch θkg_x h(p).

**2b, ω ≥ 0.** Nach (6) ist F ≥ −2ω(1 − 1/q) + αω(p − 1) + c̃ω². Erster Beitrag: höchstens εω ln q + ε(Y + κ)h(1/p).
- *q ≥ 2:* Mit (iii) kosten beide Beiträge höchstens 2,6ε[ω ln q + (Y + κ)h(1/p)]. Dazu 2ω. Wegen ω ≤ κ ≤ ½kg_x genügt 2 + 0,65 ln q ≤ 2h(p) bei A und 2 + 2,6 ln q ≤ 20h(p) bei B. Beides stimmt bei q = 2 und bleibt richtig.
- *q ≤ 2, A.* Ist m ≥ M/2, gibt (i) höchstens (ω² + κ²(p − 1)²)/(8N) ≤ ⅛c̃ω² + ¼κh(p). Ist m < M/2, gibt (ii) höchstens ¼M(ω + κ(p − 1))/N. Mit M ≤ 2g(p − 1) ist der zweite Teil ≤ κh(p), und der erste ist ≤ ½ωg_x(p − 1)/Y ≤ αω(p − 1), denn α ≥ g_x/Y.
  In beiden Fällen bleibt mit t = ln q ≤ ln 2 zu zeigen: 2,25ωt ≤ ⅞ω²/Y + ¾Yh(1/p) + g_x h(p). (Es ist kg_x − κ = g_x.) Mit h(p) ≥ 2t², g_x ≥ ω und h(1/p) ≥ 2t² − (4/3)t³ genügt √(5,25 − 3,5t) + 2t ≥ 2,25. Die linke Seite ist konkav, bei t = 0 ist sie 2,29 und bei t = ln 2 ist sie über 3,06.
- *q ≤ 2, B.* Der erste Beitrag und 2ω(1 − 1/q) kosten höchstens 3ωt + (Y + κ)h(1/p).
  - *q ≤ 3/2, m ≥ ¾M:* λ-Verlust ≤ KQ²q/(4m) ≤ Q²/(2N) ≤ ¾c̃ω² + 3κh(p). Es bleibt 3ωt ≤ ¼ω²/Y + 9Yh(1/p). Für t ≤ 0,406 ist h(1/p) ≥ 1,45t², und 2√(¼·9·1,45) > 3,6.
  - *q ≤ 3/2, m < ¾M:* Dann ist g(p − 1) ≥ M/4. Nach (ii) ist der λ-Verlust ≤ ¾MQ/N. Der Teil mit κ ist ≤ 3κ(p − 1)²/p ≤ 6κh(p) ≤ 3kg_x h(p). Für den Teil ¾Mω/N: 7kg_x h(p) ≥ 3,5g_x(p − 1)²/p ≥ (3,5/16)M²/N und 4Yh(1/p) ≥ 2g_x(p − 1)²/p² ≥ M²/(18N), zusammen ≥ 0,27M²/N.
    Mit 0,6ω²/N reicht das, denn 2√(0,27·0,6) > 0,8. Es bleibt 3ωt ≤ 0,4ω²/Y + 5Yh(1/p), und 2√(0,4·5·1,45) > 3,4.
  - *3/2 ≤ q ≤ 2:* λ-Verlust ≤ KQ ≤ ω + (Y + κ)(1 − 1/p). Es ist (1 − 1/p) ≤ 9h(1/p), und 3ωt + ω ≤ 3,1ω ≤ 8,7ω ≤ 20ωh(9/4) ≤ 10kg_x h(p).

### Fall 3: q ≥ 1, Q = −w ≤ 0

Dann ist ω = −ψ ≤ 0 und w ≤ min(ψ, m). QB₀ ≥ 0. Nach Abschnitt 4 ist F ≥ c̃ψ² ≥ ψ²/N. Für λ ≥ 0 sind die λ-Glieder ≥ 0 wie in 1b (wξq ≤ mξp/q ≤ r̂). Für λ = −l < 0 ist e^{−l} − 1 + l ≤ cosh l − 1, also sind sie ≥ (2 − ε)r̂(cosh l − 1) − εwl. **λ-Verlust ≤ Kε²w²/(2(2 − ε)r̂)** und auch **≤ εw ln(1 + 2εq)**. (Am Minimum ist sinh l ≤ εq/(2 − ε) ≤ εq, weil w ≤ m = r̂q ist, und arsinh s ≤ ln(1 + 2s).)

- *q ≥ 4:* λ-Verlust ≤ εψ ln(1 + 2εq) ≤ ½ε ln(1 + 2εq). Bei A ≤ ⅛ ln q, bei B ≤ ln q. Beides ist ≤ θh(1/p), denn h(1/p) ≥ 2 ln q − 1.
- *A, q ≤ 4:* λ-Verlust ≤ Kw²q/(56m). Für m ≥ M/2 ist das ≤ ψ²/(7N). Für m < M/2 ist es ≤ Kψq/56 ≤ ψM/(14N) ≤ M²/(14N), und kg_x h(p) ≥ g_x(p − 1)²/(2p) ≥ M²/(8N).
- *B, 3/2 ≤ q ≤ 4:* λ-Verlust ≤ ½Kwq ≤ ¼q ≤ 1, und 10h(1/p) ≥ 2,5.
- *B, q ≤ 3/2:* λ-Verlust ≤ Kw²q/(2m). Für m ≥ ¾M ist das ≤ ψ²/N. Für m < ¾M ist es ≤ ¾ψM/N, und g(p − 1) ≥ M/4 gibt 10kg_x h(p) + 10Yh(1/p) ≥ (5/16)(1 + 1/p)M²/N ≥ 0,45M²/N. Es ist ¾ψM ≤ 0,45M² + ψ².

Damit ist E[ε, θ] ≥ 0 an allen drei Stellen, und (5) ist gezeigt. ∎

**Schluss von Satz 4.** Ab einer Zeit t₀ > 0 liegen alle Städte mit (Z) ohne (K) im Bereich (3), und alles ist positiv. V = Σ c_i V_i mit V_i aus (2), aus [H] oder aus [O], Satz 3. Alle V_i sind ≥ 0, und V ist ab t₀ beschränkt. (Den integrierbaren Rest θ(t) aus [O] gibt es nur in Städten mit (B).)
In Städten mit (2) bleiben also x, y und u/M über positiven Schranken. M liegt zwischen ½ und 1 + κ, also gilt das auch für z. Das Integral von h(1/p) ist nach (5) endlich, also x → x\*. Auf der Menge Ω der Häufungspunkte ist x = x\* fest, und wie am Ende von Satz 3 in [O] folgt y = y\*, z = z\*. Die übrigen Städte gehen wie dort. ∎

## 6. Nachgerechnet, und wie scharf die 2 ist

`sh doppelt/run_all.sh`, etwa vier Minuten, Ausgaben in `doppelt/results/`. Programme vom Verfasser des Beweises. Nur `symbolic.py` ist exakt, alles andere Gleitkomma, also Hinweis und kein Beleg.

| Lauf | Ergebnis | Kontrolle |
|---|---|---|
| `symbolic.py` | (1), (4), (7), (8) und die Umrechnung in 3(a) stimmen | falsche Fassung fällt auf |
| `check.py steps` | F, die Schranken für den λ-Verlust, die Summen in Abschnitt 5 und E an den Stellen A und B: nie negativ (über 40 Mio. Punkte) | in `net` |
| `check.py lines`: die Abschätzungen aus Abschnitt 5, Fall für Fall, einzelne zusammengefasst | nie verletzt (über 40 Mio. Punkte) | keine |
| `check.py net`: V' direkt aus dem Modell, 1 bis 4 Städte mit (Z) ohne (K) | nie > 0 | V ohne das Glied mit ω²: > 0 in 598 von 8.789 Netzen (7 %) |
| `check.py sim`: Verläufe in solchen Netzen, darunter viele, in denen eine Stadt auch (B) verletzt | alle laufen ins Gleichgewicht | keine |

Nicht geprüft: Netze, die (Z) mit geschlossenen Städten oder mit (K) oder (B) mischen. Auch Knicke in g.

**Ist 2 die Grenze?** Vermutlich nicht, aber das stützt sich nur auf Gleitkomma-Suchen, deren Programme nicht abgelegt sind. Mit ln M statt ω für ω < 0 in der Funktion hielt E ≥ 0 numerisch bis etwa k = 3. Eine freie Suche nach Funktionen ähnlicher Bauart fand welche bis mindestens k = 4 (`versuche/ohne-ordnung.md`, Punkt 6). Bei extremen Raten versagt jede Funktion dieser Art ([O], Abschnitt 6). Einen Beweis für k > 2 habe ich nicht.

## 7. Schwache Stellen

1. **Zuerst angreifen:** Abschnitt 3 (b), also dass drei Stellen genügen, und die Schranken (ii) und (iii) in Fall 2. Dann der Hilfssatz vor (8).
2. Abschnitt 5 hat viele Fälle mit Zahlenschranken. `check.py lines` prüft die Zeilen an Zufallspunkten, einige davon nur zusammengefasst. Das findet grobe Fehler, ersetzt aber das Nachrechnen nicht.
3. Dass der Verlauf in endlicher Zeit in den Bereich (3) kommt, benutzt R0 > 1 und Irreduzibilität.
4. Übernommen: Netzbilanz und Schluss aus [O], für Städte mit (K) und geschlossene Städte E ≥ 0 aus [H]. Bekannte Sätze wie in [O], Abschnitt 7.
