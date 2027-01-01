# Schutz, der in zwei Schritten nachlässt: jeder Start pendelt sich ein

1.1.2027, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, kein Lean, von einer anderen Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-429.md`, ihre Befunde sind eingearbeitet), von keinem Mathematiker. Kurzfassung: `BERICHT.md`. [Q] = `../schutzverlauf-klasse/SATZ.md`, [A] = `../schutzverlauf-allmaehlich/SATZ.md` (dort Abschnitt 4: der Plan, von dem hier die drei fehlenden Teile ausgeführt sind).

## 1. Aussage

**Modell, eine Stadt.** Jeder ist in einem von drei Zuständen: z voll geschützt, p teilweise geschützt (Empfänglichkeit σ ∈ (0,1)), x voll empfänglich, x + p + z = 1. Voll geschützt bleibt man eine Exp(c)-Zeit, danach teilweise geschützt eine Exp(δ)-Zeit. Jede Ansteckung führt nach z zurück. Ansteckend ist man nur in z, im Übrigen ist der Verlauf der Ansteckungskraft beliebig, λ̄ ist sein Mittel. Mit S = x + σp und J = SF:

```
x' = −Fx + δp ,    p' = −σFp + cz − δp ,    z' = J − cz ,    F = F₀ + λ̄∗J .                          (1)
```

**Netz.** Städte i = 1..N mit eigenen c_i, δ_i, σ_i und F_i = F₀ᵢ + Σ_j λ̄_ij∗J_j.

**Voraussetzungen.** λ̄_ij ≥ 0 messbar, λ̄_ij(u) ≤ C·e^{−c_j u} (folgt aus „ansteckend nur in z“ und beschränkter Ansteckungskraft). Jedes λ̄_ij, das nicht null ist, ist auf einem Intervall positiv. R_ij = ∫λ̄_ij ist irreduzibel mit Spektralradius R0 > 1. F₀ ≥ 0 ist beschränkt und messbar mit F₀ → 0. F ist nicht fast überall null. (x,p,z)(0) ist beliebig.

> **Satz.** *Dann gibt es genau ein Gleichgewicht mit Infektion, es ist lokal stabil, und jeder solche Verlauf (x, p, z, F) läuft hinein.*

Das gilt für alle c, δ > 0, σ ∈ (0,1), R0 > 1. σ = 0 gehört nicht dazu, das ist das gewöhnliche SIRS mit zwei Phasen vollen Schutzes (`../schutzverlauf-sirs/SATZ.md`).

**Aufbau.** Abschnitt 2 bis 5 beweisen eine Ungleichung für Zahlen (Satz 1), Abschnitt 6 folgert daraus eine Ungleichung für Mittelwerte (∗), Abschnitt 7 überträgt sie auf jeden Verlauf. In 2 bis 6 ist δ = 1 (Zeiteinheit).

## 2. Normierung

Sei ρ ∈ (0,1). Es gibt genau ein F* > 0 mit ρ(1+F*)/(1+σF*) + ρF*/c = 1, denn die linke Seite wächst in F* von ρ nach ∞. Setze x* = ρ/(1+σF*), p* = x*F*, z* = ρF*/c. Das ist das Gleichgewicht von (1) mit S* = x* + σp* = ρ und x*+p*+z* = 1. Sei

```
a = x/x* ,  b = p/p* ,  w = z/z* ,  θ = x*/ρ ,  η = σp*/ρ = 1−θ ,  m = x*/z* ,  n = p*/z* = mη/(θσ) ,
X = S/ρ = θa + ηb ,     t = b/a ,     w = 1 − m(a−1) − n(b−1) ,     k = 1/σ > 1 .
```

Wie in [A]: q = ln x − (ln p)/σ, L = cz − ρp/x, M̃ = p/x + 1/σ − cz/(σp). Dann ist nach (1)

```
q' = M̃ ,      (x + p − ρ ln x)' = −F(S−ρ) + L .                                                      (2)
```

Mit κ = σp*·β und C = ρF* = cz* > 0 ist (L + κM̃)/C − ln(S/ρ) = φ(β), wobei

```
φ(β) = w(1 − β/b) − t(1 − βX/b) − ln X .                                                            (3)
```

(Nachgerechnet in `check_model.py`, exakt.) φ ist affin in β mit Steigung (tX − w)/b.

**Kurven.** Entlang einer Kurve q = const ist a ein festes Vielfaches von b^k. Ich durchlaufe sie so, dass a und b fallen. Dann wächst w, X fällt, t = b/a wächst (k > 1), und b/X = 1/(θa/b + η) wächst. Für zwei Punkte der Kurve, der frühere mit Index 2, der spätere mit Index 1, und y = b₁/b₂ ∈ (0,1) ist a₁ = y^k a₂ ≤ y a₂.

> **Satz 1.** *Es gibt eine Borel-Funktion β: ℝ → [0, 1/η] mit φ(β(q)) ≤ 0 an jedem Punkt mit a, b > 0 und w ≥ 0.*

**Was zu zeigen ist.** An einem Punkt mit tX < w („**unten**“) heißt φ(β) ≤ 0: β ≥ l, mit l der Nullstelle von φ. An einem Punkt mit tX > w („**oben**“) heißt es β ≤ u, mit u der Nullstelle. Ist tX = w, hängt φ nicht von β ab.

**Drei Werte, die oft passen.** Direkt aus (3), für β = 1, b, b/X:

- **(V1)** Ist (b−1)(w−1) ≤ 0, dann φ(1) ≤ 0. *Denn* φ(1) = w(1−1/b) + θ(1−t) − ln X, w(1−1/b) ≤ 1−1/b ≤ ln b, und ln(X/b) = ln(η + θ/t) ≥ θ ln(1/t) ≥ θ(1−t).
- **(V2)** φ(b) = t(X−1) − ln X. Das ist ≤ 0, wenn X ≥ 1 und tX ≤ 1, oder X ≤ 1 und tX ≥ 1 (wegen ln X ≥ 1−1/X).
- **(V3)** φ(b/X) = w(1−1/X) − ln X. Das ist ≤ 0, wenn (X−1)(w−1) ≤ 0.

**Vorzeichen.** Weil n/m = kη/θ > η/θ ist:

- **(W1)** X ≥ 1 und w > 1 ⇒ a > 1 > b.  **(W2)** X ≤ 1 und w < 1 ⇒ a < 1 < b.
- **(W3)** a > 1 > b ⇒ tX < 1.  a < 1 < b ⇒ tX > 1.

*(W1):* w > 1 heißt (a−1) + (kη/θ)(b−1) < 0, X ≥ 1 heißt (a−1) + (η/θ)(b−1) ≥ 0. Die Differenz gibt b < 1, dann a > 1. (W2) ebenso. *(W3):* X liegt zwischen a und b, also bX < a bzw. bX > a.

**Folgerung: An jedem Punkt ist φ(b) ≤ 0 oder φ(b/X) ≤ 0.** Ist X ≥ 1, dann w ≤ 1 (V3) oder nach (W1) a > 1 > b (V2 mit W3). Ist X ≤ 1, dann w ≥ 1 (V3) oder nach (W2) a < 1 < b (V2 mit W3). Insbesondere ist φ ≤ 0 (für jedes β), wo tX = w ist.

Ein β, das an einem Punkt passt, ist dort ≥ l bzw. ≤ u. Passt dasselbe β an zwei Punkten, kann dort nicht l > u sein.

**Hauptbehauptung.** *Für je zwei Punkte einer Kurve mit w ≥ 0, einer unten, einer oben, ist l ≤ u.* (Beweis in 4 und 5.)

**Daraus Satz 1.** Sei l(q) das Supremum aller l und u(q) das Infimum aller u auf der Kurve (−∞ bzw. +∞, wenn es keine gibt). Nach der Hauptbehauptung ist l(q) ≤ u(q). Setze

```
β(q) = max( l(q), min(u(q), 1) ) .
```

Dann ist l(q) ≤ β(q) ≤ u(q), also φ(β(q)) ≤ 0 auf der ganzen Kurve. *Schranken:* An jedem oberen Punkt ist u ≥ b oder u ≥ b/X, also u > 0, und u(q) ≥ 0. Ist l > 1 an einem unteren Punkt, ist (V1) dort verletzt. b < 1 und w < 1 scheidet aus: Nach (W2) wäre X > 1, also a > 1, und (W3), (V2) gäben l ≤ b < 1. Also ist b > 1, w > 1, nach (W1) X < 1, also a < 1, und (W3), (V2) geben l ≤ b < X/η < 1/η (X = θa + ηb > ηb). Also 0 ≤ β(q) ≤ 1/η. *Messbar:* Der Randpunkt w = 0 der Kurve hängt stetig von q ab, die Kurve ist also durch (q, s), s ≥ 0, stetig beschrieben. l ist stetig auf der offenen Menge {tX < w}. Das Supremum l(q) ist daher von unten halbstetig, u(q) ebenso von oben. Also ist β Borel. ∎

## 3. Zwei Hilfssätze

Sei M(r) = r ln r/(r−1), M(1) = 1. **Eigenschaften für r ≥ 1:** M(r) = ∫₀¹ r/(1−s+sr) ds ist konkav und wächst, 1 ≤ M(r) ≤ r. M'(r) = (r−1−ln r)/(r−1)². Aus r − 1 ≤ r ln r folgen M'(r) ≤ ln r/(r−1) = M(r)/r und rM'(r) ≤ 1.

Sei ab hier 0 < X₁ < 1 < X₂, Λ = ln X₂, 0 ≤ ω ≤ 1 und

```
W = 1 + (1−ω)(1−X₁)/(X₂−1) ≥ 1 ,
β̂(b) = b(b/X₂ + Λ − ω)/(b − ω)    für b > ω ,
G(β, b) = W(β/b − 1) + b/X₁ − β + ln X₁ .
```

β̂(b) ist die Nullstelle β von f(β,b) = ω(1−β/b) + β − b/X₂ − Λ, und f wächst in β (b > ω).

> **Lemma B.** *Ist b > ω und (b ≤ 1 oder b ≥ M(X₂)), dann ist G(β̂(b), b) ≥ 0.*

*Beweis.* Sei v = β̂/b − 1, v₀ = 1/X₂ + Λ/b − 1, E = (1−X₁)/(X₂−1). Aus f = 0 folgt v(b−ω) = b v₀, also (1−ω)v = (1−b)v + b v₀ und

```
G = Wv + b/X₁ − b(1+v) + ln X₁ = (1−b)(1+E)v + bEv₀ + b(1/X₁−1) + ln X₁ .
```

Ist b ≤ 1, dann v₀ ≥ 0 (denn Λ ≥ 1−1/X₂). Ist b ≥ M(X₂) (≥ 1), dann v₀ ≤ 0. Also (1−b)v₀ ≥ 0, und weil v = v₀·b/(b−ω) mit b/(b−ω) ≥ 1 ist, ist (1−b)v ≥ (1−b)v₀. Also G ≥ (1−b+E)v₀ + b(1/X₁−1) + ln X₁. Mit r = X₂/X₁ > X₂ =: ξ gibt Ausmultiplizieren

```
b·(rechte Seite)/(1−1/r) = N := b²r/ξ + M(ξ) − b(1+M(r)) .
```

Zu zeigen ist N ≥ 0 für 1 ≤ ξ ≤ r.

*b ≥ M(ξ):* ∂N/∂r = b²/ξ − bM'(r) ≥ 0, denn b/ξ ≥ M(ξ)/ξ ≥ M'(ξ) ≥ M'(r). Bei r = ξ ist N = (b−1)(b−M(ξ)) ≥ 0.

*b ≤ 1:* Sei b, r fest und ξ eine Minimalstelle von N in [1, r].
- ξ = r: N = (1−b)(M(r)−b) ≥ 0.
- ξ = 1: Die Funktion R(r) = (1+M(r))/√r fällt, denn (r−1)²(1+M−2rM') = (r+1)(1−r+r ln r) ≥ 0. R(1) = 2. Mit h = b√r ist N = h² + 1 − h·R(r) ≥ (1−h)² ≥ 0 (für h > 0).
- 1 < ξ < r: Aus ∂N/∂ξ = 0 folgt b²r = ξ²M'(ξ) =: g. Also N = g/ξ + M(ξ) − √g·R(r) ≥ g/ξ + M(ξ) − √g·R(ξ) = (1−h)(M(ξ)−h) mit h² = g/ξ = ξM'(ξ) ≤ 1. Das ist ≥ 0. ∎

> **Lemma B′.** *Ist ω < b₂ ≤ 1 und 0 < b₁ ≤ b₂, dann ist G(β̂(b₂), b₁) ≥ 0.*

*Beweis.* Sei β = β̂(b₂). Es ist β ≥ b₂ (v₀ ≥ 0). G(β, ·) ist konvex mit Minimum bei b̂ = √(WβX₁). Ist b̂ ≥ b₂, fällt G bis b₂, und Lemma B mit b = b₂ genügt. Sei b̂ < b₂. Lass X₁ wachsen, X₂, ω, b₂, β fest. Solange b̂ < b₂ ist, ist der Minimalwert

```
Γ(X₁) = 2√(Wβ/X₁) − W − β + ln X₁ ,
Γ' = W'·(√(β/(WX₁)) − 1) + (1 − √(Wβ/X₁))/X₁ .
```

Aus √(WβX₁) < b₂ ≤ β folgt WX₁ < β, also ist die erste Klammer positiv, und X₁ ≤ WX₁ < β ≤ Wβ, also ist die zweite negativ. Mit W' ≤ 0 folgt Γ' ≤ 0. Bei X₁ = 1 ist W = 1 und b̂ = √β ≥ √b₂ ≥ b₂. Also gibt es ein erstes X₁° ≤ 1 mit b̂ = b₂, und dort ist Γ = G(β̂(b₂), b₂) ≥ 0 nach Lemma B (für X₁° = 1 durch Grenzübergang). Also ist Γ ≥ 0. ∎

> **Lemma B″.** *Ist 1 < b₁ ≤ b₂, b₂ ≥ M(X₂) und W ≥ b₁, dann ist G(β̂(b₂), b₁) ≥ 0.*

*Beweis.* Es ist ω ≤ 1 < b₁. Sei β = β̂(b₂). Wegen W ≥ b₁ wächst G(·, b₁). Ist β ≥ b₁, dann ist G ≥ G(b₁, b₁) = b₁(1/X₁−1) + ln X₁ ≥ 1/X₁ − 1 + ln X₁ ≥ 0. Sei also β < b₁.

*(i) ω ≤ b₂/X₂.* Wegen Λ = M(1−1/X₂), M = M(X₂), ist (b₂−ω)(β−M) = (b₂−M)(b₂/X₂−ω) ≥ 0, also b₁ > β ≥ M. Die Funktion b ↦ f(β, b) ist konkav, ist 0 bei b₂ und (1−1/X₂)(β−M) ≥ 0 bei b = β. Also f(β, b₁) ≥ 0, das heißt β ≥ β̂(b₁). Nach Lemma B mit b = b₁ ≥ M ist G(β, b₁) ≥ G(β̂(b₁), b₁) ≥ 0.

*(ii) ω > b₂/X₂.* Dann ist 1−ω < (X₂−b₂)/X₂ ≤ (X₂−1)/X₂, also W ≤ 1 + (1−X₁)/X₂ ≤ 2 − X₁. Außerdem f(1, b₂) ≤ 1−1/b₂−ln b₂ + 1−b₂/X₂+ln(b₂/X₂) ≤ 0, also β ≥ 1. Damit

```
G(β,b₁) ≥ G(1,b₁) = −W(1−1/b₁) + b₁/X₁ − 1 + ln X₁ ≥ −(2−X₁)(1−1/b₁) + b₁/X₁ − 1 + ln X₁ .
```

Die rechte Seite wächst in b₁ ≥ 1, weil X₁(2−X₁) ≤ 1 ist, und ist bei b₁ = 1 gleich 1/X₁ − 1 + ln X₁ ≥ 0. ∎

## 4. Hauptbehauptung, Fall u < 1

Angenommen, l > u. Dann ist u < 1 oder l > 1. Sei hier u < 1. Am oberen Punkt ist dann (V1) verletzt. b > 1, w > 1 scheidet aus: Nach (W1) wäre X < 1, und (V3) gäbe u ≥ b/X > 1. Also ist oben **b < 1, w < 1, nach (W2) X > 1 und a > 1**. (V2) gilt, also u ≥ b(oben).

**A1: Der untere Punkt ist der frühere (Index 2), der obere der spätere (Index 1).** Dann ist w₂ ≤ w₁ < 1, X₂ ≥ X₁ > 1. Ich zeige, dass β = b₁ auch am unteren Punkt passt. Mit y = b₁/b₂ und w₂ ≤ 1 ist dort

```
φ(b₁) = w₂(1−y) − t₂(1−yX₂) − ln X₂ ≤ 1 − y + t₂(yX₂−1) − ln X₂ =: h(X₂) .
```

Aus a₁ ≤ y a₂, b₁ = y b₂ folgt 1 < X₁ ≤ yX₂. Und t₂X₂ < w₂ ≤ 1, weil der Punkt unten ist. Also X₂ ∈ [1/y, 1/t₂]. h ist konvex in X₂, mit h(1/y) = 1 − y + ln y ≤ 0 und h(1/t₂) = 1 − t₂ + ln t₂ ≤ 0. Also φ(b₁) ≤ 0, und l ≤ b₁ ≤ u. Widerspruch. (Vermutlich tritt dieser Fall gar nicht auf, die Rechnung fand keinen Punkt.)

**A2: Der obere Punkt ist der frühere (Index 2), der untere der spätere (Index 1).** Also X₂ > 1, a₂ > 1 > b₂, ω := w₂ ∈ [0, 1). Weil der Punkt oben ist, ist ω < t₂X₂ < b₂ (X₂ < a₂). Und b₁ < b₂ < 1.

*X₁ < 1 und w₁ ≥ 1:* Wäre X₁ ≥ 1, dann wäre wegen b₁ < 1 auch a₁ > 1, nach (W3) und (V2) also l ≤ b₁ < b₂ ≤ u, Widerspruch. Also X₁ < 1. w₁ < 1 hieße nach (W2) b₁ > 1. Also w₁ ≥ 1.

Nach (V1) und (V3) passen 1 und b₁/X₁ am unteren Punkt. Also ist **u < min(1, b₁/X₁)**.

*Schranke für w₁:* Aus w = 1 − m(a−1) − (kmη/θ)(b−1) ist

```
w₁ − 1 = (m/θ)[ (1−X₁) + (k−1)η(1−b₁) ] ≥ (m/θ)(1−X₁) ,
1 − ω  = (m/θ)[ (X₂−1) − (k−1)η(1−b₂) ] ≤ (m/θ)(X₂−1) ,       also w₁ ≥ W .                          (4)
```

*Schranke für u:* Aus tX/b = X/a = 1 − η(1−t) folgt am oberen Punkt

```
φ₂(β) = f(β, b₂) − η(1−t₂)(β − b₂/X₂) .                                                              (5)
```

Sei β* = β̂(b₂). Es ist β* ≥ b₂ (v₀ ≥ 0) und

```
β* − b₂/X₂ = b₂[Λ − ω(1−1/X₂)]/(b₂−ω) ≥ Λ ,   weil Λ ≥ 1 − 1/X₂ ≥ b₂(1−1/X₂) ist.                    (6)
```

Mit t₂ < 1 ist φ₂(β*) ≤ 0, also u ≥ β*. Genauer ist u = β* + Δ, wobei φ₂ die Steigung (t₂X₂−ω)/b₂ hat. Mit (1−t₂)b₂ = t₂(a₂−b₂), t₂/(t₂X₂−ω) ≥ 1/(X₂−ω) und (6):

```
Δ = η(1−t₂)b₂(β*−b₂/X₂)/(t₂X₂−ω) ≥ η(a₂−b₂)Λ/(X₂−ω) .                                               (7)
```

*Am unteren Punkt* ist u ≥ b₂ > b₁, also nach (4)

```
−φ₁(u) = w₁(u/b₁−1) + t₁(1−uX₁/b₁) + ln X₁ ≥ G(u, b₁) + (t₁ − b₁/X₁)(1 − uX₁/b₁) .                   (8)
```

Die letzte Klammer ist positiv. G(·, b₁) hat die Steigung W/b₁ − 1 ≥ 0, und G(β*, b₁) ≥ 0 nach Lemma B′. Also G(u, b₁) ≥ (W−b₁)Δ/b₁ ≥ 0.

*Ist a₁ ≤ b₁,* dann ist X₁ ≥ a₁, t₁ ≥ b₁/X₁, also φ₁(u) ≤ 0, das heißt l ≤ u. Widerspruch.

*Ist a₁ > b₁,* dann ist b₁/X₁ − t₁ = ηb₁(a₁−b₁)/(a₁X₁) und b₁ < X₁. Zu zeigen ist

```
(W−b₁)Δ ≥ η(a₁−b₁)·b₁(b₁−uX₁)/(a₁X₁) .                                                              (9)
```

Links: W − b₁ ≥ W − X₁ = (1−X₁)(X₂−ω)/(X₂−1), mit (7) also links ≥ η(a₂−b₂)Λ(1−X₁)/(X₂−1). Rechts: a₁−b₁ ≤ y(a₂−b₂), b₁/a₁ ≤ 1, u ≥ b₂/X₂ + Λ nach (6) und b₁ = yb₂, also

```
rechts ≤ η(a₂−b₂)·[ (b₁/X₁)(y − X₁/X₂) − yΛ ] .
```

Ist y ≤ X₁/X₂, ist das ≤ 0. Sonst ist die eckige Klammer wegen b₁ ≤ X₁ und y ≤ 1 höchstens y(1−Λ) − X₁/X₂ ≤ max(0, 1 − Λ − X₁/X₂). Es bleibt Λ(1−X₁)/(X₂−1) + X₁/X₂ ≥ 1 − Λ. Das ist affin in X₁. Bei X₁ = 0 heißt es M(X₂) ≥ 1, bei X₁ = 1 heißt es Λ ≥ 1 − 1/X₂. Beides gilt. Also φ₁(u) ≤ 0, Widerspruch.

## 5. Hauptbehauptung, Fall l > 1

Am unteren Punkt ist (V1) verletzt, und wie in Abschnitt 2 (Schranken) ist dort **b > 1, w > 1, X < 1, a < 1** und nach (W3), (V2) l ≤ b(unten).

**B1: Der untere Punkt ist der frühere.** Dann ist am oberen Punkt w > 1 und X < 1, nach (V3) also u ≥ b/X(oben). b/X wächst entlang der Kurve, also u ≥ b/X(unten) > b(unten) ≥ l. Widerspruch.

**B2: Der obere Punkt ist der frühere (Index 2), der untere der spätere (Index 1).** Es ist b₂ > b₁ > 1, a₁ < 1, X₁ < 1, ω := w₂. Wäre b₂ am oberen Punkt passend, wäre u ≥ b₂ > b₁ ≥ l. Also ist (V2) dort verletzt, genauer φ₂(b₂) > 0. Wäre X₂ ≤ 1, dann hätte ω < 1 nach (W2), (W3) und (V2) φ₂(b₂) ≤ 0 zur Folge, und ω ≥ 1 nach (V3) u ≥ b₂/X₂ ≥ b₂. Beides ist ausgeschlossen. Also **X₂ > 1**, nach (W1) **ω ≤ 1**, und φ₂(b₂) > 0 heißt **t₂(X₂−1) > Λ**. Nach (V1) und (V3) ist u ≥ 1 und u ≥ b₂/X₂.
Annahme l > u gibt **u < b₁**.

*b₂ ≥ M(X₂):* Ist t₂ ≤ 1, dann t₂X₂ = b₂(θ+ηt₂) ≤ b₂, also b₂(X₂−1) ≥ t₂X₂(X₂−1) > X₂Λ. Ist t₂ > 1, dann b₂ > X₂ ≥ M(X₂).

*Schranke für w₁:* Wie in (4), jetzt mit b₁, b₂ > 1, ist 0 < w₁−1 ≤ (m/θ)(1−X₁) und 1−ω ≥ (m/θ)(X₂−1), also w₁ ≤ W. Weil a₁ < b₁ ist, ist X₁ ≥ a₁, t₁ ≥ b₁/X₁. Der Punkt 1 ist unten, also W ≥ w₁ > t₁X₁ ≥ b₁. Wegen u/b₁ − 1 < 0 gilt (8) auch hier, und 1 − uX₁/b₁ > 0. Sei β* = β̂(b₂). Lemma B″ gibt G(β*, b₁) ≥ 0, und G(·, b₁) wächst. Aus der Gleichung in (6) und ω ≤ 1, Λ ≥ 1−1/X₂ folgt β* ≥ b₂/X₂.

*t₂ ≤ 1:* Nach (5) ist φ₂(β*) ≤ 0, also u ≥ β*, und (8) gibt −φ₁(u) ≥ G(u, b₁) ≥ G(β*, b₁) ≥ 0. Widerspruch.

*t₂ > 1:* Nach (5) ist u = β* − Δ mit Δ = η(t₂−1)b₂(β*−b₂/X₂)/(t₂X₂−ω) ≥ 0. Nach (8) genügt

```
(t₁ − b₁/X₁)(b₁ − uX₁) ≥ (W−b₁)Δ .                                                                 (10)
```

*Links:* t₁ − b₁/X₁ = ηb₁(b₁−a₁)/(a₁X₁) = ηt₁(b₁−a₁)/X₁, dazu t₁ ≥ t₂, b₁−a₁ ≥ y(b₂−a₂) und b₁ − uX₁ ≥ b₁(1−X₁) ≥ X₁(1−X₁). Aus b₁ > u ≥ b₂/X₂ folgt y ≥ 1/X₂. Also links ≥ ηt₂(b₂−a₂)(1−X₁)/X₂.
*Rechts:* W−b₁ ≤ W−1 = (1−ω)(1−X₁)/(X₂−1). Es ist (t₂−1)b₂ = t₂(b₂−a₂). Weil b₂ > X₂ ist, ist

```
β* − b₂/X₂ = [Λ − ω(1−1/X₂)]/(1−ω/b₂) ≤ [Λ − ω(X₂−1)/X₂]/(1−ω/X₂) ≤ X₂ − 1 ,
```

das letzte wegen Λ ≤ X₂−1. Und (1−ω)/(t₂X₂−ω) ≤ (1−ω)/(X₂−ω) ≤ 1/X₂. Also rechts ≤ ηt₂(b₂−a₂)(1−X₁)/X₂. Das ist (10). Also φ₁(u) ≤ 0, Widerspruch. ∎

## 6. Die Ungleichung für Mittelwerte

⟨·⟩ ist wie in [Q] 3 der Erwartungswert unter einem invarianten Wahrscheinlichkeitsmaß auf einer kompakten, unter Zeitverschiebung invarianten Menge Ω von Verläufen (x, p, z, F) auf ganz ℝ, die die drei Differentialgleichungen aus (1) erfüllen, mit J = SF und **beliebigem** stetigem F ≥ 0. F = λ̄∗J wird hier nicht gebraucht. Im Netz gilt Satz 2 deshalb für jede Stadt einzeln.

> **Satz 2.** *Sind x, p, z, F auf Ω durch positive Konstanten nach unten beschränkt, dann ist ⟨ln S⟩ ≥ ln(⟨J⟩/⟨F⟩).* (∗)

*Beweis.* Sei ρ = ⟨J⟩/⟨F⟩ = ⟨SF⟩/⟨F⟩. Wegen 0 < S ≤ 1−z ist ρ ∈ (0,1). Nimm dazu β(q) aus Satz 1, κ(q) = σp*β(q) ∈ [0, ρ], K(q) = ∫₀^q κ und H = x + p − ρ ln x + K(q). (q ist gegenüber der normierten Kurve nur um eine Konstante verschoben.) K ist Lipschitz-stetig. Auf Ω sind x, p, q stetig differenzierbar in t mit beschränkten Ableitungen, also ist t ↦ H Lipschitz-stetig, gleichmäßig auf Ω.
*Kettenregel:* Für fast alle t ist (K∘q)' = κ(q)q'. Sei nämlich B die Nullmenge, auf der K nicht differenzierbar oder K' ≠ κ ist. Auf {t : q(t) ∈ B} ist q' = 0 fast überall, und dort ist auch (K∘q)' = 0, weil K Lipschitz-stetig ist.
Nach (2) und Satz 1 ist also für fast alle t

```
H' = −F(S−ρ) + L + κ(q)M̃ ≤ −J + ρF + C ln(S/ρ) ,      C > 0 .
```

Für h > 0 ist ⟨H(h) − H(0)⟩ = 0, also nach Fubini ⟨H'⟩ = 0. Und ⟨−J+ρF⟩ = 0. Also 0 ≤ C⟨ln(S/ρ)⟩. ∎

Für (∗) selbst wird der Fall der Gleichheit nicht gebraucht, siehe 7 (v).

## 7. Übertragung auf jeden Verlauf

Ich folge [Q] 4 und 5 und führe nur aus, was hier anders ist. δ_i ist wieder beliebig.

*Zeiteinheit:* Satz 2 steht für δ = 1. Jede Stadt rechnet man dafür in ihrer eigenen Zeit δ_it. J_i und F_i bekommen dabei denselben Faktor, S_i keinen, (∗) bleibt also dieselbe Aussage.
*Beschränkte Variation:* [Q] verlangt sie von λ̄ und benutzt sie an zwei Stellen: F ist beschränkt, und λ̄ ist auf einem Intervall positiv. Das erste folgt hier aus λ̄_ij ≤ Ce^{−c_ju}, siehe (i), das zweite ist in Abschnitt 1 vorausgesetzt.

**(i) Beschränkt, kompakt.** Aus z_j' = J_j − c_jz_j folgt ∫_s^{s+1}J_j ≤ 1 + c_j. Mit λ̄_ij ≤ Ce^{−c_ju} ist F beschränkt, also auch J ≤ F. x, p, z sind Lipschitz-stetig, F − F₀ ist gleichgradig stetig (Verschieben ist stetig in L¹). Also ist die Menge Ω der Grenzverläufe (lokal gleichmäßige Limites von (x,p,z,F)(t_k + ·), t_k → ∞) nicht leer, kompakt, invariant, und ihre Elemente erfüllen auf ℝ (1) mit F₀ = 0. Zur Zeit t > 0 ist x_i > 0, also S_i > 0, in jeder Stadt und unabhängig vom Start: F ist beschränkt, also x' ≥ −Cx + δp, p' ≥ cz − C'p, z' ≥ −cz, und einer der drei Anfangswerte ist positiv. (p_i kann anfangs eine Zeit lang 0 sein, solange die Infektion die Stadt nicht erreicht hat.)

**(ii) S > 0 auf Ω.** Sogar x > 0: Ist x_i(t₀) = 0, dann x_i = 0 auf (−∞, t₀], weil x_i' ≥ −Cx_i ist. Dort ist dann nach (1) p_i = 0, damit z_i = 0, im Widerspruch zu x+p+z = 1.

**(iii) Dauerhaft.** Aus F_i(t) = 0 für ein i und t folgt auf Ω F = 0 überall: wörtlich [Q] 4 (ii), gebraucht wird nur S > 0. Das Wachstum bei kleinem F ([Q] 4 (iii)) braucht: Ist F_i ≤ δ₀ auf einem langen Stück, ist S_i ≥ 1−ε am Ende. Hier ist 1 − S_i ≤ p_i + z_i, und aus z' ≤ δ₀ − cz, p' ≤ cz − δp folgt das mit passendem δ₀ und passender Länge. Damit gilt [Q] 4 (iv) wörtlich: **lim inf F_i > 0 in jeder Stadt.** Vom Start wird dort nur gebraucht, dass F nicht fast überall null, F₀ → 0 und S_i(t) > 0 für t > 0 ist.
Auf Ω sind also alle F_i ≥ const > 0, nach (ii) und Kompaktheit auch x_i, S_i, J_i, daher auch z_i = e^{−c_i·}∗J_i. Und p_i: Aus p_i(t₀) = 0 folgte p_i = 0 und c_iz_i = 0 auf (−∞, t₀], im Widerspruch dazu. Also auch p_i ≥ const > 0. Satz 2 ist in jeder Stadt anwendbar, auf die Projektion des Maßes.

**(iv) Genau ein Gleichgewicht.** Bei festem F > 0 hat (1) genau eine Ruhelage, mit

```
1/S = (δ+F)/(δ+σF) + F/c ,      1/J = (δ+F)/(F(δ+σF)) + 1/c .
```

1/S wächst streng in F (σ < 1), 1/J fällt streng, denn F(δ+σF) − (δ+F)(δ+2σF) = −δ² − 2σδF − σF² < 0. J = h_i(F) wächst also streng, und h_i(sF) > s·h_i(F) für 0 < s < 1. Ein Gleichgewicht mit Infektion löst F_i = Σ_jR_ijh_j(F_j), und weil (R_ij) irreduzibel ist, sind alle F_i > 0. Seien F ≠ G zwei Lösungen. Nach Vertauschen ist s = min F_i/G_i < 1 (sonst wäre F ≥ G und G ≥ F), angenommen bei i. Dann F_i ≥ ΣR_ijh_j(sG_j) > sΣR_ijh_j(G_j) = sG_i, Widerspruch. Also gibt es höchstens eines. Dass es eines gibt, folgt aus (v), sobald es überhaupt einen Verlauf nach Abschnitt 1 gibt. Den gibt es: Zu x(0) = 1 und einem stetigen F₀ ≥ 0 mit kompaktem Träger, nicht null, ist (1) ein Volterra-System mit beschränktem Kern und lokal Lipschitz-stetiger rechter Seite, und x, p, z bleiben in [0,1]. Es hat also eine Lösung für alle t ≥ 0.

**(v) Jedes invariante Maß auf Ω sitzt auf dem Gleichgewicht.** Es gibt ein solches Maß (Krylov, Bogoliubov). Für positive Größen sei Q(f) = ln⟨f⟩ − ⟨ln f⟩ ≥ 0. (∗) heißt wegen ln S_i = ln J_i − ln F_i

```
Q(J_i) ≤ Q(F_i) .
```

Sei m_j = ⟨J_j⟩, g_j = exp⟨ln J_j⟩, k₀ = max_j m_j/g_j, angenommen in Stadt i. Dann ist ⟨F_i⟩ = ΣR_ijm_j ≤ k₀ΣR_ijg_j, und nach Jensen mit den Gewichten λ̄_ij(u)g_j du/Σ_lR_ilg_l

```
ln F_i(t) ≥ ln Σ_jR_ijg_j + Σ_j∫ (λ̄_ij(u)g_j/Σ_lR_ilg_l)·ln( J_j(t−u)/g_j ) du ,                     (11)
```

im Mittel also ⟨ln F_i⟩ ≥ ln ΣR_ijg_j. Zusammen Q(F_i) ≤ ln k₀ = Q(J_i) ≤ Q(F_i). Also überall Gleichheit. Aus der ersten folgt m_j = k₀g_j für alle j mit R_ij > 0. Auch in diesen Städten ist das Maximum angenommen, und weil (R_ij) irreduzibel ist, in allen. Aus der Gleichheit im Mittel von (11) folgt für fast jeden Verlauf und fast alle t Gleichheit in (11). Dann ist u ↦ J_j(t−u) konstant auf dem Intervall, auf dem λ̄_ij > 0 ist, für jedes j mit R_ij > 0. Das gilt für fast alle t, und J_j ist stetig, also ist J_j konstant. Jedes j kommt für ein i vor. Also sind alle J_j konstant, damit alle F_i, und x, p, z lösen auf ganz ℝ beschränkt ein lineares System mit konstantem F, J: z = J/c, p = cz/(δ+σF), x = 1−p−z. Das ist das Gleichgewicht.

(Bei einer Stadt ist das kurz: (∗) und [Q] (3) geben ⟨ln S⟩ = −ln R0, also Gleichheit in Jensen für F = λ̄∗J.)

**(vi) Lokal.** Sei F_i* die Ansteckungskraft im Gleichgewicht, g_i(z) die relative Antwort von J_i auf F_i aus [A] 3. Nach [A] Satz 2 (i) ist |g_i(iω)| ≤ 1, mit |g_i(0)| < 1, also |g_i| ≤ 1 für Re z ≥ 0. Löst v_i = ĵ_i/J_i* die linearisierte Gleichung, also v_i = g_i(z)Σ_jλ̄̂_ij(z)J_j*v_j/F_i*, dann ist in der Stadt mit größtem |v_i|

```
|v_i| ≤ |g_i(z)|·Σ_j|λ̄̂_ij(z)|J_j*·|v_i|/F_i* < ΣR_ijJ_j*·|v_i|/F_i* = |v_i| ,    falls v ≠ 0 ,
```

denn für z ≠ 0, Re z ≥ 0 ist |λ̄̂_ij(z)| < R_ij, wo R_ij > 0 ist, und für z = 0 ist |g_i(0)| < 1. Also v = 0.

**(vii) Letzter Schritt.** Wie [Q] 5, nur mit den Zuständen statt der Faltung mit P. Nach (v) gibt es t_n → ∞, so dass der Verlauf auf [t_n − 1/ε_n, t_n] bis auf ε_n → 0 im Gleichgewicht ist. Sei ν_i die Abweichung von (x_i,p_i,z_i) nach t_n, φ_i = F_i − F_i*. (1) ist bei festem F linear, n' = (A_i + F B_i)n, also

```
ν_i' = (A_i + F_i*B_i)ν_i + φ_iB_in_i* + φ_iB_iν_i .
```

Die Summe der Einträge von ν_i, B_in_i*, B_iν_i ist 0, und auf solchen Vektoren fällt exp(t(A_i+F_i*B_i)) exponentiell (irreduzible endliche Markow-Kette). Also ist S_i − S_i* = χ_i∗φ_i + e_i + r_i mit χ_i ∈ L¹, abklingendem e_i, |e_i| ≤ Cε_n, und r_i = (exponentiell fallender Kern)∗(φ_iB_iν_i). Eingesetzt in F_i = Σλ̄_ij∗(S_jF_j):

```
φ = K∗φ + f ,   K_ij = S_j*λ̄_ij + F_j*λ̄_ij∗χ_j ∈ L¹ ,   f = (Terme ≤ Cε'_n, die gegen 0 gehen) + λ̄∗(F*r + (S−S*)φ) .
```

ε'_n → 0 enthält die Vorgeschichte und F₀. 1 − K̂(z) ist für Re z ≥ 0 umkehrbar, das ist (vi), denn K̂_ij = λ̄̂_ijS_j*g_j. Nach Paley und Wiener hat K also eine Resolvente in L¹. Der Rest f ist bis auf Cε'_n quadratisch in (sup|ν|, sup|φ|), und |ν| ≤ C(ε'_n + sup|φ| + sup|φ|·sup|ν|). „Klein bleibt klein“ und „Konvergenz“ gehen dann wie in [Q]: ν ist stetig, und auf einem neuen Zeitstück der Länge ϑ ändert sich das, was die Faltungen zu φ beitragen, höchstens um ω(ϑ) → 0. Also φ → 0, ν → 0. Dasselbe Argument, von einer kleinen Störung der ganzen Vorgeschichte aus, ist die lokale Stabilität. ∎

## 8. Rechnungen

`sh run_all.sh`, rund eine Minute. Exakt ist nur `check_model.py sym`. Alles andere ist Gleitkomma, also Hinweis und kein Beleg. Beide Programme stammen vom Verfasser.

| Was | Ergebnis |
|---|---|
| Normalform (3), (2), Gleichgewicht (`sym`) | symbolisch bestätigt |
| (V1)–(V3), (W1)–(W2), Lemma B, B′, B″, (4), die Ungleichungen in A1, A2 mit (9), B2 mit (10) (`check_steps.py`) | je nach Zeile einige Hundert bis über 1 Million Zufallspunkte mit erfüllten Voraussetzungen, dreimal mit anderen Zufallszahlen, keine Verletzung |
| Hauptbehauptung l ≤ u direkt | keine Verletzung |
| (U) in den ursprünglichen Größen mit genau dem κ(q) aus dem Text (`U`) | 4800 Kurven, keine Verletzung, κ immer in [0, ρ] |
| Kontrollen | Lemma B für 1 < b < M(X₂) und die Hauptbehauptung für σ > 1 müssen scheitern können und tun es |
| ganzes Modell, 1 bis 4 Städte, zufällige Ansteckungsverläufe (`sim`) | 60 Läufe, alle eingependelt. Kontrolle mit 20 voll geschützten Stufen: schwingt weiter |

Der Fall A1 kam in keiner Stichprobe vor. Seine Ungleichung ist für sich geprüft.

## 9. Schwache Stellen

1. **Abschnitt 4 und 5** sind lang und haben viele Fälle. Am knappsten sind (9) und (10).
2. **Abschnitt 7** stützt sich auf [Q] 4 (ii) bis (iv) und den Schluss von [Q] 5. Diese Teile sind selbst nur behauptet.
3. Paley-Wiener und Krylov-Bogoliubov sind nur zitiert.
4. Die lokale Stabilität hängt an [A] Satz 2 (i) (exakte Computeralgebra, von einer anderen Sitzung bestätigt).
5. Neuheit ist nicht belegt, siehe `BERICHT.md`.
