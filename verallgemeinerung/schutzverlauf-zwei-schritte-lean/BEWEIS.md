# Beweisweg für Lean: Schutz in zwei Schritten, eine Ljapunow-Funktion

1.1.2027, Claude Opus 5.6 (KI). Status **geprüft** für eine Bevölkerung (Lean-Teil, gemergt mit `0de250c`, Abschnitt 8). Den Handbeweis hat eine andere Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-436.md`, ihre Befunde sind eingearbeitet). Für eine Bevölkerung ist er in Lean ausgeführt (Abschnitt 8), den Lean-Teil hat eine andere Sitzung geprüft (`../../pruefungen/schutzverlauf-zwei-schritte-lean-beweis/BERICHT.md`). Neuheit wird nicht behauptet. Der Satz selbst steht in `../schutzverlauf-zwei-schritte/SATZ.md` (kurz [S]), dort mit Mittelwerten unter invarianten Maßen und Paley-Wiener bewiesen. Für Lean ist das ungeeignet. Hier steht ein anderer Schluss, für eine Bevölkerung. Er zeigt das Einpendeln, nicht die lokale Stabilität, die [S] außerdem behauptet.

**Was offen war.** In [S] ist β(q) nur messbar, und wo φ = 0 ist, bleibt offen. Für eine Ljapunow-Funktion braucht man ein **stetiges** β und einen Verlustterm, der **nur im Gleichgewicht** null ist. Beides steht in Abschnitt 2 und 3. Nebenbei werden die Hilfssätze aus [S] 3 kürzer: Die Funktionen M, R und jede Ableitung fallen weg, gebraucht wird nur

```
1 − 1/r ≤ ln r ≤ r − 1     (r > 0),  mit Gleichheit nur für r = 1.                                        (L)
```

## 1. Bezeichnungen

Modell, Gleichgewicht und Normierung wie in [S] 1 und 2, hier mit beliebigem δ > 0:

```
x' = −Fx + δp ,   p' = −σFp + cz − δp ,   z' = J − cz ,   S = x+σp ,   J = SF ,   x+p+z = 1 ,
δp* = F*x* ,   cz* = ρF* =: J* ,   ρ = S* = 1/R0 ,
a = x/x* ,  b = p/p* ,  w = z/z* ,  η = σp*/ρ ,  θ = x*/ρ = 1−η ,  k = 1/σ > 1 ,  X = S/ρ = θa+ηb ,  t = b/a .
```

Mit µ = x*/(z*θ) > 0 und e = (k−1)η > 0 ist

```
w − 1 = −µ[ (X−1) + e(b−1) ] .                                                                       (1)
```

Zu β ∈ ℝ sei wie in [S] (3), nur mit tX/b = θ+ηt umgeschrieben,

```
φ(β) = w(1−β/b) − t(1−βX/b) − ln X = w − t + β(θ + ηt − w/b) − ln X .                                 (2)
```

φ ist affin in β mit Steigung (tX−w)/b. Ein Punkt ist ein Paar a, b > 0 mit w ≥ 0. Er heißt *unten*, wenn tX ≤ w, *oben*, wenn tX ≥ w (beides zugleich ist erlaubt). Die Kurve eines Punkts ist Q = ln a − k ln b. Das Gleichgewicht, kurz der Punkt **1**, ist a = b = 1, dort ist Q = 0 und φ = 0 für jedes β. Liegen zwei verschiedene Punkte auf einer Kurve, haben sie verschiedene b. Ist b₁ < b₂ und y = b₁/b₂, dann ist a₁ = y^k a₂, also

```
a₁ ≤ y·a₂ ,   also auch   X₁ ≤ yX₂ ,   t₁ ≥ t₂ ,   w₁ > w₂ .                                            (3)
```

Nur das wird von der Kurve benutzt.

## 2. Die Zahlenungleichung, streng

> **Satz A.** *Zwei Punkte liegen auf derselben Kurve mit Q ≠ 0, der eine unten, der andere oben. Dann gibt es kein β ∈ ℝ, für das an beiden φ(β) ≥ 0 ist.*

Am unteren Punkt fällt φ in β, am oberen wächst es (jeweils schwach). In der Sprache von [S] heißt der Satz l < u.

### 2.1 Einzelne Punkte

**Vorzeichen.** Aus (1):
(W1) X ≥ 1, w > 1 ⇒ b < 1 < a. (W2) X ≤ 1, w < 1 ⇒ a < 1 < b. (W3) b < 1 < a ⇒ tX < 1; a < 1 < b ⇒ tX > 1 (denn X liegt zwischen a und b).

**(V1)** (b−1)(w−1) ≤ 0 und Punkt ≠ **1** ⇒ φ(1) < 0. *Denn* φ(1) = w(1−1/b) + θ(1−t) − ln X. Es ist w(1−1/b) ≤ 1−1/b ≤ ln b. Mit r = X/b = η+θ/t ist 1−1/r = θ(1−t)/(θ+ηt) ≥ θ(1−t) (für t < 1 ist der Nenner < 1, für t > 1 ist er > 1 und der Zähler negativ). Also θ(1−t) ≤ ln(X/b), zusammen φ(1) ≤ 0. Gleichheit verlangt b = 1 und X/b = 1, also a = b = 1.

**(V2)** φ(b) = t(X−1) − ln X < 0, falls X > 1 und tX ≤ 1, oder X < 1 und tX ≥ 1. *Denn* t(X−1) ≤ (X−1)/X < ln X.

**(V3)** φ(b/X) = w(1−1/X) − ln X < 0, falls X ≠ 1 und (X−1)(w−1) ≤ 0. *Denn* w(X−1)/X ≤ (X−1)/X < ln X.

> **Lemma 1.** *Punkt ≠ **1**, φ(β) ≥ 0.*
> (i) *Ist er unten und β ≥ 1, dann β < b, w > 1, X < 1, a < 1.*
> (ii) *Ist er oben und β ≤ 1, dann b < β, w < 1, X > 1, a > 1.*

*Beweis.* (i) φ fällt, also φ(1) ≥ 0, nach (V1) (b−1)(w−1) > 0. Wäre b < 1, w < 1, dann nach (W2) X > 1, also a > 1, nach (W3), (V2) φ(b) < 0 und wegen b < β auch φ(β) < 0. Also b > 1, w > 1, nach (W1) X < 1, also a < 1, und φ(b) < 0. Wäre β ≥ b, dann φ(β) < 0.
(ii) φ wächst, also φ(1) ≥ 0 und (b−1)(w−1) > 0. Wäre b > 1, w > 1, dann nach (W1) X < 1, nach (V3) φ(b/X) < 0, und b/X > 1 ≥ β gäbe φ(β) < 0. Also b < 1, w < 1, nach (W2) X > 1, also a > 1, nach (W3), (V2) φ(b) < 0, also β > b. ∎

**Folge.** Ist ein Punkt ≠ **1** unten und oben, hängt φ nicht von β ab. Wäre φ ≥ 0, gäben (i) und (ii) mit β = 1 b > 1 und b < 1. Also ist dort φ < 0. Damit ist Satz A klar, wenn beide Punkte gleich sind.

### 2.2 Drei Hilfssätze

Seien 0 < X₁ < 1 < X₂, Λ = ln X₂, 0 ≤ ω ≤ 1, ω < b₂ und

```
W = 1 + (1−ω)(1−X₁)/(X₂−1) ≥ 1 ,     β*(b₂−ω) = b₂(b₂/X₂ + Λ − ω) ,
G(β, b) = W(β/b − 1) + b/X₁ − β + ln X₁ .
```

Mit f(β,b) = ω(1−β/b) + β − b/X₂ − Λ ist β* die Nullstelle von f(·,b₂). Direkt nachgerechnet:

```
β* − b₂/X₂ = b₂[Λ − ω(1−1/X₂)]/(b₂−ω) .                                                              (4)
```

> **Lemma 2.** *Ist b₂ ≤ 1, dann G(β*, b₂) ≥ 0.*

*Beweis.* Kurz b = b₂, ξ = X₂, r = X₁ (nur hier), A = (1−r)/(ξ−1), v = β*/b − 1, v₀ = 1/ξ + Λ/b − 1. Dann (b−ω)v = bv₀, also (1−ω)v = (1−b)v + bv₀ und G = (1−b)(1+A)v + bAv₀ + b(1/r−1) + ln r. Aus Λ ≥ 1−1/ξ folgt v₀ ≥ (1−1/ξ)(1−b)/b ≥ 0, also v ≥ v₀ und

```
G ≥ (1−b+A)v₀ + b(1/r−1) + ln r ≥ ((1−b)/b)·[ (1−b) + (b−r)/ξ ] + b(1/r−1) + ln r .
```

*r ≤ b:* Die Klammer ist ≥ 1−b, und ln r + b/r ≥ 1 + ln b ≥ 2 − 1/b. Also G ≥ (1−b)²/b + 2 − 1/b − b = 0.
*r > b:* Die Klammer ist ≥ 1−r (1/ξ < 1). Mit s = √r ist 1/b + b/r ≥ 2/s und ln r ≥ 2(1−1/s), also

```
G ≥ (1−r)(1/b + b/r − 1) + ln r ≥ (1−s²)(2/s − 1) + 2(1−1/s) = (1−s)² ≥ 0 .   ∎
```

> **Lemma 3.** *Ist b₂ ≤ 1 und 0 < b₁ ≤ b₂, dann G(β*, b₁) ≥ 0.*

*Beweis.* β := β* ≥ b₂, weil v ≥ 0. Sei τ = min(1/X₁, b₂/b₁) ≥ 1. Ich vergleiche mit dem Punkt (τX₁, τb₁), dessen W sei W'. Es ist 1 ≤ W' ≤ W, β/b₁ ≥ b₂/b₁ ≥ τ, und b₁/X₁ bleibt gleich. Also

```
G − G' = W(β/b₁−1) − W'(β/(τb₁) − 1) − ln τ ≥ W'(β/b₁)(1−1/τ) − ln τ ≥ τ − 1 − ln τ ≥ 0 .
```

Ist τb₁ = b₂, dann ist G' ≥ 0 nach Lemma 2 (für τX₁ = 1 nach der nächsten Zeile). Ist τX₁ = 1, dann W' = 1 und G' = (β/b' − 1)(1−b') ≥ 0 mit b' = τb₁ ≤ b₂ ≤ 1. ∎

> **Lemma 4.** *Ist 1 < b₁ ≤ b₂, b₂(X₂−1) ≥ X₂Λ und W ≥ b₁, dann G(β*, b₁) ≥ 0.*

*Beweis.* Sei β = β*, M = X₂Λ/(X₂−1), also Λ = M(1−1/X₂), 1 ≤ M ≤ b₂. Wegen W ≥ b₁ wächst G(·,b₁) schwach. Ist β ≥ b₁, dann G ≥ G(b₁,b₁) = b₁(1/X₁−1) + ln X₁ ≥ 0. Sei β < b₁.

*(i) ω ≤ b₂/X₂.* Aus (b₂−ω)(β−M) = (b₂−M)(b₂/X₂−ω) ≥ 0 folgt b₁ > β ≥ M. Es ist b·f(β,b) = −(b−b₂)(b−b°)/X₂ mit b° = X₂ωβ/b₂ ≤ β < b₁. Also f(β,b₁) ≥ 0. Sei β' die Nullstelle von f(·,b₁). Dann β ≥ β', und es genügt G(β',b₁) ≥ 0. Wie in Lemma 2 (mit r, A von dort), jetzt mit b = b₁ ≥ M, ist v₀ = 1/X₂+Λ/b−1 ≤ 0. Aus (b−ω)v = bv₀ folgt v ≤ v₀, also (1−b)v ≥ (1−b)v₀ und G ≥ (1−b+A)v₀ + b(1/r−1) + ln r. Es ist −v₀/(X₂−1) = (b−M)/(X₂b) ≤ b−1, also Av₀ ≥ −(1−r)(b−1), und b(1/r−1) + ln r ≥ (b−1)(1−r)/r. Also G ≥ 0.

*(ii) ω > b₂/X₂.* Dann 1−ω < (X₂−b₂)/X₂ ≤ (X₂−1)/X₂, also W ≤ 1 + (1−X₁)/X₂ ≤ 2−X₁. Ferner f(1,b₂) ≤ (1−1/b₂) + (1−b₂/X₂) − Λ ≤ ln b₂ + ln(X₂/b₂) − Λ = 0, also β ≥ 1. Damit

```
G(β,b₁) ≥ G(1,b₁) ≥ −(2−X₁)(1−1/b₁) + b₁/X₁ − 1 + ln X₁ ≥ −(2−X₁)(1−1/b₁) + (b₁−1)/X₁ ≥ 0 ,
```

das letzte wegen 1−1/b₁ ≤ b₁−1 und X₁(2−X₁) ≤ 1. ∎

### 2.3 Beweis von Satz A, Fall β ≤ 1

Nach Lemma 1 (ii) ist am oberen Punkt b < β ≤ 1, w < 1, X > 1, a > 1. Index 2 hat der Punkt mit dem größeren b.

**A1: Oben ist Punkt 1.** Dann w₂ < w₁ < 1 und 1 < X₁ ≤ yX₂. Punkt 2 ist unten, also t₂X₂ ≤ w₂ < 1 und

```
φ₂(b₁) = w₂(1−y) + t₂(yX₂−1) − ln X₂ ≤ 1 − y + y − 1/X₂ − ln X₂ < 0 .
```

φ₂ fällt und b₁ < β, also φ₂(β) < 0.

**A2: Oben ist Punkt 2.** Sei ω = w₂ ∈ [0,1). Es ist ω ≤ t₂X₂ < b₂ (X₂ < a₂), t₂ < 1, b₁ < b₂ < β ≤ 1. Annahme φ₁(β) ≥ 0.

*X₁ < 1 ≤ w₁ und βX₁ < b₁.* Wäre X₁ ≥ 1, dann a₁ > 1 > b₁ und t₁X₁ < 1. Für X₁ > 1 gibt (V2) φ₁(b₁) < 0, mit β > b₁ also φ₁(β) < 0. Für X₁ = 1 ist φ₁(β) = (w₁−t₁)(1−β/b₁) < 0, denn nach (1) ist w₁ > 1 > t₁. Also X₁ < 1, nach (W2) w₁ ≥ 1, nach (V3) φ₁(b₁/X₁) < 0, also β < b₁/X₁.

*W ≤ w₁:* Nach (1) ist w₁−1 ≥ µ(1−X₁) und 1−ω ≤ µ(X₂−1).

*Schranke für β.* Aus tX/b = 1−η(1−t) folgt

```
φ₂(β) = f(β,b₂) − η(1−t₂)(β − b₂/X₂) .                                                                (5)
```

Also φ₂(β*) = −η(1−t₂)(β*−b₂/X₂). Nach (4) und Λ ≥ 1−1/X₂ ≥ b₂(1−1/X₂) ist β*−b₂/X₂ ≥ Λ. φ₂ hat die Steigung (t₂X₂−ω)/b₂ ≥ 0, und φ₂(β) ≥ 0. Mit (1−t₂)b₂ = t₂(a₂−b₂) heißt das (t₂X₂−ω)(β−β*) ≥ ηt₂(a₂−b₂)Λ > 0, und wegen t₂X₂−ω ≤ t₂(X₂−ω)

```
(X₂−ω)(β−β*) ≥ η(a₂−b₂)Λ > 0 .                                                                       (6)
```

*Punkt 1:* Mit W ≤ w₁ und β > b₁ ist

```
−φ₁(β) ≥ G(β,b₁) + (t₁ − b₁/X₁)(1 − βX₁/b₁) .                                                          (7)
```

Nach Lemma 3 ist G(β,b₁) ≥ (W−b₁)(β−β*)/b₁ > 0. Ist a₁ ≤ b₁, dann X₁ ≥ a₁, t₁ ≥ b₁/X₁, also φ₁(β) < 0. Widerspruch. Ist a₁ > b₁, dann b₁ < X₁ und es genügt

```
(W−b₁)(β−β*) > η(a₁−b₁)(b₁/a₁)(b₁/X₁ − β) .                                                            (8)
```

Links: W−b₁ ≥ W−X₁ = (1−X₁)(X₂−ω)/(X₂−1), mit (6) also ≥ η(a₂−b₂)·Λ(1−X₁)/(X₂−1). Rechts: a₁−b₁ ≤ y(a₂−b₂), b₁/a₁ ≤ 1, β ≥ b₂/X₂+Λ, also ≤ η(a₂−b₂)·P mit P = y(b₁/X₁ − b₂/X₂ − Λ) = (b₁/X₁)(y − X₁/X₂) − yΛ. Ist y ≤ X₁/X₂ oder Λ ≥ 1, dann P ≤ 0. Sonst P ≤ y(1−Λ) − X₁/X₂ ≤ 1−Λ−X₁/X₂, und

```
Λ(1−X₁)/(X₂−1) − (1−Λ−X₁/X₂) = (1−X₁)[ΛX₂/(X₂−1) − 1] + X₁[Λ + 1/X₂ − 1] > 0 .
```

Also gilt (8), φ₁(β) < 0, Widerspruch.

### 2.4 Beweis von Satz A, Fall β ≥ 1

Nach Lemma 1 (i) ist am unteren Punkt 1 ≤ β < b, w > 1, X < 1, a < 1.

**B1: Unten ist Punkt 2.** Dann w₁ > w₂ > 1, X₁ ≤ yX₂ < 1, nach (V3) φ₁(b₁/X₁) < 0. φ₁ wächst und b₁/X₁ ≥ b₂/X₂ > b₂ > β. Also φ₁(β) < 0.

**B2: Unten ist Punkt 1.** Also 1 ≤ β < b₁ < b₂, X₁ < 1, a₁ < 1 < b₁. Annahme φ₂(β) ≥ 0. Sei ω = w₂.

*X₂ > 1.* Wäre X₂ ≤ 1, dann a₂ < 1 < b₂ und t₂X₂ > 1. Für X₂ < 1 gibt (V2) φ₂(b₂) < 0, und φ₂ wächst. Für X₂ = 1 ist φ₂(β) = (ω−t₂)(1−β/b₂) < 0, denn nach (1) ist ω < 1 < t₂.
Nach (1) ist also ω < 1. Aus φ₂(b₂) ≥ 0 folgt t₂(X₂−1) ≥ Λ, also t₂X₂ ≥ 1 > ω. Nach (V3) ist φ₂(b₂/X₂) < 0, also β > b₂/X₂, und y = b₁/b₂ > 1/X₂.

*b₂(X₂−1) ≥ X₂Λ:* Ist t₂ ≤ 1, dann t₂X₂ = b₂(θ+ηt₂) ≤ b₂. Ist t₂ > 1, dann b₂ > X₂ und X₂−1 ≥ Λ.

*w₁ < W:* Nach (1) ist w₁−1 < µ(1−X₁) und 1−ω > µ(X₂−1). Weil X₁ > a₁ ist, ist t₁ > b₁/X₁, und W > w₁ ≥ t₁X₁ > b₁. Wegen β < b₁ gilt (7) auch hier, sogar mit >, und βX₁ < b₁. Lemma 4 gibt G(β*,b₁) ≥ 0, und G(·,b₁) wächst. Nach (4) ist β* ≥ b₂/X₂.

*t₂ ≤ 1:* Nach (5) ist φ₂(β*) ≤ 0 ≤ φ₂(β), und φ₂ hat positive Steigung, also β ≥ β*. Nach (7) φ₁(β) < 0. Widerspruch.

*t₂ > 1:* Nach (5) ist β ≥ β*−Δ mit Δ = ηt₂(b₂−a₂)(β*−b₂/X₂)/(t₂X₂−ω) ≥ 0. Nach (7) genügt (t₁−b₁/X₁)(b₁−βX₁) ≥ (W−b₁)Δ.
Links: t₁−b₁/X₁ = ηt₁(b₁−a₁)/X₁, t₁ ≥ t₂, b₁−a₁ ≥ y(b₂−a₂), b₁−βX₁ ≥ b₁(1−X₁) ≥ X₁(1−X₁), y ≥ 1/X₂. Also links ≥ ηt₂(b₂−a₂)(1−X₁)/X₂.
Rechts: W−b₁ ≤ W−1 = (1−ω)(1−X₁)/(X₂−1). Weil b₂ > X₂ ist, ist nach (4) β*−b₂/X₂ ≤ [ΛX₂ − ω(X₂−1)]/(X₂−ω) ≤ X₂−1. Und (1−ω)/(t₂X₂−ω) ≤ (1−ω)/(X₂−ω) ≤ 1/X₂. Also rechts ≤ dasselbe. Widerspruch. ∎

## 3. Ein stetiges β

> **Satz B.** *Es gibt ein stetiges β: ℝ → [0, 1/η], so dass an jedem Punkt φ(β(Q)) ≤ 0 ist, mit Gleichheit nur in **1**.*

**Kompaktheit.** Sei R > 0. *Die Menge C_R aller (a, b, β) mit a, b > 0, w ≥ 0, |Q| ≤ R, β ∈ [0,1/η], φ(β) ≥ 0 ist kompakt.* Wegen w ≥ 0 sind a, b beschränkt und w ≤ w₀ := 1/z*. Zu zeigen ist, dass b auf C_R eine positive untere Schranke hat, dann auch a = e^Q b^k. Dann ist C_R abgeschlossen in einem Quader, auf dem alles stetig ist. φ ist affin in β, also ist φ(0) ≥ 0 oder φ(1/η) ≥ 0. Für b → 0 geht beides nicht, gleichmäßig in |Q| ≤ R:

```
φ(0) = w − t − ln X ≤ w₀ − e^{−R}b^{1−k} − ln(ηb) → −∞ ,
φ(1/η) = w − w/(ηb) + θ/η − ln X ≤ w₀ − 1/(ηb) + θ/η − ln(ηb) → −∞      (w ≥ 1, sobald a, b ≤ 1).
```

**Zulässige β.** Sei Z(q) die Menge der β ∈ [0,1/η] mit φ(β) < 0 auf der ganzen Kurve q. Z(q) ist konvex. Ist β₀ ∈ Z(q₀), dann β₀ ∈ Z(q) für alle q nahe q₀. Denn {(Q,β)} über C_R ist als stetiges Bild einer kompakten Menge abgeschlossen.

**Z(q) ≠ ∅ für q ≠ 0, und nahe bei 1 für q nahe 0.** Sei I = [β₀, β₁] ⊂ [0,1/η], und auf der Kurve q ≠ 0 habe kein unterer Punkt φ(β₁) ≥ 0 und kein oberer φ(β₀) ≥ 0. Sei P ⊂ I die Menge der β mit φ(β) ≥ 0 an einem unteren Punkt der Kurve, P' dasselbe mit oberen Punkten. Beide sind abgeschlossen (Kompaktheit), β₁ ∉ P, β₀ ∉ P', und P ∩ P' = ∅ nach Satz A. Ist I ganz von P ∪ P' überdeckt, ist β₀ ∈ P und β₁ ∈ P', und I zerfiele in zwei nicht leere abgeschlossene Teile. Widerspruch. Also Z(q) ∩ I ≠ ∅.

- *I = [0, 1/η]* geht für jedes q ≠ 0. Ein oberer Punkt mit φ(0) ≥ 0 hätte nach Lemma 1 b < 0. Ein unterer mit φ(1/η) ≥ 0 hätte nach Lemma 1 b > 1/η, also X > 1, aber auch X < 1.
- *I = [1−ε, 1+ε]* (ε klein, so dass I ⊂ [0,1/η]) geht für 0 < |q| < r(ε) mit einem r(ε) > 0. Ein unterer Punkt mit φ(1+ε) ≥ 0 hat φ(1) ≥ 0 und nach Lemma 1 b > 1+ε. Ein oberer mit φ(1−ε) ≥ 0 hat φ(1) ≥ 0 und b < 1−ε. Die Menge der Punkte mit φ(1) ≥ 0, |Q| ≤ 1, |b−1| ≥ ε ist kompakt, und Q hat darauf keine Nullstelle. Denn auf der Kurve Q = 0, also a = b^k, haben a−1 und b−1 dasselbe Vorzeichen und w−1 das umgekehrte, nach (V1) ist φ(1) < 0 außer in **1**. Also ist |Q| darauf ≥ r(ε) > 0.

**Auswahl.** Für q ≠ 0 sei d(q) = inf{|β−1| : β ∈ Z(q)} und d̂(s) = sup{d(q) : 0 < |q| ≤ s}. d̂ wächst, und nach dem zweiten Punkt geht d̂(s) → 0 für s → 0. Sei T(q) = {β ∈ Z(q) : |β−1| ≤ d̂(2|q|) + |q|}, eine konvexe Menge. Zu q₀ ≠ 0 gibt es β₀ ∈ Z(q₀) mit |β₀−1| ≤ d̂(|q₀|) + |q₀|/2. Für q nahe q₀ ist |q| ≥ |q₀|/2, also β₀ ∈ T(q). Eine Familie konvexer Mengen mit dieser Eigenschaft hat eine stetige Auswahl (Zerlegung der Eins; in Mathlib `exists_continuous_forall_mem_convex_of_local_const`). Das gibt β stetig auf ℝ∖{0} mit β(q) ∈ T(q). Mit β(0) = 1 ist β auch in 0 stetig. Für q ≠ 0 ist φ(β(q)) < 0 auf der ganzen Kurve. Auf der Kurve 0 ist φ(1) < 0 außer in **1**. ∎

## 4. Die Ljapunow-Funktion des Zustands

Sei K(Q) = σp*∫₀^Q β und

```
U(x,p) = x + p − ρ ln x + K(Q) ,       Q = ln(x/x*) − k ln(p/p*) .
```

> **Lemma 5.** *Entlang jeder Lösung der drei Differentialgleichungen mit x, p > 0 und beliebigem messbarem, lokal beschränktem F gilt fast überall*
> ```
> U' = J* ln(S/ρ) − J + ρF − D(x,p) ,      D = −J*·φ(β(Q)) .                                           (9)
> ```
> *D ist stetig auf {x, p > 0, x+p ≤ 1}, D ≥ 0, und D = 0 nur im Gleichgewicht.*

*Beweis.* K ist stetig differenzierbar, die Kettenregel also harmlos. In Q' hebt sich F auf: Q' = δp/x + δk − kcz/p. Und (x+p−ρ ln x)' = −J + ρF + cz − ρδp/x. Mit J* = cz* = ρF*, δp* = F*x* und κ = σp*β ist cz = J*w, ρδp/x = J*t, κδp/x = J*βηt, κδk = J*βθ, κkcz/p = J*βw/b. Nach (2) ist die Summe J*(φ(β) + ln X). Der Rest ist Satz B. ∎

*U ist nach unten beschränkt:* 0 ≤ K' ≤ σp*/η = ρ. Für Q ≥ 0 ist K ≥ 0 und U ≥ 0. Für Q < 0 ist K ≥ ρQ, also U ≥ −ρ ln x* − ρk ln(p/p*) ≥ ρk ln p*.

(9) hat dieselbe Gestalt wie (4) in `../schutzverlauf-sirs-lean/BEWEIS.md` (kurz [E]).

## 5. Von der Ungleichung zum Einpendeln

**Voraussetzungen.** λ̄ ≥ 0 ist messbar mit λ̄(u) ≤ Ce^{−cu}, R0 = ∫λ̄ > 1. F₀ ≥ 0 ist messbar, beschränkt, **integrierbar**, mit F₀ → 0 und nicht fast überall null. (Integrierbar steht nicht in [S]. Ohne das kann ∫r in (10) unendlich sein.) Der Start x, p, z ≥ 0 ist beliebig. Bezeichnungen: g = λ̄/R0, Γ(u) = ∫_u^∞ g, h(r) = r − J* ln r, N = F/R0 = ρF.

**(i) Vorbereitung.** F ist beschränkt, F ≤ M: Aus J = z' + cz und 0 ≤ z ≤ 1 folgt ∫_0^t e^{−c(t−s)}J(s)ds ≤ 1. S hat ab jedem τ > 0 eine positive untere Schranke: (x+p)' = c(1−x−p) − J ≥ c − (c+M)(x+p), und S ≥ σ(x+p). Damit gilt [E] 5 (iv) wörtlich: Ab einer Zeit t₁ ist F > 0 und −ln F(t) ≤ C₁ + C₂t. Danach ist auch z > 0 (z' ≥ J−cz), dann p > 0, dann x > 0.

**(ii) Bilanz.** [E] (5) bis (7) benutzen vom Zustand nur (9), S ≤ 1 und (i). Mit µ(t) = ∫_0^{t−t₁} g, e(t) = N(t) − ∫_{t₁}^t g(t−s)J(s)ds und r = e + J*(1−µ)(1+|ln N|) wie dort ist r integrierbar (e ≤ ρF₀ + const·e^{−c(t−t₁)}, daher die Voraussetzung an F₀), und

```
U(t) + V(t) + ∫_{t₁}^t D ds ≤ U(t₁) + ∫_{t₁}^t r ds ≤ B ,      V(t) = ∫_{t₁}^t Γ(t−s)h(J(s))ds .          (10)
```

V ist nach unten beschränkt, weil h es ist und ∫Γ < ∞.

**(iii) Untere Schranken.** In [E] folgen sie aus der Schranke für U. Hier reicht U nicht, weil K(Q) die Größe −ρ ln x aufheben kann. Stattdessen benutze ich V: Nach (10) ist V(t) ≤ B₁ für alle t ≥ t₁. Sei Y(t) = ∫_{t₁}^t Γ(t−s)J(s)ds und ζ ∈ (0,1]. Aus ln J ≤ ln ζ + J/ζ − 1 folgt für t ≥ t₁+1, mit µ₀ = ∫_0^1 Γ > 0 (Γ ist stetig, Γ(0) = 1),

```
B₁ ≥ V(t) ≥ J*µ₀(1 − ln ζ) − J*Y(t)/ζ .
```

Wählt man ζ so klein, dass µ₀(1−ln ζ) ≥ 1 + B₁/J* ist, folgt Y(t) ≥ ζ. Nun ist Γ(u) ≤ C'e^{−cu} mit demselben c, und z(t) ≥ ∫_{t₁}^t e^{−c(t−s)}J(s)ds ≥ Y(t)/C'. Also ist z ab t₁+1 über einer positiven Konstante. Aus p' ≥ cz − (δ+M)p folgt dasselbe für p, aus x' ≥ δp − Mx für x, jeweils ab einer späteren Zeit t₂.

**(iv) Zustand.** Ab t₂ liegt (x,p) in einer kompakten Teilmenge von {x, p > 0, x+p ≤ 1}, x und p sind Lipschitz-stetig, und nach (10) ist ∫D beschränkt. D ist dort stetig, ≥ 0 und nur im Gleichgewicht null. Wie in [E] 4 folgt (x,p) → (x*,p*), also z → z*, S → ρ.

**(v) Ansteckungskraft.** Wie in [E] 4, letzter Absatz, mit z' = SA + SF₀ − cz statt y'. Also F → F*. ∎

**Gleichgewicht.** Höchstens eines und mindestens eines: 1 = ρ(δ+F)/(δ+σF) + ρF/c hat für 0 < ρ < 1 genau eine Lösung F > 0, weil die rechte Seite streng wächst (σ < 1) und von ρ nach ∞ läuft.

**Genau ein Verlauf.** Wie in [E] 5 (vi): (x,p,z,F) löst Volterra-Gleichungen mit beschränkten Kernen und nach Abschneiden Lipschitz-stetiger rechter Seite. Abgeschnitten wird F durch min(max(F,0),M), x und p durch min(max(·,0),1) in den Ansteckungszahlen xF und σpF. Dann bleiben z, p, x ≥ 0 (in dieser Reihenfolge), und nach (i) ist F ≤ M, das Abschneiden ändert also nichts.

## 6. Netz

Satz A, B und Lemma 5 gelten für jeden Zustrom F, also für jede Stadt mit eigenen c_i, δ_i, σ_i. Die Gewichte und die Bilanz über alle Städte sind die aus `../schutzverlauf-sirs-netz-lean/BEWEIS.md`. Neu ist wieder nur (iii): Der Speicherterm ist dort eine Summe mit positiven Gewichten über Paare i, j mit R_ij > 0. Jeder Summand ist nach unten beschränkt, also auch jeder nach oben. Jede Stadt j kommt vor, weil (R_ij) irreduzibel ist. Ausgeführt ist das in `../schutzverlauf-zwei-schritte-netz-lean/BEWEIS.md`.

## 7. Rechnung

`python3 check.py`, Gleitkomma, also Hinweis und kein Beleg. Ausgabe: `results.txt`. Geprüft sind Lemma 2 bis 4, Satz A in der Form l < u, die Schranken nahe q = 0 und (9) mit D ≥ 0 entlang von Verläufen mit sprunghaftem F. Kontrollen, die scheitern müssen, sind dabei.

## 8. Zuordnung zu den Lean-Dateien

Alle in `lean/SIRS/PartialProtection/`.

| Hier | Datei | Satz |
|---|---|---|
| (1), (2), (V1) bis (V3), Lemma 1 | `Inequality.lean` | `phi`, `Pt`, `Pt.phi_one`, `Pt.phi_b`, `Pt.phi_b_div`, `Pt.of_lower`, `Pt.of_upper` |
| Lemma 2 bis 4 | `Auxiliary.lean` | `aux_nonneg`, `aux_nonneg_of_le`, `aux_nonneg_of_one_lt` |
| 2.3 und B1 | `Pair.lean` | `not_both_of_upper_lower`, `not_both_of_lower_upper_of_le` |
| B2 und Satz A | `NotBoth.lean` | `not_both_of_lower_upper_of_ge`, `not_both` |
| Satz B | `Selection.lean` | `exists_choice` |
| Lemma 5 und Schranke für U | `Energy.lean` | `Level`, `Level.exists_energy` |
| Genau ein Verlauf | `Existence.lean` | `exists_regular`, `IsCourse.eqOn` |
| 5 (ii) bis (iv) | `Core.lean` | `store_eq`, `city_tendsto`, `state_tendsto` |
| 5 (i), (v) | `Convergence.lean` | `Regular.exists_S_lower`, `Regular.state`, `Regular.force` |
| Gleichgewicht, Hauptsatz | `Main.lean` | `endemicLevel`, `settling` |

Abweichungen: `state_tendsto` ist gleich für endlich viele Städte mit Gewichten formuliert (Abschnitt 6), für eine Bevölkerung wird es auf eine Stadt angewandt. h ist dort r − J* ln(r/J*), das ändert nur Konstanten. Beim Abschneiden werden die beiden Ansteckungszahlen xF und σpF als Unbekannte genommen. Wiederverwendet werden Hilfssätze aus `SIRS/InfectionAge/` und `SIRS/InfectionNetwork/Core.lean`.
