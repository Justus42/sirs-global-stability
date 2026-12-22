# Mehrere Immunstufen: Wo liegt die Grenze?

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweise von Hand, nicht in Lean. Ein Prüfer hat den Stand `b35d0ca` gelesen und Satz 1 bis 4
bestätigt (`pruefungen/pr-047.md`). Seine Befunde sind danach eingearbeitet, die Sätze sind unverändert. Diese Änderungen hat er nicht gelesen.
Für eine Stadt ist die Grenze zwischen zwei und drei Stufen seit 1981 **bekannt**. Ob der Satz für Netze neu ist, ist **nicht** geklärt (Abschnitt 7).

## 1. Antwort

Modell wie in `ZIEL.md`, aber die Immunität geht über m Stufen nacheinander verloren: z_1 → … → z_m → x. T ist die mittlere Dauer der
Immunität, 1/γ die mittlere Dauer der Ansteckung.

| Fall | Ergebnis |
|---|---|
| m = 2, beliebig viele Städte, alle Raten verschieden | **Jeder infizierte Start läuft ins Gleichgewicht**, sobald R0 > 1. Explizite Funktion V (Satz 1) |
| m = 3, eine Stadt | **Kann instabil sein.** Exaktes Beispiel β = 152, γ = 133, δ = 1, 1, 1 mit R0 = 8/7 (Satz 2). Fast kein infizierter Start läuft dort in ein Gleichgewicht |
| m ≥ 3, genaue Grenze für eine Stadt | Es gibt eine Zahl Θ_m. Für γT < Θ_m ist jede Stadt stabil, sogar global. Für jedes γT > Θ_m gibt es instabile Beispiele. **Θ_3 = 324**, Θ_4 = 2048/27 ≈ 75,9, Θ_10 ≈ 12,6 (Satz 3 und Zusatz). Für feste Dauer der Immunität liegt die Grenze bei ≈ 4,60 (zweiter Zusatz) |
| m ≥ 3, Netze | Gilt γ_i T_i < Θ_m in jeder Stadt, ist das Gleichgewicht in **jedem** Netz lokal stabil (Satz 4). Global: offen |
| Kann das Netz allein Instabilität erzeugen? | Für m = 2 nein (Satz 4). **Für m = 3 ja, schon bei zwei Städten:** exaktes Beispiel, in dem jede Stadt für sich stabil ist (Abschnitt 5) |

**Zwei Stufen sind also die Grenze:** Mit zwei Stufen gilt der Hauptsatz ohne Zusatzbedingung, mit drei Stufen ist er falsch.

Größenordnung: Bei drei Stufen muss die Immunität im Mittel mehr als 324-mal so lang dauern wie die Ansteckung. Bei 5 Tagen Ansteckung sind das rund
4,4 Jahre. Instabil ist es dann nur in einem Fenster von R0 nahe 1, etwa 1,08 bis 1,16 bei γT = 400 (`results/threshold.txt`, numerisch).

## 2. Modell und Bezeichnungen

```
y_i' = x_i f_i − γ_i y_i,   f_i = Σ_j W_ij y_j          x_i + y_i + Σ_k z_ik = 1
z_i1' = γ_i y_i − δ_i1 z_i1,   z_ik' = δ_i,k−1 z_i,k−1 − δ_ik z_ik
```

W ≥ 0 irreduzibel (n = 1: W > 0), alle γ_i, δ_ik > 0, je Stadt und Stufe beliebig verschieden. R0 = Spektralradius von diag(γ)^(-1) W.
T_i = Σ_k 1/δ_ik. „Infizierter Start“ heißt: alle Anteile ≥ 0, Summe 1, y(0) ≠ 0. `*` bezeichnet das endemische Gleichgewicht. G(q) = q − q* − q* ln(q/q*).

**Gleichgewicht.** Im Gleichgewicht ist x_i f_i = γ_i y_i und z_ik = γ_i y_i/δ_ik, also y_i = f_i/(γ_i + f_i(1 + γ_i T_i)) mit f = W y. Diese Abbildung
f ↦ W y(f) ist monoton, beschränkt und streng konkav im Sinn von y(rf) > r y(f) für 0 < r < 1. Ihre Ableitung in 0 ist W diag(γ)^(-1), mit Spektralradius R0. Für
R0 > 1 gibt es deshalb genau einen positiven Fixpunkt. Alle Anteile sind dort positiv.

**Positivität.** Nach einem infizierten Start sind für t > 0 alle Anteile positiv. Zuerst x: In jeder Stadt ist zu Beginn irgendein Anteil positiv. Jeder Anteil q erfüllt q' ≥ −Cq mit einer Konstante C, bleibt also
positiv, wenn er es einmal ist. Und er speist den nächsten in der Kette y → z_1 → … → z_m → x. Also ist x_i(t) > 0 für alle t > 0 in **jeder** Stadt, auch bei x_i(0) = 0. Dann y: Ist y_j > 0 und W_ij > 0, so ist
y_i' ≥ −γ_i y_i + x_i W_ij y_j, also y_i > 0 für alle späteren Zeiten. Weil W irreduzibel ist, erreicht das von der infizierten Stadt aus jede andere, sofort für alle t > 0. Zuletzt sind z_i1, …, z_im positiv, weil y_i sie speist.

## 3. Satz 1: zwei Stufen, beliebige Netze

**Satz 1.** Sei m = 2 und R0 > 1. Dann läuft jeder infizierte Start gegen das endemische Gleichgewicht, und dieses ist stabil.

Je Stadt sei X = x*, Y = y*, Z1 = z_1*, Z2 = z_2*, M = Z1 + Z2. Die Funktion ist

```
V = Σ_i c_i [ M/(Y+M) · G(x) + G(y) + Y Z1/M · G(z_1) + Z1 · G(z_2) ]_i .
```

c_i > 0 sind so gewählt, dass β_ij = c_i x_i* W_ij y_j* gleiche Zeilen- und Spaltensummen hat (wie im Hauptsatz). Für δ_2 → ∞ (Z2 → 0) bleibt die Form
der Funktion für eine Stufe, nur mit kleinerem Gewicht bei x.

### 3.1 Rückführung auf eine Ungleichung in einer Stadt

Der Index i fehlt. Schreibe s = x/X, v = y/Y, u1 = z_1/Z1, u = z_2/Z2, φ = f/f*, ρ = φ/v und N = 1 − X = Y + M, θ = Y/N, λ = M/N (θ + λ = 1). Im Gleichgewicht sind
alle Flüsse gleich γY. Also ist, mit der Zeit in Einheiten 1/γ,

```
X s' = Y(u − sφ)    v' = sφ − v    Z1 u1' = Y(v − u1)    Z2 u' = Y(u1 − u) .
```

Sei V_i = Y·U der Beitrag der Stadt ohne c_i. Ausrechnen gibt (symbolisch geprüft, `two_stage_proof.py`, step 1)

```
U' = (φ − ln φ) − (v − ln v) + [ 1 + ln ρ − ρ c ] + λ(1 − 1/s)u − Z1(1 − 1/u)(u − u1) − (Y Z1/M)(1 − 1/u1)(u1 − v) ,
c = 1 + (s − 1)(1 − θv) .
```

*c > 0:* Für θv ≤ 1 klar, denn c = s(1 − θv) + θv. Für t = θv > 1 folgt aus Xs + Yv ≤ 1, dass s ≤ (1 − tN)/(1 − N) ist. Das ist kleiner als
t/(t − 1), weil t²N − 2tN + 1 > 0 (Diskriminante 4N² − 4N < 0). Daraus folgt c = t − s(t − 1) > 0.

Wegen 1 + ln ρ − ρc ≤ −ln c gilt **U' ≤ (φ − ln φ) − (v − ln v) − F** mit

```
F = ln c − λ(1 − 1/s)u + Z1(1 − 1/u)(u − u1) + (Y Z1/M)(1 − 1/u1)(u1 − v) .
```

Beim Summieren über die Städte trägt i das Gewicht c_i γ_i Y_i = Σ_j β_ij. Es ist φ_i = Σ_j w_ij v_j mit w_ij = W_ij y_j*/f_i*, Σ_j w_ij = 1. Da r − ln r
konvex ist, gilt φ_i − ln φ_i ≤ Σ_j w_ij (v_j − ln v_j), und wegen gleicher Zeilen- und Spaltensummen heben sich diese Terme gegen −(v − ln v) auf. Es bleibt

```
V' ≤ − Σ_i c_i γ_i Y_i F_i .
```

**Zu zeigen ist nur noch (P): F ≥ 0 für alle positiven Anteile mit Summe 1, und F = 0 nur bei s = v = u1 = u = 1.**

*Daraus folgt Satz 1:* V ist auf den positiven Zuständen stetig und positiv außer im Gleichgewicht, und wächst über alle Grenzen, sobald irgendein Anteil gegen 0
geht. Nach Abschnitt 2 ist der Zustand für t > 0 positiv. Danach bleibt er in einer kompakten Menge {V ≤ C} im Inneren. Dort fällt V streng außer im
Gleichgewicht. Nach Ljapunow ist das Gleichgewicht stabil, und jeder dieser Starts läuft hinein. ∎

### 3.2 Neue Variablen

```
ζ = Z1/M ∈ (0,1)    t = θv    p = λu1    y = λu    A = t + ζp + (1 − ζ)y    q = 1 − 1/s < 1    D = 1 − (1 − q)A
S = t + y    σ = S − 1    k = 1 − t    L = ∫_t^1 dτ/(1 − qτ)    ε = L − k
```

(y heißt ab hier λu, nicht mehr der Anteil der Infizierten.) Aus Xs + N A = 1 folgt **q = N D**. Wegen D − q = (1 − q)(1 − A) = D(1 − N) haben q, D und 1 − A **dasselbe Vorzeichen**. Weiter ist
c = (1 − qt)/(1 − q), also ln c = qL (und 1 − qt > 0). Einsetzen gibt F = N g mit

```
g = E + D(L − y) ,    E = ζ [ y − 1 − t − 2p + p/λ + λ(p/y + t/p) ]          (step 2)
```

Nach dem arithmetisch-geometrischen Mittel ist **E ≥ ζ B(p)** mit B(p) = y − 1 − t − 2p + 2√(t + p²/y). Mit k + σ = y wird B(p) = σ − 2(t + p) + 2√(t + p²/y).

### 3.3 Zwei Hilfssätze

Hier ist 0 < t < 1, y > 0. Es ist B(k) = y + t − 3 + 2√(t + k²/y).

**Hilfssatz 1.** Sei σ ≠ 0 und p > 0, mit p ≤ k falls σ > 0 und p ≥ k falls σ < 0. Dann ist B(p)/|y − p| ≥ B(k)/|σ|.

*Beweis.* Sei Ψ(p) = B'(p)(y − p) + B(p). Dann ist (B/(y − p))' = Ψ/(y − p)² und Ψ' = B''(p)(y − p), und B ist konvex. Für σ > 0 ist y > k ≥ p, also wächst Ψ bis p = k.
Für σ < 0 ist y < k ≤ p, also fällt Ψ ab p = k. In beiden Fällen genügt Ψ(k) ≤ 0: Dann ist B/|y − p| im ersten Fall fallend, im zweiten wachsend, und bei p = k am kleinsten. Mit
w = √(t + k²/y) ist w² = 1 − kσ/y und Ψ(k) = −σ − 2 + 2/w. Es ist w² − 1/(1 + σ) = σ²t/((1 + σ)y) ≥ 0, und (2 + σ)² ≥ 4(1 + σ). Also w ≥ 2/(2 + σ), das heißt Ψ(k) ≤ 0. ∎

**Hilfssatz 2.** Für alle q < 1 gilt B(k) ≥ q(y − L), mit Gleichheit nur für q = 0 und y = k.

*Beweis.* R(q) = q(y − L) = qy + ln(1 − q) − ln(1 − qt) ist streng konkav, und R' durchläuft alle reellen Werte unterhalb von y (q → −∞) bis −∞ (q → 1). Das Maximum liegt also bei
y = k/((1 − q)(1 − qt)). Setze dort z = (1 − q)/(1 − qt) und n = 1 − tz. Dann ist n = k/(1 − qt) > 0, y(1 − q) = n, k²/y = k³z/n², und
max R = y − n + ln z. Mit Q = t + k³z/n² ist zu zeigen: 2√Q ≥ 2 − t(1 − z) + ln z.

Es ist √Q ≥ 1 + ½ ln Q. Also genügt Q ≥ z e^{t(z−1)}. Wegen t(z − 1) < 1 und e^r ≤ 1/(1 − r) genügt **Q(n + t) ≥ z**. Multipliziert mit t n² und mit tz = 1 − n heißt das

```
(n + t)( t² n² + k³(1 − n) ) − (1 − n) n²  =  (n − k)² ( (1 + t²) n + k t )  ≥ 0 .          (step 5)
```

Gleichheit verlangt n = k, also z = 1, q = 0, y = k. ∎

### 3.4 Beweis von (P)

Halte t, p, y, λ, q fest und betrachte g als Funktion von ζ ∈ [0,1], mit A und D wie oben definiert. **g ist linear in ζ.** Das gegebene ζ liegt in (0,1) und in der Menge
I = {ζ ∈ [0,1] : q(1 − A) ≥ 0}.

**Sei zuerst q ≠ 0.** Dann ist am gegebenen ζ sogar q(1 − A) > 0. Also ist I ein Intervall, und ζ liegt in seinem Inneren. Es genügt: g > 0 am linken Ende von I und g ≥ 0 am rechten.
Jedes Ende ist von einem der Typen (a) ζ = 0, (b) ζ = 1, (c) A = 1. Links kommen nur (a) und (c) vor.

**(a) ζ = 0.** E = 0 und A = S. Wegen D − q = (1 − q)(1 − S) hat D das Vorzeichen von q und ist nicht 0. Für q > 0 ist S ≤ 1, also t < 1 und L > 1 − t ≥ y. Für q < 0 ist S ≥ 1. Dann ist
L < 1 − t ≤ y, falls t < 1, und L ≤ 0 < y, falls t ≥ 1. In allen Fällen g = D(L − y) > 0.

**(c) A = 1.** Dann ist t < 1, D = q und σ = ζ(y − p).
- Ist σ = 0, so ist y = k, und ζ = 0 oder p = y = k. In beiden Fällen E ≥ 0, denn B(k) = 0 bei y = k. Weiter ist q(L − k) > 0. Also g > 0.
- Ist σ ≠ 0, so ist |y − p| ≥ |σ|, wobei y − p das Vorzeichen von σ hat. Das ist die Voraussetzung von Hilfssatz 1. Er gibt E ≥ ζB(p) = |σ| B(p)/|y − p| ≥ B(k). Hilfssatz 2 gibt g ≥ B(k) + q(L − y) > 0.

**(b) ζ = 1** und A = ψ := t + p ≠ 1, also q(1 − ψ) > 0. Es ist D = (1 − ψ) + qψ und L − y = ε − σ. Damit

```
g ≥ ψ(σ − 2) + 2√(t + p²/y) + (1 − ψ)ε + qψ(ε − σ) .                                        (*)
t + p²/y = ψ²/S + (ty/S)(1 − p/y)²                                                          (step 4)
σ − 2 + 2/√S = S + 2/√S − 3 ≥ 0      (arithmetisch-geometrisches Mittel)                    (**)
```

*Fall t < 1.* Hier hat ε das Vorzeichen von q, also (1 − ψ)ε ≥ 0.
- Ist qσ ≤ qε, so sind alle Teile von (*) zusammen ≥ 0 wegen (step 4) und (**).
- Ist qσ > qε, so hat σ das Vorzeichen von q. Für q > 0 ist p < k < y, für q < 0 ist p > k > y. In beiden Fällen ist |1 − p/y|/ψ = |y − p|/(y(t + p)) mindestens so groß wie bei p = k:
  Der Ausdruck fällt in p für p < y und wächst für p > y. Nach (step 4) ist also √(t + p²/y)/ψ ≥ √(t + k²/y). Damit g/ψ ≥ σ − 2 + 2√(t + k²/y) + q(ε − σ) = B(k) + q(L − y) ≥ 0
  nach Hilfssatz 2.

*Fall t ≥ 1.* Dann ist ψ > 1, q < 0. Setze r = −q. Es ist D(L − y) = (ψ − 1 + rψ)( y + ∫_1^t dτ/(1 + rτ) ). Für 1 ≤ τ ≤ t < ψ ist (ψ − 1 + rψ)/(1 + rτ) monoton in r und liegt zwischen ψ − 1 und
ψ/τ ≥ 1, ist also mindestens min(ψ − 1, 1).
- ψ ≤ 2: D(L − y) ≥ (ψ − 1)(y + t − 1) = (ψ − 1)σ, also g ≥ ψ(σ − 2) + 2√(t + p²/y) ≥ 0 nach (step 4) und (**).
- ψ > 2: D(L − y) ≥ (ψ − 1)y + t − 1. Zusammen mit B(p) = y + t − 1 − 2ψ + 2√(t + p²/y) und ψ = t + p, t ≥ 1 folgt
  g ≥ ψy − 2p − 2 + 2√(t + p²/y) ≥ (1 + p)y − 2(1 + p) + 2√(1 + p²/y) ≥ (1 + p)( y − 2 + 2/√(1 + y) ) ≥ 0. Dabei ist 1 + p²/y ≥ (1 + p)²/(1 + y) (Cauchy-Schwarz).

Damit ist g > 0 für q ≠ 0.

**Sei nun q = 0**, also s = 1. Dann ist D = 0, A = 1, g = E und t < 1. Für σ ≠ 0 geben die Hilfssätze wie in (c) E ≥ B(k) > 0. Für σ = 0 ist p = y (da ζ > 0), t + y = 1 und
E = ζ( y/λ + λ/y − 2 ) ≥ 0, mit Gleichheit nur für y = λ. Dann ist u = u1 = 1, t = θ, v = 1. ∎

## 4. Satz 2: drei Stufen, exaktes Gegenbeispiel

Eine Stadt, **β = 152, γ = 133, δ_1 = δ_2 = δ_3 = 1**. Gleichgewicht: x* = 2800/3200, y* = 1/3200, z_1* = z_2* = z_3* = 133/3200. R0 = 8/7. Das charakteristische Polynom der
Linearisierung (Koordinaten y, z_1, z_2, z_3) ist, mit 400 multipliziert,

```
400 λ⁴ + 1219 λ³ + 3784 λ² + 8038 λ + 7600 .
```

**Satz 2.** (i) Genau zwei der vier Eigenwerte haben positiven Realteil, die anderen zwei negativen. Das endemische Gleichgewicht ist instabil.
(ii) Die infizierten Starts, die gegen irgendein Gleichgewicht laufen, bilden eine Menge vom Maß null. Für fast jeden infizierten Start gilt also lim inf y(t) < lim sup y(t): Die Infektion schwankt dauerhaft.

*Beweis (i).* Mit a1 = 1219/400, a2 = 3784/400, a3 = 8038/400, a4 = 7600/400 ist a1a2 − a3 > 0 und H = a1a2a3 − a3² − a1²a4 = −60230752/400³ < 0. Die Routh-Spalte hat genau zwei Vorzeichenwechsel
(`three_stages.py`, nur Brüche). Direkter Weg für „instabil“: Hätten alle Wurzeln Realteil ≤ 0, wäre das Polynom (λ² + aλ + b)(λ² + cλ + d) mit a, b, c, d ≥ 0, und dann

```
H = ac [ (b − d)² + (a + c)(ad + bc) ] ≥ 0 ,   Widerspruch.
```

*Beweis (ii).* Das Gleichgewicht ist hyperbolisch. Nach dem Satz von der stabilen Mannigfaltigkeit bilden die Starts, die nahe am Gleichgewicht bleiben und hineinlaufen, eine
zweidimensionale Fläche im vierdimensionalen Zustandsraum, also eine Nullmenge. Jeder Start, der hineinläuft, liegt nach endlicher ganzer Zeit auf ihr. Urbilder von
Nullmengen unter dem Fluss sind Nullmengen, und abzählbare Vereinigungen auch. Das krankheitsfreie Gleichgewicht erreicht kein infizierter Start, weil dort y'/y → β − γ > 0 gilt. Mehr Gleichgewichte
gibt es nicht. Würde y(t) gegen einen Wert laufen, liefen auch z_1, z_2, z_3 und x gegen Werte, also der Zustand gegen ein Gleichgewicht. ∎

**Was damit gezeigt ist und was nicht**

- Gezeigt: Instabilität, und dauerhaftes Schwanken für fast alle Starts.
- **Nicht** gezeigt: dass die Schwankung periodisch ist, dass es einen anziehenden Zyklus gibt, oder dass ein bestimmter einzelner Start nicht konvergiert.
- Simulation (`results/simulate.txt`, nur Hinweis): Start mit 1 % Infizierten, nach 900 bis 1.000 Zeiteinheiten schwankt y zwischen dem 0,14- und 3,2-Fachen von y*. Mit zwei Stufen und gleichem T ist die Schwankung dann verschwunden.

## 5. Welche Eigenschaft der Immunitätsdauer entscheidet

P(t) sei der Anteil, der t Zeiteinheiten nach der Genesung noch immun ist, P̂(λ) = ∫_0^∞ P e^{−λt} dt. In einer Stadt genügt w = y − y* der Gleichung
(ln y)' = −β( w + γ P∗w ) + abklingender Rest (∗ = Faltung). Die Eigenwerte mit Realteil ≥ 0 lösen

```
λ + F(1 + γP̂(λ)) = 0 ,    F = βy* = (β − γ)/(1 + γT) .                                      (E)
```

**Entscheidend ist, wie negativ Re P̂(iω) = ∫_0^∞ P(t) cos(ωt) dt werden kann, gemessen an 1/γ.** Ist dieser Wert nie negativ („positiv definit“), gibt es keine Instabilität. Ein scharfes Ende der
Immunität (fast alle verlieren sie zur gleichen Zeit) macht ihn negativ, eine breite Streuung nicht. Für jede konvexe Kurve P ist er ≥ 0 (bekannter Satz von Pólya), etwa für jede Mischung von Exponentialverteilungen.
Zwei Stufen sind nicht konvex und trotzdem noch positiv definit.

Bei m Stufen ist Re P̂(iω) = (1/ω) Π_k cos α_k · sin(Σ_k α_k) mit α_k = arctan(ω/δ_k) ∈ (0, π/2). Für m ≤ 2 bleibt die Winkelsumme unter π, für m ≥ 3 übersteigt sie π bei großem ω. **Daher kommt die Zahl drei.**

**Satz 3 (eine Stadt, m ≥ 3).** Sei Θ_m = min über a mit sin(ma) < 0, 0 < a < π/2, von m tan a / ( cos^m a · (−sin ma) ).
1. Ist γT < Θ_m, dann läuft für jedes β > γ jeder infizierte Start ins endemische Gleichgewicht. Für m ≤ 2 gilt das ohne Bedingung.
2. Ist γT > Θ_m, dann gibt es Stufenraten (gleiche) und ein β > γ, für die das Gleichgewicht instabil ist.
3. Θ_3 = 324.
4. Zu **jeder** Wahl von mindestens drei Stufenraten gibt es γ und β mit instabilem Gleichgewicht.

*Beweis.* **Gleiche Stufen sind am schlechtesten:** Es ist T = Σ tan α_k/ω, also −Re P̂(iω)/T = Π cos α_k · (−sin Σα_k)/Σ tan α_k. Bei fester Winkelsumme mit negativem Sinus ist das
am größten, wenn alle α_k gleich sind, denn ln cos ist konkav und tan konvex. Also ist −γ Re P̂(iω) ≤ γT/Θ_m, mit Gleichheit für gleiche Stufen und passendes ω.

*Zu 1.* Nach Voraussetzung ist 1 + γ Re P̂(iω) ≥ η > 0 für alle ω. Multipliziere die Gleichung mit w = y − y* und integriere bis zur Zeit τ. Links steht G(y(τ)) − G(y(0)) mit G(y) ≥ 0. Mit Parseval (w nach τ durch 0
ersetzt) ist β∫(w² + γ w·P∗w) ≥ βη∫w². Der Rest ist integrierbar und w beschränkt. Also ist ∫_0^∞ w² endlich. Da w' beschränkt ist, folgt w → 0, dann laufen alle z_k und x gegen ihre Werte.

*Zu 2 und 4.* Sei Re P̂(iω) < 0 und γ > 1/(−Re P̂(iω)). Für e ≥ 0 ist Im P̂(e + iω) < 0, weil P(t)e^{−et} streng fällt. Setze χ(e) = 1 + γ Re P̂(e + iω) + eγ|Im P̂(e + iω)|/ω. Es ist χ(0) < 0 und χ(e) → 1 für e → ∞.
Also gibt es e > 0 mit χ(e) = 0. Mit F = ω/(γ|Im P̂(e + iω)|) ist dann λ = e + iω eine Lösung von (E), und β = γ + F(1 + γT) gibt genau dieses F.

*Zu 3.* Für δ = (1,1,1) ist Re P̂(iω) = (3 − ω²)/(1 + ω²)³, am kleinsten bei ω² = 5 mit Wert −1/108. T = 3, also Θ_3 = 3·108. ∎

**Zusatz (vier Stufen).** Θ_4 = 2048/27: Für vier gleiche Stufen mit Rate 1 ist Re P̂(iω) = 4(1 − ω²)/(1 + ω²)⁴, am kleinsten bei ω² = 5/3 mit Wert −27/512, und T = 4.

**Zusatz (feste Dauer, eine Stadt).** Alle verlieren die Immunität genau nach der Zeit T, also P = 1 bis T und P = 0 danach. Dann ist Re P̂(iω) = sin(ωT)/ω, und die Grenze ist 1/max(−sin(a)/a) ≈ 4,6033 (Zahl numerisch).
Die Beweise von Teil 1 und 2 benutzen von P nur, dass es integrierbar ist und fällt, und gelten mit diesem P genauso: Für γT unter der Grenze läuft jeder infizierte Start ins Gleichgewicht, für γT darüber gibt es ein β, bei dem (E) eine Lösung mit positivem Realteil hat.
Das setzt voraus, dass auch die anfangs Immunen ihre Immunität nach spätestens T verlieren.

**Satz 4 (Netze, lokal).** Ist in jeder Stadt 1 + γ_i Re P̂_i(iω) > 0 für alle ω, dann ist das endemische Gleichgewicht für **jedes** Netz W lokal stabil. Das gilt für m ≤ 2 immer, für m ≥ 3 wenn γ_i T_i < Θ_m in jeder Stadt. Die Stufenzahl darf je Stadt verschieden sein.

*Beweis.* Sei λ ein Eigenwert mit Re λ ≥ 0. Elimination der z und x gibt [λ + γ_i + f_i*(1 + γ_i P̂_i(λ))] ŷ_i = x_i* Σ_j W_ij ŷ_j, und ŷ ≠ 0. Re P̂_i ist harmonisch in der rechten Halbebene und geht im Unendlichen gegen 0. Also gilt
1 + γ_i Re P̂_i(λ) > 0 auch dort, und die Klammer hat Betrag > γ_i. Für die Stadt mit größtem |ŷ_i|/y_i* =: r ist die rechte Seite höchstens r x_i* Σ_j W_ij y_j* = γ_i |ŷ_i|. Widerspruch. ∎

**Netz als Auslöser.** Außerhalb der Bedingung von Satz 4 kann das Netz allein Instabilität erzeugen, und zwar schon bei zwei Städten.

*Exaktes Beispiel, Quelle: Prüfer, `pruefungen/pr-047.md`, Befund 1.* γ = 200 und δ = (1,1,1) in beiden Städten, W = (w1 w1; w2 w2) mit w1 = 104 und w2 = 134909316480/1143300031 ≈ 118. Jede Stadt verteilt ihre Kontakte also je zur Hälfte
auf beide Städte.

| | R0 | Eigenwerte mit positivem Realteil |
|---|---|---|
| Stadt 1 allein, mit allen ihren Kontakten (β = 2 w1) | 1,04 | 0 |
| Stadt 2 allein, mit allen ihren Kontakten (β = 2 w2) | ≈ 1,18 | 0 |
| beide gekoppelt | ≈ 1,11 | **2** |
| beide gekoppelt, aber zwei Stufen mit gleichem T | ≈ 1,11 | 0 |

`two_cities.py` bestätigt alle vier Zeilen in exakten Brüchen. Das Programm ist ohne Blick in den Code des Prüfers geschrieben und zählt anders (Routh-Schema statt Sturm-Kette). Das gekoppelte Gleichgewicht ist also instabil. „Allein“ heißt hier: Die Stadt behält alle
ihre Kontakte bei sich. Schneidet man die Verbindung nur durch, halbieren sich die Kontakte, R0 fällt unter 1, und die Infektion stirbt aus. Der Grund für die Instabilität: Bei γ = 200 ist eine einzelne Stadt nur in einem Fenster von R0 instabil (numerisch), und die Mischung schiebt das gemeinsame R0 zwischen die beiden Einzelwerte, in dieses Fenster hinein. Zu Satz 4 passt das, denn hier ist γT = 600 > 324. Selten scheint es nicht zu sein: Auf dem Raster des Prüfers waren 188 von
1.128 Paaren je für sich stabiler Städte zusammen instabil (Gleitkomma, nur Hinweis, von mir nicht nachgerechnet).

*Auch gleiche Städte können sich aufschaukeln* (`network.py ring`, **nur numerisch**): 200 gleiche Städte im gerichteten Ring, 2 % der Kontakte mit der nächsten Stadt, 98 % in der eigenen, γ = 1000, δ = (1,1,1). Das endemische Gleichgewicht hat eine Störung mit Wachstumsrate
0,0055. Eine einzelne Stadt, die **alle** Kontakte bei sich behält (R0 = 1,008), ist lokal stabil. Schneidet man die Verbindungen dagegen nur durch, bleiben 98 % der Kontakte, R0 sinkt auf 0,988, und die Infektion stirbt aus. Es geht auch mit weniger Städten: Der Prüfer
fand einen Ring aus 60 (γ = 1000, R0 = 1,0082, 0,073 % Austausch, Rate 0,00011, von mir nachgerechnet) und bei seiner Suche die kürzesten bei etwa 50.

## 6. Nachgerechnet

| Datei | Inhalt | Ergebnis |
|---|---|---|
| `two_stage_proof.py` | Identitäten symbolisch, Hilfssätze und Fall (b) an je 2 Mio. Zufallspunkten, F an 1.000 Gleichgewichten mit je 10.000 Zuständen | keine Verletzung. Kontrolle mit falschen Gewichten: 195 von 200 verletzt |
| `network.py v` | V' direkt aus den Differentialgleichungen, 400 Netze mit 1 bis 6 Städten, je 200 Zustände | keine Verletzung |
| `network.py search` | gezielte Suche nach instabilen Gleichgewichten, m = 2 und Kontrolle m = 3, 4 | m = 2: nichts. m = 3 und 4: gefunden |
| `three_stages.py` | Satz 2 (i) in exakten Brüchen, dazu zwei weitere instabile und zwei stabile Beispiele | wie behauptet |
| `two_cities.py` | zwei Städte, allein stabil und gekoppelt instabil, exakte Brüche | wie vom Prüfer angegeben |
| `threshold.py` | Θ_m, Vergleich mit ungleichen Stufen, Fenster für R0 | wie behauptet |

Alles mit `sh run_all.sh` in etwa einer Minute. Die Numerik stammt von derselben Sitzung wie die Beweise. Eigene Rechnungen des Prüfers: `pruefungen/code/pr-047/`.

## 7. Was bekannt ist

Stand der Literaturprüfung vom 22.12.2026, Einzelheiten in `literatur/2026-12-22_kernergebnisse.md`, Abschnitt 2:

> Für eine Stadt ist bekannt, dass das endemische Gleichgewicht bei einer oder zwei Immunstufen global stabil ist und dass ab drei Stufen Schwingungen möglich sind (Hethcote, Stech, van den Driessche 1981; Stech, Williams 1981;
> Thieme, van den Driessche 1999). Wir zeigen, dass zwei Stufen auch auf jedem stark zusammenhängenden Netz mit beliebigen Raten genügen, und geben eine Lyapunov-Funktion an.

**Die beiden Arbeiten von 1981 sind nur aus zweiter Hand bekannt**, über andere Arbeiten. Im Original hat sie hier niemand gelesen.

| Aussage hier | Stand |
|---|---|
| Satz 1, eine Stadt | **bekannt** nach der Einleitung von Thieme und van den Driessche (S. 3) und nach dem Kriterium, das sie Stech und Williams 1981 zuschreiben. Ihr Theorem 6.1 behandelt den Fall **mit** Geburten (μ > 0), unser Fall folgt daraus nicht |
| Satz 1, Netze (ohne Geburten und Todesfälle) | nichts gefunden. An der Grenze zwischen zwei und drei Stufen **könnte nur das neu sein**, dazu die Funktion V. Kein Nachweis von Neuheit |
| Satz 2, drei Stufen | Phänomen **bekannt seit 1981**. Unser Beispiel mit ganzen Zahlen bestätigt es |
| Satz 3 | **im Kern bekannt:** Teil 1 ist Theorem 2.1 bei Stech und Williams, Teil 2 im Wesentlichen ihr Theorem 3.1. Der Wert Θ_3 = 324 stand in keiner gesehenen Quelle, folgt aber direkt aus ihrer Bedingung |
| Satz 4 | in einer kurzen früheren Suche nichts gefunden, in der neuen Notiz nicht eigens behandelt |
| Zwei-Städte-Beispiel (Abschnitt 5) | nicht geklärt. Brauer, van den Driessche, Wang 2008 ([doi](https://doi.org/10.1016/j.mbs.2008.05.001)) behandeln Schwingungen bei verbundenen Orten, davon ist nur der Titel bekannt |

**Nur von einer Sitzung gelesen, als ausgelesener Text der Autorenfassung (mit Zeichenfehlern, nicht das PDF, nicht die Druckfassung):**
- Thieme, van den Driessche 1999, „Global stability in cyclic epidemic models with disease fatalities“, Fields Inst. Commun. 21, 459–472 ([doi](https://doi.org/10.1090/fic/021/38),
  [Autorenfassung](https://math.la.asu.edu/~thieme/rev17f.pdf)): eine Stadt. Die Einleitung nennt die globale Stabilität für eine und zwei Stufen als bekannt (S. 3). Theorem 6.1 (S. 15) beweist sie für zwei Stufen mit Geburten und Tod
  in jeder Stufe, ohne weitere Bedingung an die Raten. Geburten sind dabei vorausgesetzt (μ > 0).

**Im Original gelesen (arXiv):**
- Gonçalves, Abramson, Gomes, [arXiv 0912.1250](https://arxiv.org/abs/0912.1250): eine Stadt, Gamma-verteilte Dauern, gleiche Art von charakteristischer Gleichung, Schwingungen. Dort steht, jeder Formparameter der Immunität
  über 1 könne Schwingungen erlauben. Das passt nur zu Satz 3, wenn auch die Ansteckungsdauer nicht exponentiell ist (Formparameter 2 ist unser m = 2). Der Prüfer hat den Volltext nachgesehen und stützt diese Lesart.
- Nevermann, Gros, [arXiv 2411.02146](https://arxiv.org/abs/2411.02146): eine Stadt, Einfluss der Verteilung der Immunitätsdauer auf Schwingungen, auch Erlang.
- Scarabel, Coldwell, Cassidy, [arXiv 2511.09196](https://arxiv.org/abs/2511.09196): eine Stadt, mehrere Dauerzustände nebeneinander sind möglich.
- Gatti, Como, [arXiv 2604.21065](https://arxiv.org/abs/2604.21065): Netz mit einer Stufe, Quelle der Vermutung.

**Nicht im Original zugänglich, nur aus Zusammenfassungen und Zitaten (Lücke):**
- Hethcote, Stech, van den Driessche 1981, SIAM J. Appl. Math. 40, 1–9 ([doi](https://doi.org/10.1137/0140001)): unser Modell mit einer Stadt. Ab drei Stufen können Schwingungen entstehen, bei einer und zwei Stufen ist das Gleichgewicht lokal stabil. Auch eine feste Immunitätsdauer kann periodische Lösungen erzeugen.
- Stech, Williams 1981, J. Math. Biol. 11, 95–103 ([doi](https://doi.org/10.1007/BF00275827)): eine Stadt, Bedingung an die Verteilung der Immunitätsdauer, unter der das Gleichgewicht global stabil ist (Theorem 2.1).
  Wird sie echt verletzt, gibt es eine Ansteckungsrate mit instabilem Gleichgewicht (Theorem 3.1). Wortlaut nach Thieme und van den Driessche. Der Beweis benutzt einen Satz von Londen, das Verfahren ist
  dasselbe wie in Satz 3. Dass die Bedingung bei zwei Stufen immer gilt und bei drei gleichen Stufen genau für γT > 324 verletzt ist, haben wir selbst ausgerechnet (Abschnitt 5, unabhängig davon auch der Literatur-Thread).

## 8. Schwache Stellen

1. **Abschnitt 3.4, Fall (b)** ist die fehleranfälligste Stelle: viele Vorzeichenfälle. Ein Prüfer sollte dort beginnen, danach Hilfssatz 1.
2. Satz 2 (ii) stützt sich auf den Satz von der stabilen Mannigfaltigkeit, Satz 3 (1) auf Parseval und die Volterra-Form. Beide sind Standard, hier aber knapp geführt.
3. Θ_5 und größere Werte sowie die Fenster für R0 sind numerisch, nicht streng eingeschlossen.
4. Das Ring-Beispiel ist rein numerisch.
5. Offen: globale Konvergenz in Netzen mit m ≥ 3 und γ_iT_i < Θ_m. Für das Netz fehlt eine Funktion V, Satz 4 ist nur lokal.
6. Für Satz 2 (i) und das Zwei-Städte-Beispiel gibt es je zwei unabhängig geschriebene exakte Programme (hier und beim Prüfer). Satz 2 (ii) bleibt ein Handbeweis. Alles stammt vom selben Modell.
7. Das Modell hat keine Geburten, keine Latenz und exponentielle Ansteckungsdauer.

## 9. Einschätzung zu Lean

**Satz 2 (i):** leicht. Die Gleichung für H mit a, b, c, d ist ein `ring`-Schritt, der Rest sind Brüche. Zu formulieren wäre „das Polynom hat eine Wurzel mit positivem Realteil“ oder gleich „die Matrix hat einen solchen Eigenwert“.
**Satz 2 (ii):** schwer, die stabile Mannigfaltigkeit und Maßaussagen über Flüsse fehlen in Mathlib vermutlich (nicht nachgesehen). Leichter wäre „nicht stabil“ mit einer quadratischen Form.

**Satz 1:** machbar. Das Gerüst „V fällt streng, also Konvergenz“ gibt es im Repo für eine Stufe. Hinzu kommen eine weitere Variable je Stadt und die Ungleichung (P). Sie braucht nur ln, Wurzel und Monotonie in einer Variablen.
Das Integral L lässt sich durch (ln(1 − qt) − ln(1 − q))/q ersetzen. Am meisten Arbeit machen Hilfssatz 1 (Ableitungen) und die Fallunterscheidung in 3.4.

**Satz 4:** mittel. Das Maximumprinzip in der Halbebene lässt sich für m = 2 durch direkte Rechnung ersetzen. Folgt für m = 2 ohnehin nahezu aus Satz 1.
