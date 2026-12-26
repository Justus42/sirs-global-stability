# Die fehlende Ungleichung (∗) ist im Allgemeinen falsch, und eine Dauerwelle neben stabilem Gleichgewicht

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweise, kein Lean, von einer anderen Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-346.md`, ihre Befunde sind eingearbeitet), von keinem Mathematiker. Bezeichnungen und Vorgeschichte: `../schutzverlauf-klasse/SATZ.md` (dort (∗), Vermutung A, Satz 1 bis 6, hier zitiert als [Q]). Kurzfassung in Alltagssprache: `BERICHT.md`.

Modell für eine Bevölkerung, ganz-oder-gar-nicht: F = λ̄∗J, J = SF, S = 1 − P∗J, P(t) = P(ζ > t), T = Eζ < ∞, R0 = ∫λ̄. ⟨·⟩ ist der Mittelwert über eine Periode.

```
(∗)   ⟨J/S⟩ · exp⟨ln S⟩ ≥ ⟨J⟩   für alle J ≥ 0 mit S = 1 − P∗J > 0 .
```

## 1. Aussagen

| | Aussage | Status |
|---|---|---|
| **Satz 1** | Es gibt Verteilungen von ζ mit endlichem Mittel und Re P̂(iω) ≥ 0 für alle ω, für die (∗) verletzt ist | behauptet, von zwei anderen Sitzungen unabhängig mit strenger Fehlerkontrolle nachgerechnet (`../schutzkurven-ungleichung/`, `../../pruefungen/pr-346.md`) |
| **Satz 2** | Für die Familie aus Abschnitt 2 mit w = 1/16 und δ ≤ e^{−R}, R ≥ 10⁴, gibt es ein zulässiges, stetiges λ̄ mit beschränktem Träger und ein R0 > 1, zu denen eine **nicht konstante periodische Lösung** mit S, F > 0 gehört, obwohl das Gleichgewicht nach [Q] Satz 4 lokal stabil ist | behauptet |
| **Folgerung** | **(b) ⇒ (a) gilt nicht mehr, wenn man beliebige Anfangszustände zulässt**, also auch Menschen, die nicht mehr ansteckend, aber noch geschützt sind. **Vermutung A im Wortlaut bleibt offen:** [Q] legt die Fassung K2 fest, und die behält 4.1(iii) aus [F], am Anfang also nur ganz Empfängliche und gerade Infizierte | behauptet |
| **Satz 3** | Ist P konvex (die Dichte von ζ steigt nie), dann gilt (∗) für gleiche scharfe Stöße in gleichem Abstand | behauptet |
| **offen** | (∗) für konvexe P und beliebiges J, (∗) für das gewöhnliche SIRS, Vermutung A für praktisch vorkommende Schutzdauern | |

**Größenordnung.** Die Beispiele sind mathematisch, nicht medizinisch. In Satz 2 ist R ≥ 10⁴ und T mindestens von der Größe exp(exp(R)), und R0 = R(∫s+T)/2 ist entsprechend riesig. In den Rechnungen reichen kleinere Werte, T bleibt aber auch dort riesig (Abschnitt 5).

## 2. Die Schutzdauer

Sei 0 < q < 1, A = artanh q, 0 < w < 1, δ = 1/(1 + Aw).

- Mit Wahrscheinlichkeit 1−δ ist ζ = N + Y. N ist ungerade mit P(N = n) = qⁿ/(nA), Y unabhängig davon mit der Dreiecksdichte tri_w auf [−w, w].
- Mit Wahrscheinlichkeit δ ist ζ exponentiell mit Rate π.

E N = sinh(2A)/(2A) < ∞. Wegen des Exponentialteils ist P(t) > 0 für alle t.

**Lemma 1.** *Re P̂(iω) ≥ 0 für alle ω.* Beweis. Für ω > 0 ist ω·Re P̂(iω) = E sin(ωζ). Aus artanh(qe^{iω}) folgt Σ_{n ungerade} qⁿ sin(nω)/n = ½·arctan(2q sin ω/(1−q²)), nie kleiner als −π/4 und ≥ 0 auf (0, π). Y hat die charakteristische Funktion sinc²(ωw/2) ≥ 0, sinc x = sin x/x. Zu zeigen ist also nur für ω ≥ π

```
(π/(4A))·sinc²(ωw/2) ≤ (δ/(1−δ))·πω/(π²+ω²) ,      δ/(1−δ) = 1/(Aw) .
```

Wegen sinc²x ≤ 1/x ist die linke Seite höchstens π/(2Aωw). Wegen ω ≥ π ist die rechte mindestens (1/(Aw))·π/(2ω). ∎

**Gefaltet auf Periode 2.** Sei f̃ die Dichte von ζ mod 2 auf dem Kreis 𝕋 = ℝ/2ℤ. Alle ungeraden Zahlen fallen auf 1, also

```
f̃(t) = (1−δ)·tri_w(t−1) + δ·e(t) ,   e(t) = πe^{−πt}/(1−e^{−2π}) auf [0, 2) .                          (1)
```

**Darauf beruht alles:** Für Verläufe mit Periode 2 zählt nur f̃. Mit q → 1 geht δ → 0 bei festem w, und jeder verliert den Schutz fast genau eine halbe Periode versetzt.

## 3. Satz 1

Ein scharfer Stoß der Masse η je Periode 2, zur Zeit 0. Nach dem Stoß ist S(t) = b + ηC(t), C(t) = ∫_0^t f̃, vor dem nächsten a = b + η. Im Stoß ist J = −S', also ⟨J/S⟩ = ½ln(a/b), ⟨J⟩ = (a−b)/2. (∗) hieße

```
Ψ := ln( ln(a/b)/(a−b) ) + ½∫_0^2 ln S ≥ 0 .
```

Bei festem Verhältnis b/η =: 1/k (jedes ist möglich: η = 1/(1/k + Σ_{j≥0}P(2j))) hängt Ψ nur von k und C ab. Für w → 0, Aw → ∞ geht C gegen die Stufe 1_{t>1}, und Ψ → ln(L⁻¹√(ab)) mit dem logarithmischen Mittel L = (a−b)/ln(a/b). Es ist √(ab) < L für a ≠ b. Also ist Ψ < 0 für kleines w und großes Aw. Ein genügend schmaler stetiger Stoß ändert Ψ beliebig wenig. ∎

Gerechnet (w = 0,2, `results/inequality_check.txt`): Ψ = −0,048 bei A = 100, −0,171 bei A = 200, kein Verstoß bei A = 60.

**Warum das nicht am Beweisweg allein liegt.** Zu einer Dauerwelle gehört nach [Q] (3) ⟨ln S⟩ ≤ −ln R0, mit ⟨J/S⟩ = R0⟨J⟩ also gerade die Verletzung von (∗). Verletzt P die Ungleichung, schließt sie Wellen also nicht mehr aus. Dass es sie gibt, zeigt Satz 2, aber nur für die dort genannte Familie. Anschaulich: Vor jedem Stoß ist S groß, und die Infektion würde dort von Runde zu Runde wachsen. In der ersten Hälfte jeder Periode ist aber fast niemand empfänglich. Dort stirbt sie viel stärker ab, als sie später wachsen kann.

## 4. Satz 2

### 4.1 Zurück auf den Kreis

Fest seien w = 1/16, k(σ) = 6σ(1−σ) auf [0,1], K(c) = ∫_0^c k, R ≥ 10⁴, μ = e^{−R}, und A so groß, dass δ ≤ e^{−R}. Zuletzt wird ε > 0 klein gewählt, abhängig von R (und w). Intervalle auf 𝕋 werden mit t ∈ ℝ geschrieben, t und t+2 sind derselbe Punkt.

**Reduziertes Problem.** Gesucht sind F ≥ 0 stetig auf 𝕋, s > 0 und c ∈ ℝ mit

```
s' = −j + f̃∗j ,   j = sF ,   ∫_𝕋 j = 1 ,   ∫_𝕋 F = R ,   F(t) = R∫_0^1 k(σ) j(t − ε(σ−c)) dσ .         (2)
```

**Lemma 2.** *Eine nicht konstante Lösung von (2) mit ε|c| < 1/2 und ε < 1/2 gibt Satz 2.* Sei P̃(t) = Σ_{n≥0}P(t+2n) auf [0,2). Es ist P̃' = δ_0 − f̃ im Sinn von Maßen auf 𝕋, also hat s + P̃∗j die Ableitung 0 und ist eine Konstante C > 0. Setze S = s/C, J = j/C. Dann S = 1 − P∗J, J = SF, F = λ̄∗J mit

```
R0 = R·C ,    λ̄(t) = (R0/ε)·k( (t−2)/ε + c ) .
```

λ̄ ≥ 0 ist stetig, von beschränkter Variation, mit Träger in (1, 3) und ∫λ̄ = R0. Dort ist P ≥ δe^{−3π} > 0, also λ̄ ≤ const·P, zulässig. Integration von s + P̃∗j = C über 𝕋 gibt 2C = ∫s + T. Aus S < 1 folgt ∫F = R0∫J < R0∫F, also R0 > 1. F > 0 folgt aus [Q] 4 (ii). ∎

**Lemma 3.** *Zu jedem stetigen F ≥ 0, F ≢ 0 auf 𝕋 gibt es genau ein s mit s' = −sF + f̃∗(sF), ∫sF = 1. Es ist s > 0, und j = sF hängt in L¹ stetig von F ab.*
Beweis. Betrachte S = 1 − P̃∗(SF) auf 𝕋. Das ist eine Fredholm-Gleichung. *Eindeutig:* Sei x = −P̃∗(xF). Dann x' = −xF + f̃∗(xF), also |x|' ≤ −|x|F + f̃∗(|x|F). Beide Seiten haben Integral 0, also gilt überall |f̃∗(xF)| = f̃∗|xF|. f̃ > 0 auf ganz 𝕋, also wechselt xF das Vorzeichen nicht. Ohne Einschränkung ist xF ≥ 0. Dann ist x = −P̃∗(xF) ≤ 0, also xF = 0 und x = 0. *Positiv:* Dasselbe Argument für S gibt, dass SF das Vorzeichen nicht wechselt. Wäre SF ≤ 0, dann S ≥ 1, also SF = 0, S = 1, F = 0, Widerspruch. Also SF ≥ 0, nicht null, und f̃∗(SF) > 0 überall. Wäre S(t) ≤ 0 irgendwo, dann im Minimum S' = −SF + f̃∗(SF) ≥ f̃∗(SF) > 0, Widerspruch. Jede Lösung s der homogenen Gleichung ist ein Vielfaches von S: s + P̃∗(sF) ist konstant = C. C = 0 gäbe s = 0. Stetigkeit: Der kompakte Operator x ↦ P̃∗(xF) hängt normstetig von F ab. ∎

### 4.2 Der Fixpunktsatz

𝒦 = {F ∈ C(𝕋): F ≥ 0, ∫F = R} ist konvex und abgeschlossen. „Lücke“ heißt {|t| ≥ 1/8}. Sei U = {F ∈ 𝒦: ∫_Lücke F < μ}, konvex und offen in 𝒦.

**Lage des Stoßes.** Für F ∈ Ū sei z ∈ (−1/8, 1/8) definiert durch ∫_{−1/2}^z F + z + 1/2 = 1. Die linke Seite steigt streng und ist bei −1/8 kleiner, bei 1/8 größer als 1. Also hängt z stetig von F ab, und

```
G0 := ∫_{−1/2}^z F = 1/2 − z ∈ [3/8, 5/8] .                                                            (3)
```

**Zusammenschieben.** Schreibe 𝕋 als (−5/4, 3/4]. Für τ ∈ [0,1] sei κ_τ(u) der Punkt des Intervalls [z − τ(z+5/4), z + τ(3/4−z)], der u am nächsten liegt, und j_τ das Bild des Maßes j[F]dt unter κ_τ. κ_τ ist monoton und schiebt alles auf z zu. j_1 = j, j_0 = δ_z.

**Abbildung.** Sei B(t) = R∫k(σ)j_τ(t−εσ)dσ und H_τ(F)(t) = B(t+v). Dabei ist v ∈ (−1, 1] so gewählt, dass ∫H_τ(F)e^{iπt}dt > 0 ist. Das geht, und v ist stetig: j hat nach (4) in der Lücke höchstens die Masse 2μ, und κ_τ schiebt keine Masse aus {|t| < 1/8} hinaus. Also hat ∫e^{iπt}dj_τ einen Realteil > 0,9, und mit seinem Winkel folgt

```
|v| ≤ 0,14 .                                                                                          (3a)
```

H: [0,1] × Ū → 𝒦 ist stetig und kompakt, weil B beschränkt und gleichmäßig Lipschitz ist (k ist es, j_τ hat Masse 1). H_0(F) ist die feste Kurve (R/ε)k(t/ε + const) nahe 0, hängt nicht von F ab und liegt in U. **Hat kein H_τ einen Fixpunkt auf ∂U, dann hat H_1 einen in U** (topologische Transversalität von Granas). Ein Fixpunkt von H_1 löst (2) mit c = v/ε. Er ist nicht konstant, denn die Lücke hat 7/8 der Länge, aber weniger als μ von R der Masse. **Satz 2 folgt also aus:**

> **Behauptung.** Für kleines ε gilt für jedes τ ∈ [0,1] und jeden Fixpunkt F = H_τ(F) ∈ Ū schon ∫_Lücke F < μ.

τ = 0 ist klar. Ab hier sei τ > 0 und F ein Fixpunkt, c = v/ε, also

```
F(t) = R∫_0^1 k(σ) j_τ(t − ε(σ−c)) dσ .     „Versatz“: ε(σ−c), von −εc bis ε(1−c).                       (2τ)
```

### 4.3 Schranken für s

- min s ≤ 1/R (aus ∫sF = 1, ∫F = R), und auf einem Umlauf kommt höchstens ∫f̃∗j = 1 dazu: **s ≤ 2.** In der Lücke hat j also höchstens Masse 2μ. (4)
- Rückkehr auf |t| ≤ 13/16: Aus {|u| < 1/8} führt der Dreiecksteil nur nach |t| > 1 − 1/8 − 1/16 = 13/16. Also ist ∫_{|t|≤13/16} f̃∗j ≤ θ0 := 2μ + δ ≤ 3e^{−R}. (5)
- Im Rest, [13/16, 19/16], kommt mindestens 1−θ0 dazu, und höchstens 2μ geht durch j ab: s(19/16) = s(−13/16) ≥ 1 − 5e^{−R}. (6)
- Auf [−13/16, 13/16]: s(−13/16)e^{−∫F} ≤ s(t) ≤ s(−13/16)e^{−∫F} + θ0, ∫ jeweils von −13/16 bis t. (7)
- Aus (3), (6), (7): j([−1/2, z]) ≥ (1−5e^{−R})e^{−μ}(1−e^{−3/8}) ≥ 0,3. κ_τ bildet [−1/2, z] in sich ab, also auch **j_τ([−1/2, z]) ≥ 0,3.** (8)

### 4.4 Schranke für c nach oben

Masse von j_τ in [−1/2, z] mit Versatz ≤ 0 (σ ≤ c) landet in [−1/2−0,14, z]. Dort hat F nach (3) höchstens die Masse 5/8 + μ. Also 0,3·R·K(c) ≤ 5/8 + μ, das heißt

```
K(c) ≤ 2,1/R ,  c ≤ c1 mit K(c1) = 2,1/R ,   0,7/R ≤ c1² ≤ 1,05/R                                       (9)
```

(K(c) = 3c² − 2c³ liegt für 0 ≤ c ≤ ½ zwischen 2c² und 3c²; c > 1 scheidet aus, weil dann K(c) = 1 ist.)

### 4.5 c < −1 ist unmöglich

Sei c < −1, h := ε(1−c) = ε + |v| ≤ 0,15. Jeder Versatz liegt in [h/2, h], alles wandert vorwärts. Nach (8) hat F auf [−1/2, z+h] mindestens Masse 0,3R, nach (7) also

```
s ≤ θ3 := 5e^{−0,3R}   auf [z+h, 13/16] .                                                             (10)
```

Sei β0 = ln(1/(2Rθ3)) = 0,3R − ln(10R), κ' = 2ln(8R) und g(t) = e^{β0(t−3/4)/h} für t ≤ 3/4, g(t) = e^{−κ'(t−3/4)/h} für t ≥ 3/4, auf [z, z+2]. Sei Φ = ∫_{z+h}^{z+2}gF. Setze (2τ) ein und verfolge jede Masse von u über κ_τ(u) zum Landepunkt t:

- u ∈ [z, z+h]: Landepunkt ≤ z+2h ≤ 3/4. Beitrag ≤ R·g(z+2h).
- u ∈ [z+h, 3/4]: κ_τ(u) ≤ u, Landepunkt ≤ u+h, dort g ≤ e^{β0}g(u). Beitrag ≤ Rθ3e^{β0}∫gF = ½∫gF über diese u.
- u ∈ [3/4, z+2): κ_τ schiebt nach rechts auf z+2 zu, Landepunkt ≥ u + h/2, dort g ≤ e^{−κ'/2}g(u) = g(u)/(8R). Mit s ≤ 2 Beitrag ≤ ¼∫gF.

Also Φ ≤ 2R·g(z+2h) ≤ 2R·e^{−0,325β0/h}. Andererseits liegt nach (3) auf [3/2, z+2] mindestens Masse 3/8, also Φ ≥ (3/8)e^{−1,4κ'/h}. Zusammen 0,325β0 ≤ 1,4κ' + h·ln(16R/3). Für R ≥ 10⁴ ist die linke Seite über 970, die rechte unter 35, und die linke wächst schneller. Widerspruch. **Also −1 ≤ c ≤ c1.**

### 4.6 Vor dem Stoß: Abfall nach hinten

Ab jetzt h := 2ε. Jeder Versatz liegt in [−εc1, h] ⊂ [−h, h], und (10) gilt weiter mit demselben Grund. Sei s1 = 1/40, t1' und t1 die ersten t ≥ 13/16 mit s(t) ≥ s1/2 und s(t) ≥ s1. Nach (6), (10) ist 13/16 < t1' < t1 < 19/16. Wegen s' ≤ sup f̃ ≤ 17 ist t1 − t1' ≥ 1/1360.

Für t ∈ [t1', z+2] ist s(t) ≥ (s1/2)·e^{−(μ+5/8)} ≥ 1/160. (Ab t1' kann s nur durch j sinken.)

Zerlege [t1', z+2] in Zellen I_i = [t1'+ih, t1'+(i+1)h], i = 0, …, n, die ganz darin liegen. D_i = ∫_{I_i}F für alle i ≥ −1.

```
D_i ≤ γ(D_{i−1} + D_i + D_{i+1} + D_{i+2}) ,   γ = 160/R ,   0 ≤ i ≤ n .                                  (11)
```

*Beweis.* κ_τ schiebt I_i nach rechts, höchstens bis zum linken Ende ᾱ = z + 2 − τ(z+5/4) des Intervalls, und nicht über z+2. *Fall 1:* ᾱ liegt höchstens h rechts von I_i. Dann bleibt das Bild in I_i ∪ I_{i+1}, und F hat nach (2τ) auf den vier Zellen mindestens die Masse R·j(I_i) ≥ (R/160)D_i. *Fall 2:* ᾱ liegt weiter rechts. Dann ist F = 0 auf I_i, denn j_τ ist auf (3/4, ᾱ) null, und F auf I_i holt nur von dort. ∎

Sei λ = 2√γ. Für R ≥ 10⁴ ist γ(λ + 1 + λ^{−1} + λ^{−2}) < 0,34 und λ ≤ 0,26. Dann ist

```
D_i ≤ λ^{i+1}D_{−1} + Rλ^{n+1−i} ,   −1 ≤ i ≤ n .                                                      (12)
```

*Beweis.* Die rechte Seite W_i erfüllt γ(W_{i−1}+W_i+W_{i+1}+W_{i+2}) < W_i, W_{−1} ≥ D_{−1}, W_{n+1}, W_{n+2} ≥ R. Wäre max D_i/W_i > 1, würde (11) an der Stelle des Maximums verletzt. ∎

### 4.7 Hinter dem Stoß und durch die Rückkehrphase

Sei κ = 1/c1 ≤ 1,2√R und 0 < β ≤ β0. Setze g(t) = e^{β(t−3/4)/h} für t ≤ 3/4 und g(t) = e^{−κ(t−3/4)/ε} für t ≥ 3/4. Für c ≤ c1 ist

```
∫k(σ)e^{−κ(σ−c)}dσ ≤ e·∫6σe^{−κσ}dσ = 6e·c1² ≤ 17,2/R .                                                 (13)
```

Sei wieder Φ = ∫_{z+h}^{z+2}gF. Beiträge nach Herkunft u:

- u ∈ [z, z+h]: ≤ R·g(z+2h). u ∈ [z+h, 3/4]: ≤ ½∫gF, beides wie in 4.5.
- u ∈ [3/4, z+2): κ_τ(u) ≥ u, und mit g(t) ≤ e^{−κ(t−3/4)/ε} für alle t und (13) ist das Mittel von g am Landepunkt ≤ (17,2/R)g(u). Für u ≤ t1 ist s ≤ s1, Beitrag ≤ 0,43∫gF. Für u ≥ t1 ist s ≤ 2, Beitrag ≤ 35∫_{t1}^{z+2}gF.
- κ_τ(u) ∈ [z+2, z+2+εc1] (rückwärts über z+2; u selbst darf weiter rechts liegen): ≤ R·e·g(z+2), weil j_τ insgesamt Masse 1 hat.

Also Φ ≤ 2R·g(z+2h) + 2eR·g(z+2) + 70∫_{t1}^{z+2}gF. Das letzte Integral schätzt (12) ab. Mit N = ⌊(t1−t1')/h⌋, g ≤ g(t1) und D_{−1} ≤ Φ/g(t1') ≤ Φ/g(t1) geben die Glieder λ^{i+1}D_{−1} mit i ≥ N zusammen höchstens λ^NΦ. Für kleines ε ist 70λ^N ≤ ½. Der Rest neben der letzten Zelle hat Masse ≤ R und g ≤ g(z+2−h) = e^{2κ}g(z+2). Es bleibt

```
Φ ≤ C_R·( g(z+2h) + g(z+2) + Σ_{i=N}^{n} g(max(t_i, t1))·λ^{n+1−i} ) ,    t_i = t1'+ih .                    (14)
```

C_R hängt nur von R ab. Mit Λ = ½ln(1/λ) > 0 ist jedes Glied der Summe höchstens C_R·exp(−[κ(t−3/4) + Λ(z+2−t)]/ε) mit einem t ∈ [t1, z+2].

### 4.8 Schluss

Sei a = 1/32. Die Masse von F außerhalb [z−a, z+a] geht für ε → 0 gegen 0, gleichmäßig in τ und F:

1. **[3/4, t1]:** höchstens Φ/g(t1), mit β = β0. Der erste Summand aus (14) gibt den Exponenten (1/ε)·(−½β0(3/4−z−2h) + κ(t1−3/4)) ≤ (1/ε)(−0,3β0 + 0,53√R) < 0. Die übrigen geben höchstens exp(−min(κ,Λ)(z+2−t1)/ε), und z+2−t1 ≥ 0,68. Es sind O(1/ε) Glieder. Alles geht exponentiell gegen 0. Dasselbe gilt für D_{−1}.
2. **[t1, z+2−a]:** nach (12) höchstens 2D_{−1} + C_R·λ^{a/h}.
3. **[z+a, 3/4]:** höchstens Φ/g(z+a), jetzt mit β = min(β0, κ, Λ). Der erste Summand gibt e^{−β(a−2h)/h}. Die übrigen sind höchstens (C_R/ε)·exp(−1,1·min(κ,Λ)/ε), und 1/g(z+a) ≤ e^{0,44β/ε}.

Damit ist auch z nahe 0: Aus ∫F e^{iπt} > 0 folgt ∫F sin(πt) = 0. Fast die ganze Masse liegt in [z−a, z+a], also ist |z| ≤ 1/20 für kleines ε. Wegen 1/20 + 1/32 < 1/8 enthält die Lücke nur Masse außerhalb [z−a, z+a], für kleines ε also weniger als μ. Das ist die Behauptung. ∎

### 4.9 Was das für Vermutung A heißt

Die Welle ist eine beschränkte positive Lösung auf ganz ℝ neben dem Gleichgewicht. Conjecture 4.2 aus [F] gilt für dieses (λ̄, ζ) also nicht. Startet man die Bevölkerung im Zustand der Welle zu einer Zeit t0, läuft sie nie ein, obwohl (b) gilt. In diesem Start sind Menschen, deren Ansteckung länger zurückliegt, die nicht mehr anstecken und noch geschützt sind. 4.1(iii) in [F] lässt am Anfang nur ganz Empfängliche und gerade Infizierte zu, deren Dauern außerdem verteilt sind wie bei frisch Infizierten. Dass auch ein solcher Start nicht einläuft, ist **nicht gezeigt**. Dafür müsste man wissen, dass die Welle andere Verläufe anzieht.

Unberührt sind Satz 1 bis 6 aus [Q]. (b) bleibt notwendig für „(∗) gilt“ und genau richtig für lokale Stabilität. Für das Einpendeln bei beliebigem Anfangszustand reicht (b) nicht.

## 5. Rechnungen

`run_all.sh`, wenige Sekunden, Gleitkomma. `wave_sim.c` rechnet das reduzierte Problem in der Zeit, mit gaußförmigem Versatz (Streuung 0,02) statt k.

| R | Aw (w = 0,1) | Ergebnis nach 1200 Perioden |
|---|---|---|
| 12 | 10⁶ | Welle, zwischen den Stößen unter 10⁻⁷⁰ des Mittelwerts. Steht noch nicht still: Dieses Minimum steigt von 10⁻⁷⁵ auf 10⁻⁷¹ |
| 4 | 10⁶, 10⁴ | Welle, unter 10⁻³⁵ des Mittelwerts, steht still |
| 4 | 1 (Kontrolle, δ = ½) | Der Stoß zerfließt langsam |

Der Start hat in allen vier Fällen überall einen Anteil von 10⁻⁶ gleichmäßig verteilter Infektionen. Einschränkung: Sehr lange geschützte Klassen behalten in dieser Zeit das Profil des Starts, die Rechnung sagt also nichts über noch viel längere Zeiten. Der Beweis benutzt sie nicht.

## 6. Satz 3: konvexe P, ein Stoß

P konvex, Stöße der Masse η im Abstand τ. Zwischen zwei Stößen ist S(t) = 1 − ηΣ_{j≥0}P(t+jτ) konkav und steigt von b auf a = b + ηP(0+). Sei zuerst P(0+) = 1. Also liegt S über der Sehne, und ⟨ln S⟩ ≥ (1/(a−b))∫_b^a ln x dx, der Logarithmus des identrischen Mittels. Das ist größer als das logarithmische Mittel L. Also ⟨J/S⟩·exp⟨ln S⟩ > (ln(a/b)/τ)·L = η/τ = ⟨J⟩. Ist P(0+) < 1, teilen sich ⟨J/S⟩ = ln(a/b)/(P(0+)τ) und ⟨J⟩ = (a−b)/(P(0+)τ) denselben Faktor, der sich kürzt. ∎

**Warum das für ungleiche Stöße nicht reicht.** S ist auch dann zwischen den Stößen konkav. Die Summe der Schranken hängt aber davon ab, wie sich die Abstände auf niedrige und hohe S verteilen. Man bräuchte zusätzlich, dass S in Zeiten mit niedrigem S schneller steigt, also ⟨J ln S⟩ ≤ ⟨J⟩⟨ln S⟩. Das ist falsch, sobald p(0+)·Eζ < 1 ist (p die Dichte von ζ), auch für P(t) = max(1−t, 0) (`../schutzkurven-ungleichung/SATZ.md`). Dieser Weg ist zu, (∗) selbst war dort nicht verletzt.

## 7. Schwache Stellen

1. **4.2:** Transversalität von Granas nur als Zitat. Gebraucht: 𝒦 konvex und abgeschlossen, U offen in 𝒦, H kompakt und auf ∂U ohne Fixpunkte, H_0 konstant in U.
2. **4.5 bis 4.7:** viele Fallunterscheidungen am Kreis, vor allem bei der Schnittstelle 3/4 und bei den Punktmassen von j_τ. Der Prüfer hat sie einzeln nachgerechnet und keinen Fehler gefunden.
3. Die Welle hat Versatz c und Periode 2 aus dem Fixpunktsatz. λ̄ ist also nicht vorher festgelegt, sondern bis auf eine kleine Verschiebung.
4. Stabilität der Welle ist nur gerechnet.
5. **Neuheit** nicht gesucht und nicht behauptet.
