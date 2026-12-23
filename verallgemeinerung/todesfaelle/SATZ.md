# Todesfälle durch die Krankheit: Läuft bei R0 > 1 jeder Verlauf ins Gleichgewicht?

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweise von Hand, nicht in Lean. Ein Prüfer (Claude Opus 5.6 in frischer Sitzung) hat sie am Stand `f71851d` gelesen und keinen
Fehler gefunden (`pruefungen/pr-057.md`). Seine fünf Hinweise sind danach eingearbeitet, diese Änderungen hat er nicht gelesen. Kein Mathematiker hat das gelesen. Neuheit ist **nicht** geprüft (Abschnitt 8). Rechnungen in Gleitkomma sind Hinweise, keine Belege. Das Gegenbeispiel ist exakt gerechnet.

## 1. Antwort

Infizierte sterben zusätzlich mit Rate d_i ≥ 0, die Stadtgröße N_i = x_i + y_i + z_i schwankt. Es kommt darauf an, woher neue Menschen kommen und wie Ansteckung zählt.

| Modell, beliebig viele Städte | Ansteckung nach Anzahl, x_i Σ W_ij y_j | Ansteckung nach Anteil, x_i Σ W_ij y_j/N_j |
|---|---|---|
| **Konstanter Zustrom Λ_i** | **Modell I. Ja, ohne Zusatzbedingung** (Satz 1), wenn Empfängliche nicht häufiger sterben als Infizierte oder Immune | **Modell C.** **Ja, ohne Zusatzbedingung,** bei gleicher natürlicher Sterberate für alle drei Gruppen einer Stadt. Lokal hier (Abschnitt 5), global in `verallgemeinerung/todesfaelle-anteil/SATZ.md` |
| **Geburten b_i N_i** | **Modell D. Nein:** Bei b_i > μ_i kann das einzige Gleichgewicht mit Infizierten instabil sein. Exaktes Beispiel mit zwei Städten. R0 ist hier nicht definiert (Abschnitt 6) | **Modell B, Anteile.** Genau ein Gleichgewicht, stabil gegen kleine Störungen, ohne Bedingung. **Global ja, falls d_i ≤ b_i** (Satz 2), nach `todesfaelle-anteil/SATZ.md`, Abschnitt 6, schon falls d_i i_i* ≤ b_i + min(b_i, δ_i(1 − i_i*)). Sonst für Netze offen, für eine Stadt nach der Literatur ohne Zusatzbedingung bekannt |

- Satz 1 erlaubt beliebig große d_i und **drei verschiedene Sterberaten** für Empfängliche, Infizierte und Immune, μ_1, μ_2, μ_3. Ist μ_1 ≤ min(μ_2, μ_3), gilt er ohne weitere Bedingung. Sonst
  verlangt er Bedingung (A) aus Abschnitt 2. Außerhalb von (A) ist das Gleichgewicht eindeutig und lokal stabil. Global ist die Frage für **eine** Stadt mit δ > 0 nach der Literatur bejaht (Tang, Teng, Abdurahman 2017, `literatur/2026-12-22_volltexte-li-tang.md`), für Netze nur unter Bedingung (B) aus `verallgemeinerung/ohne-ordnung/SATZ.md` (behauptet), sonst offen.
- **Warum Modell D scheitert:** Gibt es mehr Geburten als natürliche Todesfälle (b_i > μ_i), dann wächst dort jede Stadt ohne Infektion unbegrenzt, nur die Krankheit begrenzt sie. Stecken sich Menschen mehr bei der anderen Stadt an als in der eigenen, dann
  drückt die Stadt mit mehr Infizierten die andere immer weiter herunter und wächst selbst davon.
- **Nachtrag vom selben Tag:** Die Verweise auf `todesfaelle-anteil` in der Tabelle sind später dazugekommen. Status auch dort: behauptet, Prüfung in `pruefungen/pr-090.md`.
- d_i ≤ b_i in Satz 2 ist streng: Die Sterberate durch die Krankheit darf höchstens so groß sein wie die Geburtenrate. Hinweise auf ein Scheitern ohne die Bedingung fand ich nicht.

## 2. Modell I und Satz 1

```
x_i' = Λ_i − μ_i x_i + δ_i z_i − x_i Σ_j W_ij y_j          (Anzahlen, nicht Anteile)
y_i' = x_i Σ_j W_ij y_j − r_i y_i                          r = γ + d + μ
z_i' = γ_i y_i − e_i z_i                                   e = δ + μ + η
```

Die Sterberaten sind also μ_1 = μ (Empfängliche), μ_2 = μ + d (Infizierte), μ_3 = μ + η (Immune).

**Voraussetzungen:** Λ, γ, δ, μ_1, μ_2, μ_3 > 0, je Stadt verschieden, W ≥ 0 irreduzibel (bei einer Stadt W > 0), und in jeder Stadt

```
(A)   γ + d > 0 ,   δ + η > 0 ,   (γ + d)(δ + η) ≥ γδ .
```

**Für d, η ≥ 0, also μ_1 ≤ min(μ_2, μ_3), gilt (A) immer.** (A) erlaubt auch negative d oder η: Sterben die Infizierten seltener als die Empfänglichen, müssen die Immunen entsprechend häufiger sterben, und umgekehrt. R0 ist der Spektralradius der Matrix (Λ_i/μ_i) W_ij/r_j.

**Satz 1.** Ist R0 > 1, dann gibt es genau ein Gleichgewicht mit Infizierten, und jeder Verlauf mit nichtnegativem Start und mindestens einem Infizierten läuft dorthin.
Es ist auch stabil gegen kleine Störungen.

**Zusatz ohne (A).** Für beliebige positive Sterberaten gibt es bei R0 > 1 genau ein Gleichgewicht mit Infizierten, und es ist stabil gegen kleine Störungen.

**Bezeichnungen.** `*` ist das Gleichgewicht, G(a) = a − a* − a* ln(a/a*), h(ρ) = ρ − 1 − ln ρ ≥ 0, J* = r y*. Der Stadtindex fehlt, wo nur eine Stadt vorkommt.

```
p = x/x*    v = y/y*    u = z/z*    S = x + y + (1 + d/γ) z    n = S/S*
g = γ x*/z*     T = g + γ + d + e     θ = g/T     φ = (γ + d)/T     m = μ/T     ε = ((γ + d)(δ + η) − γδ)/T²     q = γδ/(r e) < 1
```

S ist so gewählt, dass S' nur von S und z abhängt. (A) heißt genau: φ > 0, 1 + d/γ > 0, δ + η > 0 und ε ≥ 0. Weil re = (γ + μ_2)(δ + μ_3) > γδ ist, gilt q < 1 auch ohne (A). Nachrechnen ergibt

```
n = θp + φu + (e/T) v ,     u' = −T[(1 − θ)u + θp − n] ,     n' = −T[m(n − 1) + ε(u − 1)] .                      (1)
```

**Die Funktion.** c > 0 ist wie im Hauptsatz so gewählt, dass β_ij = c_i x_i* W_ij y_j* gleiche Zeilen- und Spaltensummen hat. In Städten mit ε > 0 sei σ = φ/ε und

```
k(u) = u ln u − u + 1
f(u) = k(u) für 1 ≤ u ≤ e^σ ,   f(u) = σu − e^σ + 1 für u ≥ e^σ              also f' = min(ln u, σ)
Φ = (1/ε)[ n − 1 − ln(n − εf(u)) ]                  für u ≥ 1
Φ = (1/ε)[ n − 1 − ln n ] + k(u)·max(1, 1/n)        für u ≤ 1

V = Σ_i c_i [ G(x_i) + G(y_i) + (J_i* q_i/T_i) Φ_i ]
```

In Städten mit ε = 0 sei Φ = (u − 1 − ln u)/n. f ist konvex, f(1) = 0, f' ≤ σ, also εf(u) ≤ φ(u − 1). Damit ist D := n − εf ≥ θp + φ + (e/T)v > 0. (2)

## 3. Beweis von Satz 1

**Schritt 1, x und y.** Aus Λ + δz* = J* + μx* und δz* = qJ* folgt mit dem üblichen Verfahren (h(ρ) + ln ρ = ρ − 1, die Logarithmen von v und die Glieder β_ij v_j heben sich über alle Städte auf)

```
V' = − Σ_ij β_ij h(p_i v_j/v_i) − Σ_i c_i J_i* [ (1 − q) h(1/p) + (μx*/J*)(p − 1)²/p + qE ] ,                     (3)
E  = ln p − u + u/p + Φ_u [(1 − θ)u + θp − n] + Φ_n [m(n − 1) + ε(u − 1)] .
```

Alles hängt an **E ≥ 0**, je Stadt für sich. Sei X = θp, also θu = Xu/p, und nach (1) X ≤ n − φu < n.

**Schritt 2, u > 1.** Hier ist Φ_u = f'/D, Φ_n = (1 − 1/D)/ε. Einsetzen und Ordnen nach 1/D gibt

```
E = [ ln p − 1 + u/p − f' + m f ] + (1/D)[ B − X f' (u/p − 1) ] + (m/ε)(D − 1)²/D ,    B = f'(u − εf) − (u − 1) − m f .
```

Das letzte Glied ist ≥ 0. Der Rest ist linear in 1/D, und nach (2) ist 0 < 1/D < 1/X. Es genügen also die beiden Enden.

- *1/D = 0:* ln p − 1 + u/p ≥ ln u ≥ f'. Also ≥ 0.
- *1/D = 1/X:* Man erhält ln p − 1 + C/p + m f mit C = 1 + ((1 − θ)/θ) B − (εf' + m) f. Ist C ≥ 1, dann ist das ≥ ln C ≥ 0. Zu zeigen ist also (1 − θ)B ≥ θ(εf' + m) f.
  - *u ≤ e^σ:* B = k(1 − w) und εf' + m = w mit w = ε ln u + m ≤ φ + m. Die Behauptung heißt 1 − θ ≥ w, und das gilt, weil 1 − θ − φ − m = (δ + η)/T > 0 ist.
  - *u ≥ e^σ:* Mit ψ = φ + m ist B = (1 − ψ)f + e^σ − u. Die Behauptung heißt (1 − θ − ψ) f ≥ (1 − θ)(u − e^σ). Es ist f ≥ σ(u − e^σ), denn σe^σ − e^σ + 1 = k(e^σ) ≥ 0. Und
    (1 − θ − ψ)σ = (δ + η)(γ + d)/((γ + d)(δ + η) − γδ) > 1 ≥ 1 − θ.

**Schritt 3, u < 1 und n < 1.** Einsetzen gibt

```
E = [ ln p − 1 + u/p − ln u ] + (1/n)[ k + X ln u (1 − u/p) ] + (m/ε)(n − 1)²/n + (k/n²)[ m(1 − n) + ε(1 − u) ] .
```

Die letzten beiden Glieder sind ≥ 0. Der Rest ist linear in 1/n mit 0 < 1/n < 1/X. Bei 1/n = 0 steht h(u/p) ≥ 0. Bei 1/n = 1/X steht
ln p − 1 + (u/p)(1 − ln u) + k/(θp) ≥ ln p − 1 + 1/p ≥ 0, weil u(1 − ln u) = 1 − k und θ ≤ 1 ist.

**Schritt 4, u < 1 und n ≥ 1.** Hier ist

```
E = ln p − u + u/p + ln u [(1 − θ)u + X − n] − (1 − 1/n)(1 − u) + (m/ε)(n − 1)²/n .
```

Ohne das letzte Glied ist die Ableitung nach n mindestens −ln u − (1 − u) > 0. Es genügt also das kleinste erlaubte n. Weil n > X und n ≥ 1 ist, genügen zwei Fälle:

- *X ≥ 1, n = X:* E = ln p − 1 + u/p + (1 − θ)u ln u + (1 − u)/(θp), wachsend in p für p ≥ u + (1 − u)/θ, insbesondere für p ≥ 1/θ. Bei p = 1/θ steht
  ln(1/θ) − (1 − θ)u(1 − ln u) ≥ ln(1/θ) − (1 − θ) ≥ 0.
- *X < 1, n = 1:* Der Ausdruck ist bei festem p und u linear in θ mit 0 < θ < min(1, 1/p). Bei θ = 0 steht h(u/p) + k(u) > 0. Bei θ = 1/p (für p ≥ 1) steht
  ln p − (1 − 1/p)u(1 − ln u) ≥ ln p − 1 + 1/p ≥ 0. Bei θ = 1 (für p < 1) steht ln p + u(1/p − 1) − (1 − p) ln u, das Minimum über u liegt bei u = p und ist 1 − p + p ln p ≥ 0.

**Schritt 5, Gleichheit bei ε > 0.** In den Schritten 2 bis 4 ist E > 0:
In 2 und 3 liegt 1/D bzw. 1/n streng zwischen den Enden. Null an beiden Enden hieße in 2 p = u und p = 1, in 3 ebenso, gegen u ≠ 1. In 4 ist n > X streng oder n = 1 > X mit positivem
Wert bei θ = 0. Bei u = 1 ist E = h(1/p) + (m/ε)(n − 1)²/n. Also **E = 0 nur bei p = u = n = 1**, und dann ist auch v = 1.

**Schritt 6, Städte mit ε = 0**, zum Beispiel d = η = 0. Dort ist nach (1) n − 1 = (n(0) − 1)e^{−μt}. Mit ξ = X/n < 1 gilt

```
E = (1 − ξ)( h(u/p) + h(1/u) ) + ξ h(1/p) − (1 − 1/n)(u − 1) − m (n − 1)(u − 1 − ln u)/n² .
```

Weil u ≤ n/φ beschränkt ist, sind die beiden Störglieder höchstens C e^{−μt}(1 + V). Bei n = 1 ist E ≥ 0 mit Gleichheit nur bei p = u = 1.

**Schritt 7, Folgerung.** Φ ist stetig, Φ ≥ 0, und Φ = 0 gilt nur bei u = 1 und (für ε > 0) n = 1. An u = 1 und u = e^σ passen auch die ersten Ableitungen. Bei n = 1, u < 1 hat Φ einen
Knick, dort gelten beide Formeln für E ≥ 0. V ist entlang eines Verlaufs lokal Lipschitz-stetig, und (3) gilt fast überall.

1. *Alles wird positiv.* Λ > 0 macht x > 0. Über W erreicht die Infektion jede Stadt, γ > 0 macht z > 0. Ab einem t_0 > 0 ist V endlich.
2. *Kompaktheit.* V' ≤ C e^{−μt}(1 + V), C = 0 ohne Städte mit ε = 0. Also bleibt V beschränkt. Damit bleiben x und y zwischen zwei positiven Schranken, z ist beschränkt (z' = γy − ez) und
   bleibt aus demselben Grund über einer positiven Schranke.
3. *Grenzmenge.* Die ω-Grenzmenge L ist kompakt, liegt im Inneren, ist invariant, und in Städten mit ε = 0 ist dort n = 1. Auf L ist also V' ≤ 0. Sei P ein Punkt von L mit größtem V. Entlang
   des Verlaufs in L, der zu P führt, fällt V nicht unter V(P) und liegt nie darüber, also ist V dort konstant und V' = 0. Nach (3) sind alle p, u, n gleich 1, also P das Gleichgewicht und V(P) = 0.
   Also ist V = 0 auf ganz L, und L besteht nur aus dem Gleichgewicht.
4. *Stabilität.* Sind alle ε_i > 0, ist V eine strenge Lyapunov-Funktion mit Minimum im Gleichgewicht. Sonst gilt das auf der Menge {n_i = 1 in Städten mit ε_i = 0}, und die Abweichung davon
   klingt unabhängig vom Rest exponentiell ab. Das reicht nach dem Standardsatz über hintereinandergeschaltete Systeme.

**Gleichgewicht.** Im Gleichgewicht ist x_i = Λ_i/μ_i − t_i J_i mit t_i = (1 − q_i)/μ_i > 0, y_i = J_i/r_i und J_i = x_i Σ_j W_ij J_j/r_j. Also J_i = X_i (KJ)_i/(1 + t_i (KJ)_i) mit X_i = Λ_i/μ_i, K_ij = W_ij/r_j.
Das ist die Gleichung aus `erweiterung/SATZ.md`, Abschnitt 5, Punkt 1. Der Beweis dort (monotone, streng subhomogene Abbildung) gibt bei R0 > 1 genau eine positive Lösung. (A) wird dafür nicht gebraucht. ∎

**Beweis des Zusatzes.** Existenz und Eindeutigkeit stehen im letzten Absatz. Die lokale Stabilität folgt aus der Rechnung in Abschnitt 5 mit a = 0 und e = δ + μ_3: Gebraucht wird dort nur q < 1. ∎

**R0 ≤ 1:** Für μ_1 ≤ min(μ_2, μ_3) stirbt die Infektion aus. Das ist bekannt (Muroya, Enatsu, Kuniya 2013, Theorem 1.1). Sonst hier nicht behandelt.

## 4. Modell B und Satz 2

Geburten b_i N_i, Ansteckung nach Anteil. Die Anteile (wieder x, y, z genannt, Summe 1) bilden ein geschlossenes System. Die natürliche Sterberate hebt sich heraus.

```
x' = b(1 − x) + δz − x f + d x y ,    y' = x f − (γ + d + b) y + d y² ,    z' = γy − (δ + b) z + d y z ,    f_i = Σ_j W_ij y_j
```

**Voraussetzungen:** Die natürliche Sterberate μ_i ist innerhalb einer Stadt für Empfängliche, Infizierte und Immune gleich, sonst hebt sie sich nicht heraus. Drei verschiedene Sterberaten wie in
Modell I sind hier also nicht abgedeckt, nur der Zuschlag d_i der Infizierten. Weiter b, γ, δ > 0, d ≥ 0, W ≥ 0 irreduzibel, R0 = Spektralradius von W_ij/(γ_j + d_j + b_j) > 1.

**Satz 2.** Es gibt genau ein Gleichgewicht der Anteile mit Infizierten, und es ist stabil gegen kleine Störungen. **Ist d_i ≤ b_i in jeder Stadt**, dann läuft jeder Verlauf der Anteile mit
mindestens einem Infizierten dorthin.

Die Stadtgrößen selbst wachsen oder schrumpfen danach mit Rate b_i − μ_i − d_i y_i*.

**Beweis der globalen Aussage.** e = δ + b, λ = d y*/e, J* = (γ + d + b − d y*)y*. Aus z' = 0 folgt e − d y* = γy*/z* > 0, also λ < 1. Setze

```
V = Σ_i c_i [ G(x_i) + G(y_i) + (δ_i y_i*/e_i) G(z_i) + λ_i (z_i − z_i*)²/(2 z_i*) ] .
```

Rechnen wie in Schritt 1 gibt V' = −Σ β_ij h(p_i v_j/v_i) − Σ c_i Y_i mit

```
Y = b h(1/p) + (b − d y*) x* h(p) + λ z*(u − 1)²(δ + b − d y)
    + δz* [ (1 − x)( h(u/p) + h(1/u) ) + x h(1/p) − λ y (u − 1)²/u ] .
```

Wegen d ≤ b und y, y* ≤ 1 sind die Glieder der ersten Zeile ≥ 0, und das dritte ist ≥ λδz*(u − 1)². Weiter ist 1 − x ≥ y und (u − 1)²/u = h(u) + h(1/u).

- *u ≥ 1:* h(u) ≤ (u − 1)²/2. Das negative Glied ist höchstens δz*y h(1/u) + λδz*(u − 1)²/2, also gedeckt.
- *u < 1, λ ≤ 1/2:* Dann ist h(u) < h(1/u), also λ(h(u) + h(1/u)) < h(1/u).
- *u < 1, λ > 1/2:* Aus d y* > e/2 folgt b > δ. Sei K = δz*y und κ = K/(b + K) < 1/2. Das Minimum von b h(1/p) + K h(u/p) über p ist K ln(1/u) + (b + K) ln(1 − κ(1 − u)). Mit
  ln(1 − a) ≥ −a − a² für 0 ≤ a ≤ 1/2 ist es ≥ K h(u) − Kκ(1 − u)². Also

  ```
  Y ≥ K(1 − λ)( h(u) + h(1/u) ) + (λδz* − Kκ)(1 − u)² > 0 ,      denn Kκ < δz*/2 < λδz* .
  ```

Y = 0 gilt nur bei p = u = 1, also v = 1. V enthält ln x, ln y und ln z, und die Anteile sind beschränkt. Der Rest geht wie in Schritt 7. ∎

**Eindeutigkeit und lokale Stabilität, ohne d ≤ b.** Sei ρ = J*/y* = γ + b + d(1 − y*) und E = e − d y* > 0. Linearisiert man bei Eigenwert Λ, erhält man für die relativen Abweichungen einer Stadt

```
v̂ [ Λ + ρ − d y* + ρ y*/x* + ρ (z*/x*) e/(Λ + E) ] = ρ f̂ .
```

Es ist ρ/x* > d(1 − y*)/x* ≥ d, denn 1 − y* ≥ x*. Für Re Λ ≥ 0 hat die Klammer also Realteil > ρ, das heißt **|v̂| < |f̂|**. Im Netz ist f̂_i ein gewichtetes Mittel der v̂_j. Die
Stadt mit größtem |v̂_i| gibt einen Widerspruch, außer alle v̂ sind 0, und dann auch ẑ und x̂. *Gleichgewicht:* Bei festem f > 0 ist das System der Anzahlen linear mit einer irreduziblen
Matrix mit nichtnegativen Nebeneinträgen, es gibt also genau einen stationären Anteil y(f) (Perron). Bei Λ = 0 sagt die Formel 0 < d ln y/d ln f < 1. y(f) wächst also, y(f)/f fällt, und Existenz und Eindeutigkeit folgen
wie bei Satz 1. ∎

## 5. Modell C: was gezeigt ist

Wie Modell I (hier η = 0), aber f_i = Σ_j W_ij y_j/N_j. R0 = Spektralradius von (Λ_i/μ_i) W_ij (μ_j/Λ_j)/r_j, das ist auch der von W_ij/r_j.

**Aussage.** Bei R0 > 1 gibt es genau ein Gleichgewicht mit Infizierten. Es ist stabil gegen kleine Störungen, ohne Zusatzbedingung.

*Beweis.* Bei festem f ist y/N = 1/(1 + γ/e + r/f). Das wächst in f, und geteilt durch f fällt es, daraus Existenz und Eindeutigkeit wie oben. Sei F = J*/x*, a = d y*/N*, q = γδ/(re). Für eine Stadt ist
das Verhältnis der relativen Abweichungen von y/N und f gleich

```
H(λ) = (λ + μ + a) / [ (1 + λ/r)(λ + μ + F) − F q e/(λ + e) ] .
```

Der Nenner hat in Re λ ≥ 0 keine Nullstelle, denn dort ist |1 + λ/r||λ + μ + F| ≥ μ + F > Fq. Sei λ = iω und F' = F(1 − q e²/(ω² + e²)), also F(1 − q) ≤ F' ≤ F. Für den Nenner gilt

```
Realteil² ≥ (μ + F')² − 2(μ + F')ω²/r + ω⁴/r² ,     Imaginärteil² ≥ ω² + 2(μ + F)ω²/r ,     Summe ≥ ω² + (μ + F')² + ω⁴/r² .
```

Es ist F(1 − q) = (d + μ + γμ/e) y*/x* > d y*/N* = a. Also |H(iω)| < 1. H geht im Unendlichen gegen 0, nach dem Maximumprinzip ist |H| < 1 für Re λ ≥ 0. Schluss wie bei Satz 2. ∎

**Global:** inzwischen gelöst in `verallgemeinerung/todesfaelle-anteil/SATZ.md` (behauptet). Stand vor diesem Beweis, nur Hinweise: 60 simulierte Netze liefen alle ins Gleichgewicht. Eine lineare Optimierung fand in 11 von 11 Fällen auf den gezogenen Zuständen eine Funktion Ψ(z, S), mit der
V = Σ c[G(x) + G(y) + Ψ] fällt. Einmal war die Reserve sehr klein. Eine Formel für Ψ fehlte damals. Die naheliegenden Ansätze stehen in `versuche/todesfaelle-funktionen.md`.

## 6. Modell D: exaktes Gegenbeispiel

Wie Modell I, aber mit b(x + y + z) statt Λ und mit **b > μ**, also mehr Geburten als natürlichen Todesfällen. Für b ≤ μ gibt es bei d > 0 kein Gleichgewicht mit Infizierten, weil N' = (b − μ)N − d y < 0 wäre.

**Was „Nein“ hier heißt:** Bei b > μ gibt es keinen krankheitsfreien Gleichgewichtszustand mit Einwohnern, die übliche Definition von R0 greift also nicht. Die Frage „bei R0 > 1“ lässt sich für Modell D so nicht stellen.
Gezeigt ist genau: Im folgenden Beispiel gibt es genau ein Gleichgewicht mit Infizierten, und es ist instabil.

Zwei gleiche Städte, b = 2, μ = 1, d = 4, γ = 1, δ = 1, Ansteckung nur durch die andere Stadt: f_1 = (3/5) y_2, f_2 = (3/5) y_1.

- Gleichgewicht: x = 10, y = 4, z = 2 in beiden Städten. Es ist das einzige mit Infizierten: In jeder Stadt ist f durch b, μ, d, γ, δ festgelegt, daraus folgen y und dann x und z.
- Für Störungen, die in beiden Städten entgegengesetzt sind, ist das charakteristische Polynom 5λ³ + 77λ² + 122λ − 60. Es ist bei 0 negativ, hat also **eine positive Nullstelle (etwa 0,39)**.
  Das Gleichgewicht ist instabil, und nur eine Menge vom Maß null läuft hinein.
- In der Simulation wächst die eine Stadt unbegrenzt, in der anderen gehen Einwohner und Infizierte gegen null.

Kommt der Anteil (1 + κ)/2 der Ansteckungen aus der eigenen Stadt, dann ist die Determinante der entgegengesetzten Störungen −12κ. **Für κ < 0, also mehr Ansteckung von außen als von innen, ist das
Gleichgewicht instabil.** Bei κ = 1/2 ist es stabil. Der Grund ist allgemein: Bei festem f ist das Gleichgewicht der Kern einer linearen Matrix, bei κ = 0 ist die Determinante also immer 0.

Ein Einwand gegen das Modell, nicht gegen die Rechnung: Unbegrenztes Wachstum ohne Krankheit ist für Menschen über lange Zeit nicht realistisch.

## 7. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, etwa zwei Minuten, Ausgaben in `results/`.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identity.py` | exakt symbolisch: (1), die Formeln für E in den Schritten 2, 3, 4 und 6, die Umformungen in Schritt 2 und das Ende 1/n = 1/X in Schritt 3, die Formel für Y in Abschnitt 4. **Nicht** darin: Formel (3) (nur numerisch in `check_theorem1.py`), die Endpunkte in Schritt 4, die Linearisierungen in Abschnitt 4 und 5 | stimmen | falsches Gewicht fällt auf |
| `check_theorem1.py` | V' direkt aus V und Modell I, 600 Netze mit 1 bis 5 Städten, 1,8 Mio. Zustände. 523 Netze verletzen die bekannte Bedingung aus Abschnitt 8 | nie > 0, Formel (3) stimmt auf 10⁻¹⁰ | ohne Φ 577 Netze > 0, halbes Φ 390, f ohne Knick bei e^σ 25 |
| `check_theorem1.py wide` | dasselbe mit μ_1 > min(μ_2, μ_3) in jeder Stadt und (A), 600 Netze, 1,8 Mio. Zustände | nie > 0, Formel stimmt | wie oben |
| `check_theorem2.py` | V' in Modell B mit d ≤ b, 1.500 Netze, 4,5 Mio. Zustände | nie > 0 | ohne das quadratische Glied 245 Netze > 0, bei d = 20b 112 |
| `counterexample.py` | Abschnitt 6, exakt | instabil | mit κ = 1/2: stabil |
| `hints.py` | Modell C und Modell B außerhalb d ≤ b: Verstärkung einer Stadt, je 60 Netze simuliert, Funktion Ψ für C | Verstärkung immer < 1, alle Netze laufen ins Gleichgewicht | Modell D wird erkannt, übertriebener Störterm macht Ψ unmöglich |
| `hints.py rates` | Modell I **außerhalb** von (A), 15 Fälle: gibt es Ψ(z, x + y), sodass Σ c[G(x) + G(y) + Ψ] auf den gezogenen Zuständen fällt? | ja, in allen 15 | Rückkehrterm mal 4: unmöglich |

**Zustände nahe y = 0** (Protokoll, Abschnitt 4) treffen `check_theorem1.py` und `check_theorem2.py` nur zufällig, nicht gezielt. Gezielt gesucht hat der Prüfer, ohne Fund (`pruefungen/pr-057.md`).

Vor dem Beweis habe ich in Modell I nach Gegenbeispielen gesucht. Instabile Gleichgewichte gibt es dort nach dem Zusatz zu Satz 1 nicht, auch nicht bei einer Stadt.

## 8. Was bekannt ist

[V] Volltext gelesen, [T] Teile, [A] nur Abstract oder Suchauszug. Kurze Suche, kein MathSciNet, zbMATH oder Google Scholar.

- **Modell I, viele Städte: Muroya, Enatsu, Kuniya 2013** (Nonlinear Anal. RWA 14, 1693–1704, doi 10.1016/j.nonrwa.2012.11.005) [T]. Dasselbe Modell mit eigenen Sterberaten μ_1 ≤ min(μ_2, μ_3).
  Theorem 1.1: R0 ≤ 1 stirbt aus. Bei R0 > 1 globale Stabilität **unter der Bedingung μ_i x_i* ≥ δ_i z_i*** in jeder Stadt. Satz 1 kommt ohne diese Bedingung aus.
- **Tang, Teng, Jiang 2015** (Taiwanese J. Math. 19, 1509–1532, doi 10.11650/tjm.19.2015.4205) [T: Modell, Sätze, Schluss]. Modell mit drei Sterberaten, konstantem Zustrom und
  allgemeinerer Ansteckung Σ β_kj f_k(S_k) g_j(I_j). Der Vergleich für den bilinearen Fall:

  | | Tang u. a., Corollary 2 | Satz 1 |
  |---|---|---|
  | Sterberaten | μ_1 ≤ min(μ_2, μ_3), dort (6) | schwächer: (A) |
  | Gleichgewicht | μ_1 S* − δR* ≥ 0 | keine Bedingung |
  | Ansteckung | auch S/(1 + λS) und gesättigtes g(I) | **nur bilinear** |
  | δ = 0 | erlaubt | ausgeschlossen |

  In Remark 3 und Abschnitt 5 nennen sie als offen, ob es ohne die Bedingung (H*) und ohne (6) geht. Satz 1 beantwortet, falls er stimmt, **nur den bilinearen Fall**: ohne (H*) ganz, ohne (6) nur
  unter (A). Für die nichtlineare Ansteckung sagt er nichts. Ob seit 2015 jemand anderes die Frage beantwortet hat, ist nicht geklärt.
- **Muroya und Kuniya 2014** (Appl. Math. Lett. 38, 73–78, doi 10.1016/j.aml.2014.07.005) [V]. Dasselbe Modell I, durchgehend mit μ_1 ≤ min(μ_2, μ_3) (dort Assumption 1), δ ≥ 0 erlaubt. Bei R0 > 1
  ist das Gleichgewicht global stabil, wenn **eine** der beiden Bedingungen in **allen** Städten gilt:

  | Bedingung | Herkunft | passt zu |
  |---|---|---|
  | δ z* ≤ μ_1 x* | Muroya, Enatsu, Kuniya 2013 | langsamem Immunitätsverlust |
  | μ_3 γ/(μ_3 + δ) < 2μ_1 − μ_2 | neu dort (Theorem 3.1, in einer Formel zusammengefasst) | μ_2 + γ < 2μ_1, oder μ_2 < 2μ_1 und schnellem Immunitätsverlust |

  - *Was Satz 1 zusätzlich abdeckt, falls er stimmt:* alle übrigen Raten mit μ_1 ≤ min(μ_2, μ_3) und δ > 0, verschiedene Bedingungen in verschiedenen Städten, und die Fälle mit größerem μ_1 unter (A).
    Vor allem: Sterben Infizierte mindestens doppelt so häufig wie Empfängliche (μ_2 ≥ 2μ_1), bleibt dort nur die Bedingung von 2013. Beispiel außerhalb beider Bedingungen, zwei gleiche Städte: Λ = 6,
    μ = (1, 4, 1), γ = 5, δ = 4, W = ((4, 5), (5, 4)). Dann ist R0 = 6, x* = y* = z* = 1, also δz* = 4 > μ_1 x* = 1 und μ_2 > 2μ_1.
  - *Was Satz 1 nicht abdeckt:* Städte mit δ = 0. Für R0 ≤ 1 zeigt auch diese Arbeit das Aussterben, Satz 1 nicht.
  - Theorem 1.1(ii) nennt dort als Schranke δ > μ_3/(2μ_1 − μ_2) − 1, Theorem 3.1(ii) dagegen δ > (γ/(2μ_1 − μ_2) − 1)μ_3. Nur die zweite passt zum Beweis (Ungleichung (3.8)), die erste ist wohl ein
    Druckfehler. Die Tabelle folgt Theorem 3.1. Den Beweis dort habe ich nicht geprüft.
- **Wichtigste Lücken, nicht gelesen:** „Analysis of a multigroup SIRS
  model with structured mixing and disease-induced mortality factor“ (2026, doi 10.1007/s12190-026-02864-2) [A], laut Suchauszug unter einer hinreichenden Bedingung. Fan 2014 (doi 10.1155/2014/154725) [A].
  Beide könnten Satz 1 ganz oder teilweise enthalten.
- **Ohne Rückkehr aus der Immunität** (δ = 0), viele Städte: Guo, Li, Shuai 2006, zitiert nach Muroya u. a.
- **Eine Stadt, Modell I:** leicht. V = G(y)/W + (N − N*)²/(2d) + (z − z*)²/(2γ) hat V' = −(μ/d)(N − N*)² − (y − y*)² − (e/γ)(z − z*)² (für η = 0, d > 0). Das ist sicher bekannt.
- **Eine Stadt, Modell C:** Vargas-De-León 2011 (Chaos Solitons Fractals 44, 1106–1110) [A], laut Suchauszug unter einer Bedingung an die Raten. Mena-Lorca und Hethcote 1992 (J. Math. Biol. 30, 693–716) [A]
  behandeln fünf SIRS-Modelle mit veränderlicher Größe, darunter Zustrom und Geburten, nach Anzahl und nach Anteil. Welche Sätze dort stehen, konnte ich nicht lesen.
- **Adda und Bichara**, arXiv 1112.2662 [V]: SIRS mit verschiedenen Sterberaten für eine Stadt, aber Geburten gleichen dort alle Todesfälle aus, N ist fest. Ein anderes Modell.
- **Modell D** mit einer Stadt geht auf Anderson und May 1979 zurück (aus dem Gedächtnis, nicht nachgeschlagen). Zur Instabilität bei zwei Städten habe ich nicht gezielt gesucht.

## 9. Lohnt sich Lean?

- **Satz 1: ja, nach einer Prüfung.** Mittlerer bis hoher Aufwand. E ≥ 0 braucht nur lineare Interpolation und ln t ≤ t − 1. Unangenehm sind die Fallunterscheidungen in Φ und der Knick bei n = 1. Neu
  gegenüber `lean/SIRS/Demography/` sind veränderliche Stadtgröße, Existenz ohne feste Summe und Städte mit ε = 0. Mit d_i > 0 und η_i ≥ 0 überall entfällt Schritt 6.
- **Gegenbeispiel D: ja, geringer Aufwand**, falls nur „das Polynom hat eine positive Nullstelle“ verlangt ist.
- **Satz 2: vorerst nein.** Die Bedingung d ≤ b ist nicht nötig (Tabelle in Abschnitt 1).

## 10. Schwache Stellen

1. Gelesen hat die Beweise nur ein Prüfer desselben Modells, das kann dieselben blinden Flecken haben. Beim nächsten Lesen zuerst angreifen: Schritt 2 (Ende 1/D = 1/X), Schritt 4 und in Schritt 7 den Knick und Punkt 3.
2. Dass Satz 1 ohne die Bedingung von 2013 auskommt, ist ein Grund, besonders misstrauisch zu prüfen.
3. Existenz und Eindeutigkeit der Lösungen, Perron-Frobenius, Eigenschaften der ω-Grenzmenge, der Satz über hintereinandergeschaltete Systeme und die stabile Mannigfaltigkeit sind benutzt, nicht bewiesen.
4. Offen: für Netze Modell B außerhalb der Bedingung in der Tabelle in Abschnitt 1 und Modell I global, soweit weder (A) noch (B) gilt (Abschnitt 1), nichtlineare Ansteckung. Wanderung zwischen Städten, Latenzzeit und μ = 0 sind nicht behandelt.
5. Nicht untersucht ist, wie schnell sich das Gleichgewicht einstellt.
