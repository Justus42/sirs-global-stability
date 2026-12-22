# Ansteckung mit Sättigung: Läuft weiter jeder Verlauf ins Gleichgewicht?

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweise von Hand, nicht in Lean, von keiner zweiten Sitzung und keinem Mathematiker gelesen. Neuheit ist **nicht**
geprüft (Abschnitt 8). Baut auf `erweiterung/SATZ.md` und auf `verallgemeinerung/infektionsverlauf/SATZ.md` auf (Pull Request 46, Stand `8cc6bb7`, selbst noch nicht geprüft), hier kurz **[IV]**.

## 1. Antwort

**Ja.** Steigt die Ansteckung mit der Zahl der Infizierten, aber höchstens proportional, dann ändert sich nichts: Bei R0 > 1 läuft jeder Verlauf mit Infizierten in das eine Gleichgewicht,
bei R0 ≤ 1 stirbt die Infektion aus. Beliebig viele Städte, beliebige Raten.

| Frage | Ergebnis |
|---|---|
| SIRS mit Geburten, SEIRS, zwei ansteckende Stadien mit κ ≤ γ, dazu Typ II aus [IV] | **Ja**, unter Bedingung (S), sonst ohne neue Voraussetzung |
| Schwächste Bedingung, **eine** SIRS-Stadt | Bedingung (C), etwas schwächer als (S). Sie reicht. Ist sie irgendwo verletzt, gibt es Raten mit einem instabilen Gleichgewicht |
| Schwächste Bedingung, **viele** SIRS-Städte | Bedingung (C2) reicht für Stabilität gegen kleine Störungen und ist dafür scharf. **Ob sie für alle Verläufe reicht, ist offen** |
| Auch die Abhängigkeit von x allgemeiner, f(x) statt x | Eine Stadt: ja, für jedes steigende f. Viele Städte: gegen kleine Störungen ja, für alle Verläufe nur unter (X), **sonst offen** |
| Ansteckung stärker als proportional | **Nein im Allgemeinen.** Exakte Beispiele mit mehreren Gleichgewichten und mit Schwingungen |

## 2. Modell und Bedingungen

Modell und Bezeichnungen wie in [IV], Abschnitt 2: x empfänglich, I_q Anteil im Infektionsstadium q, z immun, Summe 1 je Stadt. **Neu ist nur** J_i, die Zahl der Neuansteckungen je Zeit:

```
J_i = x_i F_i ,      F_i = G_i( Σ_q W_iq g_iq(I_q) )            (Summe über die Stadien aller Städte)
```

Im SIRS-Fall ohne G ist das x_i Σ_j W_ij g_ij(y_j). Mit G_i kann auch der gesamte Ansteckungsdruck einer Stadt gesättigt sein.

**(S)** Jede Funktion g_iq auf [0, 1] und jedes G_i auf [0, ∞) ist stetig, 0 bei 0, sonst positiv, **monoton steigend** (Plateaus erlaubt), und **g(y)/y ist monoton fallend** (konstant erlaubt).

Beispiele: y, y/(1 + cy), 1 − e^(−cy), ln(1 + cy), min(y, c), y^p mit 0 < p ≤ 1. Konkav mit g(0) = 0 genügt. Differenzierbar muss g nicht sein.

Die zwei schwächeren Bedingungen betreffen nur Typ A (SIRS mit Geburten), dort sei g einmal stetig differenzierbar auf [0, 1], g > 0 für y > 0:

```
(C)    (1 − y) g(y)/y  ist monoton fallend                          gleichwertig   e(y) ≤ 1/(1 − y)
(C2)   zusätzlich  y g(y)/(1 − y)  monoton steigend                 gleichwertig  |e(y)| ≤ 1/(1 − y)          mit  e(y) = y g'(y)/g(y)
```

e(y) ist die prozentuale Änderung der Ansteckung bei einem Prozent mehr Infizierten. (S) heißt 0 ≤ e ≤ 1. (S) ⇒ (C2) ⇒ (C).

**R0** ist der Spektralradius von K aus [IV], gebildet mit W_iq · G_i'(0) · g_iq'(0) statt W_iq. Unter (S) existieren diese Steigungen als Grenzwerte, eventuell ∞. Ist eine benutzte Steigung ∞, dann ist
R0 = ∞. K ist irreduzibel. **Lösung** heißt jede Lösung mit zulässigem Start, die zulässig bleibt. Bei unendlicher Steigung in 0 muss sie nicht eindeutig sein, der Satz gilt dann für jede.

## 3. Satz 1 (Sättigung, viele Städte)

**Satz 1.** Es gelte (S), und jede Stadt sei vom Typ A (SIRS mit Geburten), Typ I (zwei Stadien, κ ≤ γ, SEIRS enthalten) oder Typ II mit (P) aus [IV].

- Ist R0 > 1, dann gibt es genau ein endemisches Gleichgewicht. Jeder Verlauf, der mit Infizierten startet, läuft dorthin, und es ist stabil gegen kleine Störungen.
- Ist R0 ≤ 1, dann gibt es keines, und die Infektion stirbt in jedem Verlauf aus.

Typ A ist Typ II mit einem Stadium. Alle Funktionen V sind **dieselben wie ohne Sättigung**, mit den Gewichten zum neuen Gleichgewicht.

### Beweis

h(r) = r − 1 − ln r, G(q) = q − q* − q* ln(q/q*), s = x/x*, u = z/z*, e_q = I_q/I_q*, j = J/J*, φ_i = F_i/F_i*.

**Schritt 1, der einzige neue Punkt.** Sei a_iq = W_iq g_iq(I_q*)/Σ_p W_ip g_ip(I_p*) der Anteil von q am inneren Druck, Σ_q a_iq = 1. Dann ist

```
h(φ_i) ≤ Σ_q a_iq h(e_q) .                                                                                    (1)
```

*Beweis.* Sei g_iq(I_q)/g_iq(I_q*) = r. Aus (S) folgt: r liegt zwischen 1 und e_q (steigend gibt die Seite von 1, g/y fallend die Seite von e_q). h fällt auf (0, 1) und steigt auf (1, ∞),
also h(r) ≤ h(e_q). Genauso liegt φ_i zwischen 1 und dem Mittel m = Σ_q a_iq r_q, also h(φ_i) ≤ h(m) ≤ Σ a_iq h(r_q), weil h konvex ist. ∎

**Schritt 2, der Infektionsteil.** Wie [IV], Schritt 1, mit β_iq = c_i J_i* a_iq, B_i = c_i J_i* = Σ_q β_iq, Q_q = Σ_i β_iq. c > 0 ist so gewählt, dass Σ_{q in S_i} Q_q = B_i ist (K irreduzibel, g > 0).
v_q, F_q (dort der Durchfluss), π und D = cδz* wie dort. Der Teil Σ (v_q/F_q) G(I_q) hat je Stadt wie dort die Ableitung

```
Bj − ΣQ_q e_q − B ln j + ΣQ_q ln e_q − Σ_q v_q [ π_q0 h(j/e_q) + Σ_p π_qp h(e_p/e_q) ] ,
```

denn die Ansteckung kommt nur als J vor. Der x-Teil gibt c(1 − 1/s)x' = −Bj + Bφ + cμ(1 − 1/s)(1 − x*s) + Du(1 − 1/s). Mit j = sφ und B = cμ(1 − x*) + D ist die Summe

```
V_inf' = Σ_i { B_i h(φ_i) − Σ_{q in S_i} Q_q h(e_q) }
         − Σ_i { Σ_q v_q [ π_q0 h(j/e_q) + Σ_p π_qp h(e_p/e_q) ] + c_i μ_i [ h(1/s_i) + x_i* h(s_i) ] + D_i [ ln s_i − u_i + u_i/s_i ] } .        (2)
```

Nach (1) ist B_i h(φ_i) ≤ Σ_q β_iq h(e_q). Summiert über i steht dort Σ_q Q_q h(e_q). **Die erste Zeile ist also ≤ 0.**

**Schritt 3, Rückkehr aus der Immunität.** [IV], Schritte 2 bis 4 benutzen von der Ansteckung nur J_i selbst, bei Typ I das Glied B_i h(j/ε_i) aus der v-Summe in (2), und die Summe der Anteile. Keiner benutzt, wie J_i von den Infizierten
abhängt. Sie gelten wörtlich. Also V' ≤ 0, und V' = 0 nur, wenn s_i = u_i = 1 in jeder Stadt ist. Für Typ A steht die Rechnung vollständig in `erweiterung/SATZ.md`, Abschnitt 4, und wird zu

```
V' = − Σ_ij β_ij [ h(v_j) − h(φ_ij) ] − Σ_ij β_ij h(s_i φ_ij/v_i) − Σ_i c_i μ_i [ h(1/s_i) + x_i* h(s_i) ]
     − Σ_i D_i [ (1 − x_i)( h(u_i/s_i) + h(1/u_i) ) + x_i h(1/s_i) ] ,          φ_ij = g_ij(y_j)/g_ij(y_j*) ,   ohne G_i .
```

**Schritt 4, Gleichgewicht.** Alle Anteile sind Vielfache von J_i: I_q = k_q J_i, 1 − x_i = T_i J_i. Gesucht ist J > 0 mit J = Φ(J), Φ_i = F_i/(1 + T_i F_i), F_i = F_i(J). Nach (S) ist F_i monoton, und
F_i(tJ) ≥ tF_i(J) für 0 < t < 1. Also ist Φ monoton, beschränkt durch 1/T_i, und Φ(tJ) > tΦ(J). *Höchstens eines:* wie `erweiterung/SATZ.md`, Abschnitt 5, Punkt 1. *Bei R0 > 1 eines:* Man wählt eine irreduzible Matrix
K' mit endlichen Einträgen, K' < K auf den positiven Einträgen und Spektralradius > 1, w ihr Perron-Vektor. Für kleines η ist F_i(ηw) ≥ η(K'w)_i, also Φ(ηw) ≥ ηw. Die Folge Φ(Φ(…ηw)) steigt gegen eine Lösung.

**Schritt 5, Schluss bei R0 > 1.** Wie [IV], Schritt 5. Wer infiziert ist, macht wegen g > 0 weiter jeden Nachbarn infiziert. Auf der kompakten Menge, in der die Häufungspunkte liegen, sind alle Größen, die in die Ansteckung
eingehen, positiv, und dort ist das Vektorfeld stetig. Auf einem ganzen Verlauf mit s = u = 1 gibt x' = 0 wieder J = J*, der Rest ist das lineare System von dort. Für die Stabilität gegen kleine Störungen gilt das Argument von dort.

**Schritt 6, R0 ≤ 1.** Dann sind alle benutzten Steigungen endlich, und g(y) ≤ g'(0) y gibt F_i ≤ F_i^lin, die lineare Ansteckung mit denselben Steigungen. Mit dem linken Perron-Vektor ℓ von K und m_q = erwarteter Zahl
der noch folgenden Ansteckungen aus Stadium q, gewichtet mit ℓ, ist L = Σ m_q I_q, L' = Σ_i [ R0 ℓ_i J_i − ℓ_i F_i^lin ] ≤ Σ_i ℓ_i F_i^lin (R0 x_i − 1) ≤ 0. Schluss wie `erweiterung/SATZ.md`, Abschnitt 5, Punkt 4. Ein endemisches Gleichgewicht ist damit
ausgeschlossen. ∎

**Bemerkung.** Gebraucht wird für V' ≤ 0 nur h(g(y)/g(y*)) ≤ h(y/y*) für 0 < y < 1 an den Gleichgewichtswerten y*. Das erlaubt auch manche nicht monotone g. (S) ist die einfache Bedingung, die das für jedes y* liefert.

## 4. Satz 2: Eine SIRS-Stadt, die schärfste Bedingung

x' = μ(1 − x) + δz − xWg(y), y' = xWg(y) − ry, r = γ + μ, z' = γy − (δ + μ)z, 0 < g'(0) < ∞.

**Satz 2.** (a) Gilt (C) und R0 = Wg'(0)/r > 1, dann läuft jeder Verlauf mit y(0) > 0 in das einzige endemische Gleichgewicht. g muss dafür nicht steigen.
(b) Ist (C) an einer Stelle y0 in (0, 1) verletzt, also e(y0) > 1/(1 − y0), dann gibt es Raten, für die y0 zu einem endemischen Gleichgewicht gehört und dieses ein Sattel ist. Nur eine Kurve von Starts läuft dorthin.

*Beweis (a).* Sei T = 1 + γ/(δ + μ) > 1, im Gleichgewicht ist x = 1 − Ty. *Eindeutigkeit:* Gesucht ist W(1 − Ty)g(y)/y = r. Links steht W·[(1 − y)g(y)/y]·(1 − Ty)/(1 − y), der erste Faktor fällt, der zweite streng. Der Wert läuft von
Wg'(0) > r auf 0. *Lokal:* Mit f* = Wg(y*) = ry*/x* und e = e(y*) hat die Jacobimatrix in (x, y)

```
Spur = −(δ + μ + f*) + r(e − 1) ,      Det = (δ + μ) r (1 − e) + f*(r + δ) .        Det > 0  ist gleichwertig mit  e < 1/x* .
```

Wegen x* < 1 − y* ist e ≤ 1/(1 − y*) < 1/x*. Und r(e − 1) ≤ ry*/(1 − y*) < f*, also Spur < 0. *Kein geschlossener Umlauf:* Auf einem Umlauf ist 0 < y < 1 und xWg = y' + ry. Die Divergenz ist
−(δ + μ) − Wg(y) − r + e(y)·xWg(y)/y = −(δ + μ) − Wg(y) + r(e(y) − 1) + e(y) y'/y. Das letzte Glied gibt über einen Umlauf 0. Weiter ist r(e − 1) ≤ ry/(1 − y) und (ln(1 − y))' = −(xWg − ry)/(1 − y). Über einen Umlauf ist also

```
∫ ry/(1 − y) = ∫ xWg/(1 − y) ≤ ∫ Wg ,      weil x ≤ 1 − y ,        also  ∫ Divergenz ≤ −(δ + μ)·(Dauer) < 0 .
```

Jeder Umlauf wäre demnach von beiden Seiten anziehend. Innen liegt das Gleichgewicht, das auch anzieht. Verfolgt man einen Punkt dicht innerhalb eines Umlaufs rückwärts, bleibt er innen und nähert sich nach Poincaré-Bendixson einem weiteren Umlauf, der
dann abstoßend wäre. Widerspruch. *Rand:* Der infektionsfreie Zustand ist ein Sattel, seine anziehende Kurve ist y = 0. Läge er im Limes eines Verlaufs mit y > 0, dann auch ein weiterer Punkt mit y = 0, und der verlässt rückwärts das
Gebiet. Nach Poincaré-Bendixson bleibt nur das endemische Gleichgewicht. ∎

*Beweis (b).* μ = 0, δ = 1, γ klein, W = γy0/(x*g(y0)) mit x* = 1 − y0(1 + γ) > 0. Für γ → 0 geht 1/x* gegen 1/(1 − y0) < e(y0), also Det < 0. ∎ (Ob dabei R0 > 1 ist, hängt von g ab.)

**Woher das 1 − y kommt:** Mehr Infizierte heißt weniger Empfängliche, höchstens 1 − y. Das bremst immer mit und erlaubt eine etwas mehr als proportionale Ansteckung.

## 5. Satz 3: Viele SIRS-Städte, kleine Störungen

**Satz 3.** Ist |e_ij(y_j*)| ≤ 1/(1 − y_j*) für alle i, j mit W_ij > 0, dann ist jedes endemische Gleichgewicht stabil gegen kleine Störungen, für alle Raten. Das gilt insbesondere unter (C2).

*Beweis.* Sei λ ein Eigenwert mit Re λ ≥ 0, v_i die relative Abweichung von y_i, a_ij die Anteile am Druck in Stadt i. Elimination von x und z gibt

```
v_i · [ 1 + λ/r_i + (y_i*/x_i*)( 1 + γ_i/(λ + δ_i + μ_i) ) ] = Σ_j a_ij e_ij v_j .
```

Die Klammer hat Realteil ≥ 1 + y_i*/x_i* > 1/(1 − y_i*), weil x_i* < 1 − y_i* ist. Für w_i = |v_i|/(1 − y_i*) folgt w_i < Σ_j a_ij w_j ≤ max w für jedes i mit w_i > 0. Widerspruch. (Aus v = 0 folgt x̂ = ẑ = 0.) ∎

**Beide Grenzen sind scharf.** Oben: Satz 2 (b). Unten: Ist e(y0) < −1/(1 − y0), nimmt man zwei gleiche Städte, die sich nur gegenseitig anstecken, und Raten wie in 2 (b). Für v_1 = −v_2 ist die Klammer bei λ = 0 gleich 1/x* < −e
und wächst für λ → ∞ über alle Grenzen, also gibt es ein λ > 0.

**Offen: Reicht (C) mit steigendem g in Netzen für alle Verläufe?** Die Hinweise sprechen dafür (Abschnitt 7), ein Beweis fehlt. Die einfachen Funktionen aus Satz 1 reichen nicht, siehe `versuche/saettigung-schaerfste-bedingung.md`.

## 6. Satz 4: Auch die Empfänglichen nichtlinear, J_i = f_i(x_i) F_i

Nur Typ A, f_i stetig differenzierbar auf (0, 1], stetig in 0, f_i(0) = 0, f_i' > 0, und (S) für die g. In R0 kommt der Faktor f_i(1) dazu. Existenz und Eindeutigkeit des Gleichgewichts wie in Schritt 4.

**(a) Eine Stadt: ja, für jedes solche f** (g differenzierbar mit g'(0) < ∞ wie in Abschnitt 4). Mit dem Faktor 1/(f(x)g(y)) (Dulac) ist die Divergenz −[(δ + μ)f + (μ(1 − x) + δz)f']/(f²g) − (r/f)(y/g)' < 0. Es gibt also keine Umläufe. Das Ergebnis ist bekannt (Abschnitt 8).

**(b) Netz, kleine Störungen: ja, für jedes solche f.** Beweis wie Satz 3, mit x_i*f_i'(x_i*)/f_i(x_i*) > 0 als Faktor vor y_i*/x_i*. Die Klammer hat Realteil > 1 ≥ |e_ij|.

**(c) Netz, alle Verläufe: ja unter (X).** Für jede Stadt gebe es eine Zahl κ > 0 mit

```
(X)   R(x, u) = −ln w + u(w − 1) + κ(1 − 1/u)[ (1 − x*)(u − 1) + x − x* ] > 0      für 0 < x < 1, u > 0, außer x = x*, u = 1 ,      w = f(x*)/f(x) .
```

*Beweis.* V = Σ_i c_i { ∫_{x*}^{x} (1 − f(x*)/f(t)) dt + G(y) + κδy*/(δ + μ) · G(z) }. Mit σ = 1/w ist j = σφ, und Schritt 2 gibt −B ln σ statt −B ln s. Der Geburtenteil wird −cμ[ (1 − x*)h(1/σ) + (1 − 1/σ)(x − x*) ] ≤ 0.
Der Rest ist −D[ln σ − u + u/σ] + Dκ(1 − 1/u)y*(v − u), v = y/y*. Wegen y*(v − u) = −[(1 − x*)(u − 1) + x − x*] ist das −D·R. x bleibt von 0 weg, weil z es tut. Schluss wie Satz 1. ∎

Für f(x) = x gilt (X) mit κ = 1 (das ist Satz 1). Bei x → 1 sieht man, dass κ(1 − x*) zwischen 1 − f(x*)/f(1) und ln(f(1)/f(x*)) liegen muss. **Auf einem Gitter, also nur als Hinweis,** gilt (X) an allen sieben geprüften x* für x^a mit a = 0,3 bis 5 und für
x/(1 + cx) mit c = 1 und 3. Es gilt nicht überall für x^0,1, für x/(1 + 10x) und 1 − e^(−3x), also bei starker Sättigung **in den Empfänglichen**. Dort versagt nur diese Funktion V. In 3.489 simulierten Netzen mit c = 20 bis 1000 liefen alle Verläufe ins
Gleichgewicht. Das ist offen.

## 7. Was ohne die Bedingung passiert, und Nachrechnung

**Exakt, mit Brüchen gerechnet** (`sharp.py`):

| Beispiel (γ = 1/10, δ = 1, μ = 0, wenn nicht anders gesagt) | Folge |
|---|---|
| A. Eine Stadt, g = y(1 + 143y/614 + 1210y²/307), R0 ≈ 1,057, g steigt | **Drei** endemische Gleichgewichte y* = 1/10, 1/4, 1/2, das mittlere ist ein Sattel, die äußeren sind stabil. Der Start entscheidet |
| B. Eine Stadt, γ = 1, δ = 1/10, g = y³ + y/104, R0 ≈ 4,02 | Genau ein endemisches Gleichgewicht, und es stößt ab. Nach Poincaré-Bendixson schwingen alle anderen Verläufe mit Infizierten dauerhaft |
| C. Zwei gleiche Städte, die sich nur gegenseitig anstecken, g = y/(1 + 144y⁴), R0 ≈ 22 | Das gleiche Gleichgewicht in beiden ist instabil, obwohl eine Stadt allein nach Satz 2 immer dorthin läuft. Grund: g fällt zu steil |

Dass Ansteckung stärker als proportional mehrere Gleichgewichte und Schwingungen erlaubt, ist bekannt (Liu, Levin, Iwasa, Abschnitt 8).

**Programme** vom selben Verfasser wie der Beweis, `sh run_all.sh`, etwa zwei Minuten. Hinweise, keine Belege, außer `sharp.py`.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `check_v.py` | V' direkt aus dem Modell, Netze aus Typ A, I und II (nur K = 1), 1 bis 4 Städte, auch nahe am Rand | gesättigt: 0 von 6.863 Netzen > 0, y^p: 0 von 6.965. Formel (2) mit Rückkehrteil stimmt für A und II | g = y^p, p > 1: 6.276 von 6.861 Netzen > 0 |
| `local.py` | Satz 3 über Eigenwerte, 40.000 Netze | nie instabil. **Auch SEIRS nie instabil**, dort ohne Beweis | Steigungen 30 % größer: 6.958 instabil |
| `simulate.py` | Netze, die nur (C) erfüllen, dazu f(x) stark gesättigt | 4.009 und 3.489 Netze, alle ins Gleichgewicht | überproportional: 259 von 397 nicht |
| `forced_city.py` | Wie weit verstärkt eine Stadt Schwankungen, gemessen in der für (C) passenden Größe? | größtes Verhältnis 0,9997, nie über 1 | andere Größe: 50 |
| `susceptible.py` | (X) auf einem Gitter, V' in 300 Netzen mit f = x^a | nie > 0 | κ zu klein: 27 Netze > 0 |

Nicht numerisch geprüft: Typ II mit mehreren Schweregraden, Städte vom Typ I in Formel (2).

## 8. Was bekannt ist

[V] Volltext gelesen, [A] nur Abstract oder Suchauszug. Kurze Suche, kein MathSciNet, zbMATH oder Google Scholar.

- **Eine Population ist im Wesentlichen bekannt.** Korobeinikov und Maini 2005 ([doi 10.1093/imammb/dqi001](https://doi.org/10.1093/imammb/dqi001)) [A, laut PubMed]: Ist die Ansteckung konkav in den Infizierten, sind die Gleichgewichte stabil, und für g(I)h(S) ist die
  globale Stabilität bewiesen, für SIRS und SEIRS, unabhängig davon, wie sie von S abhängt. Korobeinikov 2006 ([doi 10.1007/s11538-005-9037-9](https://doi.org/10.1007/s11538-005-9037-9)) [A, laut PubMed]: SIR und SIRS mit allgemeinem f(S, I). Ferner Korobeinikov 2007
  (doi 10.1007/s11538-007-9196-y) [A]. Ob Bedingung (C) dort oder anderswo steht, weiß ich nicht.
- **Bedingung „g steigt, g/y fällt“ und Ungleichung (1)** sind das übliche Verfahren. Enatsu, Nakata, Muroya 2012 (Nonlinear Anal. RWA 13, 2120–2133) [A] behandeln SIRS mit Verzögerung und G(I) unter Bedingungen an die Rate des Immunitätsverlusts.
- **Viele Gruppen ohne Immunitätsverlust:** Guo, Li, Shuai 2006 und 2008 (Matrix-Baum-Satz). Li, Shuai, Wang 2010 (J. Math. Anal. Appl. 361, 38–47) [V] mit proportionaler Ansteckung. Für nichtlineare Ansteckung Yuan und Wang 2010, Sun 2010, Shu, Fan, Wei 2012 [A].
- **Viele Gruppen mit Immunitätsverlust:** Muroya, Enatsu, Kuniya 2013 (Nonlinear Anal. RWA 14, 1693–1704) [V]: proportionale Ansteckung, Bedingung μS* ≥ δR* in jeder Gruppe. **Wichtigste Lücke:** Tang, Teng, Jiang 2015, „Global behaviors for a class of multi-group SIRS
  epidemic models with nonlinear incidence rate“ (Taiwanese J. Math. 19(5)) [A] behandelt genau SIRS, viele Gruppen, nichtlineare Ansteckung. Laut Abstract gibt es für R0 > 1 hinreichende Bedingungen. Der Volltext war nicht abrufbar.
- **Ohne (S):** Liu, Levin, Iwasa 1986 (J. Math. Biol. 23, 187–204, doi 10.1007/BF00276956) [A]: Hopf-, Sattel-Knoten- und homokline Verzweigungen bei SIRS mit nichtlinearer Ansteckung. 1987 (J. Math. Biol. 25, 359–380) [A]: λI^pS^q mit mehreren Einzugsgebieten und periodischen
  Lösungen. Beispiele A und B sind also nicht als neu anzusehen.

## 9. Lean: der billigste Weg

Angesehen habe ich `lean/SIRS/Demography/` (Modell A), die anderen nur dem Aufbau nach. Schätzung, nicht ausprobiert.

1. **Modell:** `∑ j, W i j * s.y j` wird `∑ j, W i j * g i j (s.y j)`. Voraussetzungen an g als eigene Struktur: lokal Lipschitz auf ℝ, g 0 = 0, positiv, monoton auf [0, 1], g(y)/y fallend. Kein äußeres G_i, keine unendliche Steigung. Das hält den vorhandenen Beweis für
   Existenz und Eindeutigkeit fast unverändert (`contDiff_field` durch lokal Lipschitz ersetzen, `Solves.eq_of_eq` verlangt nur das).
2. **`Vdot_city` und `Vdot_eq`:** In `transmission_term` wird v' zu φ_ij. Es bleibt genau ein neuer Term β_ij (h(φ_ij) − h(v_j)), und ein neues kurzes Lemma: φ zwischen 1 und v ⇒ `hfun φ ≤ hfun v`. `waning_identity`, `demography_identity` und `Fractions.lean` (Kompaktheit, LaSalle, Stabilität) bleiben.
3. **Der eigentliche Aufwand ist das Gleichgewicht.** `Reduction.lean` führt es auf den linearen Fall zurück, das geht mit g nicht. Neu nötig: monotone Folge und Eindeutigkeit aus Schritt 4.
4. **Darum in zwei Etappen:** zuerst „*wenn* ein endemisches Gleichgewicht existiert, ist es das einzige und zieht alles an“ (Punkte 1 und 2, Eindeutigkeit fällt aus V' < 0 ab). Danach Existenz bei R0 > 1 und Aussterben bei R0 ≤ 1 (Vergleich mit dem linearen Modell).

Latenzzeit: dieselbe Änderung an derselben Stelle. Am billigsten ist es, g **vor** weiteren Lean-Sätzen (zwei Stadien) in das Modell aufzunehmen und den proportionalen Fall als g = id abzuleiten. Satz 2 und 3 lohnen vorerst nicht (Poincaré-Bendixson fehlt vermutlich in Mathlib, nicht nachgesehen).

## 10. Schwache Stellen

1. Niemand außer dem Verfasser hat die Beweise gelesen. Satz 1 für Typ I und II erbt jeden Fehler aus [IV]. Für Typ A und SEIRS genügt `erweiterung/SATZ.md` (B: dort Schritt 1 ebenso mit (1) ändern).
2. Am ehesten prüfen: Schritt 3 (wird die Form der Ansteckung in [IV] wirklich nirgends benutzt?), Satz 2 (a) ab „Kein geschlossener Umlauf“, Satz 4 (c).
3. Existenz von Lösungen, LaSalle bei nicht eindeutigen Lösungen (unendliche Steigung in 0), Perron-Frobenius und Poincaré-Bendixson sind benutzt, nicht bewiesen. Schritt 5 und 6 sind knapp.
4. Sättigung, die von der Bevölkerungsgröße, von x und y zugleich oder von der Zeit abhängt, ist nicht enthalten, ebenso Impfung, Todesfälle durch die Krankheit und δ = 0.
