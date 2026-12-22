# Ansteckung mit Sättigung: Läuft weiter jeder Verlauf ins Gleichgewicht?

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweise von Hand, nicht in Lean. Ein Prüfer hat sie gelesen und keinen Fehler gefunden (`pruefungen/pr-052.md`, Stand `ff797af`).
Danach sind vier seiner Befunde zum erklärenden Text eingearbeitet (Abschnitte 1, 2, 6b, 8), **diese Änderungen hat er nicht gelesen**. Sätze und Beweise sind unverändert. Kein Mathematiker hat das gelesen. Neuheit ist **nicht**
geprüft (Abschnitt 8). Baut auf `erweiterung/SATZ.md` und auf `verallgemeinerung/infektionsverlauf/SATZ.md` auf (Pull Request 46, Stand `8cc6bb7`, Prüfung in `pruefungen/pr-046.md`), hier kurz **[IV]**.

## 1. Antwort

**Ja.** Steigt die Ansteckung mit der Zahl der Infizierten, aber höchstens proportional, dann ändert sich nichts: Bei R0 > 1 läuft jeder Verlauf mit Infizierten in das eine Gleichgewicht,
bei R0 ≤ 1 stirbt die Infektion aus. Beliebig viele Städte, beliebige Raten.

| Frage | Ergebnis |
|---|---|
| SIRS mit Geburten, SEIRS, zwei ansteckende Stadien mit κ ≤ γ, dazu Typ II aus [IV] | **Ja**, unter Bedingung (S), sonst ohne neue Voraussetzung |
| Schwächste Bedingung, **eine** SIRS-Stadt | Bedingung (C), etwas schwächer als (S). Sie reicht. Ist sie irgendwo verletzt, gibt es Raten mit einem instabilen Gleichgewicht |
| Schwächste Bedingung, **viele** SIRS-Städte | Bedingung (C2) reicht für Stabilität gegen kleine Störungen und ist dafür scharf. **Ob sie für alle Verläufe reicht, ist offen** |
| Auch die Abhängigkeit von x allgemeiner, f(x) statt x | Eine Stadt: ja, für jedes steigende f. Viele Städte: gegen kleine Störungen ja, für alle Verläufe hier nur unter (X). **Inzwischen für jedes steigende f, ohne (X), aber ohne äußeres G_i und mit endlicher Steigung von g in 0 (behauptet):** `verallgemeinerung/allgemeines-f/SATZ.md` |
| Dazu **verschiedene Sterberaten**, offene Frage von Tang, Teng, Jiang 2015 | Für f(S) = S **ja**, ohne ihre Zusatzannahme (H\*), bei gleichen oder nicht zu verschiedenen Sterberaten (Bedingung (T)). Gegen kleine Störungen auch sonst, wenn f und g im Gleichgewicht differenzierbar sind und f' dort nicht überall 0 ist. Spätere Texte zeigen mehr, **ein Rest bleibt offen, kein Gegenbeispiel gefunden** (Tabelle in Abschnitt 6b) |
| Ansteckung stärker als proportional | **Nein im Allgemeinen.** Exakte Beispiele mit mehreren Gleichgewichten und mit Schwingungen |

## 2. Modell und Bedingungen

Modell und Bezeichnungen wie in [IV], Abschnitt 2: x empfänglich, I_q Anteil im Infektionsstadium q, z immun, Summe 1 je Stadt. **Neu ist nur** J_i, die Zahl der Neuansteckungen je Zeit:

```
J_i = x_i F_i ,      F_i = G_i( Σ_q W_iq g_iq(I_q) )            (Summe über die Stadien aller Städte)
```

Im SIRS-Fall ohne G ist das x_i Σ_j W_ij g_ij(y_j). Mit G_i kann auch der gesamte Ansteckungsdruck einer Stadt gesättigt sein.

**(S)** Jede Funktion g_iq auf [0, 1] und jedes G_i auf [0, ∞) ist stetig, 0 bei 0, sonst positiv, **monoton steigend** (Plateaus erlaubt), und **g(y)/y ist monoton fallend** (konstant erlaubt).

Beispiele: y, y/(1 + cy), 1 − e^(−cy), ln(1 + cy), min(y, c), y^p mit 0 < p ≤ 1. Konkav, **monoton steigend** und g(0) = 0 genügt. Konkav allein genügt auf [0, 1] nicht: g = y(1,01 − y) fällt ab y = 0,505, und V' kann dort positiv werden (exaktes Beispiel in `pruefungen/pr-052.md`, Befund 1). Differenzierbar muss g nicht sein.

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
Gleichgewicht. Ohne äußeres G_i und bei endlicher Steigung von g in 0 zeigt das inzwischen `verallgemeinerung/allgemeines-f/SATZ.md` ohne (X) (behauptet). Sonst ist es offen.

## 6b. Satz 5: Verschiedene Sterberaten, die offene Frage von Tang, Teng, Jiang

Tang, Teng, Jiang 2015 (Abschnitt 8, Volltext gelesen) untersuchen Netze mit

```
S_k' = b_k − Σ_j β_kj f_k(S_k) g_j(I_j) − μ_k1 S_k + δ_k R_k ,   I_k' = Σ_j β_kj f_k(S_k) g_j(I_j) − (μ_k2 + γ_k) I_k ,   R_k' = γ_k I_k − (μ_k3 + δ_k) R_k .
```

- **(H)** f_k und g_k sind lokal Lipschitz und streng steigend, g_k(0) = 0, 0 < g_k'(0) < ∞, und **I/g_k(I) steigt streng**. Im gedruckten Text (S. 1512) steht der Bruch so herum, nicht g(I)/I.
  (H) ist also Bedingung (S), streng und mit endlicher Steigung. Ihr Beweis benutzt genau das: Für ḡ(y) = g(yI*)/g(I*) ist (1 − 1/ḡ(y))(ḡ(y) − y) ≤ 0.
- (6) μ_k1 ≤ min(μ_k2, μ_k3). (7) β irreduzibel.
- **(H\*)** ist eine Bedingung nur an f_k und das Gleichgewicht. Für f(S) = S/(1 + λS), auch λ = 0, wird sie dort zu μ_k1 S_k* ≥ δ_k R_k*.

Bewiesen ist dort für R0 > 1: (H), (H\*), (6), (7) ⇒ jeder Verlauf läuft ins Gleichgewicht. **Als offen genannt** (Remark 3, Abschnitt 5): ob (H) ohne (H\*) reicht, und ob es ohne (6) geht.
Abschnitt 5 nennt noch eine **dritte offene Frage**: dieselben Ergebnisse für ein SEIRS-Modell mit einer gemeinsamen Gruppe S und E, mehreren Gruppen I_i, R_i und einem Rückfluss Σ r_j I_j nach E. **Dazu sagt dieser Text nichts,** kein Satz hier ist auf dieses Modell bezogen.
In (H) fehlt f_k(0) = 0. Ohne das kann S negativ werden, ich setze es voraus.

**Maßstab:** S_k0 = b_k/μ_k1 wird 1, also x = S/S_0 usw. (g passend umskaliert). Je Stadt a = μ_1, p = μ_2 − μ_1, q = μ_3 − μ_1, r = a + p + γ, d = a + q + δ:
x' = a(1 − x) − J + δz, y' = J − ry, z' = γy − dz, J = f(x)F. Die Summe x + y + z ist jetzt **nicht** konstant.

**Satz 5.** Es gelte (H), f_k(0) = 0, (7) und R0 > 1.

- **(a)** Es gibt genau ein endemisches Gleichgewicht. Sind f und g dort differenzierbar und ist f_k' > 0 in mindestens einer Stadt, ist es stabil gegen kleine Störungen.
  **Ohne (H\*), ohne (6), für jedes f.**
- **(b)** Ist f_k(S) = S und (6) erfüllt, und gilt in jeder Stadt (T) oder (T'), dann läuft jeder Verlauf mit Infizierten dorthin:

```
(T)    (μ_3 − μ_1) + δ (μ_2 − μ_1)/(γ + μ_2 − μ_1)  ≤  μ_1                    (T')   μ_1 S* ≥ δ R*   (die Bedingung aus der Arbeit)
```

(T) gilt immer bei gleichen Sterberaten. In Worten: Die zusätzliche Sterblichkeit ist klein gegen μ_1, gerechnet je Durchlauf (Anteil, der an der Infektion stirbt, mal Rate des Immunitätsverlusts). Für (b) genügen
(S) mit endlicher Steigung und g_kj statt g_j.

### Was das für die offene Frage heißt

**Nachtrag 22.12.2026:** Zwei spätere Texte beantworten mehr, als dieser Abschnitt zeigt. Die Tabelle ist entsprechend ergänzt, Sätze und Beweise hier sind unverändert. **[AF]** ist `verallgemeinerung/allgemeines-f/SATZ.md` (Status behauptet, Handbeweis,
geprüft in `pruefungen/pr-089.md`), **[HS]** ist `verallgemeinerung/hauptsatz/SATZ.md` (verlangt δ > 0 in jeder Stadt, auch in Lean).

| Fall, immer mit (H), (7), R0 > 1 | Antwort |
|---|---|
| f(S) = S, gleiche Sterberaten, alle g | **Ja, (H) reicht.** (H\*) ist unnötig |
| f(S) = S, verschiedene Sterberaten mit (6), alle g | **Ja.** Hier gezeigt, wenn (T) oder (T') in jeder Stadt gilt, **ohne diese Bedingungen in [HS]**, dort mit δ > 0 in jeder Stadt |
| Allgemeines f, gleiche Sterberaten, eine Stadt | **Ja** nach [AF]. Hier gezeigt für glatte f und g (Satz 4a, bekannt) |
| Allgemeines f, gleiche Sterberaten, Netz | **Ja, für jedes f, nach [AF].** (X) ist dafür unnötig. Hier gezeigt nur für glattes f mit (X) (Satz 4c), und bewiesen ist (X) nur für f(S) = S |
| Allgemeines f, verschiedene Sterberaten | Nur gegen kleine Störungen: **ja, auch ohne (6)**, wenn f und g im Gleichgewicht differenzierbar sind und dort f_k' > 0 in mindestens einer Stadt ist (Satz 5a). Für alle Verläufe: ja, wenn die Raten (A) und (D) aus [AF] erfüllen, **sonst offen** |
| f oder g nur wie in (H), also nicht differenzierbar | Alle Aussagen aus [AF] und [HS] gelten auch dann. Die Sätze 4 und 5(a) hier verlangen bei anderem f Differenzierbarkeit |
| Gegenbeispiel unter (H) | **Keines gefunden.** Ein zweites endemisches Gleichgewicht gibt es nie. Sind f und g im Gleichgewicht differenzierbar, hat es keinen Eigenwert mit positivem Realteil. Stabil ist es nachweislich, wenn dazu f_k' > 0 in mindestens einer Stadt ist |
| Läse man „g(I)/I steigt“ | Nein, Beispiele A und B aus Abschnitt 7. Das ist aber nicht (H) |

„Glatt“ heißt wie in Satz 4: f stetig differenzierbar mit f' > 0. (H) allein verlangt das nicht. **Im Netz offen ist damit für alle Verläufe noch:** allgemeines f bei verschiedenen Sterberaten, wenn (A) oder (D) aus [AF] verletzt ist, f(S) = S ohne (6), soweit weder [AF] noch die Bedingung (K) aus [HS] noch (B) aus `verallgemeinerung/ohne-ordnung/SATZ.md` greift, und f(S) = S mit (6), wenn eine Stadt δ = 0 hat und eine andere mit δ > 0 die Bedingungen (D), (T) und (T') verletzt.

Satz 4 ist für Summe 1 bewiesen. Bei gleichen Sterberaten strebt die Summe gegen 1, und der Schluss am Ende dieses Abschnitts überträgt das Ergebnis.

### Beweis (a)

Im Gleichgewicht ist x = 1 − TJ mit T = (1 − δγ/(dr))/a > 0. J = f(1 − TJ)F hat zu jedem F > 0 genau eine Lösung J = Φ(F), Φ steigt, und Φ(tF) > tΦ(F) für 0 < t < 1. Weiter wie Schritt 4 in Abschnitt 3.
Sei λ ein Eigenwert mit Re λ ≥ 0. Elimination wie in Satz 3 gibt mit e_f = x*f'(x*)/f(x*) ≥ 0

```
v_i · [ 1 + λ/r + e_f (y*/x*) · ( λ + μ_2 + γ(λ + μ_3)/(λ + μ_3 + δ) ) / (λ + μ_1) ] = Σ_j a_ij e_ij v_j ,        0 ≤ e_ij ≤ 1 .
```

Sei Im λ ≥ 0, sonst konjugieren. λ + μ_2, (λ + μ_3)/(λ + μ_3 + δ) und λ + μ_1 haben alle ein Argument in [0°, 90°). Der Quotient hat also positiven Realteil, und die Klammer hat Betrag > 1 (für e_f = 0 und λ = 0 ist sie 1, siehe unten).
Für das größte |v_i| ist das ein Widerspruch. Aus v = 0 folgt ẑ = x̂ = 0. *Sonderfall:* Bei λ = 0 und e_f = 0 in einer Stadt bleibt |v_i| ≤ Σ a_ij|v_j|. Das ist nur ausgeschlossen, wenn wegen der Irreduzibilität eine Stadt e_f > 0 oder
Σ a_ij e_ij < 1 hat. Darum die Voraussetzung an f_k'. Einen Eigenwert mit positivem Realteil gibt es auch ohne sie nicht. ∎

### Beweis (b)

Bezeichnungen wie in Abschnitt 3, w = u − 1, σ = s − 1, D = δz*. Neu sind

```
c̃ = 1 + p/γ ,   n = x + y + c̃z ,   ε = c̃(q + δ) − δ = c̃q + δp/γ ≥ 0 ,        dann   n' = a(1 − n) − εz .
N = n* = x* + y* + c̃z* = 1 − εz*/a ,   ν = n/N ,   x̂ = x*/N ,   ĉ = c̃z*/N ,   X = x/N = x̂s ,   b = N/(1 − N) .
```

(c̃ und die Größe n stehen auch in der Arbeit.) Zuerst ε > 0. Wegen y ≥ 0 ist **X + ĉu ≤ ν**. Und (T) heißt ε ≤ a c̃, also 1 − N ≤ c̃z*, also **bĉ ≥ 1**, insbesondere b ≥ 1.

**V = Σ_i c_i [ G(x_i) + G(y_i) + W_i(z_i, n_i) ]** mit den Gewichten c aus Schritt 2. Schritt 2 gibt wegen a(1 − x*) + δz* = J* unverändert

```
V' ≤ − Σ c_i { B-Glieder ≥ 0  +  a[ h(1/s) + x* h(s) ]  +  D[ ln s − u + u/s ]  −  W_i' } .
```

Es genügt also je Stadt ein W mit W' ≤ D[ln s − u + u/s] + a[h(1/s) + x*h(s)].

**Fall (T).** W = (D/(γN)) ∫φ(z/z*)dz + (δ/ε) ∫ln(n/N)dn mit φ(u) = 1 − 1/u für u ≤ 1 und φ(u) = u − 1 für u ≥ 1. W ist einmal stetig differenzierbar, minimal bei (z*, N).
Aus z' = γy*(v − u), y*(v − u) = (n − N) − x*σ − (y* + c̃z*)w und n' = −a(n − N) − εz*w folgt D[ln s − u + u/s] − W' = D·E mit

```
E = ln s − u + u/s + φ(u)[ x̂σ + (1 − x̂)w − (ν − 1) ] + ln ν · [ b(ν − 1) + w ] .
```

**Behauptung: E ≥ 0, solange X + ĉu ≤ ν ≤ 2,7 ist.** (n ≤ 1 heißt ν ≤ 1/N = 1 + 1/b ≤ 2.)

*u < 1.* Setzt man s = X/x̂ ein, hängt E von x̂ nur über x̂(1 + u(1/X − 1)) − ln x̂ ab. Das Minimum über alle x̂ > 0 gibt

```
E ≥ ln( u + X(1 − u) ) − ln ν + u ln ν + (ν − X)(1/u − 1) + b(ν − 1) ln ν .
```

Das ist konkav in X, also am kleinsten bei X = ν oder X → 0. Bei X = ν ist ln(u + (1 − u)ν) ≥ (1 − u) ln ν, weil ln konkav ist, also E ≥ 0. Bei X → 0 steht dort h(ν/u) + 1 − ν + u ln ν + b(ν − 1) ln ν. Für ν ≤ 1, ℓ = −ln ν,
ist das wegen b ≥ 1 und u ≤ 1 mindestens (1 − ν)(1 + ℓ) − ℓ = 1 − ν(1 + ℓ) ≥ 0. Für ν ≥ 1 ist h(ν/u) + 1 − ν + u ln ν = ν(1/u − 1) + ln u − (1 − u) ln ν, und mit ν ≥ 1 + ln ν ist das mindestens
[1/u − 1 − ln(1/u)] + (1/u − 2 + u) ln ν ≥ 0.

*u ≥ 1.* Hier ist E = E1 + E2 mit

```
E1 = h(1/s) − wσ(1/s − x̂) + ½(1 − x̂)w² ,          E2 = ½(1 − x̂)w² − w h(ν) + b(ν − 1) ln ν .
```

E1: Ist s ≤ 1 oder 1/s ≤ x̂, ist jedes Glied ≥ 0. Sonst ist 0 ≤ σ(1/s − x̂) ≤ (1 − x̂)(1 − 1/s), und (1 − 1/s)² ≤ 2h(1/s), also ist die Diskriminante in w ≤ 0.
E2: Für ν ≤ ½ ist w ≤ u ≤ ν/ĉ ≤ bν ≤ b(1 − ν) und h(ν) ≤ ℓ, also w h(ν) ≤ b(1 − ν)ℓ. Für ν ≥ ½ genügt h(ν)² ≤ 2(1 − x̂)b(ν − 1) ln ν, und (1 − x̂)b ≥ ĉb ≥ 1. Auf [½, 1] ist h(ν) ≤ 0,8(1 − ν)² ≤ 0,4(1 − ν) und
ln(1/ν) ≥ 1 − ν. Auf [1; 2,7] ist h(ν) ≤ (ν − 1)²/2 und ln ν ≥ (ν − 1)/ν, und ν(ν − 1)² ≤ 8. ∎ (Behauptung)

**Fall (T').** W = (δ/(γx*))(z − z*)²/2 + (δ/(εx*))(n − N)²/2. Die gemischten Glieder heben sich auf, und D[ln s − u + u/s] − W' ist mindestens D[h(1/s) + (u − 1)σ²/s]. Wegen u ≥ 0 und σ²/s = h(s) + h(1/s) ist das ≥ −D h(s),
und a x* h(s) gleicht es aus. Das ist im Kern der Beweis der Arbeit.

**ε = 0** heißt p = q = 0. Dann ist n' = a(1 − n), auf jeder Häufungsmenge ist n = 1 = N, W hat nur den z-Teil, und E ≥ 0 gilt wie oben mit ν = 1.

**Schluss.** Sei Ω die Menge der Häufungspunkte eines Verlaufs mit Infizierten. Aus n' ≤ a(1 − n) folgt n ≤ 1 auf Ω. (i) Ω enthält Punkte mit y ≠ 0. Sonst liegt Ω ganz in y = 0, dort ist z' = −dz und x' = a(1 − x) + δz, und
beschränkt für alle Zeiten bleibt nur z = 0, x = 1. In der Nähe dieses Zustands wächst aber bei R0 > 1 die Summe Σ ℓ_i y_i, ℓ der linke Perron-Vektor von K. (ii) Der Verlauf in Ω durch einen solchen Punkt ist nach kurzer Zeit in allen
Komponenten positiv. Längs ihm ist V' ≤ 0, also bleibt er von 0 weg und läuft gegen eine Menge mit V' = 0. Dort ist s = 1 (Glied a) und v = φ = J/J*. Aus y' = J − ry = 0 sind y, J konstant, aus x' = 0 folgt z konstant, also J = J* (aus
x = 1 − TJ). Das endemische Gleichgewicht liegt also in Ω. (iii) Es ist stabil: V hat dort ein striktes Minimum, und in der Nähe ist V' ≤ 0. Für Städte mit ε = 0 nimmt man K(n − 1)² mit großem K dazu, das gleicht das einzige zusätzliche Glied
−Dφ(u)(ν − 1) aus, weil E bei ν = 1 in der Nähe mindestens ein Vielfaches von σ² + w² ist. Aus (ii) und (iii) folgt Ω = {Gleichgewicht}. ∎

**Warum (T)?** (T) und (T') sind die Bedingungen, unter denen die beiden Funktionen V nachweislich reichen. **Sind beide verletzt, reicht im Allgemeinen keine von beiden.** Beispiele mit einer Stadt, f(S) = S, gefunden vom Prüfer
(`pruefungen/pr-052.md`, Befund 2), hier mit `death_rates.py` in Gleitkomma nachgerechnet:

| Funktion aus Fall | μ_1, p, q, γ, δ | g | x* | x/x*, y/y*, z/z* | V'/J* |
|---|---|---|---|---|---|
| (T) | 1/50, 2, 0, 9, 900 | y | 1/100 | 217/1000, 195/2, 2367/500 | 110,5 |
| (T') | 1/1000, 1/10, 0, 2, 20 | y/(1 + 1000y) | 1/100 | 147/10, 27/10, 1/10 | 2,34 |

Das widerlegt nur diese Funktionen, nicht die Aussage: In den Simulationen lief auch dort alles ins Gleichgewicht (Hinweis, kein Beleg). Für den offenen Rest braucht man eine andere Funktion. Dass `death_rates.py lyapunov` in 4.000 Netzen, in denen mindestens eine
Stadt (T) und (T') verletzt, kein V' > 0 fand, sagt nichts: Es benutzt in Städten ohne (T) die Funktion aus (T'), und Zufallszustände treffen die seltenen Verletzungen nicht.

## 7. Was ohne die Bedingung passiert, und Nachrechnung

**Exakt, mit Brüchen gerechnet** (`sharp.py`):

| Beispiel (γ = 1/10, δ = 1, μ = 0, wenn nicht anders gesagt) | Folge |
|---|---|
| A. Eine Stadt, g = y(1 + 143y/614 + 1210y²/307), R0 ≈ 1,057, g steigt | **Drei** endemische Gleichgewichte y* = 1/10, 1/4, 1/2, das mittlere ist ein Sattel, die äußeren sind stabil. Der Start entscheidet |
| B. Eine Stadt, γ = 1, δ = 1/10, g = y³ + y/104, R0 ≈ 4,02 | Genau ein endemisches Gleichgewicht, und es stößt ab. Nach Poincaré-Bendixson schwingen alle anderen Verläufe mit Infizierten dauerhaft |
| C. Zwei gleiche Städte, die sich nur gegenseitig anstecken, g = y/(1 + 144y⁴), R0 ≈ 22 | Das gleiche Gleichgewicht in beiden ist instabil, obwohl eine Stadt allein nach Satz 2 immer dorthin läuft. Grund: g fällt zu steil |

Dass Ansteckung stärker als proportional mehrere Gleichgewichte und Schwingungen erlaubt, ist bekannt (Liu, Levin, Iwasa, Abschnitt 8).

**Programme** vom selben Verfasser wie der Beweis, `sh run_all.sh`, etwa zweieinhalb Minuten. Hinweise, keine Belege, außer `sharp.py`.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `check_v.py` | V' direkt aus dem Modell, Netze aus Typ A, I und II (nur K = 1), 1 bis 4 Städte, auch nahe am Rand | gesättigt: 0 von 6.863 Netzen > 0, y^p: 0 von 6.965. Formel (2) mit Rückkehrteil stimmt für A und II | g = y^p, p > 1: 6.276 von 6.861 Netzen > 0 |
| `local.py` | Satz 3 über Eigenwerte, 40.000 Netze | nie instabil. **Auch SEIRS nie instabil**, dort ohne Beweis | Steigungen 30 % größer: 6.958 instabil |
| `simulate.py` | Netze, die nur (C) erfüllen, dazu f(x) stark gesättigt | 4.009 und 3.489 Netze, alle ins Gleichgewicht | überproportional: 259 von 397 nicht |
| `forced_city.py` | Wie weit verstärkt eine Stadt Schwankungen, gemessen in der für (C) passenden Größe? | größtes Verhältnis 0,9997, nie über 1 | andere Größe: 50 |
| `susceptible.py` | (X) auf einem Gitter, V' in 300 Netzen mit f = x^a | nie > 0 | κ zu klein: 27 Netze > 0 |
| `death_rates.py lyapunov` | Satz 5 (b): V' direkt aus dem Modell, 4.000 Netze mit (T) oder (T') in jeder Stadt | nie > 0 | V ohne den n-Teil: 505 von 4.000 Netzen > 0 |
| `death_rates.py city` | die Behauptung E ≥ 0, 1.500 extreme Ratensätze, 16,5 Mio. Zustände, Grenzfälle mit 60 Stellen | nie < 0 | bĉ = 0,05: 626 Ratensätze < 0 |
| `death_rates.py local` | Satz 5 (a), 40.000 Netze, beliebige Sterberaten | nie instabil | Elastizitäten bis 3: 6.740 von 10.000 instabil |
| `death_rates.py simulate` | f(S) = S, (T) und (T') in jeder Stadt verletzt | 250 von 250 Netzen ins Gleichgewicht | keine |

Nicht numerisch geprüft: Typ II mit mehreren Schweregraden, Städte vom Typ I in Formel (2).

## 8. Was bekannt ist

[V] Volltext gelesen, [A] nur Abstract oder Suchauszug. Kurze Suche, kein MathSciNet, zbMATH oder Google Scholar.

- **Eine Population ist im Wesentlichen bekannt.** Korobeinikov und Maini 2005 ([doi 10.1093/imammb/dqi001](https://doi.org/10.1093/imammb/dqi001)) [A, laut PubMed]: Ist die Ansteckung konkav in den Infizierten, sind die Gleichgewichte stabil, und für g(I)h(S) ist die
  globale Stabilität bewiesen, für SIRS und SEIRS, unabhängig davon, wie sie von S abhängt. Korobeinikov 2006 ([doi 10.1007/s11538-005-9037-9](https://doi.org/10.1007/s11538-005-9037-9)) [A, laut PubMed]: SIR und SIRS mit allgemeinem f(S, I). Ferner Korobeinikov 2007
  (doi 10.1007/s11538-007-9196-y) [A]. Ob Bedingung (C) dort oder anderswo steht, weiß ich nicht.
- **Bedingung „g steigt, g/y fällt“ und Ungleichung (1)** sind das übliche Verfahren. Enatsu, Nakata, Muroya 2012 (Nonlinear Anal. RWA 13, 2120–2133) [A] behandeln SIRS mit Verzögerung und G(I) unter Bedingungen an die Rate des Immunitätsverlusts.
- **Viele Gruppen ohne Immunitätsverlust:** Guo, Li, Shuai 2006 und 2008 (Matrix-Baum-Satz). Li, Shuai, Wang 2010 (J. Math. Anal. Appl. 361, 38–47) [V] mit proportionaler Ansteckung. Für nichtlineare Ansteckung Yuan und Wang 2010, Sun 2010, Shu, Fan, Wei 2012 [A].
- **Viele Gruppen mit Immunitätsverlust:** Muroya, Enatsu, Kuniya 2013 (Nonlinear Anal. RWA 14, 1693–1704) [V]: proportionale Ansteckung, Bedingung μS* ≥ δR* in jeder Gruppe. **Am nächsten:** Tang, Teng, Jiang 2015, „Global behaviors for a class of multi-group SIRS
  epidemic models with nonlinear incidence rate“ (Taiwanese J. Math. 19(5), 1509–1532, doi 10.11650/tjm.19.2015.4205) [V]: SIRS, viele Gruppen, β_kj f_k(S_k) g_j(I_j), verschiedene Sterberaten, globale Stabilität bei R0 > 1 unter (H) und (H\*). Vergleich in Abschnitt 6b.
  Von ihren drei offenen Fragen (ohne (H\*), ohne (6), ein SEIRS-Modell mit mehreren infektiösen Gruppen) betrifft dieser Text nur die ersten beiden, und die nur zum Teil.
  Ob jemand ihre offene Frage seit 2015 beantwortet hat, ist **nicht geklärt**: zwei Websuchen und eine Suche auf alphaXiv am 22.12.2026 ergaben nichts, die Arbeiten, die sie zitieren, habe ich nicht durchgesehen.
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

1. Gelesen haben die Beweise nur der Verfasser und ein Prüfer, beide Claude Opus 5.6. Satz 1 für Typ I und II erbt jeden Fehler aus [IV]. Für Typ A und SEIRS genügt `erweiterung/SATZ.md` (B: dort Schritt 1 ebenso mit (1) ändern).
2. Am ehesten prüfen: Schritt 3 (wird die Form der Ansteckung in [IV] wirklich nirgends benutzt?), Satz 2 (a) ab „Kein geschlossener Umlauf“, Satz 4 (c).
3. Existenz von Lösungen, LaSalle bei nicht eindeutigen Lösungen (unendliche Steigung in 0), Perron-Frobenius und Poincaré-Bendixson sind benutzt, nicht bewiesen. Schritt 5 und 6 sind knapp.
4. Sättigung, die von der Bevölkerungsgröße, von x und y zugleich oder von der Zeit abhängt, ist nicht enthalten, ebenso Impfung. Todesfälle durch die Krankheit nur in Satz 5, also nur für SIRS.
5. Satz 5 (b) ist am 22.12.2026 zuletzt entstanden und am wenigsten abgelagert. Zuerst prüfen: die Behauptung E ≥ 0, die Umrechnung von W', und Punkt (iii) im Schluss.
