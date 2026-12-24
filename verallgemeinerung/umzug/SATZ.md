# Umzug zwischen Städten: Sätze, Beweise, Gegenbeispiele

Stand 24.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Beweise von Hand, nicht in Lean, von keinem Mathematiker gelesen. Eine zweite Sitzung hat Sätze und Beispiele mit eigenen Programmen bestätigt (`pruefungen/pr-217.md`, zur Fassung 3498103); ihre Befunde sind hier eingearbeitet. Die Bemerkung zu Satz 3, der Absatz zu Liu und Tian in Abschnitt 8 und E1c kamen später dazu, geprüft in `pruefungen/pr-227.md`. Neuheit nicht belegt (Abschnitt 8). Kurzfassung für Nichtmathematiker: `BERICHT.md`. Vorgänger: `verallgemeinerung/netzsatz-reisende/SATZ.md`, Abschnitt 6.

## 1. Modell

```
x_i' = δ_i z_i − x_i f_i + Σ_j P_ij x_j          f_i = Σ_j W_ij y_j ,   x + y + z = 1 in jeder Stadt
y_i' = x_i f_i − γ_i y_i + Σ_j P_ij y_j
z_i' = γ_i y_i − δ_i z_i + Σ_j P_ij z_j                                                                    (1)
```

P_ij ≥ 0 (i ≠ j), Zeilensummen 0. Alle ziehen gleich schnell um, ob gesund, infiziert oder immun. Zieht jeder mit Rate q_ji von j nach i und sind die Einwohnerzahlen N im Gleichgewicht, dann ist P_ij = q_ji N_j/N_i, also N^T P = 0. m_i = −P_ii ist die Wegzugsrate aus Stadt i, 1/m_i die mittlere Aufenthaltsdauer.
„**Ausgeglichener Verkehr**“ heißt: N_i P_ij = N_j P_ji, es ziehen je Zeit gleich viele von i nach j wie zurück. Zwei Städte sind immer ausgeglichen.
„**Ansteckung nur zu Hause**“ heißt: W_ij = 0 für i ≠ j, β_i = W_ii. Alle γ_i, δ_i > 0, W ≥ 0, W + P unzerlegbar.

E = (x*, y*, z*) ist ein Gleichgewicht mit Infizierten. Bei R0 = ϱ((diag γ − P)^(−1) W) > 1 gibt es eines (gleichmäßige Persistenz und Fixpunktsatz, Standard, z. B. Li und Shuai 2009, Proposition 3.2). Alle x*, y*, z* sind > 0.

## 2. Satz 1: eine Bedingung je Stadt

Setze k_i = δ_i z_i*/γ_i.

> **Satz 1.** In jeder Stadt gelte
>
> **(A)** W_ii (1 − z_i*) ≥ γ_i  und
> **(B)** (k_j/k_i) · (m_i + W_ii y_i*) ≤ γ_i + δ_i + m_i  für jedes j ≠ i mit P_ji > 0.
>
> Dann ist E das einzige Gleichgewicht mit Infizierten, es ist stabil, und jeder Verlauf mit y(0) ≠ 0 läuft dorthin.

In Worten: (A) R-Wert der Stadt aus Ansteckungen in ihr selbst, mal Anteil der nicht Immunen, ist mindestens 1. Das ist gleichbedeutend damit, dass von außen höchstens W_ii y_i*² Infektionen je Zeit dazukommen (Zuzug minus Wegzug von Infizierten, plus Ansteckung aus anderen Städten). (B) ist bei Aufenthalten, die viel länger dauern als die Krankheit, praktisch immer erfüllt: Links steht dann eine kleine Rate, rechts γ. In 6,4 Millionen Zufallsnetzen fiel die etwas schwächere Form (b) aus dem Beweis nur bei 0,3 % derer aus, die (A) erfüllten (Abschnitt 7). (B) selbst hat der Prüfer ausgezählt: bei Aufenthalten ab 100 Krankheitsdauern kein Ausfall in 2,9 Millionen Netzen mit (A). Ausnahme ist ein sehr großes R: Bei R = 30 und Immunität 25 verletzen schon gleiche Städte (B).

Ohne Umzug und ohne Ansteckung aus anderen Städten gilt in (A) W_ii x_i* = γ_i, (A) ist dann immer erfüllt.

### Beweis

h(r) = r − 1 − ln r, e(u) = u ln u − u + 1, D(a, b) = e(a) − e(b) − (a − b) ln b, alle ≥ 0. s, v, u sind die Verhältnisse von x, y, z zum Gleichgewicht.

**Gewichte.** M = diag(x*)W − diag(γ) + P hat Einträge ≥ 0 außerhalb der Diagonale, ist unzerlegbar, und M y* = 0. Also gibt es c > 0 mit c^T M = 0:

```
Σ_{k≠i} c_k P_ki = c_i (γ_i + m_i) − Σ_k c_k x_k* W_ki .                                                   (2)
```

**Funktion.** V = Σ_i c_i [ x_i* h(s_i) + y_i* h(v_i) + k_i z_i* e(u_i) ].

**Formel.** Mit J_ij = x_i* W_ij y_j* und Summen über i ≠ j bei P:

```
V' = − Σ_ij c_i J_ij h(s_i v_j/v_i) − Σ_{i≠j} c_i P_ij [ y_j* h(v_j/v_i) + x_j* h(s_j/s_i) + k_i z_j* D(u_j, u_i) ]
     − Σ_i c_i δ_i z_i* [ (1 − x_i) h(u_i/s_i) + (1 − x_i*) e(u_i) + x_i* e(s_i) ]
     + Σ_i x_i* (c^T P)_i h(s_i) + Σ_i [ z_i* ((ck)^T P)_i − c_i k_i (P z*)_i ] e(u_i) .                       (3)
```

*x und y.* Mit den Gleichgewichtsgleichungen ist der Beitrag der Stadt i (ohne c_i)

```
δz*[ h(u) − h(s) − h(u/s) ] + J_i h(s_i) + Σ_j J_ij [ h(v_j) − h(v_i) − h(s_i v_j/v_i) ]
  + Σ_{j≠i} P_ij x_j* [ h(s_j) − h(s_i) − h(s_j/s_i) ] + Σ_{j≠i} P_ij y_j* [ h(v_j) − h(v_i) − h(v_j/v_i) ] ,   J_i = Σ_j J_ij .
```

Benutzt wird nur (1 − 1/a)(b − a) = h(b) − h(a) − h(b/a) und für die Ansteckung (1 − 1/s)(1 − s v_j) + (1 − 1/v_i)(s v_j − v_i) = 2 − 1/s + v_j − v_i − s v_j/v_i. Summiert mit c heben sich die h(v) wegen (2) weg. Der Faktor vor h(s_i) ist c_i(J_i − δz_i* − Σ_{j≠i} P_ij x_j*) + x_i* Σ_{k≠i} c_k P_ki = x_i*(c^T P)_i, weil J_i − δz_i* = (Px*)_i. Es bleibt c_i δz_i* [h(u_i) − h(u_i/s_i)] = c_i δz_i* [u_i(1 − 1/s_i) − ln s_i].
*z.* Aus y = 1 − x − z folgt z_i' = −γ_i x_i*(s_i − 1) − (γ_i + δ_i + m_i) z_i*(u_i − 1) + Σ_{j≠i} P_ij z_j*(u_j − 1). Multipliziert mit c_i k_i ln u_i. Es ist k_i γ_i = δ_i z_i* und (γ_i + δ_i + m_i) z_i* = γ_i(1 − x_i*) + Σ_{j≠i} P_ij z_j*. Der Umzugsteil ist also c_i k_i Σ_{j≠i} P_ij z_j* (u_j − u_i) ln u_i = c_i k_i Σ_{j≠i} P_ij z_j* [e(u_j) − e(u_i) − D(u_j, u_i)].
*Zusammen* bleibt je Stadt −c_iδz_i* { ln s − u(1 − 1/s) + ln u [x*(s − 1) + (1 − x*)(u − 1)] }, und die Klammer ist (1 − x)h(u/s) + (1 − x*)e(u) + x*e(s) (`stufe2/bauform/SATZ.md`, Schritt 3). ∎ (3)

`formula_check.py` rechnet V' direkt aus dem Modell und aus (3): gleich bis 10^(−13), mit falschen Gewichten nie.

**Vorzeichen.** Die beiden letzten Summen in (3) sind die einzigen, die positiv sein können.
- *s:* Der Term j = i in der ersten Summe gibt −c_i J_ii h(s_i), J_ii = x_i* W_ii y_i*. Es genügt also **(a)** (c^T P)_i ≤ c_i W_ii y_i*. Nach (2) ist (c^T P)_i = c_i γ_i − Σ_k c_k x_k* W_ki ≤ c_i(γ_i − x_i* W_ii). Mit (A) und 1 − z* = x* + y* folgt (a).
- *u:* Wegen γ_i(1 − x_i*) = (γ_i + δ_i) z_i* − (Pz*)_i genügt **(b)** ((ck)^T P)_i ≤ c_i k_i(γ_i + δ_i). Nach (a) ist Σ_{j≠i} c_j P_ji ≤ c_i(m_i + W_ii y_i*), also Σ_{j≠i} c_j k_j P_ji ≤ c_i · max k_j · (m_i + W_ii y_i*), und (B) gibt (b).

Es bleibt V' ≤ −Σ_i c_i δ_i z_i* [ (1 − x_i) h(u_i/s_i) + x_i* e(s_i) ]. Bei V' = 0 ist s_i = 1, wegen y_i > 0 ist x_i < 1, also u_i = 1. Also V' < 0 außer in E.

**Konvergenz.** Für t > 0 sind alle y_i > 0 (W + P unzerlegbar, x_i > 0), dann z_i > 0 wegen z_i' ≥ γ_i y_i − (δ_i + m_i) z_i, dann x_i > 0: Bei x_i = 0 wäre x_i' ≥ δ_i z_i > 0. (Zuerst x_i ≥ 0; ist anfangs x_i = 0 und z_i = 0, dann ist y_i = 1 und z_i' > 0.) V fällt, also bleiben x_i und y_i über einer festen Zahl > 0, dann auch z_i. Auf dieser kompakten Menge ist V' < 0 außer in E, also läuft alles nach E. V ist nahe E positiv definit, also ist E stabil. Ein zweites solches Gleichgewicht müsste ebenfalls nach E laufen. ∎

(a) und (b) sind etwas schwächer als (A) und (B), man muss dafür aber c ausrechnen.

## 3. Satz 2: seltener Umzug, Bedingung nur an die Raten

Ansteckung nur zu Hause, γ und δ in allen Städten gleich, m = größte Wegzugsrate, μ = m/δ, ϱ = min_i β_i/(γ + m).

> **Satz 2.** P sei unzerlegbar, δ ≤ γ/20, μ ≤ 1, ϱ > 1 + μ und
> **(ϱ − 1 − μ)² ≥ 1,1 μ (ϱ + μ).**
> Dann gilt für jedes Umzugsmuster und beliebige Stadtgrößen: Es gibt genau ein Gleichgewicht mit Infizierten, es ist stabil, und jeder Verlauf mit Infizierten läuft dorthin.

| ϱ | 1,2 | 1,5 | 2 | 3 | 4 | ab 4,45 |
|---|---|---|---|---|---|---|
| größtes μ | 0,023 | 0,094 | 0,237 | 0,544 | 0,858 | 1 |
| mittlerer Aufenthalt in jeder Stadt mindestens … mal die mittlere Immunitätsdauer | 43 | 10,7 | 4,3 | 1,9 | 1,2 | 1 |

ϱ ist etwas kleiner als der kleinste R-Wert min β_i/γ. Mit diesem R-Wert statt ϱ und der ungünstigsten Immunität (20 Krankheitsdauern) braucht man für R = 1,5 / 2 / 3 / 4 das 10,9- / 4,35- / 1,93- / 1,24-Fache, und Aufenthalt gleich Immunität genügt ab R = 4,67. Das ist die Tabelle in `BERICHT.md`.

*Beweis.* R0 > 1, denn W − γ + P angewandt auf (1, …, 1) ist β_i − γ > 0. Sei E ein Gleichgewicht. Wir zeigen (A) und (b).

*Untere Schranke.* Aus y_i' = 0: β_i x_i* ≤ γ + m, also x_i* ≤ 1/ϱ. Aus z_i' = 0 und z ≤ 1: (δ + m_i) z_i* ≤ γ y_i* + m_i. Mit z_i* ≥ 1 − 1/ϱ − y_i* folgt y_i* ≥ [δ − (δ + m)/ϱ]/(γ + δ + m) = δ(ϱ − 1 − μ)/(ϱ(γ + δ + m)).
*Obere Schranke.* In der Stadt mit dem größten y* =: Y ist (Py*)_i ≤ 0, also γY ≤ J_i = δ z_i* + (Px*)_i ≤ δ(1 − Y) + m/ϱ. Also Y ≤ δ(1 + μ/ϱ)/(γ + δ).
*(A).* Bei Ansteckung nur zu Hause ist β_i x_i* = γ − (Py*)_i/y_i*, also (A) ⇔ (Py*)_i ≤ β_i y_i*². Es genügt mY ≤ ϱ(γ + m) y_i*². Mit beiden Schranken genügt

```
(ϱ − 1 − μ)² ≥ μ(ϱ + μ) K ,   K = (γ + δ + m)²/((γ + m)(γ + δ)) ,
```

und für δ, m ≤ γ/20 ist K ≤ 1,1²/1,05² < 1,1.
*(b).* Hier ist k_i proportional zu z_i*. Aus (2): Σ_{j≠i} c_j P_ji/c_i = γ + m_i − β_i x_i* = m_i + (Py*)_i/y_i* ≤ mY/y_i*. Im Maximum von z* =: Z ist δZ ≤ γY, und (δ + m) z_i* ≥ γ y_i*, also Z/z_i* ≤ (1 + μ)Y/y_i*. Es genügt also m(1 + μ)T² ≤ γ mit T = Y/y_i* ≤ κ(ϱ + μ)/(ϱ − 1 − μ), κ = (γ + δ + m)/(γ + δ) ≤ 1,05.
Für ϱ ≤ 4 ist nach Voraussetzung T² ≤ κ²(ϱ + μ)/(1,1 μ), also m(1 + μ)T² ≤ 1,01 · δ · 2 · 5 ≤ 0,51 γ. Für ϱ > 4 ist T ≤ 1,05 · 5/2, also m(1 + μ)T² ≤ 14 m ≤ 0,7 γ. ∎

`small_movement_check.py`: 5,8 Millionen Netze, die die Voraussetzungen erfüllen, davon 176.000 nahe an der Grenze. Kein Verstoß gegen (A) oder (b), beide Schranken eingehalten. (Ein Vorzeichenfehler in einer ersten Fassung der oberen Schranke fiel genau dadurch auf.)

## 4. Satz 3: gleiche Städte. Satz 4: sehr wenig Umzug, wenn die Städte schon durch Ansteckung verbunden sind

> **Satz 3.** γ und δ seien überall gleich, Σ_j W_ij = B > γ für alle i und Σ_i N_i W_ij = B N_j für alle j. Dann gilt die Folgerung von Satz 1 bei **jedem** Umzug mit N^T P = 0.

*Beweis.* x* = γ/B, y*, z* sind in allen Städten gleich, c = N erfüllt c^T M = 0, k ist konstant. Also c^T P = (ck)^T P = 0 und Pz* = 0: (a) und (b) gelten. ∎ Die zweite Bedingung gilt zum Beispiel, wenn Ansteckung nur zu Hause stattfindet oder Kontakte gegenseitig sind (N_i W_ij = N_j W_ji).

**Bemerkung (Verhältnis zu Liu und Tian 2020).** Bei Ansteckung nur zu Hause geht es auch mit deren einfacherer Funktion. Hier ist W = B·I, alle Städte haben dasselbe Gleichgewicht x* = γ/B, y*, z*, und

```
U = Σ_i N_i [ (y_i − y* − y* ln(y_i/y*))/B + (z_i − z*)²/(2γ) ] ,     U' ≤ − Σ_i N_i [ (y_i − y*)² + (δ/γ)(z_i − z*)² ] .
```

Ohne Umzug gilt Gleichheit, denn y_i'/y_i = B(x_i − x*) und x_i − x* = −(y_i − y*) − (z_i − z*). Der Umzug trägt −(y*/B) Σ_{i≠j} N_i P_ij (y_j/y_i − 1 − ln(y_j/y_i)) − (1/2γ) Σ_{i≠j} N_i P_ij (z_j − z_i)² ≤ 0 bei, beides wegen N^T P = 0. (Vom Prüfer exakt an Zufallsnetzen nachgerechnet, `pruefungen/code/pr-217/remark_theorem3.py`.) U ist die Funktion L aus dem Beweis von Theorem 3.3 dort, ohne den Term für die Gesamtbevölkerung und geteilt durch α + 2μ. Hinzu kommt nur, dass der Umzug nicht symmetrisch sein muss.

> **Satz 4.** W sei unzerlegbar, ϱ(diag(γ)^(−1)W) > 1, P beliebig. Dann gibt es ε_0 > 0, sodass für (1) mit εP statt P und 0 ≤ ε ≤ ε_0 die Folgerung von Satz 1 gilt.

*Beweis.* ε_0 wird nicht ausgerechnet. (i) Sei ℓ > 0 linker Eigenvektor von W − diag(γ) zum Eigenwert σ > 0, L = Σ ℓ_i y_i. Ist L ≤ η über die Zeit T_0(η) = ln(1/η)/min δ, dann ist max z ≤ Cη (max z' ≤ Cη − min δ · max z) und L' ≥ (σ − C'η − C'ε)L > 0 für kleine η, ε. Da L höchstens mit fester Rate fällt, gilt nach einer Weile L ≥ η' für ein festes η' > 0, unabhängig von ε und Start. (ii) Die Menge {L ≥ η'} ist kompakt, und nach Zeit 1 sind von dort aus alle x, y, z > 0, stetig in Start und ε. Alle Verläufe landen also in einer festen kompakten Menge G im Inneren. (iii) E_0 ist linear stabil: Für P = 0 sind die beiden letzten Summen in (3) null, und der Rest ist nahe E_0 eine negativ definite quadratische Form in allen 2n freien Richtungen. (A) wird dafür nicht gebraucht. Es gibt also eine Kugel U um E_0, aus der für kleine ε alles gegen das Gleichgewicht E_ε läuft. (iv) V_0, die Funktion ohne Umzug, hat aus demselben Grund (c^T P = 0 bei P = 0) auf G ohne U eine Ableitung ≤ −ω + Cε < 0. Jeder Verlauf erreicht also U. ∎

Satz 4 sagt nicht, wie wenig Umzug nötig ist. E1c unten erfüllt die Voraussetzung und ist bei einem Aufenthalt von 2.500 Krankheitsdauern noch instabil, ε_0 kann also klein sein.
**„Ansteckung nur zu Hause“ fällt bei mehreren Städten nicht unter Satz 4**, denn dann ist W zerlegbar. Dort gibt es nur Satz 2, der Rest ist offen (Abschnitt 6, Punkt 4).

## 5. Gegenbeispiele, exakt gerechnet

`counterexamples.py`. γ = 1, Zeiteinheit ist eine Krankheitsdauer. y* ist vorgegeben, x*, z*, W folgen als Brüche. In allen Beispielen sind γ und δ in allen Städten gleich, und **alle ziehen gleich schnell um, egal ob gesund, infiziert oder immun**. Zahl der instabilen Eigenwerte aus dem Routh-Schema in Brüchen und unabhängig aus Fehlerschranken für alle Eigenwerte (Arb): immer **2**. Beide Wege stehen in einem Programm. Das zweite, unabhängig geschriebene Programm ist `pruefungen/code/pr-217/examples_exact.py` (Sturm-Kette); es bestätigt alle Fälle.

| | Städte | Ansteckung | Umzug | Immunität 1/δ | führendes Paar |
|---|---|---|---|---|---|
| **E1** | 2, gleich groß | wer sich in Stadt 2 aufhält, steckt niemanden an; wer in Stadt 1 ist, steckt in beiden an, W_11 = 1,137, W_21 = 23,4 | symmetrisch, Aufenthalt 400 | 500 | 0,00231 ± 0,0132 i |
| **E1b** | wie E1, mit 1 % Ansteckung aus Stadt 2 | überall > 0 | wie E1 | 500 | 0,00218 ± 0,0134 i |
| **E1c** | wie E1b, aber W_11 = 1,018, W_21 = 52,1, W_22 = 0,013 | überall > 0 | symmetrisch, Aufenthalt 2.500 | 500 | 0,00054 ± 0,00667 i |
| **E2** | 3 im Kreis | nur zu Hause, β = 0,050 / 2,17 / 1,08 | Aufenthalt 48 / 1 / 156 | 500 | 0,00094 ± 0,0150 i |
| **E4** | 3 im Kreis | nur zu Hause, **β = 1,06 / 8,65 / 1,45, alle > 1** | Aufenthalt 31 / 0,2 / 112 | 500 | 0,00081 ± 0,0380 i |
| **E3** | 3 in einer Reihe | nur zu Hause, β = 1,003 / 0,31 / 6,99 | **ausgeglichen**, Wegzug 0,0022 / 0,0061 / 6 | 10.000 | 0,000038 ± 0,00085 i |
| **E3b** | 3 in einer Reihe | nur zu Hause, β = 1,020 / 0,011 / 4,35 | **ausgeglichen**, Wegzug 0,0058 / 0,029 / 3,3 | 2.500 | 0,0000107 ± 0,00349 i |

E1c und E3b hat der Prüfer gefunden, hier sind sie mit unserem Programm nachgerechnet.

**Exakte Parameter.** Die Tabelle oben ist gerundet und nur zur Übersicht. Bei E3 ist das Gleichgewicht mit den gerundeten Werten sogar stabil. Maßgeblich sind diese Brüche (γ = 1, P_ii = −Σ_{j≠i} P_ij, nicht genannte P_ij sind 0):

| | δ | P_ij für i ≠ j | y* |
|---|---|---|---|
| **E1**, **E1b** | 1/500 | P_12 = P_21 = 1/400 | (46, 790)/10^6 |
| **E1c** | 1/500 | P_12 = P_21 = 1/2.500 | (13, 528)/10^6 |
| **E2** | 1/500 | P_13 = 1/48, P_21 = 1, P_32 = 1/156 | (47, 8200, 2200)/10^7 |
| **E4** | 1/500 | P_13 = 1/31, P_21 = 5, P_32 = 1/112 | (86, 3700, 810)/10^6 |
| **E3** | 1/10.000 | P_12 = 22/10^4, P_21 = 30/10^4, P_23 = 31/10^4, P_32 = 6 | (26, 9, 2010)/10^8 |
| **E3b** | 1/2.500 | P_12 = 83/14300, P_21 = 83/5680, P_23 = 1/71, P_32 = 10/3 | (760, 242, 16700)/10^8 |

Daraus folgt alles Weitere: z* = (δ − P)^(−1) y*, x* = 1 − y* − z*, J_i = y_i* − (Py*)_i und W_ij = J_i a_ij/(x_i* y_j*). Dabei ist a_ij der Anteil der Ansteckungen in Stadt i durch Leute, die sich in Stadt j aufhalten: in E2, E3, E3b und E4 a_ii = 1, in E1 a_11 = a_21 = 1, in E1b und E1c a_11 = a_21 = 99/100 und a_12 = a_22 = 1/100, sonst 0.

**Einziges Gleichgewicht.** In E1, E1b, E2, E3 und E4 ist E das einzige Gleichgewicht mit Infizierten (Rechnung des Prüfers, `pruefungen/code/pr-217/uniqueness.py`). Für E1c und E3b gibt dasselbe Programm, von uns mit den Brüchen oben aufgerufen, ebenfalls nur eines. Bei R0 > 1 verschwindet die Infektion nicht, also laufen dort fast alle Verläufe in kein Gleichgewicht. Allein aus „instabil“ folgte das nicht.

Damit sind als allein ausreichend **widerlegt**:
- „Alle ziehen gleich schnell um“ (alle Beispiele).
- „Der Umzug ist symmetrisch, die Städte sind gleich groß“ (E1, E1b, E1c, mit Ansteckung zwischen den Städten).
- „Der Verkehr ist ausgeglichen, Ansteckung nur zu Hause“ (E3, E3b). P ist dort nicht symmetrisch, die Städte sind sehr verschieden groß (E3: 57,7 %, 42,3 % und 0,02 %). Für gleich große Städte mit Ansteckung nur zu Hause ist nichts widerlegt.
- „Jede Stadt hält die Infektion schon allein am Leben“ (E4).
- „In jeder Stadt entstehen die meisten neuen Fälle vor Ort“ (E4: 71 %, 98 % und 96 %, der Rest zieht infiziert zu). (A) verlangt viel mehr: Der Zuschuss von außen darf, gemessen an allen Fällen der Stadt, höchstens W_ii y_i*/γ_i betragen, also meist nur Promille.
- „Umzüge sind selten“ (E1c, Aufenthalt 2.500 Krankheitsdauern, das Fünffache der Immunität, μ = 0,2). Dort sind zwei Voraussetzungen von Satz 2 verletzt: Es wird auch zwischen den Städten angesteckt, und Stadt 2 hat für sich nur R = 0,013. An welcher von beiden es liegt, zeigt das Beispiel nicht. (Bei E1b ist zusätzlich μ = 1,25 > 1, es liegt also außerhalb der Tabelle zu Satz 2.)

**Simulation** (`simulate.py`, kein Beweis): E1b, E2 und E4 laufen aus 1 % Abweichung und aus einem frischen Ausbruch in dieselbe bleibende Welle. Bei E4 dauert sie 177 Zeiteinheiten, die Infiziertenzahl schwankt je Stadt zwischen dem 0,12- und 3,6-Fachen des Gleichgewichts. Bei E2 sind es 556. Bei E1b sinkt sie auf 10^(−33), eine echte Infektion wäre ausgestorben. Ohne Umzug läuft alles zur Ruhe, mit 20-mal schnellerem Umzug auch. Bei E2 heißt das im zweiten Fall aber: R0 fällt auf 0,992, und die Infektion stirbt aus. Das ist kein Beispiel dafür, dass es sich mit Infizierten einpendelt.

**Warum es schwingt.** Man steckt sich vor allem an einem Ort an und nimmt die Immunität mit. In E4 kommen alle alle 143 Wochen (bei einer Woche Krankheit) für gut einen Tag durch den Ort mit β = 8,65. Nach einer Welle ziehen die Immunen weiter und kommen erst rund drei Jahre später zurück. Die Rückmeldung „viele Infizierte, danach weniger Empfängliche“ kommt also verspätet an der falschen Stelle an, und verspätete Rückmeldung schaukelt auf. Dieser Absatz ist eine Deutung.

**Ausgeglichener Verkehr, Grenzfall kurzer Raten.** Für δ → 0, Ansteckung nur zu Hause, kleines y* ist der Dämpfungsbeitrag in erster Ordnung ⟨y*J, B⁺J⟩ + const, B = −P, B⁺ die Pseudoinverse. Diese Zahl kann ab drei Städten negativ werden (zwei Städte, die schnell tauschen, mit J = 0 und 1,7, und eine dritte, schwach verbundene mit J = 1). So wurde E3 gefunden. Überschlag, kein Beweis.

## 6. Was offen ist

1. **Ansteckung nur zu Hause (oder gegenseitige Kontakte), ausgeglichener Verkehr, gleiche Raten, Immunität bis etwa 1.000 Krankheitsdauern:** Kein Gegenbeispiel gefunden, weder in 3,2 Millionen Zufallsnetzen (nur zu Hause) noch in gezielten Suchen mit 2 bis 5 Städten. Der beste gefundene Wert war bei Ansteckung nur zu Hause immer der von gleichen Städten, Re λ/|λ| = −sqrt(δ/(γ + δ)). Bei gegenseitigen Kontakten (nur bei Immunität 500 gesucht) lag er einmal knapp darüber, −0,0441 statt −0,0447, also weit von instabil. Status **vermutet**, auch nur für kleine Störungen. Bei 2.500 Krankheitsdauern ist es falsch (E3b), bei 10.000 auch (E3). Dazwischen und darunter: Die Suche des Prüfers mit 3 bis 5 Städten fand bei 2.000, 1.500, 1.250 und 1.000 nichts Instabiles, bei 2.000 und 1.500 aber schon schlechter gedämpfte Netze als gleiche Städte (Gleitkomma). Wo die Grenze liegt, ist offen.
2. **Zwei Städte, Ansteckung nur zu Hause, gleiche Raten:** kein Gegenbeispiel, auch nicht bei δ = 1/100.000. Vermutet.
3. **Woran der Beweis scheitert.** Das Gewicht c ist durch die Infizierten festgelegt, bei ausgeglichenem Verkehr und Ansteckung nur zu Hause ist c_i = N_i y_i*. Für den Umzug der Gesunden und Immunen bräuchte man c = N. Der Unterschied ist genau x_i*(c^T P)_i h(s_i) in (3), und dieser Rest ist nur unter (A) von der Dämpfung in derselben Stadt gedeckt. Ungenutzt sind dabei die Terme P_ij x_j* h(s_j/s_i). (A) ist deshalb nicht scharf: In den meisten Zufallsnetzen ohne (A) ist das Gleichgewicht trotzdem stabil.
4. **Beliebig seltener Umzug, Ansteckung nur zu Hause, außerhalb von Satz 2:** offen, wenn eine Stadt für sich R ≤ 1 hat, γ oder δ je Stadt verschieden sind oder die Immunität kürzer als 20 Krankheitsdauern ist. Haben alle Städte für sich R > 1, dürfte der Beweis von Satz 4 Stadt für Stadt übertragbar sein (vermutet, nicht ausgeführt). Ein Gegenbeispiel haben wir nicht.
5. Sehr schneller Umzug sollte wie eine einzige Bevölkerung wirken. In den Simulationen stimmt das, bewiesen ist es hier nicht.
6. Umzugsraten, die vom Gesundheitszustand abhängen, Geburten, Impfung und Todesfälle sind nicht behandelt.

## 7. Nachgerechnet

`sh run_all.sh`, rund fünf Minuten. Gleitkomma ist ein Hinweis, kein Beleg.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `counterexamples.py` | E1 bis E4 samt E1b, E1c und E3b exakt | je 2 instabile Eigenwerte | Ring von E2 mit gleich starker Infektion überall: 0 |
| `formula_check.py` | (3) und V' ≤ 0 unter (a), (b); alle Raten je Stadt verschieden, 1 bis 5 Städte, 8.000 Netze | stimmt, nie > 0 | zufällige Gewichte: Formel falsch in allen Netzen |
| `small_movement_check.py` | Satz 2 | kein Verstoß | – |
| `random_networks.py` | 6,4 Millionen Netze, 2 bis 7 Städte, Ansteckung nur zu Hause, β ≤ 6, Immunität 25 bis 500, Umzug 10^(−4) bis 1 | instabil: ausgeglichen 0 von 3,2 Millionen, im Kreis 9 von 3,3 Millionen. Alle 9 haben eine Stadt mit β ≤ 1,2 und Umzug über 10 δ | – |
| dasselbe | wie oft gilt (A)? | Bei β > 1,2 überall und mittlerem Umzug unter δ/4 in 87 %, bei Umzug über 10 δ in 4 % | – |
| `search.py` | gezielte Suche | siehe Abschnitt 6 | findet die bekannten Fälle mit 5, 3 und 2 Städten |

Die Zufallsnetze sind nicht repräsentativ: Die Zahl der Ansteckungen je Stadt ist vorgegeben, β folgt daraus. E4 zeigt, dass die Zufallssuche seltene Fälle übersieht.

## 8. Was bekannt ist (Suche am 24.12.2026)

[V] einschlägige Seiten im Volltext gelesen, [Z] nur nach der Darstellung in einer anderen Arbeit, [S] nur Abstract oder Suchauszug.

- **SIS, Umzug für Gesunde und Infizierte gleich schnell:** Bei R0 > 1 genau ein Gleichgewicht mit Infizierten, und alles läuft dorthin. [Jin und Wang 2005](https://doi.org/10.1016/j.jmaa.2005.01.034) [Z, nach Li und Shuai]. Der Grund ist, dass das System monoton wird. Mit Immunität geht das verloren.
- **SIR mit Geburten, lebenslange Immunität:** Li und Shuai 2009, Canad. Appl. Math. Quart. 17, 175 [V, [Text](https://sites.ualberta.ca/~myli/research/ps_files/SIR-patch-2009.pdf)]: globale Stabilität, wenn nur Gesunde oder nur Infizierte umziehen oder a_ij S_j* = λ b_ij I_j* gilt. Bei gleich schnellem Umzug heißt das, das Verhältnis Gesunde zu Infizierte ist in verbundenen Städten gleich.
- **Am nächsten an Satz 1:** [Kuniya, Muroya und Enatsu 2014](https://doi.org/10.3934/mbe.2014.11.1375) [V, [Text](https://www.rs.tus.ac.jp/yenatsu/achievement/mbe_1214.pdf)]: SIR mit Geburten, Ansteckung auch zwischen Städten, **Umzug für alle gleich schnell**. Bei R0 > 1 global stabil, wenn β_kk(S_k* + I_k*) ≥ γ_k in jeder Stadt. **Das ist (A) in anderen Buchstaben.** Sie bemerken auch, dass kleiner Umzug genügt. Satz 1 überträgt das auf nachlassende Immunität, dafür kommt (B) dazu. Die Idee ist also nicht neu.
- **SIRS mit Umzug:** [Liu und Tian 2020](https://doi.org/10.1016/j.jde.2020.07.038), J. Differential Equations 269, 10995 [V]. Modell (1.3): in jeder Stadt S' = Λ − βSI − μS + νR, I' = βSI − (γ+μ+α)I, R' = γI − (μ+ν)R, dazu Umzug mit Gewichten ω(x,y) = ω(y,x). **Alle Raten sind in allen Städten gleich, angesteckt wird nur zu Hause, der Umzug ist symmetrisch.** Theorem 3.3: Ziehen alle drei Gruppen gleich schnell um und ist R0 > 1, dann läuft alles in das überall gleiche Gleichgewicht.
  *Beweis geprüft:* Er stimmt. Die Rechnung für L' haben wir symbolisch nachvollzogen, die Umzugsterme sind ≤ 0 wie behauptet. Vorausgesetzt, aber im Theorem nicht gesagt, sind ein zusammenhängender Graph (sonst bleibt ein Teil ohne Infizierte infektionsfrei) und μ > 0. Außerdem darf I_0 nicht überall null sein, was das Wort „nontrivial“ dort nicht eindeutig sagt. Theorem 3.2 (R0 < 1) gilt dort nur für genügend kleine Anfangswerte.
  *Kein Widerspruch zu Abschnitt 5:* In E2, E3, E3b und E4 ist β je Stadt verschieden, in E1, E1b und E1c wird auch zwischen den Städten angesteckt. Der Satz in der dortigen Diskussion, der Umzug habe keinen Einfluss auf das Langzeitverhalten, gilt also nur für gleiche Städte und gleich schnellen Umzug aller Gruppen.
  *Verhältnis zu Satz 3:* Der Kern ist dort vorweggenommen. Satz 3 lässt zusätzlich jeden Umzug mit N^T P = 0 zu (auch im Kreis und bei verschieden großen Städten) sowie Ansteckung zwischen Städten. Umgekehrt haben Liu und Tian Geburten, Todesfälle und Sterblichkeit durch die Krankheit, Satz 3 nicht. Wörtlich enthält keiner den anderen, denn unser Modell wäre dort μ = α = Λ = 0. Dass ihre Funktion diesen Fall trotzdem trägt, zeigt die Bemerkung zu Satz 3. Die Sätze 1, 2 und 4 stehen dort nicht.
  Noch nicht angesehen: die dort zitierte Arbeit von Song, Lou und Xiao zu SEIRS mit räumlich verschiedenen Raten (J. Differ. Equ. 267, 2019, 5084).
- **Muroya, Enatsu und Kuniya 2013** ([doi](https://doi.org/10.1016/S0252-9602%2813%2960003-X)) [S]: SIR mit Umzug und Ansteckung zwischen Gruppen, Bedingungen ungelesen.
- **Schwingen durch Umzug:** [Brauer, van den Driessche und Wang 2008](https://doi.org/10.1016/j.mbs.2008.05.001) [S]: zwei Orte, SIRS mit **fester** Immunitätsdauer. Umzug kann Schwingungen dämpfen, verstärken oder verlagern. Dort schwingt aber schon ein einzelner Ort. [Sun, Mai und Jin 2025](https://doi.org/10.1186/s13662-024-03862-z) [S]: zwei Orte, die Schwingung kommt aus der Vorsicht der Menschen.
  Dass Umzug ein sonst immer stabiles SIRS-Modell mit festen Raten zum Schwingen bringt, fanden wir nicht beschrieben. Das ist kein Beleg für Neuheit.
- Keine Suche wurde von einem Sicherheitsfilter gestoppt. ScienceDirect und PubMed waren aus dieser Umgebung nicht erreichbar.

## 9. Schwache Stellen

E1 bis E4, Formel (3) und die Sätze 1 bis 4 hat eine zweite Sitzung nachgerechnet, mit demselben KI-Modell. Übrig bleiben:

1. Kein Mathematiker und kein Lean.
2. Die Suche nach fremden Gegenbeispielen ist lückenhaft (Abschnitt 8).
