# SIRS mit Altersstruktur bei langer Immunität: Einpendeln und Dauerwellen

25.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweise, kein Lean. Gegengelesen von einer anderen KI-Sitzung am Stand e2376c9 (`pruefungen/pr-278.md`), deren Befunde sind eingearbeitet, die Änderungen selbst noch nicht nachgelesen. Kurzfassung: `BERICHT.md`.

## 1. Modell

Bezeichnungen wie in `../altersstruktur-eindeutig/BEWEIS.md`: Höchstalter ω < ∞, π(a) Überlebenswahrscheinlichkeit, s, i, r Anteile im Alter a, b Empfänglichkeit, h Ansteckungskraft, g Genesungsrate, w Rate des Schutzverlusts, alle ≥ 0, messbar, beschränkt. λ = b(a)J(t), J(t) = ∫hπ i da. Neugeborene sind empfänglich, die Krankheit tötet nicht.

```
SIRS (üblich):  s' = −λs + w r        i' = λs − g i      r' = g i − w r         ' = ∂t + ∂a
Variante K:     s' = −λs + w(1 − s)   i' = λs − g i
```

In Variante K läuft die Uhr des Schutzes **ab der Ansteckung**, nicht erst ab der Genesung. Wer in der Zeit der Infektion schon wieder empfänglich wird, kann sich erneut anstecken, i zählt dann laufende Infektionen. Dauert die Infektion eine Woche und der Schutz Jahre, unterscheiden sich die Modelle nur um den Term −w·i in der ersten Gleichung.

Hilfsgrößen: G(x) = x − 1 − ln x ≥ 0, null nur bei x = 1. Π(a) = ∫_a^ω h(σ)π(σ) exp(−∫_a^σ g) dσ ist die Ansteckung, die von einem im Alter a Infizierten noch ausgeht (mal π). Es gilt

```
Π' = gΠ − hπ,   Π(ω) = 0,   R0 = ∫Π b da.                                             (1)
```

## 2. Satz 1: Einpendeln in Variante K, für jede Empfänglichkeit

Vorarbeit: Ohne Schutzverlust und mit gleich ansteckenden Infizierten bewiesen Melnik und Korobeinikov 2013 das Einpendeln mit einer Funktion V derselben Bauart.

**Satz 1.** Variante K, w > 0 fast überall, R0 > 1.
1. Für beliebige b, h, g, w gibt es genau ein Gleichgewicht mit Infektion, J*.
2. Ist zusätzlich **Π(a)·exp(−∫_0^a w) nicht steigend**, also Π' ≤ wΠ, dann läuft jede Lösung, bei der J einmal über eine Zeitspanne ω positiv bleibt, gegen dieses Gleichgewicht.

**Zusatz.** Die Bedingung in 2 gilt, wenn hπ·exp(−∫w) nicht steigt und g − w mit dem Alter nicht fällt (zum Beispiel g und w konstant). In Worten: Der Beitrag eines Alters zur Ansteckung wächst mit dem Alter höchstens so schnell, wie der Schutz schwindet, **und** Genesungsrate minus Verlustrate fällt nicht mit dem Alter. Über b wird nichts verlangt. Ohne die zweite Hälfte ist es falsch: Mit hπ konstant, g = 104, 26, 104 auf 0–2, 2–4, 4–75, w = 1/10, b = 4, 3, 1 und J* = 3/100 ist das Gleichgewicht von Variante K instabil, z = 0,0536 ± 1,7419i (`code/counterexamples.py`, mit Fehlerschranken in `pruefungen/pr-278.md`).

*Beweis des Zusatzes.* Mit f = hπ e^{−∫w}, ĝ = g − w ist X = Πe^{−∫w} = ∫_a^ω f(σ)exp(−∫_a^σ ĝ)dσ und X' = ĝX − f. Ist ĝ(a) ≤ 0, ist X' ≤ 0. Sonst ist ĝ(σ) ≥ ĝ(a) > 0 für σ ≥ a, also X ≤ f(a)/ĝ(a) und X' ≤ 0. ∎

*Beweis von 1.* Bei konstantem J ist J = ∫Π b J s(·;J) da, also ist ein Gleichgewicht eine Lösung von S(J) := ∫Πb s(·;J) = 1. Für p = −∂s/∂J gilt p' = bs − (Jb + w)p, p(0) = 0, also p > 0, sobald b einmal positiv war. S fällt streng, S(0) = R0 > 1, und S(J) → 0 für J → ∞, weil s(a;J) → 0 für fast jedes a mit b(a) > 0. ∎

*Beweis von 2.* Sterne bezeichnen das Gleichgewicht, u = s/s*, n = i/i*, m = J/J*, λ* = bJ*. Sei

```
V(t) = ∫ Π(a) [ s* G(u) + i* G(n) ] da.                                               (2)
```

(Wo i* = 0 ist, war b bisher null, dort ist auch i = 0, und der Term wird weggelassen.) Entlang der Kohorten gilt durch Nachrechnen

```
(s*G(u))' = −λ*s*G(u) − λ*s*(m−1)(u−1) + w[ (1−s*)G(u) − (u−1)²/u ]
          = −λ*s*G(u) − λ*s*(m−1)(u−1) − w s*G(u) − w G(1/u)                          (3)
(i*G(n))' = λ*s*[ G(mu) − G(mu/n) ] − g i* G(n)                                       (4)
```

Die zweite Zeile von (3) benutzt G(u) + G(1/u) = (u−1)²/u. Nun ist dV/dt = ∫Π(…)' + ∫Π'(…), denn die Ränder tragen nichts bei (Π(ω) = 0, bei a = 0 ist u = 1 und i* = 0). Der Term mit Π' = gΠ − hπ hebt in (4) das −g i*G(n) auf und lässt −∫hπ i*G(n). Weil G konvex ist und m = ∫hπ i* n / J*, ist ∫hπ i*G(n) ≥ J*G(m) (Jensen), und J* = ∫hπ i* = ∫Πλ*s*. Der Anteil von i ist also höchstens

```
∫Πλ*s*[ G(mu) − G(m) ] da = ∫Πλ*s*[ (m−1)(u−1) + G(u) ] da.                            (5)
```

Zusammen mit (3) heben sich beide Terme mit λ* weg:

```
dV/dt ≤ −∫ [ (wΠ − Π') s* G(u) + w Π G(1/u) ] da ≤ 0.                                 (6)
```

*Folgerung.* Sei J > 0 auf [t0, t0+ω]. Dann bleibt J für alle t ≥ t0 positiv: Wäre t1 > t0+ω die erste Nullstelle danach, wäre J auf (t1−ω, t1) positiv. Weil s auf jeder dieser Kohorten positiv ist, wäre dann i(t1, a) überall dort positiv, wo i*(a) > 0 ist, und wegen J* = ∫hπ i* > 0 auch J(t1) > 0, ein Widerspruch. (6) gilt also für alle t ≥ t0+ω. J ist stetig, also liegt m dort zwischen zwei positiven Zahlen. Im Zeitpunkt t0+ω sind alle später Geborenen, daher sind u und n beschränkt und von null weg beschränkt, und V(t0+ω) < ∞. Aus V ≥ 0 und (6) folgt ∫ D dt < ∞ für D(t) = ∫wΠ G(1/u) da. Sei t_k → ∞. J ist beschränkt (eine Kohorte steckt sich höchstens 1 + ∫w-mal an, also i ≤ 1 + ∫w) und gleichgradig stetig (i ist entlang der Kohorten Lipschitz, und Verschieben ist in L¹ stetig), also konvergieren J(t_k + ·) und damit s(t_k + ·, a) auf einer Teilfolge lokal gleichmäßig gegen eine Lösung (J̃, s̃) für alle Zeiten. Nach Fatou ist ∫_{−T}^{T} D̃ dt ≤ liminf ∫_{t_k−T}^{t_k+T} D dt = 0. Also ist s̃ = s* für fast alle a mit Π(a) > 0 und alle t. Dort ist dann (λ̃ − λ*)s* = 0, also b(a)(J̃ − J*) = 0. Wegen R0 > 0 ist b nicht überall null, wo Π > 0 ist. Also J̃ = J*, und damit J(t) → J*, s → s*, i → i*. ∎

Dass die Infektion nicht verschwindet, ist mitbewiesen.

**Bemerkung zum üblichen SIRS.** Dieselbe Rechnung mit −w i zusätzlich ergibt in (6) statt wΠG(1/u) den Ausdruck wΠ[(1−i*)G(1/u) + (1−1/u)(i−i*)]. Der letzte Teil hat kein festes Vorzeichen. Das Einpendeln **aller** Verläufe im üblichen SIRS ist damit **nicht** bewiesen (siehe `versuche/altersstruktur-lange-immunitaet.md`).

**Bemerkung zu mehreren Niveaus.** Nach Teil 1 hat Variante K bei beliebigen Altersverläufen nie mehrere Gleichgewichte. Im üblichen SIRS kommen sie vor, sogar bei konstantem g > 2w (`../altersstruktur-eindeutig/BEWEIS.md`, Satz B). Der Effekt hängt also ganz daran, dass die Schutzuhr erst mit der Genesung startet.

## 3. Satz 2: das übliche SIRS bei kurzer Infektion

Vorarbeit: Für lebenslange Immunität (w = 0) stehen A, B und die Formel Re z ≈ −B/(2A) bei Andreasen 1992, Gleichungen (11) und (12) (siehe `BERICHT.md`, Abschnitt 4). Neu gegenüber dieser Arbeit sind hier der Schutzverlust, die beiden Bedingungen und die Fehlerabschätzung.

Sei g = 1/ε konstant und H := hπ/g fest, während ε → 0. b und H seien Lipschitz-stetig, H(ω) = 0, w messbar, beschränkt und fast überall positiv, R = ∫H b da > 1. s0 und J0 seien das Gleichgewicht des Grenzmodells:

```
s0' = −J0 b s0 + w(1 − s0),  s0(0) = 1,   ∫H b s0 da = 1.                              (7)
```

J0 ist eindeutig (Beweis wie in Satz 1, Teil 1). Setze λ = J0 b und

```
A = ∫ H b² s0 da,     B = H(0) b(0)² + ∫ H b ( w b + b' s0 ) da.                       (8)
```

**Satz 2.** Für kleine ε hat das SIRS-Modell bei J0 genau ein Gleichgewicht J_ε → J0, und:
1. Ist **B < 0**, so ist es instabil. Es gibt ein Paar von Eigenwerten mit Re z = −B/(2A) + o(1) > 0 und Im z = ±√(J0A/ε)·(1 + o(1)).
2. Ist **H' ≤ 2wH** fast überall **oder b' ≥ −w b** fast überall, so ist es für alle genügend kleinen ε linear stabil: Es gibt keinen Eigenwert mit Re z ≥ 0. Wie klein, hängt von b, H und w ab.

In Worten zu 2: Bei **glatten Kurven, gleicher Infektionsdauer in jedem Alter und genügend kurzer Infektion** ist das Gleichgewicht stabil, wenn der Ansteckungsbeitrag mit dem Alter höchstens doppelt so schnell steigt, wie der Schutz schwindet, oder wenn die Empfänglichkeit mit dem Alter höchstens so schnell sinkt, wie der Schutz schwindet. Über eine feste Infektionsdauer sagt der Satz nichts.

**Die Voraussetzungen sind nötig.** Mit konstantem b (also b' ≥ −wb), w = 1/10, J*b = 1/5 und g = 52 ist das Gleichgewicht instabil für

- H = 1, 10, 1 auf 0–1, 1–2, 2–75: z = 0,0271 ± 3,2253i, und H = 1, 20, 1: z = 0,1224 ± 3,2350i. Ein Sprung von H im Alter c macht einen Sprung in k' und damit einen Zusatzterm in B, der mit cos(Ωc) schwankt und für ε → 0 nicht verschwindet.
- dasselbe H = 1, 20, 1 mit linearen Übergängen auf 0,5–1,5 und 1,5–2,5 und linearem Abfall auf null ab 70: z = 0,0482 ± 3,2429i. Hier fehlt nur „ε genügend klein“. Der Grenzwert −B/(2A) ist −0,124, eine Woche ist für diese Kurven also zu lang.

Die Fälle stammen aus der Gegenlese (`pruefungen/pr-278.md`, dort mit Fehlerschranken), nachgerechnet in `code/counterexamples.py`.

**Satz 2, Zusatz (gleiche Rangfolge).** Ist H = π·φ(b) mit nicht fallendem φ und nicht steigendem π, π(ω) = 0 (φ, π Lipschitz), dann ist B > 0. Dann gibt es für kleine ε keine Instabilität vom Typ 1. Langsamere Schwingungen sind damit nicht ausgeschlossen, dafür bräuchte man zusätzlich P(z) ≠ 0 für Re z ≥ 0 (siehe unten).

### 3.1 Echo-Kern

Linearisierung im Grenzmodell: p = −δs/δJ-Antwort auf e^{zt},

```
p' = −(z + λ + w)p + b s0,  p(0) = 0,     P(z) := ∫H b p da = ∫_0^ω k(c) e^{−zc} dc,
k(c) = ∫_c^ω H(a)b(a) E(a−c, a) b(a−c)s0(a−c) da,   E(τ,a) = exp(−∫_τ^a (λ+w)).        (9)
```

k(c) ≥ 0 sagt, wie viele Ansteckungen c Jahre später fehlen, weil sich heute jemand angesteckt hat. Ist b(ω)H(ω) = 0 und sind b, H Lipschitz, so ist k ∈ W^{2,∞} (k'' ist nur messbar und beschränkt, weil b', H' und w es sind), k(0) = A, k(ω) = k'(ω) = 0, und aus s0' = −λs0 + w(1−s0) folgt

```
k'(0) = −H(0)b(0)² − ∫H b [ (b s0)' + (λ+w) b s0 ] da = −B,
(b s0)' + (λ+w) b s0 = b' s0 + w b.                                                   (10)
```

Zweimal partiell integriert: P(z) = A/z − B/z² + z^{−2}∫_0^ω k''(c)e^{−zc}dc. Das Integral geht für |z| → ∞ gleichmäßig in Re z ≥ 0 gegen null (Riemann-Lebesgue: k'' in L¹ durch glatte Funktionen annähern und partiell integrieren). Also P(z) = A/z − B/z² + o(|z|^{−2}). Mehr folgt nicht, weil k'' nicht glatt sein muss.

### 3.2 Die beiden Bedingungen

**Aus b' ≥ −wb.** Nach (10) ist die Ableitung des Integranden von k nach c gleich −H b E·(b's0 + wb) an der Stelle a−c, und b's0 + wb ≥ wb(1−s0) ≥ 0. Also fällt k, und B > 0. Für Re z ≥ 0, z ≠ 0 ist zP(z) = k(0) − ∫(−k')e^{−zc}dc mit −k' ≥ 0 und ∫(−k') = k(0). Der Betrag des Integrals ist kleiner als k(0), weil −k' eine Dichte ist und nicht auf den Punkten 2πℤ/|z| sitzt. Also P(z) ≠ 0. P(0) > 0 ist klar.

**Aus H' ≤ 2wH.** Multipliziere die Gleichung für p mit (H/s0)·p̄ und nimm den Realteil. Mit x = Re z ≥ 0 und (H/s0)' = (H/s0)[H'/H + λ − w(1−s0)/s0] ergibt partielle Integration (Ränder null)

```
Re P(z) = ∫ (H/s0)|p|² [ x + λ/2 + w/2 + w/(2 s0) ] da − ½ ∫ (H'/s0)|p|² da.           (11)
```

Wegen w/s0 ≥ w ist das ≥ ½∫(1/s0)|p|²[Hλ + Hw(1/s0 − 1)] > 0. Also P(z) ≠ 0. (Es genügt schon H' ≤ (λ + w + w/s0)H.) Ebenso ist, mit ∫H b b' s0 = −½H(0)b(0)² − ½∫b²(H s0)',

```
B = ½H(0)b(0)² + ½∫ b² [ H(λ s0 + w + w s0) − H' s0 ] da > 0.                          (12)
```

**Zusatz.** Mit M(x) = ∫_0^x φ(y)y dy ≤ φ(x)x²/2 ist ∫πφ(b)b b's0 = −M(b(0)) − ∫M(b)(πs0)', und −(πs0)' ≥ −πw(1−s0). Also B ≥ ½H(0)b(0)² + ∫H b² w(1 − (1−s0)/2) > 0.

### 3.3 Rückführung des vollen Modells auf P

s, J und λ = Jb gehören jetzt zum Gleichgewicht J_ε. Es existiert nahe J0, weil i = O(ε) gleichmäßig ist, die Gleichgewichtsbedingung also in C¹ gegen S(J) = 1 geht und S' < 0 ist. (Andere Gleichgewichte gibt es für kleine ε nicht: ∫g i ≤ 1 + ω·max w gibt eine von ε unabhängige Schranke für J, und dort ist nach dem Hilfssatz in `../altersstruktur-realismus/BERICHT.md`, Abschnitt 3, höchstens eines.)

Sei j = δi, ρ = δr, p = j + ρ, χ = bs − λp. Dann (z + 1/ε + ∂a)j = χ und (z + ∂a)p = χ − wρ. Für den Operator

```
U_z f(a) = (1/ε) ∫_a^ω exp(−(z + 1/ε)(σ−a)) f(σ) dσ,   |U_z f| ≤ max|f| für Re z ≥ 0,
```

ist ∫hπ j = ∫χ·U_zH. Die Eigenwertgleichung ist ∫χ·U_zH = 1 = ∫bs·U_0H. Aus U_0 − U_z = εz U_0U_z und (1+εz)U_zf = f + εU_zf' (für f(ω) = 0) wird nach Multiplikation mit 1+εz

```
εz [ 1 + ε∫ b s U_0U_zH' ] + J [ ∫ H b p + ε ∫ (U_zH') b p ] = 0.                      (13)
```

p unterscheidet sich von der Lösung p0 des Grenzproblems (9) (mit s, J_ε) um δ mit δ' = −(z+λ+w)δ + wj, und |j| ≤ ε·max|χ| ist O(ε). Partielle Integration in a gibt ∫H b δ = O(ε/(1+|z|)) und p0 = O(1/(1+|z|)). Für ε → 0 konvergieren s, s' und λ gleichmäßig gegen s0, s0' und J0b, denn i = O(ε). In k_ε, k_ε' und k_ε'' stehen sie nur als Faktoren neben festen beschränkten Funktionen (b, H, w, b', H'). Daher gehen A_ε → A, B_ε → B und k_ε'' → k'' gleichmäßig, also auch in L¹, und das Restglied o(|z|^{−2}) von P_ε ist gleichmäßig in ε. Also gleichmäßig für Re z ≥ 0:

```
εz(1 + O(ε)) + J[ P_ε(z) + O(ε/(1+|z|)) + O(ε²) ] = 0.                                 (14)
```

*|z| ≤ Z.* Für ε → 0 geht die linke Seite gleichmäßig gegen J0P(z). Ist P ≠ 0 auf Re z ≥ 0, gibt es dort für kleine ε keine Lösung.

*|z| ≥ Z, Z groß.* Multipliziert mit z: εz²(1+O(ε)) + J[A − B/z + o(|z|^{−1}) + O(ε) + O(ε²|z|)] = 0. Also ist |z| von der Größe ε^{−1/2}, alle Fehler in der Klammer sind o(√ε), und

```
z² = −(J A/ε)(1 − B/(A z) + o(√ε)),   z = ±iΩ(1 − B/(2Az)) + o(1),   Ω = √(JA/ε),
Re z = −B/(2A) + o(1).                                                                (15)
```

Ist B > 0, liegt also keine Lösung in Re z ≥ 0. Ist B < 0, gibt es sie: (14) gilt mit denselben Schranken auf Re z ≥ −1 (Konstanten ändern sich nur um einen festen Faktor), und in den Scheiben um ±iΩ − B/(2A) mit festem kleinem Radius liefert der Satz von Rouché genau eine Lösung. ∎

„Linear stabil“ überträgt sich auf kleine Störungen des nichtlinearen Modells nach dem üblichen Satz über linearisierte Stabilität. Okuwa, Inaba, Kuniya 2019 benutzen ihn in ihrem Abschnitt 4 für dieses Modell. Hier ist er nur zitiert.

## 4. Satz 3: Beispiele mit instabilem Gleichgewicht, nachgewiesen mit Fehlerschranken

Übliches SIRS, Zeiteinheit Jahr, Infektion im Mittel eine Woche (g = 52), Höchstalter 75, Raten je Altersstufe konstant. hπ = c·H mit der angegebenen Konstanten c, J*·b ist die Ansteckungsrate Empfänglicher.

| Name | Schutz im Mittel | Altersstufen | b | H | J* | R0 | c | instabiler Eigenwert z |
|---|---|---|---|---|---|---|---|---|
| M10 | 10 Jahre | 0–2, 2–4, 4–75 | 4, 3, 1 | 1, 4, 1 | 3/100 | 1,29432… | 0,65320… | 0,0597465… ± 1,6399789…i |
| M5 | 5 Jahre | 0–1,5, 1,5–3, 3–75 | 5, 3, 1 | 1, 5, 1 | 1/20 | 1,29210… | 0,65785… | 0,0505098… ± 2,1400828…i |
| M2 | 2 Jahre | 0–1, 1–2, 2–75 | 15, 6, 1 | 1, 15, 1 | 1/25 | 1,30376… | 0,37580… | 0,2500872… ± 3,2421268…i |

**Satz 3.** In jedem der drei Beispiele ist R0 > 1, es gibt genau ein Gleichgewicht mit Infektion, und es ist instabil.

Die Beispiele benutzen Stufen und fallen deshalb **nicht** unter Satz 2. Der Nachweis ist davon unabhängig.

*Nachweis.* Bei konstanten Raten je Stufe sind ∫H i und ∫H j Matrixexponentiale. `code/certificate.py` wertet sie in Kugelarithmetik (Arb, 200 Bit) aus. Für F(z) = ∫H j − ∫H i liegt die Newton-Menge z0 − F(z0)/F'(D) ganz in der Scheibe D, also hat F in D genau eine Nullstelle, und sie hat positiven Realteil. *Eindeutigkeit:* Aus r ≤ 1 folgt ∫_0^a g i ≤ 1 + w a, also für jedes Gleichgewicht J ≤ c[(1 + 75w) + (max H − 1)(1 + w a₂)]/g mit a₂ dem Ende der zweiten Stufe. Damit ist J·max b ≤ 0,64, 1,42 und 7,21, weit unter (√g − √w)² ≥ 42. Unter dieser Grenze gibt es nach dem Hilfssatz in `../altersstruktur-realismus/BERICHT.md`, Abschnitt 3 (Status behauptet), höchstens eines. ∎

Ein zweites, unabhängig geschriebenes Programm (`pruefungen/code/pr-278/`, eigene Kugelschranken, Satz von Rouché) bestätigt R0, c und die Eigenwerte in allen drei Fällen.

**Dauerwelle, nur simuliert.** In allen drei Fällen laufen zwei verschiedene Starts (2 % Störung und weit weg) auf dieselbe Welle, 300 Jahre gerechnet: Abstand 4,6, 3,3 und 2,3 Jahre, Spitze beim 6,2-, 4,6- und 7,8-Fachen von J*, Tal bei 1,0 %, 4,6 % und 0,5 %. Dass die Welle existiert und stabil ist, ist nicht bewiesen.

**Warum.** Wer sich als Kleinkind ansteckt, ist kurz darauf geschützt, genau in dem Alter, in dem Kinder besonders ansteckend wären. Viele Ansteckungen heute fehlen also etwa eine Altersstufe später. Ist dieses Echo stärker als die Dämpfung durch neu Empfängliche, schaukelt es sich auf. Der Wellenabstand ist etwa das Doppelte dieser Verzögerung.

## 5. Gegenproben (Gleitkomma, wenn nicht anders gesagt)

| Datei in `code/` | Was | Ergebnis |
|---|---|---|
| `identities.py` | (3), (4), (5) und (10) symbolisch | stimmen |
| `lyapunov_check.py` | Satz 1 an 12 Zufallsfällen, dazu ein Fall mit verletzter Bedingung | V steigt nie, J → J*. Im Kontrollfall steigt V zeitweise |
| `limit_check.py` | Satz 2: Eigenwerte des vollen Modells für g = 50 bis 3.200, glatte Kurven | Re z nähert sich −B/(2A), für B < 0 und B > 0. Abweichung bei g = 50 bis 0,017, ab g = 800 etwa 0,002 |
| `counterexamples.py` | Fälle ohne die Voraussetzungen von Satz 1 (Zusatz) und Satz 2, mildere Unterschiede mit sieben Stufen | instabil, siehe Abschnitte 2 und 3 |
| `certificate.py` | Satz 3 (Fehlerschranken) | bestätigt |
| `simulate.py` | Verläufe zu Satz 3 | Dauerwellen |
| `robustness.py` | Satz 3 mit realistischer Sterblichkeit, verwischten Stufen, längerer Infektion, höherem J* | siehe `BERICHT.md` |
| `search_condition.py` | Suche nach Instabilität im üblichen SIRS bei fallendem H und beliebigem b, auch bei längerer Infektion | 46 örtliche Suchen: keine. Kontrolle ohne Bedingung: gefunden |
| `search_contrast.py` | mildeste Altersunterschiede für Instabilität (braucht jax) | siehe `BERICHT.md` |

## 6. Offen

- Einpendeln **aller** Verläufe im üblichen SIRS, wenn der Schutz mehr als doppelt so lange hält wie die Infektion. Satz 1 gilt nur für Variante K, Satz 2 nur für kleine Störungen.
- Wie klein ε in Satz 2 sein muss. Eine Zahl fehlt, und eine Woche reicht nicht für alle glatten Kurven (Beispiel in Abschnitt 3).
- Ob echte Kontaktmuster je instabil werden. Dafür fehlen geprüfte Zahlen in feinen Altersstufen.
- Kontakte, die nicht trennbar sind (Kinder treffen vor allem Kinder), Todesfälle durch die Krankheit.
- Existenz und Stabilität der Dauerwelle.
