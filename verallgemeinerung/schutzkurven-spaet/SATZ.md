# Schutz, der erst hält und später nachlässt: Herleitungen

25.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweise, von einer anderen Sitzung desselben KI-Modells geprüft und bestätigt (`../../pruefungen/pr-237.md`), von keinem Mathematiker gelesen. Kurzfassung: `BERICHT.md`. Nachtrag: Satz 1 ist inzwischen für zwei Schutzzustände in jeder Stadt in Lean bewiesen und geprüft (`../schutzkurven-spaet-lean/BEWEIS.md`), ohne die Städte mit allgemeiner Schutzkurve. Der Rest nicht.
[I] = `../immunstufen/SATZ.md`, [S] = `../schutzkurven-vermutung/SATZ.md`, [K] = `../schutzkurven-logkonvex/SATZ.md`, [N] = `../schutzkurven-netz/BERICHT.md`.

## 1. Aussagen

**Modell** wie in [K]: Städte i = 1..n, y_i infiziert, x_i empfänglich, x_i + y_i + (Immune) = 1, F_i = Σ_j W_ij y_j, y_i' = x_iF_i − γ_iy_i. W ≥ 0 irreduzibel, γ_i > 0, R0 = Spektralradius von diag(γ)^(−1)W > 1. Keine Geburten, keine Todesfälle.
P_i(t) ist der Anteil, der t Zeiteinheiten nach der Genesung noch geschützt ist, T_i = ∫P_i < ∞, P̂_i(λ) = ∫_0^∞P_i(t)e^{−λt}dt. **h(t) = −P'/P ist das Verlustrisiko**: wie schnell jemand, der bis jetzt geschützt ist, den Schutz gerade verliert. Hier geht es um **steigendes** h.
Zugelassene Starts wie in [K]: jemand ist infiziert, und auch die anfangs Immunen verlieren den Schutz irgendwann.

**Zwei Schutzzustände.** Nach der Genesung ist man stark geschützt. Den Schutz verliert man daraus mit Rate e ≥ 0, in den schwach geschützten Zustand wechselt man mit Rate c > 0, und dort verliert man ihn mit Rate δ > 0:

```
z_1' = γ y − (c+e) z_1,    z_2' = c z_1 − δ z_2,    x = 1 − y − z_1 − z_2 .
```

Für e < δ steigt das Risiko von h(0) = e an, gegen den Grenzwert min(c+e, δ). Für e = 0 sind das die zwei Stufen aus [I], für e = δ ist es konstant, für e > δ fällt es.

| | Aussage | Status |
|---|---|---|
| **Satz 1** | Hat jede Stadt **zwei Schutzzustände mit beliebigen Raten** (e_i ≥ 0, c_i, δ_i > 0) **oder** eine Kurve mit nie steigendem Risiko (Voraussetzung (K) in [K]), von Stadt zu Stadt beliebig gemischt, dann läuft jeder zugelassene Start ins endemische Gleichgewicht, für alle γ, W mit R0 > 1 | behauptet |
| **Satz 2** | (Faustregel) Sei h nicht fallend, h(0) > 0, und D die zufällige Schutzdauer. Ist **E[h(D)] ≤ 2h(0)**, dann ist Re P̂(iω) > 0 für alle ω. Insbesondere, wenn sich das Risiko höchstens verdoppelt | behauptet |
| Folgerung 2a | Gilt die Faustregel in jeder Stadt, ist das endemische Gleichgewicht in **jedem** Netz lokal stabil, und eine einzelne Stadt läuft von jedem zugelassenen Start hinein | behauptet |
| Zusatz 2b | Die Zahl 2 ist scharf: Springt h einmal von h_0 auf h_1, so gilt Re P̂(iω) ≥ 0 für alle ω **genau dann**, wenn E[h(D)] ≤ 2h_0 | behauptet |
| Zusatz 2c | Ohne die Faustregel genügt für Folgerung 2a: γ_i (E[h_i(D)] − 2h_i(0)) < h_i(0)² in jeder Stadt | behauptet |
| Zusatz 3 | Erfüllt P die Bedingung Re P̂ ≥ 0, dann auch e^{−at}P(t) mit a > 0, allgemein P·Q mit einer zweiten solchen Kurve Q. Zusätzliches konstantes Risiko schadet also nie | behauptet |
| Schwingen | Ist Re P̂_i(iω) < 0 für ein ω, gibt es Raten und ein Netz mit instabilem Gleichgewicht ([S] Satz B). Schwellen in Abschnitt 6 | [S] |
| **Offen** | Globale Konvergenz im Netz für alle Kurven, die nur die Faustregel (oder nur Re P̂ ≥ 0) erfüllen | kein Gegenbeispiel gefunden, Abschnitt 5 |

## 2. Satz 2: die Faustregel

P(t) = exp(−∫_0^t h), h nicht fallend, rechtsstetig, h_0 = h(0) > 0. D hat die Dichte hP. Sei G(t) = 1/(iω + h(t)), ω ≠ 0.

**Zerlegung.** P(t)e^{−iωt} ist stetig mit Ableitung −(iω+h)P e^{−iωt}, G ist rechtsstetig und von beschränkter Variation. Also ist d(P e^{−iωt}G) = −P e^{−iωt}dt + P e^{−iωt}dG. Integrieren von 0 bis ∞ (der Rand bei ∞ verschwindet, weil |G| ≤ 1/|ω| und P → 0):

```
P̂(iω) = 1/(iω+h_0) + ∫_{(0,∞)} P(t) e^{−iωt} dG(t) .                                   (1)
```

**Abschätzung.** Steigt h von a auf b ≥ a ≥ h_0, so ist |1/(iω+b) − 1/(iω+a)| = (b−a)/(|iω+a||iω+b|) ≤ (b−a)/(ω²+h_0²), streng kleiner für b > a. Das gilt für Sprünge und für stetiges Wachsen. Also

```
Re P̂(iω) ≥ [ h_0 − ∫_{(0,∞)} P dh ] / (ω²+h_0²) ,   streng, falls h nicht konstant ist.          (2)
```

**Bedeutung des Integrals.** Aus d(hP) = P dh − h²P dt folgt ∫P dh = ∫h²P dt − h_0 = E[h(D)] − h_0. Der Rand hP geht dabei längs einer Folge gegen 0: Ist P(t) > 0 für alle t, folgt das aus ∫hP dt = 1. Endet P erst in endlicher Zeit τ, also P(t) → 0 für t → τ (Beispiel (1−t)^k mit k ≥ 2, das die Regel erfüllt), dann laufen alle Integrale nur bis τ, und ∫_0^τ h = ∞. Wäre hP ≥ ε > 0 nahe τ, so wäre E h(D) = ∫h²P ≥ ε∫h = ∞ (Integrale nahe τ), im Widerspruch zu E h(D) ≤ 2h_0. Also

```
Re P̂(iω) ≥ [ 2h_0 − E h(D) ] / (ω²+h_0²) .                                              (3)
```

Ist E h(D) ≤ 2h_0, so ist die rechte Seite ≥ 0, und Re P̂(iω) > 0: für nicht konstantes h wegen der strengen Ungleichung, für konstantes h ist es h_0/(ω²+h_0²). Für ω = 0 ist P̂(0) = T > 0. Aus h ≤ 2h_0 folgt E h(D) ≤ 2h_0. ∎

**Folgerung 2a.** Gebraucht wird nur 1 + γ_iRe P̂_i(λ) > 0 für Re λ ≥ 0. Das gilt, weil Re P̂ in der rechten Halbebene das Poisson-Integral der Randwerte ist, also ≥ 0.

*Jedes Netz, lokal.* „Lokal stabil“ heißt hier: Liegt die ganze Vorgeschichte nahe am Gleichgewicht, bleibt der Verlauf nahe und läuft hinein. Genauer: Ist |y(0) − y*| klein und A_i(t) für alle t ≥ 0 nahe bei γ_iy_i*∫_t^∞P_i, dem Wert im Gleichgewicht, dann bleibt y nahe y* und y → y*. [I] Satz 4 allein ist dafür nur eine Aussage über Eigenwerte. Sie besagt det Δ(λ) ≠ 0 für Re λ ≥ 0. Den Rest gibt [K] 7 mit t0 = 0: Dort ist h_i(t) = −A_i(t) + γ_iy_i*∫_t^∞P_i, also klein und → 0, und das Argument „klein bleibt klein“ gibt |y − y*| ≤ 4C3(δ+H) für alle t. Zur Konvergenz: Aus v = g + ϱ∗g mit ϱ ∈ L¹ und h → 0 folgt lim sup|v| ≤ C (lim sup|v|)² mit einer festen Konstante C. Ist lim sup|v| < 1/C, so ist es 0.

*Eine Stadt, jeder zugelassene Start.* Sei β = W_11 und w = y − y*. Der Beweis in [I] Satz 3, Teil 1, reicht hier nicht: Er braucht einen integrierbaren Rest, und das ist bei zugelassenen Starts (nur A → 0) nicht gesichert. Stattdessen auf der Limesmenge Ω aus [K] 4: Dort gibt es keinen Rest, es ist x − x* = −(w + γP∗w), also genau

```
(ln y)' = −β (w + γ P∗w) .
```

Sei μ ein invariantes Wahrscheinlichkeitsmaß auf Ω. Wegen w(ln y)' = (y − y* ln y)' ist E[w(ln y)'] = 0, also E[w²] + γE[w·P∗w] = 0. Die Funktion u ↦ E[w(t)w(t−u)] ist stetig und positiv definit, nach Bochner also ∫cos(ωu)ν(dω) mit einem endlichen symmetrischen Maß ν ≥ 0. Mit Fubini heißt das

```
∫ (1 + γ Re P̂(iω)) ν(dω) = 0 .
```

Der Integrand ist positiv, also ν = 0 und E[w²] = 0. Damit sitzt μ auf dem konstanten Verlauf y*, dieser liegt in Ω, und [K] 7 gibt y → y*. ∎
Im Kern ist das für eine Stadt das Kriterium von Stech und Williams (1981). Neu hergeleitet ist hier nur die Übersetzung in das Verlustrisiko.

**Zusatz 2b.** Springt h bei s von h_0 auf h_1, so ist nach (1) ω²Re P̂(iω) = h_0 + (h_1−h_0)P(s)cos(ωs) + O(1/ω) und ∫P dh = (h_1−h_0)P(s). Ist das größer als h_0, so ist Re P̂(iω) < 0 für ω = (2k+1)π/s mit großem k. ∎
Für andere Formen ist die Regel hinreichend, aber **nicht notwendig**. Beispiele: zwei Stufen (h(0) = 0) erfüllen Re P̂ ≥ 0. Dasselbe gilt für P = exp(−(t/s)^k) mit 1 < k ≤ 2, denn das sind charakteristische Funktionen symmetrischer stabiler Verteilungen. Für k > 2 verletzen sie die Bedingung nach [S] Satz C. Gamma-verteilte Dauer mit Form k: Re P̂(iω) = sin(kα)cos^k(α)/ω mit α = arctan(ωT/k), nie negativ genau für k ≤ 2. In beiden Familien ist die Grenze also die Form 2.

**Zusatz 2c.** Nach (3) ist γ Re P̂(iω) ≥ −γ(E h(D) − 2h_0)/h_0² > −1 für alle ω, also 1 + γ Re P̂ > 0 auf der Achse und (Poisson-Integral) in der rechten Halbebene. Mehr braucht der Beweis von 2a nicht: In [K] 7 hat die Diagonale von Δ(λ) dann Realteil ≥ γ_i + F_i*(1 + γ_iRe P̂_i(λ)) > γ_i, und das genügt dort. ∎

**Zusatz 3.** Setzt man P gerade fort, heißt Re P̂ ≥ 0, dass P die Fouriertransformierte eines Maßes ≥ 0 ist (P stetig, [S] Satz C). Das Produkt zweier solcher Funktionen gehört zur Faltung der Maße, also wieder zu einem Maß ≥ 0. Für e^{−at} ist das Maß die Cauchy-Verteilung. ∎

## 3. Zwei Schutzzustände: die Ungleichung für eine Stadt

Sei e < δ. Eine Stadt mit irgendeinem festen Vergleichswert f* > 0 für den Zustrom hat genau ein Gleichgewicht X, Y, Z1, Z2 > 0 mit Summe 1:

```
X f* = γY = (c+e) Z1,    δ Z2 = c Z1 .
```

M = Z1+Z2, N = Y+M, θ = Y/N, λ = M/N, ζ = Z1/M, G(q) = q − q* − q* ln(q/q*), s = x/X, v = y/Y, u1 = z_1/Z1, u = z_2/Z2, φ = f/f*. Von den stark Geschützten verliert der Anteil π = e/(c+e) den Schutz direkt, κ = 1−π wechselt in den schwachen Zustand. Setze

```
ω = π/ζ = e(c+δ) / (δ(c+e)),    1 − ω = c(δ−e) / (δ(c+e)) .        Also: 0 ≤ ω < 1 genau für 0 ≤ e < δ.
U = λ G(x) + G(y) + (1−ω) (Y Z1/M) G(z_1) + Z1 (δ−e)/δ · G(z_2) .                              (4)
```

Für e = 0 ist das die Funktion aus [I] Satz 1.

**Satz 3.1.** Es gilt

```
U' ≤ γY [ (φ − ln φ) − (v − ln v) − F ],    F ≥ 0 ,  und F = 0 nur für s = v = u1 = u = 1 .
```

*Beweis.* In Zeiteinheiten 1/γ ist

```
X s' = Y(π u1 + κ u − sφ),   v' = sφ − v,   Z1 u1' = Y(v − u1),   Z2 u' = κY(u1 − u) .
```

Ausrechnen wie in [I] 3.1, mit c̃ = 1 + (s−1)(1−θv) > 0 und 1 + ln(φ/v) − (φ/v)c̃ ≤ −ln c̃, gibt die Behauptung mit

```
F = ln c̃ − λ(1−1/s)(π u1 + κ u) + (1−ω) [ Z1(1−1/u)(u−u1) + (Y Z1/M)(1−1/u1)(u1−v) ] .
```

**Der entscheidende Schritt:** Bei festen X, Y, Z1, Z2 ist F eine gewichtete Mischung zweier bekannter Fälle. Denn π = ωζ, also π u1 + κ u = (1−ω)u + ω(ζu1 + (1−ζ)u), und damit

```
F = (1−ω) F_2 + ω F_1 ,
F_2 = ln c̃ − λ(1−1/s) u + Z1(1−1/u)(u−u1) + (Y Z1/M)(1−1/u1)(u1−v) ,
F_1 = ln c̃ − λ(1−1/s)(ζu1 + (1−ζ)u) .
```

*F_2 ≥ 0, null nur im Gleichgewicht:* Das ist wörtlich Aussage (P) aus [I] 3. Sie ist dort für **alle** positiven X, Y, Z1, Z2 mit Summe 1 und alle Zustände mit Summe 1 gezeigt und hängt nicht davon ab, woher die Gleichgewichtswerte kommen.

*F_1 ≥ 0:* Mit den Bezeichnungen aus [I] 3.2 sei t = θv, A = t + λ(ζu1+(1−ζ)u), q = 1−1/s, L = ∫_t^1 dτ/(1−qτ). Dort steht: ln c̃ = qL, und q hat dasselbe Vorzeichen wie 1−A. Also ist F_1 = q(L − (A−t)).
- q > 0: Dann ist A < 1, also t < 1 und L > 1−t > A−t.
- q < 0: Dann ist A > 1. Für t < 1 ist L < 1−t < A−t. Für t ≥ 1 ist L ≤ 0 < A−t.
- q = 0: F_1 = 0.

Wegen 1−ω > 0 folgt F ≥ 0, und F = 0 erzwingt F_2 = 0. ∎

**Warum das geht, in Worten.** Ein Anteil ω des Verlusts wirkt so, als träfe er alle Geschützten gleich (eine Stufe, F_1), der Rest so, als müsste jeder erst beide Zustände durchlaufen (zwei Stufen, F_2). Gleichwertig: P(t) = e^{−et}·(Kurve aus zwei Stufen mit Raten c und δ−e).

**Folgerung (Unruhe).** Für ein invariantes Wahrscheinlichkeitsmaß auf vollständigen, beschränkten, von 0 weg beschränkten Verläufen sei Q(v) = ln E v − E ln v ≥ 0. Dann gilt für eine Stadt mit e < δ

```
Q(y) ≤ Q(f),   mit Gleichheit nur, wenn y fast überall konstant ist.                              (5)
```

*Beweis.* Wähle f* = E f. Dann ist E[φ − ln φ] = 1 + Q(f). Mit r = E y/Y ist E[v − ln v] = r − ln r + Q(y) ≥ 1 + Q(y). Aus E[U'] = 0 und 3.1 folgt 1 + Q(f) ≥ 1 + Q(y) + E F. Gleichheit erzwingt E F = 0, also v = 1 fast überall. ∎

Für Kurven aus (K) gilt (5) auch: [K] Satz 5.1 sagt E y · E[f/y] ≤ E f, und nach Jensen ist ln E[f/y] ≥ E ln f − E ln y. Der Fall e ≥ δ gehört dazu: Für e = δ ist P = e^{−δt}. Für e > δ ist P(t) = p e^{−δt} + (1−p)e^{−(c+e)t} mit p = c/(c+e−δ) ∈ (0,1), eine Mischung, also log-konvex.

## 4. Satz 1: vom Einzelnen zum Netz

1. **Dauerhafte Infektion, Kompaktheit:** [K] 3 und 4 benutzen von P nur, dass es fällt und integrierbar ist, und von den anfangs Immunen nur A_i → 0. Beides gilt hier. Also sind auf der Limesmenge Ω alle y_i ≥ η > 0, alle x_i und bei zwei Zuständen z_1 = γ∫e^{−(c+e)a}y(t−a)da und ebenso z_2 nach unten beschränkt. U ist auf Ω beschränkt und stetig differenzierbar.
2. **Kein invariantes Maß außer dem Gleichgewicht:** Sei μ invariant auf Ω, m_j = E y_j, g_j = exp E ln y_j, K = max_j m_j/g_j, angenommen in Stadt i. Dann ist E f_i = Σ_jW_ijm_j ≤ KΣ_jW_ijg_j. Das geometrische Mittel ist superadditiv, also exp E ln f_i ≥ Σ_jW_ijg_j. Zusammen Q(f_i) ≤ ln K = Q(y_i). Mit (5) gilt Gleichheit, also ist y_i konstant und K = 1. Damit ist jedes y_j fast überall konstant, und μ sitzt auf konstanten Verläufen. (Dieselbe Hilfsaussage steht für periodische Verläufe in [N] 3.)
3. **Ein Gleichgewicht:** Konstante Verläufe mit y > 0 lösen γ_iy_i = (1−(1+γ_iT_i)y_i)(Wy)_i, hier mit T = 1/(c+e) + c/((c+e)δ). Davon gibt es genau eines ([S] 5). Es liegt in Ω.
4. **Konvergenz:** [K] 7 schließt von „liegt in Ω“ auf Konvergenz und braucht dafür nur P_i ∈ L¹ und Re P̂_i(λ) ≥ 0 für Re λ ≥ 0. Für zwei Zustände ist mit a = c+e

```
Re P̂(iω) = [ aδ(c+δ) + e ω² ] / ((ω²+a²)(ω²+δ²)) > 0 .     ∎
```

**Einfacherer Weg, wenn jede Stadt e_i < δ_i hat.** Mit f* aus dem Netzgleichgewicht und c_i aus den gleichen Zeilen- und Spaltensummen wie in [I] 3.1 ist V = Σ_ic_iU_i eine Ljapunow-Funktion: V' ≤ −Σ_ic_iγ_iY_iF_i < 0 außer im Gleichgewicht. Der Schluss ist dann derselbe wie in [I] 3.1, ohne Maße und ohne Paley-Wiener.

## 5. Angriff (Gleitkomma, nur Hinweis)

`run_all.sh` erzeugt `results/` neu (rund zwei Minuten auf 4 Kernen).

| Programm | Frage | Ergebnis | Kontrolle |
|---|---|---|---|
| `two_states.py` | Stimmt die Zerlegung von F und die Formel für Re P̂? Ist V' < 0, direkt aus den Differentialgleichungen? | symbolisch 0. 1.500 Netze mit 1 bis 5 Städten, je 300 Zustände, keine Verletzung | Gewichte von z_1, z_2 halbiert, verdoppelt, vervierfacht: 43, 2 und 19 Netze mit V' > 0 |
| `hazard_rule.py`, Teil 1 | Hält Ungleichung (3)? Ist die 2 scharf? | je 2.000 steigende Treppenfunktionen mit E h(D) = 1,5 h_0 und 2 h_0: Re P̂ nie negativ, (3) nie verletzt | E h(D) = 2,1 h_0: 1.762 von 2.000 negativ |
| `networks.py states` | Schwingen Netze mit zwei Schutzzuständen? | 1.000 Netze, größtes γT bis 398, y(0) ab 10⁻¹³: alle eingependelt | drei Stufen, γT 600 bis 1.500: 29 von 40 schwingen ohne Abnahme |
| `networks.py rule` | Schwingen Netze, die nur die Faustregel erfüllen (E h(D) zwischen 1,7 und 2 h_0)? | 800 Netze, größtes γT bis 294: 799 eingependelt, eines schwang am Ende noch, aber abnehmend (eine Stadt, R0 = 1,11) | E h(D) zwischen 6 und 20 h_0: 16 von 40 schwingen ohne Abnahme |
| `city_attack.py` | Gibt es im Grenzfall sehr langer Immunität eine Stadt mit Faustregel, die (5) verletzt? | 400 Kurven mit E h(D) = 2h_0, gezielte Minimierung: keine | E h(D) = 2,5 h_0: 34 von 60 verletzt, 4 h_0: 51 von 60 |

**Grenzen:** `city_attack.py` prüft nur den Grenzfall γT → ∞ mit langsamen Wellen, bei denen immer mindestens ein Zehntel empfänglich bleibt. Für endliches γT ist (5) unter der Faustregel nur durch die Netzläufe getestet. Alle Programme stammen vom Verfasser.

**Warum der Beweis nicht für alle Kurven der Faustregel reicht.** Die Ungleichung aus [K] Satz 5.1, E y·E[f/y] ≤ E f, braucht 1/P̂ als Bernstein-Funktion. Steigendes Risiko gibt dort Teile mit falschem Vorzeichen. Schon für zwei Stufen ist sie im Grenzfall langer Immunität falsch: Für viele gleiche kurze Wellen im Abstand τ verlangte sie Σ_{k≥0} τ p(kτ) ≥ 1 mit p = −P', und für p = te^{−t} ist die Summe ((τ/2)/sinh(τ/2))² < 1 (überschlagen, nicht ausgeführt). Die schwächere Ungleichung (5) gilt dort trotzdem. Man bräuchte (5) unter der Faustregel, dann folgte das Netz wie in Abschnitt 4.

## 6. Wann es schwingt

Θ sei 1/max_ω(−Re P̂(iω)/T). Für γT < Θ ist 1 + γ Re P̂ > 0. Dann ist das Gleichgewicht in jedem Netz lokal stabil, und eine Stadt konvergiert von jedem zugelassenen Start (Beweis wie bei Folgerung 2a und Zusatz 2c). Für γT > Θ gibt es Kontaktraten, bei denen das Gleichgewicht einer Stadt instabil ist ([I] Satz 3, Satz 4). γT ist die mittlere Schutzdauer geteilt durch die mittlere Dauer der Ansteckung. Zahlen aus `hazard_rule.py` (Gleitkomma).

| Schutzdauer | Streuung (Standardabweichung / Mittel) | Θ |
|---|---|---|
| zwei Schutzzustände, beliebig | | nie instabil |
| Risiko verdoppelt sich höchstens | | nie instabil |
| Gamma, Form 2 | 0,71 | nie instabil |
| Gamma, Form 2,5 / 3 / 4 / 5 | 0,63 / 0,58 / 0,50 / 0,45 | 2006 / 324 / 76 / 39 |
| Gamma, Form 10 / 20 | 0,32 / 0,22 | 12,6 / 7,6 |
| exp(−(t/s)^k), k = 2 | 0,52 | nie instabil |
| exp(−(t/s)^k), k = 2,5 / 3 / 4 | 0,43 / 0,36 / 0,28 | 38 / 18 / 10 |
| Risiko springt nach halbem Verlust auf das 3-Fache / 5-Fache / 10-Fache | 0,68 / 0,59 / 0,53 | nie / 39 / 15 |
| sicher für 10 % / 25 % / 50 % des Mittels, dann konstantes Risiko | 0,90 / 0,75 / 0,50 | 727 / 104 / 21 |
| für alle gleich lang | 0 | 4,6 |

- **Die Streuung allein entscheidet nicht:** Bei 0,52 kann es nie instabil werden (k = 2), bei 0,59 schon ab γT = 39 (Sprung auf das 5-Fache). Ein plötzlicher Anstieg ist schlimmer als ein allmählicher.
- **Etwas Verlust von Anfang an stabilisiert.** Konstantes Zusatzrisiko macht Gamma-Kurven der Form 3 / 4 / 6 / 10 / 20 unbedenklich, sobald es rund 13 / 26 / 41 / 54 / 64 % aller Verluste ausmacht. Bei einer Kurve mit einem Sprung nach unten (alle verlieren den Schutz gleichzeitig) hilft es nie ganz, weil P dann unstetig bleibt ([S] Satz C).
- Θ betrifft nur das Gleichgewicht. Große Dauerwellen kann es schon darunter geben ([N], Nevermann und Gros, beides numerisch).

## 7. Literatur (Stand 25.12.2026)

| Arbeit | Gelesen | Bezug |
|---|---|---|
| Stech, Williams 1981, [doi](https://doi.org/10.1007/BF00275827) | **nein**, nicht zugänglich, nur über Zitate | Kriterium für eine Stadt und beliebige Schutzkurven, Kern von Folgerung 2a |
| Nevermann, Gros, [arXiv 2411.02146](https://arxiv.org/abs/2411.02146) | arXiv-Fassung, ausgelesener Volltext | eine Stadt, geglättete Stufen, Schwingungen bei schmaler Verteilung oder langer Immunität. Kein Kriterium über das Verlustrisiko, kein Netz |
| Blyuss, Kyrychko, [arXiv 1201.4587](https://arxiv.org/abs/1201.4587) | arXiv-Fassung, ausgelesener Volltext | eine Stadt **mit Geburten**, beliebige Verteilung der Schutzdauer. Globale Stabilität nur, wenn die Geburtenrate größer als die Genesungsrate ist. Kein Netz |
| Opoku-Sarkodie u. a., [arXiv 2201.07137](https://arxiv.org/abs/2201.07137) | nur Suchtreffer | starker und schwacher Schutz nacheinander, dazu Auffrischung durch Kontakt, eine Stadt. Ein anderes Modell |
| Gatti, Como, [arXiv 2604.21065](https://arxiv.org/abs/2604.21065) | siehe `ZIEL.md` | Netz mit einer Stufe |

Gesucht über Websuche und alphaXiv nach Netzen mit mehrstufigem oder altersabhängigem Immunverlust, nach zwei Immunklassen mit Verlust aus beiden und nach steigendem Verlustrisiko. Weder Satz 1 noch die Faustregel gefunden. **Das belegt keine Neuheit.** Keine Suche wurde von einem Sicherheitsfilter gestoppt.

## 8. Schwache Stellen, für den Prüfer

1. **Satz 3.1:** Gilt (P) aus [I] 3 wirklich für beliebige X, Y, Z1, Z2, also auch für Werte, die hier von anderen Raten stammen? Für (P) selbst ist das in Lean bewiesen: `city_pos` in `lean/SIRS/ImmuneStages/OneCity.lean` gilt für alle X, Y, Z₁, Z₂ > 0 mit Summe 1 und alle positiven s, v, u₁, u mit Xs + Yv + Z₁u₁ + Z₂u = 1. Nicht in Lean sind die Zerlegung von F und F_1 ≥ 0. Zu prüfen bleibt: Sind die Gewichte in (4) richtig umgerechnet (Z2u' trägt den Faktor κ)?
2. **F_1:** die Vorzeichen bei t ≥ 1.
3. **(5):** Wahl f* = E f, und dass U auf Ω beschränkt ist.
4. **Abschnitt 4** stützt sich auf [K] 3, 4 und 7. Die Aussage dort, dass nur Integrierbarkeit und Re P̂ ≥ 0 gebraucht werden, ist hier zentral.
5. **(1) und (2):** Stieltjes-Integral bei Sprüngen von h, Rand bei ∞.
