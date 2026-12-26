# Impfschema ohne Wellen: Kriterium, Sätze, Gegenbeispiel, Vermutung

26.12.2026, Claude Opus 5.6 (KI). **Status: behauptet.** Handbeweise, kein Lean. Eine andere Sitzung hat die erste Fassung gegengelesen (`pruefungen/pr-319.md`, Pull Request 321): A, D, E und F halten, Teil (b) der Vermutung nicht. Ihre Befunde sind hier eingearbeitet, die überarbeitete Fassung hat sie nachgelesen (Abschnitt 8 dort). Zahlen sind Gleitkommarechnung und nur ein Hinweis, außer wo „exakt“ steht.
Kurzfassung in Alltagssprache: `BERICHT.md`. Vorarbeit: `../auffrischung/SATZ.md` (dort Uhrmodell und Gleichung (2)), `../altersstruktur-lange-immunitaet/BEWEIS.md` (dort die Zahl B).
Keine Empfehlung für echte Impfprogramme.

## 1. Aussagen im Klartext

„Kurze Infektion“ heißt immer: Schutz, Abstände und R0 bleiben fest, die Ansteckungsdauer wird genügend klein. Wie klein, hängt vom Fall ab. „Stabil“ heißt: Kleine Störungen klingen in den linearisierten Gleichungen ab.

- **Satz A (eine Stadt, Schutz ganz oder gar nicht, Uhr startet nach Impfung und nach Infektion neu).** Streut der Abstand glatt, und sei es noch so wenig, dann ist das Gleichgewicht bei kurzer Infektion stabil. Genau feste Abstände sind es nicht (Satz 3 der Vorarbeit).
- **Folgerung (Preis der Stabilität, nur Schutz ganz oder gar nicht).** Fällt die Verlustrate nicht mit der Zeit, dann gibt es bei gleicher Dosenzahl und kurzer Infektion stabile glatte Schemata, deren Infiziertenzahl beliebig nahe am Minimum liegt. Bei allmählichem Verlust ist das nicht gezeigt, und die Rechnungen in Abschnitt 8 sprechen dagegen.
- **Satz D (allmählich nachlassender Schutz, dieselbe Uhr).** Ob das Gleichgewicht bei kurzer Infektion stabil ist, entscheidet eine berechenbare Funktion Z: Nullstelle rechts der Achse heißt instabil, keine Nullstelle rechts oder auf der Achse heißt stabil. Liegt eine genau auf der Achse und keine rechts, sagt der Satz nichts.
- **Satz E (Gegenbeispiel).** Bei allmählich nachlassendem Schutz gibt es glatte Schutzkurven und glatt streuende Abstände, bei denen das Gleichgewicht für **jede** genügend kurze Infektion instabil ist. Für diesen Schutz ist die Aussage von Satz A also falsch.
- **Satz F (Termine, die eine Infektion nicht verschiebt).** Bei allmählich nachlassendem Schutz, kleiner Ansteckungsgefahr (jeder steckt sich zwischen zwei Terminen selten an) und kurzer Infektion ist das Gleichgewicht stabil, für jede Verteilung der Abstände, **auch für genau feste**. Bewiesen ist das für eine vereinfachte Fassung (die Schutzuhr läuft ab Ansteckung, nicht ab Genesung) und für Termine, die gleichmäßig über die Bevölkerung verteilt sind. Eine Kampagne, bei der alle am selben Tag geimpft werden, ist nicht erfasst. Bei großer Ansteckungsgefahr ist die Aussage falsch (Abschnitt 7).
- **Satz B und C (Alter).** Impfung nach Alter ändert die Zahl B nicht. Sinkt die Empfänglichkeit mit dem Alter nicht schneller, als der Schutz schwindet, ist jedes glatt über das Alter verteilte Schema bei kurzer Infektion stabil. Genaue Geburtstage können Wellen auslösen, wenn der Schutz sehr lange hält.
- **Vermutung** und ihre Grenzen: Abschnitt 7.

## 2. Echo-Kern und zwei Hilfssätze

Eine zusätzliche Infektion heute fehlt später bei den Empfänglichen. **k(c)** sei die mittlere Empfänglichkeit, die c Zeiteinheiten später deshalb fehlt. β = R0γ, F = βy die Ansteckungsgefahr, γ die Genesungsrate, `^` die Laplace-Transformation.

**Hilfssatz 0.** k ≥ 0 sei nicht steigend, absolut stetig, integrierbar, nicht null. Dann ist k̂(z) ≠ 0 für Re z ≥ 0.
*Beweis.* k̂(0) > 0. Für z ≠ 0 ist z k̂(z) = k(0) + ∫k'(c)e^{−zc}dc = ∫(−k'(c))(1 − e^{−zc})dc. Der Realteil von 1 − e^{−zc} ist für fast alle c > 0 positiv. ∎

**Hilfssatz 1 (kurze Infektion).** Die Eigenwerte seien die Nullstellen von z + Fβk̂(z), k ∈ W^{2,1}(0,∞), k(0) > 0, F und k fest, β → ∞.
1. Ist k'(0) < 0 und k̂ ≠ 0 auf Re z ≥ 0, dann gibt es für großes β keine Nullstelle mit Re z ≥ 0.
2. Hat k̂ eine Nullstelle mit Re z > 0, dann hat die Gleichung für großes β auch eine.

*Beweis.* (1) Zweimal partiell integriert und Riemann-Lebesgue: k̂(z) = k(0)/z + k'(0)/z² + o(|z|^{−2}), gleichmäßig in Re z ≥ 0. Für |z| ≤ R ist |k̂| ≥ c_R > 0, also gibt es dort für großes β keine Nullstelle. Für |z| ≥ R wäre z² = −Ω²(1 + κ/z + o(1/|z|)) mit Ω² = Fβk(0), κ = k'(0)/k(0). Also |z|/Ω → 1, z = ±iΩ + κ/2 + o(1), und Re z → κ/2 < 0, Widerspruch. (2) Teile durch Fβ. z/(Fβ) → 0 gleichmäßig auf Kompakta, Satz von Hurwitz. ∎

Die schnellen Schwingungen haben also die Dämpfung **k'(0)/(2k(0))**. Das ist −B/(2A) aus der Vorarbeit. **Das Kriterium hat zwei Teile:** B > 0 (schnelle Schwingungen im eigenen Takt der Epidemie) und k̂ ≠ 0 rechts der Achse (langsame Schwingungen im Takt des Schemas). Hat k Sprünge oder Knicke, kommen im ersten Teil Zusatzterme dazu (Satz 3 der Vorarbeit, Satz C unten).

## 3. Schutz ganz oder gar nicht, Uhr startet nach Infektion neu

Bezeichnungen und Gleichung (2) aus `../auffrischung/SATZ.md`: G(a) = P(V > a), Schutzkurve P, Q der empfängliche Anteil bei Uhrstand a, E = P + Q, K(v) = e^{−Fv}∫Q(u)G(u+v)du, βB∫GQ = γ.

**Satz A.** P und G seien nicht steigend, P' und G' absolut stetig, und a ↦ (1+a)(|G'|+|G''|), (1+a)(P + |P'| + |P''|) seien integrierbar (oder G ≡ 1, keine Impfung). R0 > 1 und P, G fest, ohne Infektion sei der empfängliche Anteil größer als 1/R0. Dann gibt es γ_0, sodass für γ > γ_0 jedes Gleichgewicht mit y > 0 stabil ist: Gleichung (2) hat keine Nullstelle mit Re z ≥ 0.

*Beweis.* Wegen E − Q = P lautet (2)

```
H(z) = z L[GE](z) + F L[GQ](z) + (Fγ/∫GQ) K̂(z) L[GP](z).                                      (1)
```

Wie im Beweis von Satz 3 der Vorarbeit liegt F für alle großen γ in einem festen Intervall [F₋, F₊] ⊂ (0, ∞). Alles Folgende ist gleichmäßig in diesem F.
*|z| ≤ R:* K und GP sind positiv, nicht steigend, nicht null (K' = −FK + e^{−Fv}∫QG'(u+v)du ≤ 0). Nach Hilfssatz 0 ist |K̂ L[GP]| ≥ c_R > 0. Die ersten zwei Terme sind beschränkt. Also H ≠ 0 für großes γ.
*|z| ≥ R:* Mit E'(0) = 0, Q(0) = 0, Q'(0) = −P'(0) = w0, v0 = −G'(0) und m = ∫Q(−G')/∫QG (mittlere Impfrate der Empfänglichen) ist

```
z L[GE] = 1 − v0/z + o(1/|z|),  z L[GP] = 1 − (v0+w0)/z + o(1/|z|),  z L[GQ] = O(1/|z|),
z K̂ = K(0)(1 − (F+m)/z) + o(1/|z|),  K(0) = ∫GQ.
```

Aus z²H = 0 und nach Division durch 1 − v0/z + o(1/|z|) wird mit Ω² = Fγ: z² = −Ω²(1 − (F+m+w0)/z + o(1/|z|)) + O(1). Wie in Hilfssatz 1 folgt z = ±iΩ − (F+m+w0)/2 + o(1), also Re z < 0, Widerspruch. ∎

Für G ≡ 1 (keine Impfung) folgt derselbe Satz ohne Impfung.

**Folgerung (Preis der Stabilität geht gegen null).** Schutz ganz oder gar nicht, Verlustrate nicht fallend, P glatt wie in Satz A. D sei die Dosenzahl, mit R0S_0 > 1 bei festem Abstand 1/D (Fall (a) von Satz 2 der Vorarbeit). Zu jedem η > 0 gibt es eine glatte Verteilung V0 mit Mittelwert 1 und ein γ_0, sodass für jedes γ > γ_0 gilt: Streckt man V0 mit einem passenden Faktor t, der von γ abhängt, dann gibt es ein stabiles Gleichgewicht mit derselben Dosenzahl D und höchstens (1+η)-mal so vielen Infizierten wie bei festen Abständen.
*Beweis.* *Wahl von V0.* F_fest sei die Ansteckungsgefahr bei festen Abständen im Grenzfall γ → ∞. S_V(F) aus (4) der Vorarbeit (jede Verteilung passend gestreckt, sodass D Dosen verbraucht werden) hängt stetig ab von V0 (Verteilungskonvergenz), 1/γ und F, bis F = 0 und 1/γ = 0. Nach Schritt 4 dort ist S_fest(F) < 1/R0 für F = F_fest(1+η/2), und S_fest(0) = S_0 > 1/R0. Wähle V0 mit zweimal stetig differenzierbarer Verteilungsfunktion auf [1−δ, 1+δ], δ so klein, dass beide Ungleichungen für V0 und alle großen γ auch gelten, die zweite noch auf einem Stück 0 ≤ F ≤ F₋ mit F₋ > 0. Dann gibt es für große γ ein Gleichgewicht mit F ∈ [F₋, F_fest(1+η/2)]. Die Infiziertenzahl ist F/β, und die Ansteckungsgefahr bei festen Abständen geht für γ → ∞ gegen F_fest. Das gibt den Faktor 1+η.
*Stabilität.* Satz A gilt für ein festes Schema, hier hängt es über t von γ ab. Nach (4) liegt t für diese F und alle großen γ in einem festen Intervall [t₋, t₊] ⊂ (0, ∞): Für t → 0 geht e → 1 und ℓ → 0, für t → ∞ geht e → 0, während ℓ von null wegbleibt, beides passt nicht zu (4). Alle Abschätzungen im Beweis von Satz A sind auf der kompakten Menge der (F, t) gleichmäßig: Für |z| ≤ R ist |K̂ L[GP]| stetig in (z, F, t) und nirgends null, also ≥ c_R > 0. Für große |z| sind die Reste Laplace-Transformierte zweiter Ableitungen, die in L¹ stetig von (F, t) abhängen, also gilt Riemann-Lebesgue gleichmäßig, und F + m + w0 ≥ F₋ > 0. Ein γ_0 genügt also für alle. ∎

**Faustregel für die nötige Streuung (Überschlag, kein Satz).** Bei Streuung mit charakteristischer Funktion χ um den Mittelwert M ist die Dämpfung ungefähr −(F+m+w0)/2 + ½ΩQ(M)|χ(Ω)|. Stabil also, wenn |χ(Ω)| < (F+m+w0)/(ΩQ(M)). Die nötige Streuung zählt in **eigenen Takten der Epidemie 2π/Ω**, nicht in Impfabständen.
Gerechnet in 24 Fällen (Schutz 1 bis 10 Jahre, R0 2 bis 5, `results/spread_rule.txt`): Die größte noch instabile Standardabweichung lag zwischen 0,04 und 0,34 Takten, die Regel sagte 0 bis 0,32. Sie trifft bei langem Schutz und **liegt bei kurzem Schutz zu niedrig**, bis zu 0,16 Takte (Schutz 365 Tage, R0 = 5), ist also keine sichere Schranke. Die Dämpfung selbst nähert sich (F+m+w0)/2, je nach Fall verschieden schnell: Bei R0 = 1,5 und Streuung 0,25 sind es bei 1040 Ansteckungsdauern −0,208 gegen −0,225, bei 4160 dann −0,226 (`results/short_infection.txt`).

## 4. Allmählich nachlassender Schutz, Uhr startet nach Infektion neu

Jeder hat bei Uhrstand a die Empfänglichkeit σ(a), nicht fallend, σ(0) = q ≥ 0. Der Rest q ist erlaubt: Ein Impfstoff schützt dann schon am Anfang nicht ganz. m(a) = G(a)exp(−F∫_0^a σ), f = σm, K1(v) = ∫σ(u)m(u+v)du, K2(v) = ∫σ(u)f(u+v)du. (2) der Vorarbeit lautet

```
H(z) = z m̂ + F f̂ + (Fγ/∫f) Z(z),        Z := K̂2 m̂ − K̂1 f̂.                                   (2)
```

**Satz D.** σ sei zweimal differenzierbar mit beschränkten Ableitungen und nicht konstant auf dem Träger von G, G wie in Satz A. F und die Kurven seien fest, γ → ∞. (R0 = F/γ + ∫m/∫f hängt dann schwach von γ ab und hat einen festen Grenzwert.)
1. Hat Z eine Nullstelle mit Re z > 0, dann ist das Gleichgewicht für alle großen γ instabil.
2. Hat Z keine Nullstelle mit Re z ≥ 0, dann ist es für alle großen γ stabil, mit Dämpfung der schnellen Schwingungen

```
Re z → −½ [ ( ∫σ'(σ−q)m + σ'(0)∫σm ) / ∫σ(σ−q)m + Fq ] < 0.                                    (3)
```

*Beweis.* m̂ ≠ 0 auf Re z ≥ 0 (Hilfssatz 0), also gehört jede Nullstelle von H zu einer echten Schwingung. (1) Teile (2) durch γ, Hurwitz. (2) Für |z| ≤ R wie in Satz A. Für große |z|: z²Z = A0 + A1/z + o(1/|z|) mit A0 = K2(0) − qK1(0) = ∫σ(σ−q)m > 0. Mit m'(0) = e1, f'(0) = σ'(0) + qe1 ist A1 − e1A0 = K2'(0) − qK1'(0) − σ'(0)K1(0). Partiell integriert ist K2'(0) − qK1'(0) = ∫σ((σ−q)m)' = −∫σ'(σ−q)m. Aus z²H = 0 wird z² + Fqz + O(1) = −(Fγ/∫f)(A0 + (A1−e1A0)/z + o(1/|z|)), also z = ±iΩ + Re-Teil (3) + o(1). ∎

(3) stimmt mit der direkten Rechnung überein (−0,519 gegen −0,519, −0,586 gegen −0,591, −0,736 gegen −0,735, `results/short_infection.txt`).

**Satz E (Gegenbeispiel).** Es gibt σ und G wie in Satz D (σ glatt, nicht fallend, wahlweise auch σ(0) = 0, V mit glatter Dichte) und F > 0, sodass Z eine Nullstelle mit Re z > 0 hat. Das Gleichgewicht ist dann für alle genügend kurzen Infektionen instabil.

*Beweis.* Zuerst der Grenzfall F = 0, V = M = 1 genau, σ = q vor der Zeit 2/3, σ = 1 danach, p = 1 − q. Sei τ = 1 nach der Zeit 2/3, sonst 0, s = ∫_0^1 τ = 1/3, w = e^{−z/3}. Mit σ = q + pτ heben sich die Terme mit q² weg:

```
Z = p { q (s m̂ − L[τm])/z + p L[(1/3 − v)₊] (m̂ − L[τm]) },
m̂ = (1−w³)/z,   L[τm] = (w²−w³)/z,   L[(1/3−v)₊] = (z/3 − 1 + w)/z²,
Z = p(1−w)/(3z³) · Φ(z),     Φ(z) = q z (1−w)(1+2w) + p (z − 3 + 3w)(1+w).                      (4)
```

Für q = 1 ist Φ = z(1−w)(1+2w), mit der einfachen Nullstelle w = −1/2, also **z = 3 ln 2 + 3πi**. Nach Hurwitz hat Φ für q nahe 1 eine Nullstelle in der Nähe, dort ist w ≠ 1, also Z = 0 mit Re z > 0. Halte so ein q fest. Nähere σ in L¹(0, 2) durch glatte nicht fallende Kurven, V durch Verteilungen mit glatter Dichte auf [1−δ, 1+δ], und nimm F > 0 klein. m̂, f̂, K̂1, K̂2 konvergieren gleichmäßig auf Kompakta, Hurwitz gibt wieder eine Nullstelle mit Re z > 0. Satz D, Teil 1. ∎

**Es reicht ein kleiner Rest q.** Für q = 0,99 bis 0,01 liegt die Nullstelle von Φ bei Re z = 2,07 bis 0,043, **exakt** eingeschlossen (Intervall-Newton, `stages_exact.py`): q = 0,3 gibt 1,0219 + 9,1603i, die Welle wächst je Impfabstand also um das 2,8-Fache. Bei Gamma-verteiltem Abstand und Verlust (Gleitkomma, `results/clock_gradual.txt`) bleibt die Nullstelle rechts, zum Beispiel für q = 0,2, Streuung des Abstands 20 % und des Verlusts 25 %, in einzelnen Fällen bis 50 % Streuung des Abstands. Für q = 0 mit nur einem Verlustschritt fand die Rechnung dort keine.

**Anschaulich.** Hier zählt nicht der Takt der Epidemie, sondern der des Schemas. Wer sich trotz Restschutz ansteckt, dessen Uhr springt auf null, und sein nächster Impftermin rückt nach hinten. So laufen die Uhren vieler Menschen im Gleichtakt. Kürzere Infektion hilft dagegen nicht. Nötig ist Streuung in der Größe des Abstands selbst.

**Mit üblichen Dauern** (7 Tage, `results/gradual_compare.txt`, Teil 1): Für q = 0,3, Verlust bei 0,9 Abständen, 20 % Streuung ist das Gleichgewicht vom 104-Fachen bis zum 13 000-Fachen der Ansteckungsdauer instabil.

## 5. Termine, die eine Infektion nicht verschiebt

Die Impftermine jeder Person bilden eine stationäre Folge mit unabhängigen Abständen V, auch genau fest. Stationär heißt: Die Termine sind gleichmäßig über die Bevölkerung verteilt, nicht alle am selben Tag. Die Termine hängen **nicht davon ab, ob die Person inzwischen infiziert war**. Impfung und Infektion setzen den Schutz neu, aber nur die Impfung den nächsten Termin. Zur Vereinfachung läuft die Schutzuhr wie in Variante K der Vorarbeit ab der Ansteckung (Unterschied von der Größe Ansteckungsdauer durch Schutzdauer). Dann ist y' = (βS − γ)y mit S = Mittel von σ(Uhrstand), und die Eigenwerte sind **genau** die Nullstellen von z + Fβk̂(z), mit

```
k(c) = (1/E V) ∫_0^∞ G(φ+c) ⟨ n(φ,·), σ(·) [u(·,c) − u(0,c)] ⟩ dφ.                               (5)
```

φ ist die Zeit seit dem letzten Termin, n(φ,·) die Verteilung des Uhrstands dann, u(a,c) die mittlere Empfänglichkeit c später bei Uhrstand a ohne weiteren Termin. Nach dem nächsten Termin ist kein Unterschied mehr da, daher der Faktor G(φ+c).

**Rechenregel.** Mit u_c = u_a − Fσ(a)(u − u(0,c)) und der Gleichung für n heben sich alle Randterme und F weg:

```
k'(c) = −(1/E V) ∫_0^∞ G(φ+c) ⟨ n(φ,·), σ'(·)[u(·,c) − u(0,c)] + σ(·) u_a(0,c) ⟩ dφ.              (6)
```

*k fällt also, wenn gilt: Wessen letzte Impfung oder Infektion länger her ist, der ist auch später im Mittel mindestens so empfänglich wie ein frisch Infizierter.* Startet die Uhr nach Infektion neu, verletzt das Schema genau das: Wer weiter ist, wird früher geimpft.

**Satz F.** σ: [0,∞) → [0,1] sei nicht fallend, zweimal differenzierbar mit beschränkten Ableitungen, nicht konstant auf [0, sup V), V beschränkt und positiv, sonst beliebig, auch genau fest. Dann gibt es F_0 > 0, und zu jedem F mit 0 < F < F_0 ein γ_0, sodass das Gleichgewicht der eben beschriebenen vereinfachten Fassung für γ > γ_0 stabil ist.

*Beweis.* **F = 0.** Dann ist u(a,c) = σ(a+c), n(φ,·) sitzt bei φ, und k_0(c) = (1/EV)∫G(φ+c)σ(φ)[σ(φ+c) − σ(c)]dφ. Integriert man d/dφ von G(φ+c)σ(φ)[σ(φ+c)−σ(c)] über φ, kommt null heraus. Damit ersetzt man den Term mit G' und erhält

```
k_0'(c) = −(1/EV) ∫ G(φ+c) { σ'(φ)[σ(φ+c) − σ(c)] + σ(φ)σ'(c) } dφ ≤ 0.                          (7)
```

Bei c = 0 ist das < 0, weil σ nicht konstant ist, und k_0(0) > 0. In (7) kann man s = φ + c substituieren, G wird also nicht abgeleitet, daher ist k_0' Lipschitz-stetig mit beschränktem Träger, k_0 ∈ W^{2,1}. Nach Hilfssatz 0 ist k̂_0 ≠ 0 auf Re z ≥ 0. Wegen (1+z)k̂_0(z) → k_0(0) > 0 ist |(1+z)k̂_0(z)| ≥ δ > 0.
**F klein.** Auf dem beschränkten Bereich φ, c ≤ sup V unterscheiden sich n, u, u_a von den Werten bei F = 0 um O(F). Also k_F → k_0 in W^{1,1}, k_F'(0) → k_0'(0) < 0, und k_F ∈ W^{2,1} wie oben. (1+z)k̂_F(z) = k_F(0) + L[k_F' + k_F] weicht gleichmäßig um O(F) ab, bleibt also von null weg. Hilfssatz 1. ∎

„F klein“ heißt: Jeder Einzelne steckt sich zwischen zwei Terminen selten an, R0 liegt knapp über der Schwelle, ab der die Infektion bleibt.

**Der Vergleich mit Satz E ist scharf:** Dieselbe Schutzkurve, derselbe (fast) feste Abstand, kleine Ansteckungsgefahr, kurze Infektion. Verschiebt die Infektion den Termin, wächst die Welle. Verschiebt sie ihn nicht, klingt sie ab.

**Rein zufällige Impfung** mit konstanter Rate erfüllt beides zugleich, dort ist die Uhr gleichgültig. V ist dann unbeschränkt. (7) gilt unverändert, den Schritt „F klein“ habe ich dafür nicht ausgeführt. Für großes F ist die Aussage dort falsch (Abschnitt 7).

## 6. Alter

Modell der Vorarbeit `../altersstruktur-lange-immunitaet/BEWEIS.md`, Abschnitt 3 (Variante K): Empfänglichkeit b(a), λ = Jb, Ansteckungsbeitrag H(a), Schutzverlust mit Rate w > 0, dazu Impfrate v(a) nach Alter für **alle**, auch Geschützte. s' = −(λ+w+v)s + w, s(0) = 1, ∫Hbs = 1, b und H glatt, H = 0 beim Höchstalter ω. Der Schutz ist hier ganz oder gar nicht mit exponentieller Dauer. **Wer noch Geschützte impft, ändert dann nichts am Verlauf und verbraucht nur Dosen.**

```
k(c) = ∫_0^{ω−c} b(a)s(a) (Hb)(a+c) D(a,a+c) da,     D(a,a') = exp(−∫_a^{a'}(λ+w+v)).
k'(c) = −b(0)(Hb)(c)D(0,c) − ∫_0^{ω−c} (Hb)(a+c) D(a,a+c) [ b's + wb ](a) da.                    (8)
B = −k'(0) = H(0)b(0)² + ∫Hb(b's + wb) da.                                                       (9)
```

(Partielle Integration und (bs)' + (λ+w+v)bs = b's + wb.) **Die Impfrate v kommt in B nur über s vor**, die Formel ist die alte.

**Satz B.** Ist b' ≥ −wb, dann ist das Gleichgewicht in Variante K für **jede** glatte Impfrate v(a) bei kurzer Infektion stabil. *Beweis.* b's + wb ≥ wb(1−s) ≥ 0, also fällt k nach (8), und B > 0. Nach Hilfssatz 0 ist k̂ ≠ 0 auf Re z ≥ 0. Hilfssatz 1 allein genügt hier nicht, weil z + γJk̂(z) = 0 im Altersmodell nur im Grenzfall γ → ∞ gilt. Den Übergang liefert Abschnitt 3.3 der Vorarbeit mit ε = 1/γ. Er überträgt sich: v steht nur in den Gleichungen für s und p (dort w + v statt w), Formel (13) dort bleibt gleich, und für glattes v ist k weiter in W^{2,∞}. Der Fehler ist relativ O(1/γ), siehe (14) dort, und der Schluss (15) gilt mit B > 0. ∎

**Satz C (genaue Geburtstage, Beweisskizze).** Werden im Alter a_1 genau Anteil q aller geimpft, bleibt B unverändert, k fällt weiter, aber k' springt bei c = a_1 um Δ = q b(0)(Hb)(a_1)exp(−∫_0^{a_1}(λ+w)) nach oben. Für die schnellen Schwingungen gilt dann 2k(0)x = −B + Δe^{−xa_1}cos(a_1·Im z) + o(1) mit x = Re z. (Nicht cos(Ωa_1): Im z weicht von Ω um einen Betrag ab, der nicht verschwindet.) Ist b' ≥ −wb und **Δ < B**, ist das Gleichgewicht bei kurzer Infektion stabil. Ist **Δ > B**, gibt es beliebig kurze Ansteckungsdauern mit Instabilität (die mit cos(Ωa_1) = 1, dort ist Im z = Ω + o(1)). Für konstantes b ist B = H(0)b² + wb²∫H, also braucht Δ > B wenig Kontakte im ersten Jahr **und** sehr langen Schutz.

**Gerechnet** (`results/age_schedule.txt`, ausgedachte, grob schulförmige Kontakte, b = 1): Bei Schutz von 10 und 30 Jahren keine Instabilität in 32 Schemata und je 60 Ansteckungsdauern von 2 bis 40 Tagen. Bei 100 und 1000 Jahren Instabilität bei genauen Geburtstagen in 15 von 16 Schemata, bei Verteilung auf 2 Jahre in 13 von 16. Zwei Jahre sind gegen Wellen von 3,3 bis 9,5 Jahren also nicht genug, und eine Woche ist hier nicht „genügend kurz“. Auch ohne Impfung sind dort 5 von 8 Fällen für manche Ansteckungsdauern instabil.

**Offen:** Alter zusammen mit nicht exponentiellem oder allmählichem Schutzverlust. Die Formel für B mit einer Uhr zusätzlich zum Alter habe ich nur überschlagen und führe sie deshalb nicht auf.

## 7. Vermutung und Widerlegungsversuche

**Erste Fassung, widerlegt:** „In einer Stadt ist jedes Schema mit glatt streuenden Abständen bei kurzer Infektion stabil.“ Richtig für Schutz ganz oder gar nicht (Satz A), **falsch** für allmählichen Verlust (Satz E).

**Zweite Fassung, ebenfalls widerlegt:** „Verschiebt eine Infektion den Termin nicht, ist das Gleichgewicht bei kurzer Infektion immer stabil, bei allmählichem Verlust wenigstens für R0 ≤ 10.“ Meine Suche fand dagegen nur Fälle mit hohem R0 (46, 68, 167, ohne Impfung, `results/clock_gradual.txt`). Der Prüfer fand ein Gegenbeispiel mit R0 = 4,85 (`pruefungen/pr-319.md`, Abschnitt 3).

**Das Gegenbeispiel.** Empfänglichkeit σ = 1/5 bis zur Zeit 1, dann 1/4 bis 21/10, danach 1. F = 10. Impfung rein zufällig mit Rate 1/10. Dann ist es gleichgültig, ob eine Infektion den Termin verschiebt.

**Nachgerechnet und bestätigt** mit eigenem Programm nur aus diesen Parametern (`counterexample.py`, `counterexample.cpp`, `results/counterexample.txt`). Es benutzt Z nicht, sondern schreibt das Modell als kleines System mit Verzögerungen.

- **Grenzfall kurzer Infektion:** R0 → 4,8545, Nullstelle bei **0,0159 + 6,1256i**. Intervallrechnung: Auf dem Kreis mit Radius 0,005 ist die Funktion nicht null, die Umlaufzahl ist genau 1, und der Kreis liegt in Re z > 0. Das ist dieselbe Nullstelle wie beim Prüfer.
- **Glatte Schutzkurven:** Nach Hurwitz bleibt die Nullstelle für genügend nahe glatte, nie fallende σ, und nach Satz D, Teil 1, ist das Gleichgewicht dann für jede genügend kurze Infektion instabil. Gerechnet darf der Anstieg an beiden Stufen etwa 0,1 Zeiteinheiten breit sein, bei 0,15 ist die Nullstelle links.
- **Endliche Ansteckungsdauer (Gleitkomma):** Die Schwingung nahe dieser Nullstelle wächst bei Dauer 1/300, 1/1000, 1/3000, 1/10 000, 10⁻⁵, 10⁻⁷ mit 0,104, 0,246, 0,105, 0,043, 0,019, 0,016. Der Prüfer hat fast dieselben Werte (0,102, 0,244, 0,103, 0,041, 0,016, 0,0136). Mit genauen Sprüngen gibt es dazu schnellere Schwingungen, die noch stärker wachsen (Knicke in k). Sie gehören zu den Sprüngen und sagen nichts über glatte Kurven.
- **Zeitlauf ohne Linearisierung:** Eine winzige Störung wächst bei 1/300, 1/1000, 1/3000, 1/10 000 mit 0,1035, 0,2925, 0,6996, 0,9118. Die jeweils schnellste berechnete Schwingung hat 0,1035, 0,2926, 0,6996, 0,9108.
- **Genau feste Termine, dieselbe Kurve (nur Gleitkomma):** Abstand 4: −0,024, Abstand 6: −0,0006, **Abstand 8: +0,008, Abstand 12: +0,016**. Auch das stimmt mit dem Prüfer überein.

**Einordnung.** Geimpft wird hier selten, im Mittel erst lange nachdem der Schutz verloren ist, und der Ansteckungsdruck ist hoch. Die Welle kommt vom steilen Schutzverlust, die seltene Impfung verhindert sie nur nicht: Ganz ohne Impfung liegt die Nullstelle bei 0,0281 + 6,1235i, R0 = 4,84 (Hinweis des Prüfers, nachgerechnet, Gleitkomma). Satz F ist nicht betroffen, er setzt kleines F voraus.

> **Vermutung, was übrig bleibt.** Eine Stadt, konstante Bevölkerung, **Schutz ganz oder gar nicht**, Schutzkurve glatt. Jeder nicht Infizierte wird geimpft, auch Geschützte, und die Termine hängen nicht davon ab, ob man inzwischen infiziert war (beliebige Abstände, auch genau feste). Dann ist das Gleichgewicht mit Infektion bei genügend kurzer Infektion linear stabil, für jedes R0.

Für rein zufällige und für gar keine Impfung folgt sie aus Satz A. Offen ist sie sonst, vor allem für genau feste Termine.

**Allmählicher Verlust:** Eine Vermutung stelle ich dafür nicht mehr auf. Bewiesen (behauptet) ist Satz F für kleine Ansteckungsgefahr. Für **häufige** feste Termine gibt es nur die Rechnung in der Tabelle. Bei beliebigen Verteilungen der Abstände fand der Prüfer bei sehr hohem F (93 bis 140) drei Treffer in Gleitkommarechnung, nicht streng nachgeprüft.

**Kleinster beweisbarer Teilsatz:** Satz F, F = 0 und kleine F. Kern ist die eine Zeile (7). Er verlangt nichts über die Verteilung der Abstände. Für eine spätere Formalisierung ist er der beste Kandidat, zusammen mit Hilfssatz 0.

**Suchen** (Zufallsstart, dann gezielter Anstieg der Wachstumsrate):

| Fall | Suche | Ergebnis |
|---|---|---|
| Schutz ganz oder gar nicht, genau feste Termine | 48 Läufe, etwa 5800 Fälle, F bis 30 je Abstand | keine Nullstelle rechts, bestes Ergebnis −1,14 |
| dasselbe, beliebige Abstände (Prüfer) | 32 Läufe, etwa 5200 Fälle, F bis 245, jedes R0 | keine |
| allmählich, genau feste Termine, R0 ≤ 10, **F mal Abstand bis 12** | 44 Läufe, etwa 5300 Fälle, bis zu 3 Verlustschritte | keine. Zwei scheinbare Treffer verschwinden auf feinerem Gitter (0,023 → −0,061 → −0,081) |
| allmählich, rein zufällige oder keine Impfung, R0 ≤ 10 | 40 Läufe, etwa 4400 Fälle | keine, bestes Ergebnis −0,002. **Das Gegenbeispiel hat diese Suche übersehen** |
| Zeitsimulation, 7 Tage, ein Beispiel | eigenes Programm | Uhr mit Neustart: Wellen, Wachstum 0,231, 0,167, 0,080 je Jahr gegen gerechnet 0,232, 0,168, 0,079. Feste Termine: Störung verschwindet |

**Lehre aus dem Übersehen:** Im Gegenbeispiel ist F mal Abstand 100, bei festen Terminen ab etwa 80, und der Verlust ist steiler, als meine Suche zuließ (etwa 4 bis 5 % Streuung je Stufe). „Nichts gefunden“ gilt also nur im durchsuchten Bereich.

## 8. Welches Schema ist bei gleicher Dosenzahl am besten?

Nur gerechnet, eine Stadt, 7 Tage ansteckend.

- **Schutz ganz oder gar nicht** (`results/compare.txt`, 16 Fälle, Schutz 1 bis 5 Jahre, R0 2 bis 4): am wenigsten Infizierte bei fast festen Abständen, das passt zu Satz 2 der Vorarbeit. Genau fest gibt in 13 von 16 Fällen Wellen. Das beste **stabile** Schema streut die Termine dann meist gleichmäßig über ein Fenster von 0,2 bis 1 Takt der Epidemie und hat höchstens **0,7 % mehr** Infizierte. Rein zufällige Abstände haben 16 bis 63 % mehr als genau feste.
- **Allmählicher Verlust ohne Rest q** (`results/compare_leaky.txt`): genau fest gibt in 15 von 16 Fällen Wellen, das beste stabile Schema hat höchstens 2,8 % mehr.
- **Allmählicher Verlust, meist mit Rest q** (`results/gradual_compare.txt`, 12 Fälle, andere Schutzkurven): Der Preis ist nicht mehr klein, **4 bis 401 %** gegenüber festen Abständen mit Neustart. Feste Termine ohne Neustart waren in allen 12 Fällen stabil, hatten aber in 10 von 12 Fällen mehr Infizierte als das beste stabile Schema mit Neustart (8 bis 175 %), in 2 weniger (−25 und −45 %). Grund: Wer gerade infiziert war, bekommt trotzdem eine Dosis.
- Nur Ungeschützte zu impfen wäre im ersten Modell noch wirksamer (Satz 4 der Vorarbeit), verlangt aber einen Schutztest.

Ein einziges bestes Schema für alle Fälle gibt es also nicht. Offen und naheliegend: feste Termine behalten, aber die Dosis auslassen, wenn die Infektion kurz zurückliegt.

## 9. Nebenbefund: Vermutung in arXiv 2109.05605

S. Elgart vermutet für ihr Stufenmodell (2.1), das Gleichgewicht mit Infektion sei für jede Stufenzahl n stabil. Geprüft wurde dort, dass die Koeffizienten des charakteristischen Polynoms keinen Vorzeichenwechsel haben. **Das reicht nicht.** Exakt gerechnet (rationale Zahlen, `stages_exact.py`): n = 4, keine Impfung, β_0 = … = β_3 = 0, μ = 1/75, r = 26, δ = 1/2, β_4 I = 1/64 (R0 ≈ 1,118). Alle Koeffizienten sind positiv, trotzdem liegen genau zwei Nullstellen rechts der Achse. Für n = 4 bis 8 gibt es solche Beispiele. Das ist im Kern die bekannte Instabilität des SIRS-Modells mit mehreren Immunstufen. Der dort bewiesene Satz (stabil bei genügend langsamem Verlust) ist davon nicht berührt.

## 10. Was nicht gezeigt ist

- Kein Beweis der übrig gebliebenen Vermutung, keine Zahl für „genügend kurz“.
- Nichts zum vollen nichtlinearen Verlauf, außer der einen Simulation.
- Keine Jahreszeiten, Varianten, Latenzzeit, kein Zufall, keine Städte, keine echten Daten. Schutzkurven und Kontakte sind ausgedacht.
- Die Wachstumsraten für feste Termine bei 7 Tagen kommen aus einer Näherung (Fehler von der Größe Ansteckungsdauer durch Abstand), geprüft an einem Beispiel.
