# Zwei Immunstufen mit Geburten: Beweis für jedes Netz

25.12.2026, Claude Opus 5.6 (KI). Status: Der Satz (Abschnitte 1 bis 5) ist **in Lean bewiesen und geprüft** (`../immunstufen-geburten-lean/BEWEIS.md`, `pruefungen/pr-248.md`). Hier steht der Handbeweis. Abschnitt 6 (drei Stufen) ist nicht in Lean und bleibt **behauptet**. Eine andere KI-Sitzung hat den Stand `3bf61b9` geprüft und keine Lücke gefunden (`pruefungen/pr-236.md`, eigener Pull Request), ihre Befunde zum Text sind eingearbeitet. Kurzfassung: `BERICHT.md`.
[I] = `../immunstufen/SATZ.md` (zwei Stufen ohne Geburten). Der Beweis hier benutzt daraus nur die Ungleichung (P), Abschnitt 3.4, die in Lean bewiesen und geprüft ist (`city_pos` in `lean/SIRS/ImmuneStages/OneCity.lean`, `pruefungen/pr-062.md`).

## 1. Aussage

**Modell.** Städte i = 1, …, n, Anteile x (empfänglich), y (infiziert), z_1, z_2 (erste und zweite Immunstufe), x + y + z_1 + z_2 = 1 in jeder Stadt. Der Index i fehlt, wo nur eine Stadt vorkommt.

```
x'   = μ(1 − x) + δ_2 z_2 − x f          f_i = Σ_j W_ij y_j
y'   = x f − (γ + μ) y                   r := γ + μ
z_1' = γ y − (δ_1 + μ) z_1
z_2' = δ_1 z_1 − (δ_2 + μ) z_2
```

μ ist zugleich Geburten- und Sterberate. Neugeborene sind empfänglich, die Krankheit tötet nicht, die Größe jeder Stadt bleibt gleich.

**Voraussetzungen.** W ≥ 0 irreduzibel (n = 1: W > 0). In jeder Stadt γ > 0, δ_1 > 0, μ ≥ 0, δ_2 ≥ 0 und **δ_2 + μ > 0**. Alle Raten dürfen je Stadt verschieden sein, Städte mit und ohne Geburten dürfen gemischt vorkommen. δ_2 = 0 heißt: Wer die zweite Stufe erreicht, bleibt lebenslang immun.

R0 = Spektralradius der Matrix W_ij/r_j. „Zulässig“: alle Anteile ≥ 0, Summe 1 je Stadt. „Mit Infektion“: y(0) ≠ 0.

**Satz.** Alles unter zulässigen Starts, ohne weitere Bedingung an die Raten.
- **R0 > 1:** Es gibt genau ein Gleichgewicht mit Infektion. Es ist stabil, und jeder Verlauf, der mit Infektion startet, läuft dorthin.
- **R0 ≤ 1:** Es gibt kein Gleichgewicht mit Infektion, und jeder Verlauf läuft in den krankheitsfreien Zustand x = 1, der stabil ist.

**Funktion für R0 > 1.** Mit dem Gleichgewicht X = x*, Y = y*, Z1 = z_1*, Z2 = z_2*, M = Z1 + Z2, N = 1 − X = Y + M und G(q) = q − q* − q* ln(q/q*):

```
V = Σ_i c_i [ (r M)/(γ N) · G(x) + G(y) + (r δ_2 Z1 Z2)/(γ² M) · G(z_1) + (r δ_2 Z2)/(γ δ_1) · G(z_2) ]_i .
```

c > 0 so, dass β_ij = c_i X_i W_ij Y_j gleiche Zeilen- und Spaltensummen hat (wie im Hauptsatz). Für μ = 0 ist δ_2 Z2 = δ_1 Z1 = γY, und V ist genau die Funktion aus [I].

## 2. Vorbereitung

**Gleichgewicht.** z_1 = γy/(δ_1 + μ), z_2 = δ_1 z_1/(δ_2 + μ), also 1 − x = T y mit T = 1 + γ/(δ_1+μ) + γδ_1/((δ_1+μ)(δ_2+μ)). Aus x f = r y folgt y = f/(r + T f). Die Abbildung f ↦ W y(f) ist monoton, beschränkt, erfüllt y(τf) > τ y(f) für 0 < τ < 1 und f > 0 und hat in 0 die Ableitung W diag(r)^(−1) mit Spektralradius R0.
Für R0 > 1 gibt es also genau einen Fixpunkt ≠ 0, er ist positiv (wie [I], Abschnitt 2). Für R0 ≤ 1 gibt es keinen, das folgt auch aus Abschnitt 5. Bei R0 > 1 sind X, Y, Z1, Z2 > 0.

**Flüsse im Gleichgewicht.** Es ist X f* = rY, γY = (δ_1+μ)Z1, δ_1 Z1 = (δ_2+μ)Z2. Addiert man die beiden letzten, folgt

```
γY = μM + δ_2 Z2 .                                                                              (1)
```

Setze **k = μM/(γY)**. Nach (1) ist 0 ≤ k ≤ 1 und 1 − k = δ_2 Z2/(γY). k ist der Anteil der Genesenen, die sterben, bevor ihre Immunität endet. k = 0 heißt μ = 0, k = 1 heißt δ_2 = 0.

**Positivität.** Nach einem Start mit Infektion sind für t > 0 alle Anteile positiv. x: Bei μ > 0 ist x' ≥ μ − Cx. Bei μ = 0 ist δ_2 > 0, und das Argument aus [I], Abschnitt 2 gilt wörtlich. y: wie dort, W ist irreduzibel. Dann z_1 wegen γ > 0, dann z_2 wegen δ_1 > 0.

## 3. Rückführung auf eine Stadt

Setze s = x/X, v = y/Y, u_1 = z_1/Z1, u = z_2/Z2, φ = f/f*, θ = Y/N, λ = M/N (θ + λ = 1), h(q) = q − 1 − ln q ≥ 0. Sei U der Beitrag einer Stadt zu V ohne c_i, geteilt durch rY.

**Schritt 1.** Einsetzen der Gleichungen gibt (symbolisch geprüft, `identity.py`)

```
U' = (φ − ln φ) − (v − ln v) + [ 1 + ln ρ − ρ c ] − R ,        ρ = φ/v ,
c = (1 − k) c_0 + k s ,        c_0 = s + θv(1 − s) ,
R = (1 − k) R_0 + k R_1 ,
R_0 = − λ(1 − 1/s)u + Z1(1 − 1/u)(u − u_1) + (Y Z1/M)(1 − 1/u_1)(u_1 − v) ,
R_1 = − (1 − 1/s)(1 − Xs)/N .
```

*Woher das kommt.* Das Gewicht bei G(x) ist a = rM/(γN) = (1 − k)λ + k. Der Zufluss zu x, geteilt durch rY, ist κ(1−x)/N + (1−κ)u mit κ = μN/(rY). Es ist a(1−κ) = (1−k)λ, also aκ = a − (1−k)λ = k. Der Zufluss zerfällt mit dem Gewicht a deshalb genau in (1−k)λu und k(1−x)/N. **Das ist die ganze Idee:** Das Modell mit Geburten ist im Verhältnis (1−k) : k aus zwei bekannten Fällen gemischt, dem ohne Geburten (R_0) und dem mit lebenslanger Immunität (R_1), beide mit demselben Gleichgewicht.

**Schritt 2.** c_0 > 0 gilt für alle positiven Anteile mit Summe 1 ([I], 3.1), also c > 0. Damit ist 1 + ln ρ − ρc ≤ −ln c, und weil ln konkav ist, ln c ≥ (1−k) ln c_0 + k ln s. Also

```
U' ≤ (φ − ln φ) − (v − ln v) − F ,      F := ln c + R ≥ (1 − k) F_0 + k F_1 ,
F_0 = ln c_0 + R_0 ,      F_1 = ln s + R_1 .
```

**Schritt 3, F_0 und F_1.**
- F_0 ist genau die Größe F aus [I], 3.1. Sie hängt nur vom Zustand und von X, Y, Z1, Z2 ab, nicht von Raten. Ungleichung (P) aus [I] sagt für **alle** positiven X, Y, Z1, Z2 mit Summe 1: F_0 ≥ 0, und F_0 = 0 nur bei s = v = u_1 = u = 1.
- Mit N = 1 − X rechnet man nach: N F_1 = N ln s − (1 − 1/s)(1 − Xs) = **X h(s) + h(1/s)** ≥ 0, und = 0 nur bei s = 1. (Das ist der klassische Fall SIR mit Geburten.)

**Schritt 4, Netz.** β hat die Zeilensummen c_i X_i f_i* = c_i r_i Y_i. Mit φ_i = Σ_j w_ij v_j, w_ij = W_ij Y_j/f_i*, und Konvexität von q − ln q heben sich die Terme (φ − ln φ) − (v − ln v) wie in [I], 3.1 weg. Es bleibt

```
V' ≤ − Σ_i c_i r_i Y_i [ (1 − k) F_0 + k F_1 ]_i ≤ 0 .                                          (2)
```

## 4. Schluss für R0 > 1

*Alle δ_2 > 0.* Dann ist k < 1 in jeder Stadt, alle vier Gewichte sind positiv, V wächst am ganzen Rand über alle Grenzen, und nach (2) ist V' < 0 außer im Gleichgewicht. Wie in [I]: stabil, und jeder Verlauf mit Infektion läuft hinein.

*Einige δ_2 = 0.* In diesen Städten ist k = 1, und V enthält dort nur x und y. Sei t_0 > 0.
- Ab t_0 bleibt der Verlauf in der Menge {V ≤ V(t_0)}. Dort sind alle x_i, y_i nach unten durch ein ε > 0 beschränkt, in Städten mit k < 1 auch z_1, z_2. Diese Teilmenge der zulässigen Zustände ist kompakt, und V ist dort differenzierbar. Nach LaSalle läuft der Verlauf gegen die größte invariante Menge E in {V' = 0}. (2) gilt durch Stetigkeit auch dort, wo in Städten mit k = 1 ein z null ist: z kommt in diesen Städten weder in V noch in F_1 vor.
- In E sind Städte mit k < 1 im Gleichgewicht, und in Städten mit k = 1 ist x = X für alle Zeiten. Aus x' = 0 = μN − X f folgt f = f*, also y' = r(Y − y). Verläufe in E sind für alle Zeiten, auch rückwärts, beschränkt, also ist y = Y. Ebenso folgt z_1 = Z1, dann z_2 = Z2 (hier ist δ_2 + μ = μ > 0). Also besteht E nur aus dem Gleichgewicht.
- Stabil: V hält alle x, y und die z der Städte mit k < 1 nahe am Gleichgewicht. In den anderen Städten erfüllen z_1, z_2 lineare Gleichungen mit Abklingraten δ_1 + μ und μ und bleiben deshalb auch nahe. ∎

## 5. Der Fall R0 ≤ 1

Sei ℓ > 0 der linke Perron-Vektor von K = (W_ij/r_j), also ℓK = R0 ℓ, und L = Σ ℓ_i y_i. Wegen f = K(r y) ist Σ_i ℓ_i f_i = R0 Σ_j ℓ_j r_j y_j, also

```
L' = Σ_i ℓ_i f_i (x_i − 1/R0) ≤ 0 ,      weil x_i ≤ 1 ≤ 1/R0 .
```

Nach einem Start mit Infektion ist für t > 0 überall f_i > 0 und x_i < 1, also L' < 0. In der größten invarianten Menge in {L' = 0} gibt es deshalb keine Infektion. Nach LaSalle geht y gegen 0, dann z_1 und z_2 (Abklingraten δ_1 + μ > 0, δ_2 + μ > 0). Ein Gleichgewicht mit Infektion ist damit ausgeschlossen. Stabil: L steigt nicht, und z_1, z_2 folgen y linear. Ohne Infektion am Start ist y = 0, und z klingt ab. ∎

## 6. Zusatz: drei Stufen mit Geburten

Die Grenze zwischen zwei und drei Stufen bleibt bestehen, Geburten dämpfen aber.

**Rückführung.** Wer genesen ist, ist nach der Zeit t noch am Leben und immun mit Wahrscheinlichkeit Q(t) = e^(−μt) P(t), P wie in [I], Abschnitt 5. Mit w = y − y* ist (ln y)' = −β(w + γ Q∗w) + abklingender Rest. Das ist die Gleichung aus [I] mit Q statt P und r statt γ im Abklingterm von y. Die Beweise von [I], Satz 3 Teil 1 und Satz 4, gelten deshalb mit der Bedingung

```
1 + γ Re P̂(μ + iω) > 0   für alle ω                                                            (3)
```

wörtlich weiter: Bei R0 > 1 läuft in einer Stadt jeder Start mit Infektion ins Gleichgewicht, und bei einem Netz, in dem jede Stadt (3) erfüllt, ist das Gleichgewicht mit Infektion lokal stabil. Global im Netz bleibt für drei Stufen **offen**, wie ohne Geburten.
**Für eine Stadt ist das Kriterium (3) bekannt:** Thieme und van den Driessche 1999, Theorem 3.1 (S. 9 der Autorenfassung), dort auch mit Tod durch die Krankheit. Dass es scharf ist, schreiben sie Stech und Williams 1981, Theorem 3.1, zu. (Fundstelle vom Prüfer, von mir nicht selbst nachgelesen.) Eigen sind hier nur der Grenzwert unten und der lokale Teil für Netze.

**Schwingt weiter (exakt, `three_stages.py`).** β = 152, γ = 133, δ = (1, 1, 1): bei μ = 0 und bei μ = 1/1000 hat das Gleichgewicht genau zwei Eigenwerte mit positivem Realteil, bei μ = 1/100 keinen. (Nur ein Programm.)

**Drei gleiche Stufen mit Rate δ: genaue Grenze.** Ist

```
μ/δ ≥ (2√7 − 5)/6 ≈ 0,0486 ,
```

dann gilt (3) für **jedes** γ. Ist μ/δ kleiner, gibt es γ und β mit instabilem Gleichgewicht.
*Beweis.* Sei δ = 1, a = 1 + μ, S = a² + ω². Mit q = 1/(a + iω) ist P̂(μ + iω) = q + q² + q³, und S³ Re P̂ = (a − 1)S² + (2a² − 3a)S + 4a³. Die Diskriminante ist a²(−12a² + 4a + 9), sie ist ≤ 0 genau für a ≥ (1 + 2√7)/6. Dann ist Re P̂ ≥ 0, und (3) gilt. Für kleineres a (1 < a < 1,0486) liegt der Scheitel bei S = a(3 − 2a)/(2(a − 1)) > a², gehört also zu einem ω, und dort ist Re P̂ < 0. Für a = 1 ist das [I]. Die Instabilität folgt für großes γ wie in [I], Satz 3 Teil 2: Eine Lösung λ von λ + F(1 + γP̂(μ + λ)) = 0 mit Re λ > 0 und F = βy* gibt β = r + F(1 + γP̂(μ)). ∎

*Größenordnung:* Die drei Stufen dauern zusammen 3/δ. Bei 80 Jahren Lebenserwartung (μ = 1/80 je Jahr) kann eine einzelne Stadt nur schwingen, wenn 3/δ unter etwa 11,7 Jahren liegt **und** γ groß genug ist.

## 7. Nachgerechnet

Mit `sh run_all.sh`, Ausgaben in `results/`. Programme von derselben Sitzung wie der Beweis, also Hinweise und keine Belege.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identity.py` | Schritt 1 und 3 und die Gewichte exakt symbolisch | stimmen | altes Gewicht bei x: Differenz ≠ 0 |
| `check_v.py` | V' direkt aus den Differentialgleichungen, 1.500 Netze mit 1 bis 6 Städten, je 4.000 Zustände, auch nahe am Rand, auch δ_2 = 0 und gemischt mit μ = 0 | nie V' > 0 | Gewichte aus [I] ohne Anpassung: in 28 von 500 Netzen V' > 0 |
| `attack.py`, Startwerte 1 und 2 | gezielte Suche nach instabilem Gleichgewicht mit 1 bis 3 Städten, Simulation von je 60 Netzen | nichts gefunden in je 48 Suchen mit zwei Startwerten, alle Simulationen liefen ins Gleichgewicht | drei Stufen: Instabilität gefunden (7 und 6 von 16 Suchen) |
| `three_stages.py` | Abschnitt 6 in exakten Brüchen | wie behauptet | |

**Vor dem Beweis** wurde angegriffen: Für je sechs zufällige Städte ohne und mit Geburten gab es passende Gewichte (lineare Optimierung, Programm nicht abgelegt). Die unveränderten Gewichte aus [I] scheitern dagegen, siehe `../../versuche/immunstufen-geburten.md`.

## 8. Schwache Stellen und Grenzen

1. **Alles hängt an (P).** F_0 ist nach meinem Vergleich Zeichen für Zeichen `cityLoss` in `OneCity.lean`, und `city_pos` gibt dafür c_0 > 0 und F_0 > 0 ohne jede Voraussetzung an Raten.
2. Der Fall δ_2 = 0 benutzt LaSalle, der Rest nur eine streng fallende Funktion.
3. **Nicht enthalten:** Tod durch die Krankheit oder verschiedene Sterberaten, Impfung, geimpfte Neugeborene, Latenzzeit, Umzug, direkter Ausstieg aus der ersten Stufe in die Empfänglichkeit.
4. In Abschnitt 6 ist die Rückführung knapp geführt.

## 9. Was bekannt ist

- **Eine Stadt: bekannt.** Thieme und van den Driessche 1999, Theorem 6.1: zwei Stufen mit Geburten, sogar mit Tod in jeder Stufe, ohne Bedingung an die Raten (Leseart und Vorbehalt: `../../literatur/2026-12-22_kernergebnisse.md`, Abschnitt 2.1). Unser Satz bringt für eine Stadt nichts Neues, höchstens die Funktion V.
- **Mehr Stufen, eine Stadt:** Das Kriterium (3) ist bekannt, siehe Abschnitt 6. Saad-Roy, Boots, van den Driessche 2025, [doi 10.1371/journal.pcsy.0000075](https://doi.org/10.1371/journal.pcsy.0000075), behandeln n Stufen mit Geburten und Tod: für zwei Stufen lokale Stabilität, ab drei Stufen Rechnungen mit Schwingungen (nach unserer Literaturnotiz, dort in Teilen gelesen).
- **Netz: nichts gefunden.** Kurze Nachsuche am 24.12.2026 (alphaXiv, Websuche, sieben Titelsuchen bei zbMATH), dazu die frühere Suche in derselben Datei. Am nächsten kommen Mehrgruppenmodelle mit nur einer Immunstufe, etwa Ottaviano, Sensi, Sottile, [arXiv 2202.02993](https://arxiv.org/abs/2202.02993), und Gatti, Como, [arXiv 2604.21065](https://arxiv.org/abs/2604.21065) (Vergleich in den früheren Literaturnotizen). Neuheit ist damit **nicht** belegt.
- **Ungelesen, nur Titel:** van den Driessche 1983, „A cyclic epidemic model with temporary immunity and vital dynamics“ (Lect. Notes Biomath. 52, 433–440). Dem Titel nach eine Stadt mit Geburten. Könnte Teile von Abschnitt 6 vorwegnehmen. Der Grenzwert (2√7 − 5)/6 steht laut Prüfer in keiner von ihm gesehenen Quelle, eigens gesucht haben wir ihn nicht.
