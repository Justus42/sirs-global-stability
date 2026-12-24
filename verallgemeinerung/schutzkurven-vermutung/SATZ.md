# Schutzkurven-Vermutung: Herleitungen

24.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, von einer anderen Sitzung desselben KI-Modells gelesen (`pruefungen/pr-222.md`), kein Lean. Kurzfassung für Nichtmathematiker: `BERICHT.md`.
[I] = `../immunstufen/SATZ.md`.

## 1. Aussagen

**Modell.** Städte i = 1..n, keine Geburten, keine Todesfälle. y_i infiziert, x_i empfänglich, Z_i immun, x_i + y_i + Z_i = 1.

```
y_i' = x_i F_i − γ_i y_i,   F_i = Σ_j W_ij y_j,   Z_i(t) = (Anfangsimmune) + γ_i ∫_0^t P_i(t−s) y_i(s) ds
```

P_i ist die Schutzkurve: fallend, integrierbar, P_i(0) = 1. T_i = ∫P_i, P̂_i(λ) = ∫_0^∞ P_i(t)e^{−λt}dt. W ≥ 0 ist irreduzibel, γ_i > 0, R0 = Spektralradius von diag(γ)^(−1)W > 1.
„Infizierter Start“: alle Anteile ≥ 0, Summe 1, y(0) ≠ 0.

**Vermutung.** Für feste Kurven P_1..P_n gilt „für alle γ und alle W mit R0 > 1 läuft jeder infizierte Start ins endemische Gleichgewicht“ genau dann, wenn Re P̂_i(iω) ≥ 0 für alle ω und alle i.

| | Aussage | Status |
|---|---|---|
| Satz A | **Hinrichtung für Mischungen:** Ist jedes P_i eine Mischung P_i(t) = Σ_k p_ik e^{−δ_ik t} (endlich viele Klassen, je Stadt verschieden, p_ik, δ_ik > 0, Σ_k p_ik = 1), dann läuft für alle γ, W mit R0 > 1 jeder infizierte Start ins endemische Gleichgewicht | behauptet |
| Satz B | **Rückrichtung:** Ist Re P̂_i(iω) < 0 für eine Stadt und ein ω, dann gibt es γ, W, bei denen die Linearisierung im Gleichgewicht eine wachsende Lösung hat. Für endlich viele Stufen folgt: Nicht jeder Start läuft ins Gleichgewicht | behauptet, im Kern [I] Satz 3 |
| Satz C | Jede Phase sicheren Schutzes (P = 1 auf [0, s], s > 0) verletzt die Bedingung. Schärfer: Die Bedingung erzwingt 1 − P(t) ≥ c t² für kleine t, mit c > 0 | behauptet |
| Zusatz D | Satz A für jede Kurve mit 1/P̂(λ) = λ + α + ∫(1−e^{−λu})ν(du), α > 0, ν ≥ 0 (Klasse N). Dazu sollte jede log-konvexe Kurve gehören: Das Risiko, den Schutz gerade jetzt zu verlieren, steigt nie mit der Zeit seit der Genesung | hier **nur Skizze**, ausgeführt in `../schutzkurven-logkonvex/SATZ.md` (behauptet, ungeprüft) |
| Rest | Hinrichtung für Kurven mit Re P̂ ≥ 0 außerhalb der Klasse N | **offen**, bis auf zwei Stufen ([I] Satz 1) |

Für Mischungen ist Re P̂(iω) = Σ_k p_k δ_k/(δ_k² + ω²) > 0. Satz A ist also ein Teil der Hinrichtung, nicht die ganze Vermutung.

**Was „Klasse“ heißt.** In Satz A wird die Klasse bei **jeder Genesung neu gelost**, mit Wahrscheinlichkeit p_ik. Gehört dagegen jeder Mensch dauerhaft zu einer Gruppe mit eigener Verlustrate, ist das ein anderes Modell: ein Netz mit den Knoten (i,k), einer Klasse je Knoten und den Kontakten W_ij p_jm, also schon ein Fall des Hauptsatzes (`../HAUPTSATZ_LEAN.md`).

## 2. Satz A: Bezeichnungen und Aufbau

```
z_ik' = γ_i p_ik y_i − δ_ik z_ik,   Z_i = Σ_k z_ik,   ρ_i = Σ_k δ_ik z_ik,   N_i = 1 − Z_i = x_i + y_i
x_i' = ρ_i − x_i F_i,   N_i' = ρ_i − γ_i y_i
```

In jeder Stadt seien die δ_ik verschieden (gleiche zusammenfassen). Aufbau: 3 zeigt, dass die Infektion in jeder Stadt dauerhaft bleibt. 4 zeigt eine Ungleichung für **eine** Stadt unter beliebigem Zustrom F. 5 setzt sie zum Netz zusammen. 6 schließt auf Konvergenz.

## 3. Positivität und dauerhafte Infektion

**Positivität.** Jeder Anteil q erfüllt q' ≥ −Cq, bleibt also ≥ 0, und positiv, wenn er es einmal ist. Ist x_i(0) = 0, so ist y_i(0) > 0 oder ein z_ik(0) > 0. y_i speist alle z_ik, jedes z_ik speist x_i. Also ist x_i(t) > 0 für t > 0. Wegen Irreduzibilität ist dann y_i(t) > 0 für alle i und t > 0, danach auch alle z_ik.

**Untere Schranke für y.** Wähle θ ∈ (0,1] mit θγ_i < min_k δ_ik für alle i. Aus y_i' ≥ −γ_i y_i und y_i ≤ 1 folgt für s ≤ t: y_i(s) ≤ min(1, y_i(t)e^{γ_i(t−s)}) ≤ y_i(t)^θ e^{θγ_i(t−s)}. Also

```
Z_i(t) ≤ e^{−δ_min t} + C_i y_i(t)^θ,   C_i = γ_i ∫_0^∞ P_i(u) e^{θγ_i u} du < ∞ .
```

Ist y_i(t) klein und t groß, so ist also x_i(t) nahe 1. Wähle ε > 0 so klein, dass (1−ε)W − diag(γ) noch einen positiven Perron-Eigenwert s hat (möglich wegen R0 > 1), mit Eigenvektor φ > 0. Sei w(t) = min_i y_i(t)/φ_i. Es gibt w0 > 0 und t0, sodass für t ≥ t0 und w(t) ≤ w0 in jeder Stadt, die das Minimum annimmt, x_i ≥ 1−ε gilt. Dort ist y_i' ≥ (1−ε)w(Wφ)_i − γ_i w φ_i = s w φ_i. Also wächst w, solange w ≤ w0, mindestens mit Rate s. Deshalb ist lim inf w ≥ w0.

Aus y_i ≥ η folgen untere Schranken für alle z_ik, dann für ρ_i, und wegen x_i' ≥ ρ_i − x_i Σ_j W_ij auch für x_i.

**Folge.** Die ω-Limesmenge Ω jedes infizierten Starts ist kompakt, invariant, besteht aus vollständigen Bahnen (t ∈ ℝ), und alle Anteile sind auf Ω durch eine positive Konstante nach unten beschränkt.

## 4. Die Ungleichung für eine Stadt

Sei μ ein invariantes Wahrscheinlichkeitsmaß des Flusses auf Ω, E der Erwartungswert. Der Index i fehlt. F ist irgendeine stetige positive Funktion auf Ω. Benutzt wird: E[d/dt H] = 0 für jede längs des Flusses stetig differenzierbare beschränkte Funktion H.

**Satz 4.1.** Mit m = E y gilt **m · E[F/y] ≤ E[F]**, mit Gleichheit nur, wenn y = m auf dem Träger von μ.

### 4.1 Umformung

Es ist F = (y' + γy)/x, also F(1 − m/y) = y'(1−m/y)/x + γ(y−m)/x. Mit x = N − y sei

```
H(y,N) = −ln x − (m/N) ln(y/x),    H_y = (1−m/y)/x,    H_N = −(1−m/N)/x + (m/N²) ln(y/x).
```

Sei g(N) eine Stammfunktion von −1/N + (m/N²) ln(m/(N−m)). Das setzt N > m voraus, siehe 4.3. Mit ℓ = ln(y/x) − ln(m/(N−m)) und N' = ρ − γy ergibt sich

```
F(1−m/y) = d/dt[H − g(N)] + ρ R + γ [ (m/N²) y ℓ + (y−m)/N ],     R = (1/N) [ (y−m)/x − (m/N) ℓ ].
```

Nachrechnen: F(1−m/y) = dH/dt − H_N N' + γ(y−m)/x. Zieht man von H noch g(N) ab, steht vor N' der Faktor −H_N + g'(N) = R. Mit N' = ρ − γy entsteht ρR, und −γyR + γ(y−m)/x ist γ mal die letzte Klammer. `identities.py` prüft das symbolisch.

### 4.2 Vorzeichen der beiden Reste

- **R ≥ 0**, null nur bei y = m: Bei festem N ist R(m) = 0 und R_y = (y−m)/(x² y).
- **y ℓ ist konvex in y** (festes N): (yℓ)'' = 1/y + 2/x + y/x² > 0. Tangente bei y = m: yℓ ≥ (N/(N−m)) (y−m). Eingesetzt: (m/N²) yℓ + (y−m)/N ≥ (y−m)/(N−m).

Also

```
E[F] − m E[F/y] ≥ E[ρR] + γ E[ (y−m)/(N−m) ] .                                   (1)
```

### 4.3 N > m

Auf einer vollständigen beschränkten Bahn ist Z = γP∗y (Integral über die ganze Vergangenheit), also (δ_0 + γP)∗y = 1 − x.

1 + γP̂(λ) = 1 + γΣ p_k/(λ+δ_k) hat K einfache Pole und K einfache reelle negative Nullstellen −η_j, je eine zwischen benachbarten Polen und eine links von allen. Also ist 1/(1+γP̂) = 1 − r̂ mit r(t) = Σ_j ρ_j e^{−η_j t}. Alle ρ_j sind positiv, denn das Residuum von 1/(1+γP̂) in −η_j ist 1/(γP̂'(−η_j)) < 0. Mit y_e = 1/(1+γT) = 1 − ∫r folgt y = y_e − x + r∗x, also

```
N = x + y = y_e + r∗x ≥ y_e .
```

Mittelwerte: E Z = γT m, also m(1+γT) = 1 − E x, d. h. m = y_e(1 − E x). Damit ist **N − m ≥ y_e E x > 0**. Die Schranke ist gleichmäßig, H und g(N) sind also beschränkt und glatt.

### 4.4 Der letzte Term: E[(y−m)/(N−m)] ≥ 0

Sei q(Z) = 1/(1−m−Z) = 1/(N−m), auf dem Wertebereich von Z positiv und **wachsend**. P̂ hat K−1 einfache Nullstellen −s_j < 0 zwischen den Polen. Dort hat 1/P̂ das Residuum 1/P̂'(−s_j) =: −σ_j s_j < 0. Also

```
1/P̂(λ) = λ + α + Σ_j σ_j λ/(λ+s_j),    α = 1/T,  σ_j > 0 .
```

Für vollständige Bahnen heißt γŷ = Ẑ/P̂ ausgeschrieben: γy = Z' + αZ + Σ_j σ_j (Z − a_j), wobei a_j(t) = ∫_0^∞ s_j e^{−s_j u} Z(t−u) du ein gewichteter Mittelwert der Vergangenheit von Z ist. Wegen E a_j = E Z ist γm = αE Z, also γ(y−m) = Z' + α(Z − E Z) + Σ_j σ_j(Z − a_j). Mal q(Z), dann Erwartungswert:

- E[Z' q(Z)] = 0 (Ableitung einer Stammfunktion).
- E[(Z − E Z) q(Z)] ≥ 0, weil q wächst.
- Sei Q' = q, also Q konvex. Dann q(Z)(Z − a_j) ≥ Q(Z) − Q(a_j). Nach Jensen und Invarianz ist E Q(a_j) ≤ E Q(Z). Also E[q(Z)(Z − a_j)] ≥ 0.

Der letzte Term in (1) ist also ≥ 0, und ρR ≥ 0. Damit ist die Ungleichung gezeigt. Gleichheit erzwingt E[ρR] = 0. Da ρ > 0 auf Ω, ist R = 0 μ-fast überall, also y = m. ∎

## 5. Vom Einzelnen zum Netz

Sei μ invariant auf Ω, m_i = E y_i, v_i = y_i/m_i. Wähle c_i > 0 so, dass β_ij = c_i W_ij m_j gleiche Zeilen- und Spaltensummen hat (möglich, weil (W_ij m_j) irreduzibel ist). Satz 4.1 mit F_i = Σ_j W_ij y_j, mal c_i, summiert:

```
Σ_ij β_ij E[v_j/v_i] ≤ Σ_ij β_ij .
```

Andererseits ist v_j/v_i ≥ 1 + ln v_j − ln v_i, und wegen der gleichen Zeilen- und Spaltensummen fällt Σ_ij β_ij E[ln v_j − ln v_i] weg. Also gilt auch ≥, und damit Gleichheit. Jede der n Ungleichungen aus 4.1 ist dann eine Gleichheit, also y_i = m_i μ-fast überall, für jede Stadt. Auf dem Träger von μ sind alle y_i konstant, damit auf vollständigen Bahnen auch alle z_ik und x_i: **μ sitzt auf einem Gleichgewicht mit y > 0.**

**Eindeutigkeit.** Im Gleichgewicht ist γ_i y_i = (1 − (1+γ_iT_i)y_i)(Wy)_i. Wären y ≠ ỹ zwei positive Lösungen, sei (nach Vertauschen) y_i/ỹ_i = κ > 1 das Maximum der Verhältnisse. Dann ist γ_i = (1−(1+γ_iT_i)y_i)(Wy)_i/y_i < (1−(1+γ_iT_i)ỹ_i)(Wỹ)_i/ỹ_i = γ_i, Widerspruch. Die Existenz folgt aus Ω ≠ ∅ und dem eben Gezeigten.

## 6. Konvergenz

Ω ist kompakt und invariant, trägt also ein invariantes Wahrscheinlichkeitsmaß. Nach 5 ist das der Punkt E*. Also E* ∈ Ω.

**E* ist lokal asymptotisch stabil** ([I] Satz 4, hier mit Klassen). Sei λ ein Eigenwert mit Re λ ≥ 0, Eigenvektor (ŷ, ẑ). Dann ẑ_ik = γ_i p_ik ŷ_i/(λ+δ_ik), also ŷ ≠ 0, und [λ + γ_i + F_i*(1 + γ_i P̂_i(λ))] ŷ_i = x_i* Σ_j W_ij ŷ_j. Für Re λ ≥ 0 ist Re P̂_i(λ) > 0, der Betrag der Klammer also > γ_i. In der Stadt mit größtem |ŷ_i|/y_i* ist die rechte Seite höchstens γ_i|ŷ_i|. Widerspruch.

Die Bahn kommt E* beliebig nahe, gerät also in dessen Einzugsbereich und konvergiert. ∎ (Satz A)

**Wo Mischungen gebraucht werden:** r ≥ 0 (4.3), σ_j > 0 (4.4), endlich viele Größen (Ω, Maße, lokale Stabilität).

**Nebenergebnis.** Aus 4.1 folgt mit ln E[F/y] ≥ E[ln F] − E[ln y]: ln E y − E ln y ≤ ln E F − E ln F. Keine Stadt gibt also eine unruhigere Welle weiter, als sie empfängt. Das ist die Hilfsaussage aus `../schutzkurven-netz/BERICHT.md`, Abschnitt 3, für Mischungen.

## 7. Satz B: Rückrichtung, auch für jede einzelne Stadt im Netz

**Gleichgewicht für allgemeine P.** Im Gleichgewicht ist Z_i = γ_iT_iy_i, die Gleichungen hängen also nur von T_i ab. Es sind dieselben wie bei einer Klasse mit δ_i = 1/T_i. Existenz und Eindeutigkeit für R0 > 1 folgen damit aus 5.

**Reicht [I] Abschnitt 5 (Satz 3, Zu 2 und 4)?** Für **eine** Stadt ja. Der Beweis dort benutzt von P nur: integrierbar, fallend, P(0) = 1. Kurz: Sei Re P̂(iω) < 0 und γ > 1/(−Re P̂(iω)). Für e > 0 ist Im P̂(e+iω) < 0, weil P(t)e^{−et} streng fällt. χ(e) = 1 + γ Re P̂(e+iω) + eγ|Im P̂(e+iω)|/ω ist stetig, → 1 für e → ∞ und nahe e = 0 negativ (eγ|Im P̂|/ω → 0). Eine Nullstelle e > 0 gibt λ = e + iω mit

```
λ + b(1 + γP̂(λ)) = 0,   b = ω/(γ|Im P̂(e+iω)|) > 0,   β = γ + b(1+γT).
```

Das ist die charakteristische Gleichung der Stadt mit Kontaktrate β > γ in ihrem Gleichgewicht.

**Im Netz folgt es nicht von selbst**, denn W muss irreduzibel sein. Es fehlt dieser Schritt: Verletzt Stadt 1 die Bedingung, gib ihr γ_1 = γ und W_11 = β wie eben. Alle anderen Städte bekommen W_jj < γ_j. Alle übrigen Kontakte sind ε > 0. Dann ist R0 ≥ β/γ > 1.

- *Gleichgewicht für ε → 0:* Jeder Häufungspunkt y⁰ der endemischen Gleichgewichte löst die entkoppelten Gleichungen, also y⁰_j = 0 für j ≥ 2. Aus γ = x_1(Wy)_1/y_1 ≥ x_1β folgt x_1 ≤ γ/β, also bleibt y_1 von 0 weg. Also ist y⁰ das Gleichgewicht der einzelnen Stadt 1.
- *Wurzel:* D_ε(λ) = det( diag(λ + γ_i + F_i(1+γ_iP̂_i(λ))) − (x_iW_ij) ) ist analytisch in Re λ > 0 und konvergiert dort lokal gleichmäßig gegen [λ + b(1+γP̂_1(λ))]·Π_{j≥2}(λ + γ_j − W_jj). Das hat die Nullstelle e + iω und ist nicht identisch null. Nach Hurwitz hat D_ε für kleine ε eine Nullstelle mit positivem Realteil. ∎

**Was daraus für Bahnen folgt.** Bestehen die Kurven aus endlich vielen Stufen, ist das System eine gewöhnliche Differentialgleichung. Bahnen, die gegen E* laufen, liegen irgendwann in einer Zentrums-stabilen Mannigfaltigkeit kleinerer Dimension. Die Starts, die gegen E* laufen, bilden also eine Nullmenge. Für allgemeine P ist hier nur „die Linearisierung hat eine wachsende Lösung“ gezeigt. Dass dann wirklich nicht jeder Start konvergiert, ist plausibel, aber **nicht hergeleitet**.

Zahlenbeispiel (`necessity.py`, Gleitkomma): Stadt 1 mit drei Stufen, Stadt 2 mit einer. Bei Kontakten 0,001 und 0,01 zwischen den Städten ist der führende Eigenwert +0,0021 und +0,0020, bei 0,1 ist er −0,0059. Starke Kopplung kann die Instabilität also aufheben.

## 8. Satz C: sicherer Schutz

Das Argument des Koordinators stimmt. Ausgeführt: Vorausgesetzt ist, dass P in 0 stetig ist, also niemand den Schutz sofort verliert. Bei P = 1 auf [0, s] ist das von selbst erfüllt. Setze P gerade fort. P ist beschränkt, integrierbar, stetig in 0, und die Fouriertransformierte 2 Re P̂(iω) ist ≥ 0. Dann ist Re P̂ integrierbar (Fejér-Mittel in t = 0), und

```
P(t) = (2/π) ∫_0^∞ Re P̂(iω) cos(ωt) dω .
```

(Insbesondere ist P stetig, Sprünge sind ausgeschlossen.) P ist also positiv definit, und es gilt |P(t+s) − P(t)|² ≤ 2(1 − P(s)). Ist P(s) = 1 für ein s > 0, dann ist P periodisch mit Periode s, im Widerspruch zu ∫P < ∞. ∎

**Schärfer.** Hat P in 0 einen Sprung, P(0+) < 1, ist 1 − P(t) ≥ c t² für kleine t trivial (die Formel oben gilt dann nicht). Sonst ist 1 − P(t) = (2/π)∫ Re P̂(iω)(1 − cos ωt) dω, und nach Fatou ist lim inf_{t→0} (1−P(t))/t² ≥ (1/π)∫ω² Re P̂(iω) dω > 0 (eventuell ∞). Kurven, die flacher als quadratisch beginnen, verletzen die Bedingung. Drei Stufen beginnen mit 1 − P ~ t³ und fallen darunter, passend zu [I]. Zwei Stufen beginnen mit t² und erfüllen die Bedingung gerade noch.

**Grenze der Aussage:** Verletzt heißt, dass es passende Raten und ein Netz mit instabilem Gleichgewicht gibt, nicht dass jedes Netz schwingt. Für 0,1 Zeiteinheiten sicheren Schutz und danach exponentiellen Verlust mit Rate 1 ist min Re P̂ = −0,00124, instabil wird das Gleichgewicht einer Stadt nach 7 also erst ab γ ≈ 806 (Genesungsrate je Zeiteinheit). Bei 0,01 Zeiteinheiten sind es rund 78.000. Das ist nur die Schwelle für die Instabilität **am Gleichgewicht**. Eine große Dauerwelle kann es auch neben einem stabilen Gleichgewicht geben (Nevermann, Gros für eine Stadt; `../schutzkurven-netz/` für zwei Städte, beides numerisch), also womöglich schon bei kleinerem γ.

## 9. Zusatz D (Skizze, nicht bewiesen)

Nachtrag: vollständig ausgeführt in `../schutzkurven-logkonvex/SATZ.md` (behauptet, ungeprüft).

4.1 und 4.2 benutzen P gar nicht. 4.3 braucht nur r ≥ 0. 4.4 braucht nur 1/P̂(λ) = λ + α + ∫(1−e^{−λu})ν(du) mit einem Maß ν ≥ 0 (Klasse N), denn dann ersetzt Z(t−u) die Mittelwerte a_j. r ≥ 0 folgt daraus von selbst: r̂ = γ/(γ + 1/P̂), und der Kehrwert einer Bernstein-Funktion ist die Laplace-Transformierte eines Maßes ≥ 0. Jede log-konvexe Kurve sollte zur Klasse N gehören (Gegenstück von Kaluzas Satz über log-konvexe Folgen, siehe Gripenberg, Londen, Staffans 1990). Die Klasse ist größer: 1/P̂ = λ + 0,7 + 0,3(1−e^{−λ/2}) gibt ein fallendes P, dessen Verlustrisiko bei t = 1/2 springt und danach wieder steigt (Beispiel des Prüfers, numerisch nachgerechnet). **Die Sätze zu log-konvexen Kurven habe ich aus dem Gedächtnis benutzt und nur in Suchtreffern zitiert gesehen, das Buch ist nicht gelesen.** Damit wären für die Klasse N nichtkonstante periodische Verläufe ausgeschlossen. Für Konvergenz fehlen dann noch Kompaktheit und lokale Stabilität mit unendlich vielen Größen.

## 10. Was offen bleibt und warum der Weg dort endet

Für Kurven mit Re P̂ ≥ 0 außerhalb der Klasse N hat ν negative Teile. Dann trägt 4.4 nicht mehr, und r kann negativ werden, sodass auch 4.3 fehlt. Bei drei Stufen (die Re P̂ ≥ 0 verletzen) wird die rechte Seite von (1) in `stationary.py` tatsächlich negativ (bis −0,18), die Ungleichung 4.1 blieb dort in 4.000 zufälligen Verläufen richtig. **Verletzbar ist sie bei drei Stufen trotzdem** (Hinweis des Prüfers, `chain3_control.py`): Mit F = c·y^{1−ε} auf einer nichtkonstanten Dauerwelle ist E[y^{1−ε}] < E[y]·E[y^{−ε}], weil y und y^{−ε} gegenläufig sind. Für γ = 400, δ = 1, c = 415, ε = 2·10⁻⁵ gibt es so eine Welle (Gleitkomma), der relative Verstoß ist −5,2·10⁻⁵. Ob 4.1 für alle P mit Re P̂ ≥ 0 gilt, ist offen. Eine asymptotische Betrachtung (sehr lange Immunität, seltene hohe Wellen) lässt vermuten, dass 4.1 dort falsch werden kann, während die schwächere Hilfsaussage ln E y − E ln y ≤ ln E F − E ln F hielt. Diese würde für das Netz genügen.

## 11. Schwache Stellen, für den Prüfer

1. **4.3 und 4.4:** Vertauschen von Faltung und Umkehrung auf vollständigen beschränkten Bahnen, und E a_j = E Z. Alle Kerne fallen exponentiell, ich sehe kein Problem.
2. **Jensen in 4.4:** a_j muss im Definitionsbereich von Q liegen. Er ist Mittelwert von Z-Werten derselben Bahn, für die 4.3 gilt.
3. **3:** Der Schritt „w wächst, solange w ≤ w0“ benutzt die Dini-Ableitung eines Minimums.
4. **5:** Gleichheit in der Summe erzwingt Gleichheit in jeder Stadt nur, weil jede einzelne Ungleichung dieselbe Richtung hat und c_i > 0 ist.
5. **7:** Für allgemeine P folgt nur lineare Instabilität.
6. **Neuheit:** nicht belegt. Siehe 13.

## 12. Rechnungen

Alles Gleitkomma, also Hinweis und kein Beleg. `run_all.sh` erzeugt `results/` neu (rund 5 Minuten auf 4 Kernen).

| Programm | Frage | Ergebnis | Kontrolle |
|---|---|---|---|
| `identities.py` | Stimmen die Formeln in 4.1 und 4.2? | alle Differenzen symbolisch 0 | |
| `stationary.py` | Gilt 4.1 für zufällige periodische Verläufe? | Mischungen 4.000, fallendes Risiko 4.000: nie verletzt, auch (1) nie | drei Stufen: (1) wird negativ. Zufällige Verläufe verletzen 4.1 dort nicht, sind also ein schwacher Test. Einen echten Verstoß zeigt `chain3_control.py` |
| `kernel_attack.py` | Gibt es **irgendeine** Kurve mit Re P̂ ≥ 0 und einen Verlauf, der die Hilfsaussage verletzt? | 40 Läufe, 0 Treffer, kleinster bezogener Abstand 0,18. Wellen mit sehr tiefen Tälern waren dabei | Schranke auf 1 + γRe P̂ ≥ 0,05 gelockert: 12 von 40 Treffer, bei 0,3: 3 von 40 |
| `chain3_control.py` | Positivkontrolle für 4.1, siehe 10. Dazu min Re P̂ der Zwei-Sprung-Kurven aus 13 | Verstoß −5,2·10⁻⁵ gefunden | |
| `network_sim.py` | Schwingen zufällige Netze (1 bis 7 Städte)? | 1.500 mit Mischungen, 1.500 mit Mischungen aus ein- und zweistufigen Klassen, y(0) ≥ 10⁻⁴: alle eingependelt. Dieselben Netze mit Starts nahe null, y_i(0) zwischen 10⁻¹⁴ und 10⁻⁴ (`low`): alle eingependelt. Ein erster Lauf hatte dort einen Ausreißer (eine Stadt), weil die Rechenzeit für das Anwachsen zu kurz war. Mit längerer Zeit pendelt auch er sich ein | drei Stufen bei langer Immunität: 40 von 40 schwingen, auch mit Starts nahe null |
| `necessity.py` | Satz B und C in Zahlen | siehe 7 und 8 | |

In `kernel_attack.py` ist γ = 1 gesetzt. Die Bedingung Re P̂ ≥ 0 wird dort auf einem Raster erzwungen, bei den besten Läufen ist sie auf einem feineren Raster erfüllt. In den Kontrollläufen wird die gelockerte Schranke auf dem feineren Raster etwas unterschritten (−1,14 statt −0,95). Dort gibt es also auch Treffer, die schon die Stech-Williams-Bedingung verletzen. Bei −0,7 liegen alle gezeigten Treffer über −1.

## 13. Literatur (Stand 24.12.2026)

| Arbeit | Was gelesen | Bezug |
|---|---|---|
| Nevermann, Gros, EPJ B 98 (2025), [10.1140/epjb/s10051-024-00858-2](https://doi.org/10.1140/epjb/s10051-024-00858-2) | arXiv-Fassung [2411.02146](https://arxiv.org/abs/2411.02146), ausgelesener Volltext, nicht die Zeitschriftenfassung | Eine Stadt. Kurven mit einem Sprung und mit zwei Sprüngen (1, dann ½, dann 0), geglättet über N Stufen. Nicht zu verwechseln mit unseren zwei Stufen. Bei zwei Sprüngen gibt es ein stabiles Gleichgewicht neben einer großen Dauerwelle. Diese Kurve erfüllt Re P̂ ≥ 0 bei N = 2 und 4 und verletzt es bei N = 6, 8, 20 (`chain3_control.py`, Gleitkomma). Ein Widerspruch wäre nur eine Dauerwelle bei N ≤ 4, davon habe ich dort nichts gelesen. Kein Netz |
| ScienceDirect S0025556426000611 (Math. Biosci. 2026) | **nicht geöffnet.** Vermutlich Scarabel, Coldwell, Cassidy, [arXiv 2511.09196](https://arxiv.org/abs/2511.09196), davon Zusammenfassung, Einleitung und Anfang des Modellteils. Dass es dieselbe Arbeit ist, ist nicht bestätigt | Eine Stadt, zwei mögliche Dauerzustände. Ansteckung und Immunverlust hängen an der Zeit seit der Infektion, ein anderes Modell |
| Stech, Williams 1981 | Original weiter nicht zugänglich, nur aus Zitaten | Kriterium für eine Stadt, Kern von Satz B |
| Muroya, Enatsu, Kuniya 2013 und 2015 | nur Zusammenfassungen | Netze, nur hinreichende Bedingungen an die Raten |
| [arXiv 2311.00592](https://arxiv.org/abs/2311.00592) | arXiv-Fassung, ausgelesener Text nach Modell und Stabilität durchsucht, nicht ganz gelesen | El Khalifi, Britton: eine Stadt, zwei **feste** Personengruppen mit verschiedener Verlustrate, mit Geburten und Todesfällen. Keine Mischung im Sinn von Satz A. Gefunden: genau ein endemisches Gleichgewicht für R0 > 1, keine Aussage zu dessen Stabilität |

Gesucht über Websuche und alphaXiv nach Netzen mit allgemeiner Immunitätsdauer sowie positiv definiten, vollständig monotonen und log-konvexen Kernen. Weder ein Satz noch ein Gegenbeispiel für Netze gefunden. Das belegt keine Neuheit. Keine Suche wurde von einem Sicherheitsfilter gestoppt.
