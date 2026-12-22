# Ein gemeinsamer Hauptsatz für Netzwerk-SIRS

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Neuheit ist **nicht** geprüft, kein Mathematiker hat den Beweis gelesen. Der Lean-Beweis steht in `lean/SIRS/Unified/`, Klartext dazu in `verallgemeinerung/HAUPTSATZ_LEAN.md`.

**Was gegengelesen ist.** Eine zweite Sitzung hat die Fassung vom Commit `abf0438` geprüft (Pull Request 69, `pruefungen/hauptsatz-handbeweis.md`).
Eine dritte hat die Änderungen seit `abf0438` am Stand `6f201be` geprüft (Pull Request 72, `pruefungen/pr-071.md`):
1. Sättigung je Städtepaar, g_ij statt g_j, in Aussage und Beweis. Der erste Prüfer hatte den Schritt vorgeschlagen.
2. Ergänzte Begründungen nach seinen Befunden: ρ > 0 und ℓ < 1 in Fall IIa, w in geschlossenen Städten, die Tabelle zum größten Glied in Abschnitt 4, die Eindeutigkeit ohne (K) in Abschnitt 5.
3. Einschränkungen im Text (Abschnitte 1, 2 und 6).

**Danach ergänzt und von niemandem gegengelesen:** das Schlussargument am Ende von Abschnitt 4 (ab „Schluss“), nach Befund 2 aus Pull Request 72. In Lean ist dieser Schritt bewiesen (`extinction`).

## 1. Antwort

**Die Erweiterungen passen zusammen.** Ein Satz enthält zugleich: Geburten mit fester Rate, drei verschiedene Sterberaten, Impfung der Empfänglichen, Ansteckung mit Sättigung, beliebig viele Städte.
Die Raten dürfen sich von Stadt zu Stadt unterscheiden, im Rahmen der Voraussetzungen in Abschnitt 2. Jedes Städtepaar darf seine eigene Sättigungskurve haben. Sonderfälle sind das Modell von Gatti und Como und das geprüfte Modell mit Geburten.

Der Beweis setzt die drei Einzelbeweise **nicht** zusammen. Er benutzt eine neue, einfachere Funktion V: die übliche, plus **ein** Glied in x + y + t·z. Die Funktion mit Fallunterscheidung und Knick aus Pull Request 57 wird nicht gebraucht.

## 2. Modell und Satz

x, y, z sind die Zahlen der Empfänglichen, Infizierten und Immunen, gemessen an der normalen Größe der Stadt.

```
x_i' = μS_i (1 − x_i) − ν_i x_i + δ_i z_i − x_i Σ_j W_ij g_ij(y_j)
y_i' = x_i Σ_j W_ij g_ij(y_j) − (γ_i + μI_i) y_i
z_i' = γ_i y_i + ν_i x_i − (δ_i + μR_i) z_i
```

γ Genesung, δ Verlust der Immunität, ν Impfung, μS, μI, μR die Sterberaten von Empfänglichen, Infizierten und Immunen. Geboren wird mit fester Rate μS_i.

**Voraussetzungen**

1. W ≥ 0 irreduzibel, γ, δ > 0, ν ≥ 0.
2. **0 ≤ μS ≤ μI und μS ≤ μR.** Wo schneller geimpft als genesen wird (ν > γ), zusätzlich **μR ≤ μI**.
3. Eine Stadt mit μS = 0 ist geschlossen: μI = μR = 0, und dort ist x + y + z = 1.
4. Sättigung, für jedes Städtepaar: g_ij(0) = 0, g_ij steigt (Plateaus erlaubt), g_ij(y)/y fällt und geht für y → 0 gegen 1. Beispiele: y, y/(1 + cy), 1 − e^(−cy) geteilt durch c, min(y, c).

„g_ij(y)/y geht gegen 1“ ist nur eine Normierung: Eine andere Steigung steckt man in W. Aus 4 folgt |g(a) − g(b)| ≤ |a − b| auf [0, ∞), g muss also nicht differenzierbar sein.

**R0** ist der Spektralradius der Matrix `x0_i W_ij / (γ_j + μI_j)`. x0_i ist die Zahl der Empfänglichen ohne Infektion:

```
x0 = μS(δ + μR) / ( μS(δ + μR) + ν μR ) ,    in geschlossenen Städten  x0 = δ/(δ + ν) ,        z0 = ν x0/(δ + μR) .
```

**Satz.** Zu jedem Start mit x, y, z ≥ 0 gibt es genau eine Lösung für t ≥ 0, sie bleibt ≥ 0.
- **R0 ≤ 1:** Es gibt kein Gleichgewicht mit Infektion. Der Zustand (x0, 0, z0) ist stabil, und jede Lösung läuft dorthin.
- **R0 > 1:** Es gibt genau ein Gleichgewicht mit Infektion. Es ist stabil, und jede Lösung, die mit Infektion startet, läuft dorthin. (x0, 0, z0) ist nicht stabil.

**Was darin steckt**

| Modell | Einstellung |
|---|---|
| Gatti und Como | μS = μI = μR = 0, ν = 0, g(y) = y |
| Mit Geburten (`SIRS.Demography`) | μS = μI = μR, ν = 0, g(y) = y |
| Impfung, SIRS (Pull Request 56, Teil A für SIRS), ohne den Randfall γ = 0 | μS = μI = μR, g(y) = y |
| Todesfälle, Satz 1 (Pull Request 57) | ν = 0, g(y) = y, dort ist statt 2. nur (K) verlangt |
| Sättigung, Satz 1 für SIRS und Satz 5(b) mit f(S) = S (Pull Request 52) | ν = 0. Die Bedingungen (T) und (T') entfallen |

Nicht enthalten: der Randfall γ = 0 (keine Genesung), den Pull Request 56 bei positiver Sterberate erlaubt, Geburten proportional zur Stadtgröße, Ansteckung nach Anteil bei schwankender Größe, unendliche Steigung von g in 0, ein zusätzliches äußeres G_i, Impfung bei der Geburt, Latenzzeit, mehrere Immunstufen.

**Schwächste Bedingung, die der Beweis bei R0 > 1 trägt.** Mit r = γ + μI, e = δ + μR und der positiven Lösung τ von γτ² − (r − e)τ − δ = 0 reicht für offene Städte (alle Sterberaten > 0) statt 2.

```
(K)    (γ − ν) τ  ≤  γ − ν + μI − μS .
```

Für ν = 0 ist (K) genau Bedingung (A) aus Pull Request 57. Aus 2. folgt (K), siehe Schritt 3. **Ohne (K)** ist das Gleichgewicht weiter eindeutig, und wenn alle Raten außer ν positiv und die g_ij in y_j* differenzierbar sind, auch stabil gegen kleine Störungen (Abschnitt 5). Die Frage nach allen Verläufen ist offen.

## 3. Beweis für R0 > 1

`*` ist das Gleichgewicht, h(q) = q − 1 − ln q ≥ 0, G(q) = q − q* − q* ln(q/q*). Je Stadt: a = μS + ν, r = γ + μI, e = δ + μR, p = x/x*, v = y/y*, u = z/z*, J* = r y*, D = δz*.

```
V = Σ_i c_i [ G(x_i) + G(y_i) + w_i G(P_i) + κ_i G(z_i) ] ,        P_i = x_i + y_i + t_i z_i ,
```

c > 0 so, dass β_ij = c_i x_i* W_ij g_ij(y_j*) gleiche Zeilen- und Spaltensummen hat. t, w, κ > 0 werden je Stadt gewählt.

**Schritt 1, Netz.** Sei φ_ij = g_ij(y_j)/g_ij(y_j*). Nach Voraussetzung 4 liegt φ_ij zwischen 1 und v_j, also h(φ_ij) ≤ h(v_j). Mit p φ_ij/v_i ≥ 1 + ln p + ln φ_ij − ln v_i folgt

```
V' ≤ Σ_ij β_ij [ h(v_j) − h(v_i) ] − Σ_i c_i E_i = − Σ_i c_i E_i ,
E = J* ln p − (1 − 1/p)(μS + δz − a x) − w (1 − P*/P) P' − κ (1 − z*/z) z' .
```

Es genügt **E ≥ 0 je Stadt**, mit Gleichheit nur im Gleichgewicht.

**Schritt 2, eine Stadt.** Setze α = a − tν, ρ = r − tγ, f(t) = te − δ − tρ. Dann ist P' = μS − ρP − (α − ρ)x − f z. Sei π = P/P* und

```
ξ' = (γ − ν)x*/(γP*) ,   k = κγP*/D ,   R = wρP*/D ,   χ = w f z*/D ,   λ' = w(α − ρ)x*/D ,   A = a x*/D ,   B = μS/D .
```

Aus μS + D = J* + a x* und γP* = (γ − ν)x* + (e + tγ)z* folgt durch Einsetzen

```
E/D = ln p − u + u/p + R (π − 1)²/π + (1 − 1/π)[ χ(u − 1) + λ'(p − 1) ] + k(1 − 1/u)[ (1 − ξ')u − π + ξ'p ] + A h(p) + B h(1/p) .   (1)
```

Es ist stets ξ'p < π. Schreibe p = πb². **Grundrechnung:** Für 0 ≤ χ < 1, χp < π, ξ' = χ, k = 1 ist

```
ln p − u + u/p + (π−1)²/π + χ(1 − 1/π)(u − p) + (1 − 1/u)[(1 − χ)u − π + χp]
     = h(1/π) + 2h(1/b) + χ(1 − b)² + (π − χp)(u − πb)²/(uπ²b²) .                                                               (2)
```

**Fall I, ν ≥ γ.** t = τ, also f(t) = 0 und ρ = e − δ/t > 0. κ = δ/(e + tγ), w = δγ/(er − δγ). Mit s = (ν − γ)x*/((e + tγ)z*) ist k = R = 1/(1 − ξ') = 1 − s, 0 ≤ s < 1, χ = 0. Nach (K) ist
λ' = −ℓ mit ℓ ≥ 0. Wegen (1 − 1/π)(p − 1) = h(p) − h(b²) + h(1/π) wird (1) zu

```
E/D = (1 − s − ℓ) h(1/π) + 2(1 − s) h(1/b) + ℓ h(b²) + (A − s − ℓ) h(p) + B h(1/p) + s(u − p)²/(up) + (1 − s)(u − πb)²/(uπb²) .
```

1 − s − ℓ > 0 folgt aus μS > 0, denn μS = ρP* − (ρ − α)x*. Und A ≥ s + ℓ heißt ae ≥ δν: Aus f(t) = 0 folgt (e + tγ)ρ + δγ = er, und damit D(s + ℓ) = δx*(νr − aγ)/((e + tγ)ρ).
In geschlossenen Städten hat die Formel für w eine 0 im Nenner. Dort ist P = 1 fest, das Glied G(P) ändert sich nicht, und w = 1 geht. Es ist π = 1, t = 1, die Glieder mit R, ℓ, B entfallen, und A ≥ s gilt wegen a = ν.

**Fall II, ν < γ.** c = (r − a)/(γ − ν) ist die Stelle mit α = ρ. (K) heißt c > 0 und f(c) ≥ 0. Immer κ = D/(γP*), also k = 1, und 0 < ξ' < 1. Sei H(t) = f(t)z* − (1 − ν/γ)ρ(t)x*, H(0) < 0.

- **IIa, H(c) ≥ 0:** Wähle t in (0, c] mit H(t) = 0. Dann ist α ≤ ρ. Auch ρ > 0: Wäre ρ ≤ 0, dann wegen H(t) = 0 auch f(t) ≤ 0, also te ≤ δ + tρ ≤ δ. Zugleich wäre t ≥ r/γ, zusammen er ≤ δγ, falsch in offenen Städten. Mit w = D/(ρP*) ist R = 1, χ = ξ'.
- **IIb, H(c) < 0 < f(c):** t = c, w so, dass χ = ξ' ist. Dann ist α = ρ > 0 und R > 1.
- **IIc, H(c) < 0 = f(c):** t = c, χ = λ' = 0, R = 1 + 2P*/(tz*).

*IIa und IIb.* Sei λ = χ + λ'. In IIa ist λ ≤ χ wegen α ≤ ρ, in IIb ist λ = χ. (1) ist mindestens die rechte Seite von (2) plus λ(1 − 1/π)(p − 1) + A h(p) + B h(1/p).
Ist λ = −ℓ < 0, dann ist wieder A ≥ ℓ und ℓ < 1: Aus der Wahl von t folgt (e + tγ)ρ = (1 − χ)(er − δγ), und A ≥ ℓ heißt dann wieder ae ≥ δν. Alles ist ≥ 0.
Ist 0 ≤ λ ≤ χ < 1, dann ist der Rest mindestens (1 − λ)[h(1/π) + 2h(1/b)] + λC mit

```
C = 2h(1/π) + h(πb²) + 2h(1/b) + (1 − b)² − h(b²) .    Mit q = πb:   C = b(q² − 2q + 2)/q + 2/b + ln b + ln q − 3
                                                                       ≥ b/q + 1/b + ln q − 2 ≥ 2/√q + ln q − 2 = 2h(1/√q) ≥ 0 .
```

*Warum ℓ < 1 ist, wenn λ = −ℓ < 0:* Im Gleichgewicht ist μS = ρP* + (α − ρ)x* + f z*. In IIa heißt das λ = μS/(ρP*) − 1 > −1. In IIb kommt λ < 0 nicht vor.

*IIc und geschlossene Städte.* (1) ist mindestens (2) plus (R − 1)(π − 1)²/π − χ(1 − 1/π)(u − p) mit χ = ξ'. Bei π = 1 fällt der Zusatz weg. Sonst gilt σu + χp ≤ π mit σ = tz*/P*, und R − 1 = 2/σ.
Für π > 2 ist χ(π − 1)(u − p)/π ≤ (π − 1)/σ ≤ 2(π − 1)²/(σπ). Für π ≤ 2 zerlege u − p = (u − πb) + πb(1 − b). Der erste Teil ist höchstens σ(u − πb)²/(π²b²) + χ²b²(π − 1)²/(4σ), der zweite
höchstens χ(1 − b)² + χb²(π − 1)²/4. Wegen χb² < 1 ist das durch (2) und den Zusatz gedeckt.

In allen Fällen ist E = 0 nur bei π = b = 1 und u = 1, also im Gleichgewicht. ∎

**Schritt 3, aus Voraussetzung 2 folgt (K).** ν < γ: c ≥ 1, und f(c) ≥ c(e − μS) − δ ≥ c(δ + μR − μS) − δ ≥ 0. ν ≥ γ: Wegen μR ≤ μI ist τ ≥ 1, und α − ρ = μS − μI + (ν − γ)(1 − τ) ≤ 0.
Nur für ν = γ reicht μS ≤ μI. ∎

**Schritt 4, Schluss.** Startet eine Lösung mit Infektion, sind für t > 0 alle x, y, z positiv. V ist dort definiert, seine Niveaumengen sind kompakt und halten Abstand vom Rand, und V' < 0 außer im Gleichgewicht. Daraus folgen Konvergenz,
Stabilität und Eindeutigkeit des Gleichgewichts.

**Schritt 5, Existenz.** Aus x' + y' = 0 und z' = 0 folgt x_i = x0_i − T_i y_i mit T_i > 0 (offen: T = (er − δγ)/(ae − δν), geschlossen: T = (γ + δ)/(δ + ν)). Gesucht ist ein Fixpunkt von
y_i ↦ x0_i F_i/(r_i + T_i F_i), F_i = Σ_j W_ij g_ij(y_j). Die Abbildung ist monoton und beschränkt. Ist R0 > 1, gibt es v ≥ 0, v ≠ 0 und q > 1 mit Σ_j x0_i W_ij v_j ≥ q r_i v_i. Wegen g_ij(y)/y → 1 ist εv für kleines ε
eine Unterlösung. Knaster-Tarski gibt den Fixpunkt.

## 4. Beweis für R0 ≤ 1

Es gibt v > 0 mit Σ_j x0_i W_ij v_j ≤ r_i v_i. Sei x̃ = x − x0, z̃ = z − z0 und s > 0 die positive Lösung von νs² + (e − a)s − δ = 0, λ = a − sν. Dann ist se − δ = λs und

```
Q = x̃ + y + s z̃ ,     Q' = − λQ − (r − sγ − λ) y .
```

*λ ≥ 0 und r − sγ ≥ λ:* Wegen μS ≤ μR ist s ≤ 1, also λ = μS + ν(1 − s) ≥ 0. Für ν ≤ γ ist μI + γ(1 − s) ≥ λ. Für ν > γ ist λ = μR − δ(1/s − 1) ≤ μR ≤ μI. λ = 0 gilt nur in geschlossenen Städten, dort ist Q = 0.

Mit s z̃ = Q − y − x̃ folgt x̃' = −(a + δ/s)x̃ + (δ/s)(Q − y) − xF. Man betrachtet das Größte von

```
y_i/v_i ,     K1 (x̃_i + ηy_i) ,     K2 Q_i ,     −k1 Q_i ,     −k2 x̃_i ,
```

η klein, K1 groß gegen 1/η, K2 groß gegen K1, k1 klein, k2 klein gegen k1. Ist y_i/v_i das Größte und positiv, dann ist x̃_i ≤ y_i(1/(K1 v_i) − η) < 0, also y_i' ≤ (x_i/x0_i − 1) r_i y_i < 0. Für die anderen Glieder sei M > 0 das Größte und G = r − sγ − λ ≥ 0.

| Größtes Glied | Warum es fällt | Bedingung |
|---|---|---|
| K1 (x̃ + ηy) | Ableitung ≤ −(a + δ/s)M/K1 + (δ/s)M/K2 + y[η(a + δ/s) − δ/s − ηr], und η xF ≤ xF | η ≤ (δ/s)/(a + δ/s), η ≤ 1, K2 = 2 K1 |
| K2 Q | Q' = −λQ − Gy < 0 | λ > 0 |
| −k1 Q | (−Q)' = λQ + Gy ≤ −λM/k1 + G v_i M | k1 G v_i < λ |
| −k2 x̃ | x < x0, also xF ≤ r v_i M, dazu −Q ≤ M/k1 und y ≤ v_i M | k2 (δ/(s k1) + (δ/s)v_i + r v_i) < a + δ/s |

Man wählt η, K1 (mit K1 η v_i > 1), K2, k1, k2 in dieser Reihenfolge. In geschlossenen Städten ist Q = 0, das zweite und dritte Glied der Tabelle sind dort nie das Größte und positiv.

*Schluss.* Sei m(t) das Maximum aus 0 und allen fünf Gliedern über alle Städte. Ist m(t) > 0, so hat nach dem eben Gezeigten jedes Glied, das dort den Wert m(t) hat, eine Ableitung < 0. Die übrigen Glieder bleiben kurz danach unter m(t), weil sie stetig sind.
Also ist m kurz nach t **echt** kleiner als m(t), und m steigt nie. m = 0 gilt nur in (x0, 0, z0): Aus den Gliedern folgt y = 0, Q = 0, x̃ ≤ 0 und x̃ ≥ 0, also auch z̃ = 0. Damit ist (x0, 0, z0) stabil.

Dass m fällt, genügt noch nicht, denn m könnte über 0 stehen bleiben. Die Verläufe sind beschränkt, weil (x + y + z)' ≤ μS(1 − (x + y + z)) ist. Die Menge Ω der Häufungspunkte eines Verlaufs für t → ∞ ist deshalb nicht leer und kompakt, und
eine Lösung, die in Ω startet, bleibt in Ω. m fällt längs des Verlaufs gegen einen Wert m∞ ≥ 0 und ist stetig im Zustand, also ist m = m∞ auf ganz Ω. Wäre m∞ > 0, so wäre m längs einer Lösung in Ω konstant und positiv, müsste aber sofort echt fallen.
Also ist m∞ = 0, Ω besteht nur aus (x0, 0, z0), und der Verlauf läuft dorthin.

Dasselbe ohne das erste Glied zeigt: Ohne Infektion läuft jede Lösung nach (x0, 0, z0), auch bei R0 > 1. ∎

## 5. Ohne (K): Stabilität gegen kleine Störungen

Alle Raten > 0 (ν ≥ 0), sonst beliebig, g_ij in y_j* differenzierbar. Dann ist 0 ≤ ε_ij = y_j* g_ij'(y_j*)/g_ij(y_j*) ≤ 1. Für einen Eigenwert Λ mit Re Λ ≥ 0 gibt Elimination von x und z für die relativen Abweichungen v_i von y_i

```
v_i · [ 1 + Λ/r + (F*/r) K(Λ) ] = Σ_j (Anteil von j am Druck in i) ε_ij v_j ,      K(Λ) = [ (Λ + r)(Λ + e) − δγ ] / [ (Λ + a)(Λ + e) − δν ] .
```

Auf der imaginären Achse hat Re K das Vorzeichen von ω⁴ + ω²(ar + e² + δγ + δν) + (er − δγ)(ae − δν) > 0. K ist rechts davon analytisch und geht gegen 1, also ist dort Re K > 0. Die Klammer hat also Betrag > 1, rechts steht höchstens
das größte |v_j|. Widerspruch. ∎

**Eindeutigkeit, ebenfalls ohne (K) und ohne Differenzierbarkeit.** Sei Φ_i(y) = x0_i F_i/(r_i + T_i F_i) die Abbildung aus Schritt 5 und 0 < θ < 1. Weil g_ij(y)/y fällt, ist F(θy) ≥ θF(y), also Φ(θy) > θΦ(y). Sind y, ŷ zwei
Fixpunkte mit Infektion und ist θ = min ŷ_i/y_i < 1, dann ist ŷ = Φ(ŷ) ≥ Φ(θy) > θy in jeder Stadt, ein Widerspruch. Ebenso mit vertauschten Rollen. ∎

## 6. Nachgerechnet

`sh run_all.sh`, etwa eine Minute, Ausgaben in `results/`. Gleitkomma, ein Hinweis, kein Beleg. Vom selben Verfasser wie der Beweis. V' wird direkt aus dem Modell gerechnet, ohne (1) und (2). Gerechnet ist mit einer Kurve g_j je ansteckender Stadt, nicht je Städtepaar.

| Lauf | Ergebnis | Kontrolle: neue Gewichte mal 0,3 |
|---|---|---|
| Voraussetzung 2 (`ord`) | V' nie > 0 | fast immer verletzt |
| gleiche Sterberaten, jede Impfrate (`equal`) | V' nie > 0 | fast immer verletzt |
| geschlossene Städte (`closed`) | V' nie > 0 | in jedem vierten Netz verletzt |
| beliebige Sterberaten (`outside`) | in etwa 5 % der Netze V' > 0: Ohne (K) versagt diese Funktion | |

**Gegenbeispiele:** Mehrere Gleichgewichte mit Infektion gibt es nach Abschnitt 5 auch ohne (K) nicht, und unter den dort genannten Bedingungen auch keine, die gegen kleine Störungen instabil sind.

## 7. Schwache Stellen

1. Zuerst angreifen: Formel (1), die Behauptung A ≥ s + ℓ, die Ungleichung C ≥ 0, Fall IIc.
2. Dass eine so einfache Funktion genügt, ist ein Grund, besonders misstrauisch zu prüfen. Sie könnte bekannt sein. Danach wurde nicht gesucht.
3. Existenz der Lösungen, die Sätze über v bei R0 ≤ 1 und R0 > 1 und der Schluss von V auf Konvergenz sind hier benutzt. In Lean sind sie bewiesen.
