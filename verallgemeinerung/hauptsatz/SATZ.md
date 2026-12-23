# Ein gemeinsamer Hauptsatz für Netzwerk-SIRS

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Neuheit ist **nicht** geprüft, kein Mathematiker hat den Beweis gelesen. Der Lean-Beweis steht in `lean/SIRS/Unified/`, Klartext dazu in `verallgemeinerung/HAUPTSATZ_LEAN.md`.

**Was gegengelesen ist.** Eine zweite Sitzung hat die Fassung vom Commit `abf0438` geprüft (Pull Request 69, `pruefungen/hauptsatz-handbeweis.md`).
Eine dritte hat die Änderungen seit `abf0438` am Stand `6f201be` geprüft (Pull Request 72, `pruefungen/pr-071.md`):
1. Sättigung je Städtepaar, g_ij statt g_j, in Aussage und Beweis. Der erste Prüfer hatte den Schritt vorgeschlagen.
2. Ergänzte Begründungen nach seinen Befunden: ρ > 0 und ℓ < 1 in Fall IIa, w in geschlossenen Städten, die Tabelle zum größten Glied in Abschnitt 4, die Eindeutigkeit ohne (K) in Abschnitt 5.
3. Einschränkungen im Text (Abschnitte 1, 2 und 6).

Eine vierte Gegenlese, von außerhalb des Projekts, hat den Beweis am Stand `ae923bb` nachgerechnet, auch das Schlussargument in Abschnitt 4 (`pruefungen/gegenlesen-hauptsatz.md`). Sie fand keinen Fehler, aber Lücken in der Darstellung.

**Danach geändert** nach diesen Befunden und von einer fünften Sitzung am Stand `27a0d91` geprüft (`pruefungen/pr-093-handbeweis.md`, bestanden). Der Satz ist inhaltlich gleich, neu ist die Ausführung:
- Abschnitt 2: Voraussetzungen 1 und 4 genauer, dazu g(y) ≤ y und g(y) > 0; Definition von „zulässig“, „mit Infektion“ und „stabil“; Starts ohne Infektion im Satz; „hinreichende“ statt „schwächste“ Bedingung (K).
- Abschnitt 2, „Vorbereitungen“ (a) bis (d): neu ausgeschrieben.
- Abschnitt 3: geschlossene Städte als eigener Fall vor Fall I und II; in den Fällen IIa, IIb und IIc die Gewichte w und die Gründe für ρ > 0; der Gleichheitsfall; Schritt 3 nur für offene Städte; Schritt 4 ausgeschrieben; Schritt 5 ergänzt.
- Abschnitt 4: Schranken für die Stabilität und die beiden Folgerungen am Ende.

**Nach diesem Stand noch geändert**, nach den Befunden der fünften Sitzung: der Grund für ρ > 0 in Fall I, der Buchstabe N für die Summe in Vorbereitung (a), der Beweis für Starts ohne Infektion am Ende von Abschnitt 4 und der Hinweis dazu bei (K).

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

1. W ≥ 0 irreduzibel, γ, δ > 0, ν ≥ 0. Bei einer einzigen Stadt heißt irreduzibel W > 0.
2. **0 ≤ μS ≤ μI und μS ≤ μR.** Wo schneller geimpft als genesen wird (ν > γ), zusätzlich **μR ≤ μI**.
3. Eine Stadt mit μS = 0 ist geschlossen: μI = μR = 0, und dort ist x + y + z = 1.
4. Sättigung, für jedes Städtepaar: g_ij(0) = 0, g_ij steigt (Plateaus erlaubt), g_ij(y)/y fällt (muss nicht echt fallen) und geht für y → 0 gegen 1. Beispiele mit c > 0: y, y/(1 + cy), 1 − e^(−cy) geteilt durch c, min(y, c).

„g_ij(y)/y geht gegen 1“ ist nur eine Normierung: Eine andere Steigung steckt man in W. Aus 4 folgt |g(a) − g(b)| ≤ |a − b| auf [0, ∞), g muss also nicht differenzierbar sein. Außerdem ist g(y) ≤ y, und g(y) > 0 für y > 0.

**R0** ist der Spektralradius der Matrix `x0_i W_ij / (γ_j + μI_j)`. x0_i ist die Zahl der Empfänglichen ohne Infektion:

```
x0 = μS(δ + μR) / ( μS(δ + μR) + ν μR ) ,    in geschlossenen Städten  x0 = δ/(δ + ν) ,        z0 = ν x0/(δ + μR) .
```

**Zulässig** heißt ein Zustand, wenn in jeder Stadt x, y, z ≥ 0 sind und in jeder geschlossenen Stadt x + y + z = 1 ist. **Mit Infektion** heißt: y_i > 0 in mindestens einer Stadt.
**Stabil** heißt ein Gleichgewicht, wenn es zu jedem ε > 0 ein η > 0 gibt, so dass jede Lösung mit zulässigem Start im Abstand < η für alle t ≥ 0 im Abstand < ε bleibt.

**Satz.** Zu jedem zulässigen Start gibt es genau eine Lösung für t ≥ 0, und sie bleibt zulässig. Alle folgenden Aussagen gelten unter zulässigen Zuständen.
- **R0 ≤ 1:** Es gibt kein Gleichgewicht mit Infektion. Der Zustand (x0, 0, z0) ist stabil, und jede Lösung läuft dorthin.
- **R0 > 1:** Es gibt genau ein Gleichgewicht mit Infektion. Es ist stabil, und jede Lösung, die mit Infektion startet, läuft dorthin. Jede Lösung, die ohne Infektion startet, läuft nach (x0, 0, z0), und dieser Zustand ist nicht stabil.

Ohne die Bedingung x + y + z = 1 in geschlossenen Städten wäre der Satz falsch: Dort bleibt die Summe erhalten, und zu jeder Summe gehören eigene Gleichgewichte.

**Was darin steckt**

| Modell | Einstellung |
|---|---|
| Gatti und Como | μS = μI = μR = 0, ν = 0, g(y) = y |
| Mit Geburten (`SIRS.Demography`) | μS = μI = μR, ν = 0, g(y) = y |
| Impfung, SIRS (Pull Request 56, Teil A für SIRS), ohne den Randfall γ = 0 | μS = μI = μR, g(y) = y |
| Todesfälle, Satz 1 (Pull Request 57) | ν = 0, g(y) = y, dort ist statt 2. nur (K) verlangt |
| Sättigung, Satz 1 für SIRS und Satz 5(b) mit f(S) = S (Pull Request 52) | ν = 0. Die Bedingungen (T) und (T') entfallen |

Nicht enthalten: der Randfall γ = 0 (keine Genesung), den Pull Request 56 bei positiver Sterberate erlaubt, Geburten proportional zur Stadtgröße, Ansteckung nach Anteil bei schwankender Größe, unendliche Steigung von g in 0, ein zusätzliches äußeres G_i, Impfung bei der Geburt, Latenzzeit, mehrere Immunstufen.

**Eine schwächere hinreichende Bedingung für den Teil R0 > 1.** Ob es noch schwächer geht, ist nicht untersucht. Mit r = γ + μI, e = δ + μR und der positiven Lösung τ von γτ² − (r − e)τ − δ = 0 reicht für offene Städte (alle Sterberaten > 0) statt 2.

```
(K)    (γ − ν) τ  ≤  γ − ν + μI − μS .
```

Für ν = 0 ist (K) genau Bedingung (A) aus Pull Request 57. Aus 2. folgt (K), siehe Schritt 3. Starts ohne Infektion brauchen weder 2. noch (K), siehe Ende von Abschnitt 4. **Ohne (K)** ist das Gleichgewicht weiter eindeutig, und wenn alle Raten außer ν positiv und die g_ij in y_j* differenzierbar sind, auch stabil gegen kleine Störungen (Abschnitt 5). Die Frage nach allen Verläufen ist offen.

### Vorbereitungen für beide Fälle

Kurz: a = μS + ν, r = γ + μI, e = δ + μR, F_i = Σ_j W_ij g_ij(y_j).

**(a) Lösungen.** Setze g_ij(y) = 0 für y < 0. Dann ist die rechte Seite lokal Lipschitz-stetig, es gibt also lokal genau eine Lösung. Bei x = 0 ist x' = μS + δz ≥ 0, bei y = 0 ist y' = xF ≥ 0, bei z = 0 ist z' = γy + νx ≥ 0, also bleiben x, y, z ≥ 0
(üblicher Satz über Vektorfelder, die am Rand nicht hinauszeigen). Für die Summe N = x + y + z ist N' = μS − μS x − μI y − μR z. In geschlossenen Städten ist N' = 0, also bleibt N = 1. In offenen ist N' ≤ μS − m·N mit m = min(μS, μI, μR) > 0,
also bleibt N beschränkt. Damit existiert die Lösung für alle t ≥ 0 und bleibt zulässig.

**(b) Positivität.** *Für t > 0 ist x_i > 0. Startet die Lösung mit Infektion, sind für t > 0 auch alle y_i und z_i > 0.* Immer derselbe Schluss: Ist eine Größe ≥ 0 und zu einer Zeit t₁ > 0 gleich 0, dann ist dort auch ihre Ableitung 0.
- *x:* Wäre x_i(t₁) = 0, dann 0 = x_i' = μS + δz. Offen ist das falsch wegen μS > 0. Geschlossen folgt z_i(t₁) = 0, also auch 0 = z_i' = γy_i, also y_i(t₁) = 0, im Widerspruch zur Summe 1.
- *y:* Wegen y_j' ≥ −r_j y_j bleibt y_j > 0, wenn es am Start so ist. Sei y_j > 0 für alle t > 0 und W_ij > 0. Wäre y_i(t₁) = 0, dann 0 = y_i' = x_i F_i ≥ x_i W_ij g_ij(y_j) > 0, falsch. Weil W irreduzibel ist, erreicht man so jede Stadt.
- *z:* Wäre z_i(t₁) = 0, dann 0 = z_i' ≥ γy_i > 0, falsch.

Ein Gleichgewicht ist eine konstante Lösung. In jedem Gleichgewicht mit Infektion sind also alle x, y, z > 0.

**(c) Der Vektor v.** Die Matrix M_ij = x0_i W_ij / r_i ist ≥ 0 und irreduzibel, denn x0 > 0. Sie entsteht aus der Matrix von R0 durch M = diag(r)⁻¹ · (x0_i W_ij / r_j) · diag(r), hat also denselben Spektralradius. Nach Perron und Frobenius gibt es v > 0 mit

```
Σ_j x0_i W_ij v_j = R0 r_i v_i .
```

**(d) Die Gewichte c.** Sei (x*, y*, z*) ein Gleichgewicht mit Infektion und L_ij = x_i* W_ij g_ij(y_j*). L ist ≥ 0 und irreduzibel und hat die Zeilensummen J_i* = r_i y_i* > 0. Die Matrix L_ij/J_i* hat Zeilensummen 1, also gibt es m > 0 mit
Σ_i m_i L_ij/J_i* = m_j. Mit c_i = m_i/J_i* haben die β_ij = c_i L_ij die Zeilensummen m_i und die Spaltensummen m_j.

## 3. Beweis für R0 > 1

Das Gleichgewicht mit Infektion liefert Schritt 5, der die Schritte 1 bis 4 nicht benutzt.

`*` ist das Gleichgewicht, h(q) = q − 1 − ln q ≥ 0, G(q) = q − q* − q* ln(q/q*). Je Stadt: a = μS + ν, r = γ + μI, e = δ + μR, p = x/x*, v = y/y*, u = z/z*, J* = r y*, D = δz*.

```
V = Σ_i c_i [ G(x_i) + G(y_i) + w_i G(P_i) + κ_i G(z_i) ] ,        P_i = x_i + y_i + t_i z_i ,
```

c > 0 so, dass β_ij = c_i x_i* W_ij g_ij(y_j*) gleiche Zeilen- und Spaltensummen hat (Vorbereitung (d)). t, w, κ > 0 werden je Stadt gewählt.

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

**Geschlossene Städte, vorab.** Hier haben die Formeln für w unten eine 0 im Nenner, deshalb ein eigener Fall: **t = w = 1.** Es ist P = P* = 1 fest, also π = 1 und p = b², und das Glied G(P) ändert sich nicht. Wegen a = ν, r = γ, e = δ, μS = 0 sind
α = ρ = f = 0, also R = χ = λ' = B = 0 in (1). Aus z' = 0 im Gleichgewicht folgt γ = (γ − ν)x* + (δ + γ)z*.

- *ν < γ:* κ = D/γ, also k = 1, und 0 < ξ' < 1. (1) ist die linke Seite von (2) bei π = 1 mit ξ' an der Stelle von χ, plus A h(p), und ξ'p = (1 − ν/γ)x < 1:

```
E/D = 2h(1/b) + ξ'(1 − b)² + (1 − ξ'p)(u − b)²/(ub²) + A h(p) .
```

- *ν ≥ γ:* κ = δ/(δ + γ). Mit s = (ν − γ)x*/((δ + γ)z*) ist k = 1 − s > 0, k(1 − ξ') = 1 und kξ' = −s. Man teilt (1) in den Anteil 1 − s, dort gilt (2) mit χ = 0, und den Anteil s, dort gilt ln p − u + u/p + (1 − 1/u)(u − p) = −h(p) + (u − p)²/(up):

```
E/D = (1 − s)[ 2h(1/b) + (u − b)²/(ub²) ] + s(u − p)²/(up) + (A − s) h(p) .
```

  A ≥ s heißt ν/δ ≥ (ν − γ)/(δ + γ), und das stimmt.

In beiden Fällen ist E ≥ 0, und E = 0 nur bei b = 1 und u = 1. **Ab hier sind alle Städte offen, alle Sterberaten also > 0.**

**Fall I, ν ≥ γ.** t = τ, also f(t) = 0. Es ist ρ > 0: f(r/γ) = (er − δγ)/γ > 0, also τ < r/γ und ρ = r − τγ > 0. κ = δ/(e + tγ), w = δγ/(er − δγ). Mit s = (ν − γ)x*/((e + tγ)z*) ist k = R = 1/(1 − ξ') = 1 − s, 0 ≤ s < 1, χ = 0. Nach (K) ist
λ' = −ℓ mit ℓ ≥ 0. Wegen (1 − 1/π)(p − 1) = h(p) − h(b²) + h(1/π) wird (1) zu

```
E/D = (1 − s − ℓ) h(1/π) + 2(1 − s) h(1/b) + ℓ h(b²) + (A − s − ℓ) h(p) + B h(1/p) + s(u − p)²/(up) + (1 − s)(u − πb)²/(uπb²) .
```

1 − s − ℓ > 0 folgt aus μS > 0, denn μS = ρP* − (ρ − α)x*. Und A ≥ s + ℓ heißt ae ≥ δν: Aus f(t) = 0 folgt (e + tγ)ρ + δγ = er, und damit D(s + ℓ) = δx*(νr − aγ)/((e + tγ)ρ).

**Fall II, ν < γ.** c = (r − a)/(γ − ν) ist die Stelle mit α = ρ. (K) heißt c > 0 und f(c) ≥ 0. Immer κ = D/(γP*), also k = 1, und 0 < ξ' < 1. Sei H(t) = f(t)z* − (1 − ν/γ)ρ(t)x*, H(0) < 0.

- **IIa, H(c) ≥ 0:** Wähle t in (0, c] mit H(t) = 0. Dann ist α ≤ ρ. Auch ρ > 0: Wäre ρ ≤ 0, dann wegen H(t) = 0 auch f(t) ≤ 0, also te ≤ δ + tρ ≤ δ. Zugleich wäre t ≥ r/γ, zusammen er ≤ δγ, aber er − δγ = δμI + γμR + μIμR > 0. Mit w = D/(ρP*) ist R = 1, χ = ξ'.
- **IIb, H(c) < 0 < f(c):** t = c, w = ξ'D/(f z*), also χ = ξ'. Dann ist α = ρ, und aus H(c) < 0 folgen ρ > 0 und R = (1 − ν/γ)ρx*/(f z*) > 1.
- **IIc, H(c) < 0 = f(c):** t = c. Aus H(c) < 0 folgt ρ > 0. Mit w = (1 + 2P*/(tz*)) · D/(ρP*) ist χ = λ' = 0 und R = 1 + 2P*/(tz*).

*IIa und IIb.* Sei λ = χ + λ'. In IIa ist λ ≤ χ wegen α ≤ ρ, in IIb ist λ = χ. (1) ist mindestens die rechte Seite von (2) plus λ(1 − 1/π)(p − 1) + A h(p) + B h(1/p).
Ist λ = −ℓ < 0, dann ist wieder A ≥ ℓ und ℓ < 1: Aus der Wahl von t folgt (e + tγ)ρ = (1 − χ)(er − δγ), und A ≥ ℓ heißt dann wieder ae ≥ δν. Alles ist ≥ 0.
Ist 0 ≤ λ ≤ χ < 1, dann ist der Rest mindestens (1 − λ)[h(1/π) + 2h(1/b)] + λC mit

```
C = 2h(1/π) + h(πb²) + 2h(1/b) + (1 − b)² − h(b²) .    Mit q = πb:   C = b(q² − 2q + 2)/q + 2/b + ln b + ln q − 3
                                                                       ≥ b/q + 1/b + ln q − 2 ≥ 2/√q + ln q − 2 = 2h(1/√q) ≥ 0 .
```

*Warum ℓ < 1 ist, wenn λ = −ℓ < 0:* Im Gleichgewicht ist μS = ρP* + (α − ρ)x* + f z*. In IIa heißt das λ = μS/(ρP*) − 1 > −1. In IIb kommt λ < 0 nicht vor.

*IIc.* (1) ist mindestens die rechte Seite von (2) mit ξ' an der Stelle von χ, plus (R − 1)(π − 1)²/π − χ(1 − 1/π)(u − p) mit χ = ξ'. Es gilt σu + χp ≤ π mit σ = tz*/P*, und R − 1 = 2/σ.
Für π > 2 ist χ(π − 1)(u − p)/π ≤ (π − 1)/σ ≤ 2(π − 1)²/(σπ). Für π ≤ 2 zerlege u − p = (u − πb) + πb(1 − b). Der erste Teil ist höchstens σ(u − πb)²/(π²b²) + χ²b²(π − 1)²/(4σ), der zweite
höchstens χ(1 − b)² + χb²(π − 1)²/4. Wegen χb² < 1 ist das durch (2) und den Zusatz gedeckt.

In allen Fällen ist E = 0 nur bei π = b = 1 und u = 1. Dann sind x = x*, z = z* und P = P*, also auch y = y*. ∎

**Schritt 3, aus Voraussetzung 2 folgt (K) in offenen Städten.** ν < γ: c ≥ 1, und f(c) ≥ c(e − μS) − δ ≥ c(δ + μR − μS) − δ ≥ 0. ν ≥ γ: Wegen μR ≤ μI ist τ ≥ 1, und α − ρ = μS − μI + (ν − γ)(1 − τ) ≤ 0.
Nur für ν = γ reicht μS ≤ μI. ∎

**Schritt 4, Schluss.** Sei E* = (x*, y*, z*) das Gleichgewicht aus Schritt 5. Nach den Schritten 1 bis 3 ist V' < 0 in jedem zulässigen Zustand mit lauter positiven Werten außer E*, und dort ist V ≥ 0 mit V = 0 nur in E*.

*Konvergenz.* Eine Lösung starte mit Infektion. Nach (b) sind für t > 0 alle Werte positiv. Halte ein t₀ > 0 fest und sei m der Wert von V zur Zeit t₀. Danach ist V ≤ m. Alle Glieder von V sind ≥ 0, und G(q) geht für q → 0 und für q → ∞ gegen ∞.
Also liegen alle x, y, z ab t₀ in einem festen Intervall [q₁, q₂] mit 0 < q₁. Die Menge Ω der Häufungspunkte des Verlaufs für t → ∞ ist deshalb nicht leer und kompakt, besteht aus zulässigen Zuständen mit lauter positiven Werten, und eine Lösung, die in Ω startet, bleibt in Ω
(Stetigkeit im Startwert). V fällt längs des Verlaufs gegen einen Grenzwert, also hat V auf ganz Ω diesen Wert. Läge ein Zustand außer E* in Ω, würde V längs der Lösung von dort sofort echt fallen, im Widerspruch dazu. Also ist Ω = {E*}, und der Verlauf läuft nach E*.

*Stabilität.* Sei ε > 0 so klein, dass im Abstand ≤ ε von E* alle Werte positiv sind. Auf den zulässigen Zuständen mit Abstand genau ε hat V ein positives Minimum m_ε (gibt es keine solchen Zustände, ist nichts zu zeigen). Weil V stetig ist und V(E*) = 0, gibt es ein η < ε mit V < m_ε im
Abstand < η. Eine Lösung von dort kann den Abstand ε nie erreichen, weil V nicht steigt.

*Eindeutigkeit.* Ein zweites Gleichgewicht mit Infektion wäre eine konstante Lösung, müsste aber nach E* laufen.

*(x0, 0, z0) ist nicht stabil.* Ersetze in einer Stadt x0 durch x0 − ε und y = 0 durch y = ε, mit 0 < ε < x0. Der Zustand ist zulässig, auch in geschlossenen Städten, beliebig nahe an (x0, 0, z0) und hat Infektion. Die Lösung läuft nach E*, und E* hat von (x0, 0, z0) einen festen
positiven Abstand. ∎

**Schritt 5, Existenz.** Aus x' + y' = 0 und z' = 0 folgt x_i = x0_i − T_i y_i mit T_i > 0 (offen: T = (er − δγ)/(ae − δν), geschlossen mit x + y + z = 1: T = (γ + δ)/(δ + ν)). Gesucht ist ein Fixpunkt von
Φ_i(y) = x0_i F_i/(r_i + T_i F_i), F_i = Σ_j W_ij g_ij(y_j). Φ ist stetig und monoton, und Φ_i(y) < x0_i/T_i. Sei v > 0 aus Vorbereitung (c). Wegen g_ij(y)/y → 1 geht Φ_i(εv)/ε für ε → 0 gegen R0 v_i > v_i. Für kleines ε ist also εv ≤ Φ(εv), und
Φ bildet die Vektoren zwischen εv und (x0_i/T_i) in sich ab. Knaster-Tarski gibt dort einen Fixpunkt. Er hat y ≥ εv > 0, dazu x = x0 − Ty > 0 und z = (νx + γy)/e > 0, ist also ein zulässiges Gleichgewicht mit Infektion. ∎

## 4. Beweis für R0 ≤ 1

Nach Vorbereitung (c) gibt es v > 0 mit Σ_j x0_i W_ij v_j = R0 r_i v_i ≤ r_i v_i. Sei x̃ = x − x0, z̃ = z − z0 und s > 0 die positive Lösung von νs² + (e − a)s − δ = 0, λ = a − sν. Dann ist se − δ = λs und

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
Also ist m kurz nach t **echt** kleiner als m(t), und m steigt nie. m = 0 gilt nur in (x0, 0, z0): Aus den Gliedern folgt y = 0, Q = 0, x̃ ≤ 0 und x̃ ≥ 0, also auch z̃ = 0.
Genauer ist 0 ≤ y_i ≤ v_i m, −m/k2 ≤ x̃_i ≤ m/K1 und −m/k1 ≤ Q_i ≤ m/K2, und z̃ = (Q − y − x̃)/s. Ist m klein, dann ist also der ganze Zustand nahe bei (x0, 0, z0), und umgekehrt, weil m stetig ist. Weil m nie steigt, ist (x0, 0, z0) stabil.

Dass m fällt, genügt noch nicht, denn m könnte über 0 stehen bleiben. Die Verläufe sind beschränkt, weil (x + y + z)' ≤ μS(1 − (x + y + z)) ist. Die Menge Ω der Häufungspunkte eines Verlaufs für t → ∞ ist deshalb nicht leer und kompakt, und
eine Lösung, die in Ω startet, bleibt in Ω. m fällt längs des Verlaufs gegen einen Wert m∞ ≥ 0 und ist stetig im Zustand, also ist m = m∞ auf ganz Ω. Wäre m∞ > 0, so wäre m längs einer Lösung in Ω konstant und positiv, müsste aber sofort echt fallen.
Also ist m∞ = 0, Ω besteht nur aus (x0, 0, z0), und der Verlauf läuft dorthin.

*Kein Gleichgewicht mit Infektion.* Es wäre eine konstante Lösung, die nicht nach (x0, 0, z0) läuft, im Widerspruch zum eben Gezeigten.

*Starts ohne Infektion, für jedes R0.* Mit y = 0 am Start bleibt y = 0, weil die Lösung eindeutig ist. Dann ist F = 0, und jede Stadt läuft für sich, nach linearen Gleichungen:
x̃' = −a x̃ + δ z̃, z̃' = ν x̃ − e z̃. In offenen Städten hat die Matrix die Spur −(a + e) < 0 und die Determinante ae − δν = μS e + νμR > 0, also haben beide Eigenwerte negativen Realteil, und (x, z) läuft nach (x0, z0).
In geschlossenen Städten ist z = 1 − x, also x̃' = −(δ + ν) x̃, mit demselben Ergebnis. Das gilt auch bei R0 > 1 und benutzt weder Voraussetzung 2 noch (K), nur dass in offenen Städten alle Sterberaten > 0 sind. ∎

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
3. Benutzt werden bekannte Sätze: lokale Existenz und Eindeutigkeit, Stetigkeit im Startwert, Perron und Frobenius, Knaster und Tarski. In Lean ist der ganze Satz bewiesen.
