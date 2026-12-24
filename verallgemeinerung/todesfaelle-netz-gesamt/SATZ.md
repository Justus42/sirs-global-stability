# Der ganze Netzsatz: Todesfälle, Impfung, geimpfte Neugeborene

Stand 24.12.2026, Claude Opus 5.6 (KI). Status dieses Handbeweises: **behauptet**. Zu beiden Sätzen gibt es einen Lean-Beweis (nächster Absatz), deren Status führt `STATUS.md`. Von keinem Mathematiker gelesen. Neuheit: **unbekannt**, hier nicht gesucht.

Dieser Text sagt den ganzen Satz einmal vollständig, so wie `FatalTheorem` und `UnconditionalTheorem` in `lean/SIRS/FatalNetwork/Statement.lean` (Pull Request 196, sha256 79b24969…). Lean nimmt die Beweise beider Sätze an: `fatalTheorem` und `unconditionalTheorem` in `Main.lean` im selben Ordner. Eine unabhängige KI-Sitzung hat das für den Commit c3996b9 geprüft und keinen Befund an Aussage oder Beweis (`pruefungen/pr-196.md`). Bei Abgabe des Berichts lief dort der Bau auf GitHub noch. Der Lean-Beweis geht nicht überall denselben Weg wie dieser Text, die Unterschiede stehen in `verallgemeinerung/netzsatz-todesfaelle-lean/BEWEIS.md`.

**Neu von Hand bewiesen wird hier nur, was in den Teiltexten fehlt:** Abschnitt 4b und 4c (Bedingung (D) zusammen mit geimpften Neugeborenen, und alles gemischt) und Abschnitt 5 (was ganz ohne Bedingungen gilt, und warum der Zustand ohne Infektion stabil oder nicht stabil ist). Diese Abschnitte hat eine unabhängige KI-Sitzung nachgeleitet und nachgerechnet: keine Lücke, fünf Befunde zum Wortlaut, hier eingearbeitet (Abschnitt 9).

| Kürzel | Text | Fassung | Prüfstand |
|---|---|---|---|
| **[T]** | `verallgemeinerung/todesfaelle-netz/SATZ.md`, Bedingungen (A), (B), (C) | 22bc01d6…, Pull Request 189. Danach dort nur Verweise ergänzt | nachgeleitet, bestanden (`pruefungen/netzsatz-todesfaelle.md`) |
| **[D]** | `verallgemeinerung/todesfaelle-netz-schnelle-genesung/SATZ.md`, Bedingung (D) | a811c664…, Pull Request 195 | nachgeleitet, bestanden, auch diese Fassung |
| **[P]** | `verallgemeinerung/netzsatz-reisende/TODESFAELLE.md`, geimpfte Neugeborene | fabea87d…, Pull Request 190 | Teil Neugeborene bestanden |
| **[E]** | `verallgemeinerung/todesfaelle-zwei-stadien/BERICHT.md`, Abschnitt 4 | Pull Request 184 | Pull Request 187 |

Alle Prüfungen stammen von Sitzungen desselben KI-Modells. [T] stützt sich für (A) auf die früheren Netzsätze ohne Todesfälle, [D] auf deren Kern.

## 1. Kurz und einfach

**Worum es geht.** Mehrere Städte stecken sich gegenseitig an. Wer angesteckt ist, durchläuft bis zu zwei ansteckende Stadien, ist danach immun und kann die Immunität wieder verlieren. Geimpft werden kann bei der Geburt und später. Menschen können im ersten Stadium, im zweiten oder als Immune zusätzlich sterben. Jede Stadt darf eigene Zahlen haben.

**Was herauskommt.** Eine einzige Kennzahl, R0, entscheidet:

- **R0 höchstens 1:** Die Infektion verschwindet überall, egal wie viele am Anfang krank sind.
- **R0 über 1:** Sobald jemand ansteckend ist, bleibt die Infektion, und zwar überall. Die Zahlen pendeln sich immer auf dieselben Werte ein, egal wie es anfängt. Dauerhafte Wellen gibt es nicht.

**Wann das gezeigt ist.** Jede Stadt muss mindestens eine Zeile erfüllen, verschiedene Städte dürfen verschiedene erfüllen:

1. Niemand stirbt zusätzlich, weder an der Krankheit noch an ihren Folgen.
2. Die Immunität hält lebenslang.
3. Es gibt keine Impfung außer bei Neugeborenen.
4. Es wird auch später geimpft, die Immunen sterben nicht häufiger als Gesunde, und dazu gilt eines von beiden: Im ersten Stadium genest man nicht schneller und stirbt nicht häufiger als im zweiten. Oder die Immunität hält im Mittel länger als das zweite Stadium.

In den Zeilen 3 und 4 muss man außerdem aus dem zweiten Stadium genesen können. In Zeile 4 stehen einfache hinreichende Fassungen, die genauen Ungleichungen stehen in Abschnitt 3. Meist hält die Immunität länger als die Krankheit selbst. Dann bleibt, wenn auch später geimpft wird, nur eine echte Einschränkung: Immune dürfen nicht häufiger sterben als Gesunde. (Das ist eine Einschätzung, keine Auswertung von Daten.)

**Was vorausgesetzt ist.** Alle Raten sind fest, also keine Jahreszeiten und keine Verhaltensänderung. In jede Stadt mit Geburten kommen immer gleich viele Neugeborene. In einer Stadt ohne Geburten stirbt auch niemand. In jeder Stadt müssen Empfängliche nachkommen, durch ungeimpfte Neugeborene oder weil Immunität nachlässt. Jeder Angesteckte hat eine Chance, ins zweite Stadium zu kommen, und bleibt nicht ewig darin. Die Ansteckung richtet sich nach der **Zahl** der Ansteckenden, nicht nach ihrem Anteil. Niemand zieht um, die Städte sind nur durch Ansteckung verbunden, und zwar so, dass die Infektion von jeder in jede gelangen kann, direkt oder über andere. Zufall kommt nicht vor.

**Was offen bleibt**, jeweils nur für Städte mit Todesfällen und nachlassender Immunität:

- Es wird nach der Geburt geimpft, **und** Immune (auch Geimpfte) sterben häufiger als Gesunde.
- Es wird nach der Geburt geimpft, **und** sowohl das erste Stadium als auch die Immunität sind im Mittel kürzer als das zweite Stadium, und zwar so deutlich, dass beide Ungleichungen (I₁) und (I₂) in Abschnitt 3 verletzt sind.
- Aus dem zweiten Stadium genest niemand (γ = 0).

**Nachtrag 24.12.2026:** Diese Fälle sind inzwischen teilweise geklärt (`../todesfaelle-netz-luecken/SATZ.md`, `pruefungen/pr-219.md`, behauptet, kein Lean). Werden Empfängliche geimpft und sterben Immune zusätzlich, gibt es Netze mit einer dauerhaften Welle, bei unrealistischen Raten. Dass dort nicht jeder Verlauf ins Gleichgewicht läuft, ist auch in Lean bewiesen (`../todesfaelle-gegenbeispiel-lean/BEWEIS.md`, `pruefungen/pr-232.md`). Die Fälle überschneiden sich, das kann also in jedem von ihnen vorkommen. Kein Gegenbeispiel ist bekannt, wenn in keiner Stadt, die (A), (B) und (C) verletzt, beides zusammenkommt.

In allen drei Fällen gibt es bei R0 über 1 genau einen Dauerzustand mit Infektion. Wann alles dorthin läuft und wann die Infektion bei R0 höchstens 1 verschwindet, steht mit dem Rest, der offen bleibt, im neuen Text.

## 2. Modell

n Städte, in jeder x Empfängliche, a und y Ansteckende im ersten und zweiten Stadium, z Immune (Genesene und Geimpfte). Der Index i fehlt meist.

```
x' = μ(1 − p) − (μ + ν)x + δz − J                       J_i = x_i F_i ,   F_i = Σ_j ( W^A_ij a_j + W^I_ij y_j )
a' = J − r a                                            r = α + κ + μ + d_a
y' = αa − ρ y                                           ρ = γ + μ + d_y
z' = μp + κa + γy + νx − e z                            e = δ + μ + η                                       (1)
```

μ Geburtsrate und Sterberate ohne Krankheit, p Anteil der geimpften Neugeborenen, ν Impfung der Empfänglichen, α Übergang ins zweite Stadium, κ und γ Genesung aus dem ersten und zweiten, δ Verlust der Immunität, d_a, d_y, η zusätzliche Sterberaten im ersten Stadium, im zweiten und bei Immunen (in Lean dA, dY, dZ).
**Einheiten:** Jede Stadt wird in der Größe gemessen, die sie ohne zusätzliche Todesfälle hätte. Diese ist also 1. In [T], [D], [E] steht Λ/μ, das ist nur ein anderer Maßstab: W_ij hier ist die Rate je Person mal Λ_j/μ_j.

**Voraussetzungen (V).** W^A, W^I ≥ 0, W^A + W^I irreduzibel (bei einer Stadt: positiv). In jeder Stadt α > 0, γ + μ > 0, **δ + μ(1 − p) > 0**, 0 ≤ p ≤ 1, alle übrigen Raten ≥ 0. Ist μ = 0 (**geschlossene Stadt**), dann ist auch d_a = d_y = η = 0.

**Erlaubte Zustände:** alle Zahlen ≥ 0, und in geschlossenen Städten x + a + y + z = 1.
**Mit Infizierten:** Irgendwo ist a_i > 0, oder es ist y_i > 0 und W^I_ki > 0 für ein k.

**Wörter.** *Läuft dorthin* heißt: Alle Zahlen gehen für t → ∞ gegen die des genannten Zustands. *Stabil* heißt (nach Ljapunow): Zu jedem noch so kleinen Abstand ε gibt es ein d > 0, sodass jede Lösung mit erlaubtem Start im Abstand unter d für alle t ≥ 0 im Abstand unter ε bleibt. *Nicht stabil* heißt: Das gilt nicht, es gibt also ein ε und erlaubte Starts beliebig nahe am Zustand, deren Lösungen sich irgendwann weiter als ε entfernen.

**Ohne Infektion** ist x = x°, a = y = 0, z = z° mit

```
x° = μ( e − p(μ + η) ) / ( μe + ν(μ + η) )   (geschlossen: δ/(δ + ν)) ,        z° = (μp + νx°)/e ,        x° > 0 .
```

**R0** ist der Spektralradius der Matrix K_ij = x°_i w_ij mit w_ij = W^A_ij/r_j + W^I_ij α_j/(r_jρ_j). Sie ist irreduzibel, weil W^A + W^I es ist und x°, α > 0 sind.

## 3. Satz

Bedingungen an eine Stadt:

- **(A)** d_a = d_y = η = 0.
- **(B°)** γ > 0, und dazu: **ν = 0**, oder **η = 0 und mindestens eine der Ungleichungen**

  ```
  (I₁)   κ(α + κ + d_a) ≤ κ(γ + d_y) + αγ ,              (I₂)   κδ ≤ κ(γ + d_y) + αγ .
  ```

- **(C)** δ = 0.

(I₁) gilt zum Beispiel für κ ≤ γ und d_a ≤ d_y, und für κ = 0. (I₂) gilt zum Beispiel für δ ≤ γ + d_y. (B°) ist `CondB` in Lean.

> **Satz 1 (`FatalTheorem`).** Es gelte (V), und jede Stadt erfülle (A), (B°) oder (C), verschiedene Städte auch verschiedene. Dann gilt:
>
> 1. Zu jedem erlaubten Start gibt es genau eine Lösung für alle t ≥ 0. Sie bleibt erlaubt.
> 2. **R0 ≤ 1:** Es gibt kein erlaubtes Gleichgewicht mit Infizierten. Der Zustand ohne Infektion ist stabil, und jede Lösung läuft dorthin.
> 3. **R0 > 1:** Der Zustand ohne Infektion ist nicht stabil. Lösungen, die ohne Infizierte starten, laufen dorthin. Es gibt genau ein erlaubtes Gleichgewicht mit Infizierten. Es ist stabil, und **jede Lösung, die mit Infizierten startet, läuft dorthin.**

> **Satz 2 (`UnconditionalTheorem`).** Es gelte nur (V). Dann gilt Punkt 1. Bei R0 ≤ 1 gibt es kein erlaubtes Gleichgewicht mit Infizierten. Ist zusätzlich in jeder Stadt ν = 0 oder η = 0 oder δ = 0, dann gilt Punkt 2 ganz.
> Bei R0 > 1 ist der Zustand ohne Infektion nicht stabil, Lösungen ohne Infizierte am Anfang laufen dorthin, und es gibt genau ein erlaubtes Gleichgewicht mit Infizierten.

**(B°) ist (B) oder (D).** Mit (B) aus [T], also (I₁) und (ν = 0 oder η = 0), und (D) aus [D], also nicht (I₁) und dazu ν = 0 oder [η = 0 und (I₂)], gilt: Eine Stadt mit γ > 0 erfüllt (B°) genau dann, wenn sie (B) oder (D) erfüllt.
Denn gilt (I₁), dann verlangt (B°) genau „ν = 0 oder η = 0“. Gilt (I₁) nicht, dann verlangt (B°) genau „ν = 0, oder η = 0 und (I₂)“. (In [D] steht (I₂) als κ(δ − γ − d_y) ≤ αγ und (I₁) als κ(r̂ − ρ̂) ≤ αγ mit r̂ = α + κ + d_a, ρ̂ = γ + d_y.)

**Die Zusatzbedingung in Satz 2 ist in Satz 1 immer erfüllt:** (A) gibt η = 0, (B°) gibt ν = 0 oder η = 0, (C) gibt δ = 0.

**Woraus Satz 1 folgt**

| Teil | Wo bewiesen |
|---|---|
| 1. Lösungen | 5.1 |
| 2. kein Gleichgewicht mit Infizierten | 5.2 |
| 2. Aussterben | [E] Aussage A, [T] Abschnitt 2 und 2b, [P] Abschnitt 2, hier 4b |
| 2. Zustand ohne Infektion stabil | 5.3 |
| 3. Zustand ohne Infektion nicht stabil | 5.4 |
| 3. Lösungen ohne Infizierte | 5.5 |
| 3. genau ein Gleichgewicht, stabil | [E] Aussage L, [T] Abschnitt 2b, hier 4b |
| 3. alle Lösungen mit Infizierten laufen hin | je Stadt [T] und [D], zusammengesetzt mit p hier in 4c |

## 4. Geimpfte Neugeborene, und alle Bedingungen gemischt

### 4a. Umrechnung ([P], Abschnitt 2)

Setze je Stadt z_m := μp/e und σ := 1 − p(μ + η)/e (geschlossen: z_m = 0, σ = 1). Es ist σe = δ + μ(1 − p) + (1 − p)η > 0. Die Zahlen

```
X = x/σ ,   A = a/σ ,   Y = y/σ ,   Z = (z − z_m)/σ                                                           (2)
```

erfüllen genau (1) **mit p = 0**, denselben Raten und W_ijσ_j statt W_ij. Das neue Netz heiße N₀. Dabei gilt:

- N₀ erfüllt (V): W_ijσ_j ist null genau dort, wo W_ij es ist, und δ + μ ≥ δ + μ(1 − p) > 0.
- (A), (B°), (C) enthalten weder p noch W, bleiben also gleich. „Mit Infizierten“ bleibt gleich.
- x° = σX°, also ist die Matrix K von N₀ gleich K_ijσ_j/σ_i. Sie hat dieselben Eigenwerte, **R0 ist dasselbe**.
- (2) ist eine umkehrbare affine Abbildung. Gleichgewichte entsprechen sich, ebenso Stabilität und Konvergenz. Ein Gleichgewicht mit x, a, y ≥ 0 hat e(z − z_m) = κa + γy + νx ≥ 0, also Z ≥ 0: **Erlaubte Gleichgewichte entsprechen erlaubten.**

**Der einzige Unterschied:** Erlaubte Starts mit z < z_m haben Z < 0. Solche Starts behandeln [T], [D], [E] nicht. X, A, Y bleiben ≥ 0.

### 4b. Was bei Z < 0 bleibt

**(i)** Z' ≥ −eZ, also Z(t) ≥ −ζe^(−et) mit ζ := max(−Z(0), 0). (Bei μ > 0 ist e > 0. In geschlossenen Städten ist ζ = 0.)

**(ii) Beschränkt.** S := X + A + Y + Z erfüllt S' = μ(1 − S) − d_aA − d_yY − ηZ ≤ μ(1 − S) + ηζe^(−et). Also ist S beschränkt, und wegen X, A, Y ≥ 0, Z ≥ −ζ jede einzelne Zahl.

**(iii) Die Menge Ω der Häufungspunkte** für t → ∞ ist also nicht leer, kompakt und invariant, und durch jeden ihrer Punkte läuft ein voller Verlauf (t von −∞ bis ∞) in Ω. **In Ω ist nach (i) X, A, Y, Z ≥ 0.** Ω besteht also aus erlaubten Zuständen von N₀, und auf Ω gilt N₀ ohne jede Abweichung.

**(iv) Aussterben bei R0 ≤ 1.** Der Beweis in [E], Aussage A, mit [T], Abschnitt 2 und 2b, braucht: Auf Ω ist X ≤ X°, und bei X = X° ist X' ≤ −J. Das gilt, **wenn in jeder Stadt ν = 0, η = 0 oder δ = 0 ist** (unter (A), (B°), (C) ist das erfüllt, siehe Abschnitt 3), denn dann folgt es wie in 5.3 (i) mit ζ = 0. Dafür genügen Verläufe in Ω. In [E] fällt bei R0 < 1 die gewichtete Summe „auf Dauer“ schon außerhalb von Ω. Dafür genügt X ≤ X° im Grenzwert, und das folgt aus X ≤ X° auf Ω. Damit gehen alle A_i, Y_i gegen 0, und X, Z gegen den Zustand ohne Infektion (5.5).

**(v) Gleichgewicht.** Aussage L ([E], [T] 2b) gibt genau ein erlaubtes Gleichgewicht mit Infizierten, und alle Eigenwerte dort haben negativen Realteil. Es ist also stabil in einer vollen Umgebung, auch für Z < 0 (in geschlossenen Städten bei fester Größe).

### 4c. Alle Verläufe mit Infizierten laufen ins Gleichgewicht

Sei R0 > 1, jede Stadt erfülle (A), (B), (C) oder (D), und der Start sei mit Infizierten. Gerechnet wird in N₀.

**Schritt 1. Ω enthält einen Punkt mit A_i > 0 für ein i.** Das ist [T], Abschnitt 9, Punkt 2. Dort wird der Verlauf selbst benutzt, nicht Ω, also ist Z < 0 zu beachten: Gingen alle A_i gegen 0, dann auch alle Y_i, und X, Z gegen X°, Z°, denn sie lösen ein lineares stabiles System mit Störung gegen 0 (5.5, ohne Vorzeichen von Z). Dann wäre auf Dauer X_i ≥ (1 − ε)X°_i, und nach 5.4, Formel (5), wüchse eine positive gewichtete Summe der A_i, Y_i exponentiell, Widerspruch.
(Die Summe ist beim Start positiv und bleibt es, weil a' ≥ −ra und y' ≥ −ρy ist.)

**Schritt 2. Der volle Verlauf durch diesen Punkt** liegt in Ω, also ist überall X, A, Y, Z ≥ 0, und er löst N₀ exakt. [T], Abschnitt 9, Punkt 3, gibt auf ihm zu allen Zeiten X_i, A_i, Y_i > 0 und in Städten nach (B) Z_i > 0. In Städten nach (D) folgt Z_i > 0 genauso, denn auch dort ist δ, γ > 0: Z_i(t) = ∫₀^∞ e^(−eτ)(κA + γY + νX)(t − τ)dτ.

**Schritt 3. Was [D] von einem Verlauf benutzt.** Alles in [D], Abschnitt 3 bis 6, spielt auf vollen Verläufen. Benutzt werden:

| Gebraucht in [D] | Hier erfüllt, weil |
|---|---|
| Verlauf für alle Zeiten, beschränkt, Gleichungen mit p = 0 | Schritt 2 und (2) |
| x, a, y, z, J > 0 und x ≥ x_min > 0 | Schritt 2. X_i > 0 gilt auf jedem Verlauf in Ω, auch ohne Infizierte (in offenen Städten wegen X' ≥ μ > 0 bei X = 0, in geschlossenen siehe unten), und Ω ist kompakt |
| Λ, μ, α, γ > 0, ν = 0 oder η = 0 | (D) mit Todesfällen, Λ = μ > 0 nach (V). Städte ohne Todesfälle fallen unter (A) |
| Q = Λ/μ − x − a − y − z ≥ 0 (Fall I) | Q' = −μQ + d_aA + d_yY + ηZ auf einem vollen beschränkten Verlauf mit Z ≥ 0 |
| beliebige andere Städte | die Ungleichung (1) in [D] gilt je Stadt für jedes J(t) > 0 |

*Geschlossene Stadt, X = 0:* Dann ist nach [T], Abschnitt 9, Punkt 3, Z = Y = A = 0 in der ganzen Vergangenheit, also X = 1, Widerspruch. Das benutzt nur diese eine Stadt.

p kommt in keinem dieser Punkte mehr vor. **Also gilt die Stadtungleichung aus [D], und ebenso die aus [T] für (A), (B), (C), auf dem Verlauf aus Schritt 2 unverändert.**

**Schritt 4. Zusammensetzen.** Sei V = V_inf + Σ_i c_iJ_i*U_i mit V_inf und den Gewichten c_i aus [T], Abschnitt 2a, für N₀, und U_i nach der Art der Stadt i:

| Stadt | U_i | Eigenschaft |
|---|---|---|
| (A) | [T], Abschnitt 9, Punkt 4 | ≥ 0, darf von der Vergangenheit abhängen |
| (B) | φ(Φ + L)/Γ, [T] | ≥ 0 |
| (C) | 0 | |
| (D), Fall II | [D], 5d | ≥ 0, hängt von der Vergangenheit ab |
| (D), Fall I | [D], (10) | kann negativ sein, aber zusammen mit dem Anteil der Stadt i an V_inf ist es ≥ 0 ([D], Abschnitt 7, Punkt 1) |

*V fällt* nach [T], 2a, und den Stadtungleichungen. Dabei wird von U_i nur die Ableitung entlang des Verlaufs gebraucht.
*V ist nach unten beschränkt,* denn V_inf ist eine Summe über Städte aus Gliedern ≥ 0, und jede Stadt nach Fall I verbraucht nur ihren eigenen Anteil. Aus demselben Grund hält V jedes A_i für t ≥ 0 von 0 fern: in Fall I nach [D], Abschnitt 7, Punkt 1, sonst durch das Glied 𝒢(A_i) in V_inf. Damit auch jedes Y_i, und Z_i in Städten nach (B) und (D).
*Grenzverlauf.* Für t_k → ∞ konvergiert eine Teilfolge der verschobenen Verläufe gleichmäßig auf beschränkten Zeiträumen gegen einen vollen Verlauf in Ω. Alle U_i konvergieren mit: die Funktionen des Zustands aus Stetigkeit, die von der Vergangenheit abhängigen, weil sie die ferne Vergangenheit nur mit gleichmäßig kleinem Gewicht enthalten ([D], Abschnitt 7, Punkt 3, und [N], Abschnitt 8, Punkt 4, siehe [T]). Auf dem Grenzverlauf ist V also konstant.
*Gleichheit.* Jede Stadtungleichung ist dort fast immer eine Gleichheit, denn alle haben dasselbe Vorzeichen und positive Gewichte. Jede Stadt ist dann im Gleichgewicht: (A), (B), (C) nach [T], Abschnitt 9, Punkt 5, (D) nach [D], Abschnitt 7, Punkt 4. Jeder dieser Schlüsse benutzt nur die eigene Stadt.
Das Gleichgewicht liegt also in Ω. Es ist nach 4b (v) in einer vollen Umgebung asymptotisch stabil, der Verlauf kommt ihm beliebig nahe und läuft hinein. Mit (2) zurückgerechnet ist das die Behauptung. ∎

## 5. Was ohne (A), (B°), (C) gilt

Hier gilt nur (V), in den Koordinaten von (1), p beliebig. **u · v** ist die Summe über die Städte.

### 5.1 Lösungen

Die rechte Seite von (1) ist ein Polynom, also gibt es zu jedem Start genau eine Lösung bis zu einem Höchstzeitpunkt, und je zwei Lösungen mit demselben Start stimmen überein, solange beide bestehen.

*Alle Zahlen bleiben ≥ 0.* Addiere eine kleine Zahl ε > 0 zu jeder der Gleichungen. Wird für das veränderte System eine Zahl zum ersten Mal null und sind alle anderen ≥ 0, dann ist ihre Ableitung mindestens ε: bei x = 0 ist x' ≥ μ(1 − p) + δz + ε, bei a = 0 ist a' = J + ε, bei y = 0 ist y' = αa + ε, bei z = 0 ist z' = μp + κa + γy + νx + ε. Sie kann also nicht negativ werden. ε → 0 gibt die Behauptung.
*Beschränkt.* S = x + a + y + z erfüllt S' = μ(1 − S) − d_aa − d_yy − ηz ≤ μ(1 − S). Also ist S ≤ max(S(0), 1), die Lösung besteht für alle t ≥ 0. Für μ = 0 ist S' = 0, die Größe bleibt 1. ∎

### 5.2 R0 ≤ 1: kein Gleichgewicht mit Infizierten

Sei ein erlaubtes Gleichgewicht mit Infizierten gegeben. **Zu zeigen: R0 > 1.**

*Überall ist x_i > 0.* Wäre x_i = 0, dann 0 = x_i' = μ(1 − p) + δz, also μ(1 − p) = 0 und δz = 0. Nach (V) ist dann δ > 0, also z = 0, und 0 = z' = μp + κa + γy gibt μp = 0. Zusammen ist μ = 0, also γ > 0, y = 0, und 0 = y' = αa gibt a = 0. Die Größe wäre 0 statt 1, Widerspruch.
*Überall ist a_i > 0.* Irgendwo ist a_j > 0, denn y_j = α_ja_j/ρ_j. Ist a_j > 0 und W^A_ij + W^I_ij > 0, dann ist F_i > 0, also J_i > 0 und a_i = J_i/r_i > 0. Weil das Netz irreduzibel ist, erreicht man so jede Stadt.
*Überall ist x_i < x°_i.* Auflösen von x' = z' = 0 mit a = J/r, y = αa/ρ gibt **x = x° − G₀J** mit

```
G₀ = [ e − δ(κρ + αγ)/(rρ) ] / ( (μ + ν)e − δν )       (geschlossen: G₀ = (r + δ + δα/γ)/(r(δ + ν)), [T] 2b) .
```

Es ist G₀ > 0, denn κρ + αγ ≤ rρ gibt e − δ(…)/(rρ) ≥ e − δ = μ + η > 0 für μ > 0, und (μ + ν)e − δν = μe + ν(μ + η) > 0. (p kommt nur in x° vor.)
*Schluss.* Es ist J_i = x_iF_i = x_i Σ_j w_ijJ_j < Σ_j K_ijJ_j in jeder Stadt, weil F_i > 0 ist. Sei u > 0 der Links-Eigenvektor von K zum Eigenwert R0 (Perron und Frobenius). Dann ist u · J < u · KJ = R0(u · J), also R0 > 1. ∎

**Gleichgewichte bei R0 > 1:** Es gibt genau eines mit Infizierten. Das ist [E], Aussage L, für beliebige Sterberaten (mit [T], 2b, für geschlossene Städte), nach (2) auch für p > 0. Keine der Bedingungen wird dort benutzt. (Die Rechnung oben zeigt x_i, a_i > 0, also ist jedes Gleichgewicht mit Infizierten eines der dort gezählten.)

### 5.3 R0 ≤ 1: Der Zustand ohne Infektion ist stabil, falls überall ν = 0, η = 0 oder δ = 0

Gerechnet wird in N₀ aus 4a. Sei d der Abstand des Starts vom Zustand ohne Infektion, d ≤ 1. C und c > 0 sind Zahlen, die nur vom Netz abhängen (C darf von Zeile zu Zeile wachsen).

**(i) X_i(t) ≤ X°_i + C d e^(−ct).** Es ist ζ ≤ Cd, denn Z°= νX°/e ≥ 0.
- *ν = 0* (dann X° = 1, Z° = 0): Nach 4b (ii) ist S ≤ 1 + Cd e^(−ct), und X ≤ S − Z ≤ S + ζe^(−et).
- *η = 0, μ > 0:* Hier ist S' ≤ μ(1 − S) ohne Zusatzglied, also S ≤ 1 + Cde^(−μt). Wegen Z = S − X − A − Y ≤ S − X ist X' ≤ μ − (μ + ν)X + δ(S − X), und X° = (μ + δ)/(μ + ν + δ).
- *δ = 0:* X' ≤ μ − (μ + ν)X, und X° = μ/(μ + ν).
- *geschlossen:* S = 1, also X' ≤ δ − (δ + ν)X, und X° = δ/(δ + ν).

(Fallen in der ersten Zeile die Raten μ und e zusammen, dann wähle c etwas kleiner.)

**(ii) Eine gewichtete Summe.** Sei u > 0 mit uK = R0u, W die Matrizen von N₀, und

```
θ^Y_j = Σ_i u_iX°_iW^I_ij/ρ_j ,      θ^A_j = ( Σ_i u_iX°_iW^A_ij + α_jθ^Y_j )/r_j = R0 u_j > 0 ,      ℒ = θ^A · A + θ^Y · Y .
```

Dann heben sich die Glieder mit A und Y bis auf Σ_i u_iX°_iF_i auf, und es ist genau

```
ℒ' = Σ_i u_iF_i( R0 X_i − X°_i ) ≤ Σ_i u_iF_i( X_i − X°_i ) ≤ Cd e^(−ct) Σ_i u_iF_i ≤ Cd e^(−ct) ℒ .            (3)
```

Das letzte ≤ gilt wegen Σ_iu_iX°_iF_i = Σ_j [(r_jθ^A_j − α_jθ^Y_j)A_j + ρ_jθ^Y_jY_j] ≤ max(r, ρ)·ℒ. Also ist ℒ(t) ≤ ℒ(0)e^(Cd/c) ≤ Cd für alle t ≥ 0.

**(iii) Schluss.** Wegen θ^A > 0 ist A_i ≤ Cd, dann wegen Y' = αA − ρY auch Y_i ≤ Cd, also F_i, J_i ≤ Cd. X − X°, Z − Z° lösen das lineare stabile System aus 5.5 mit Störungen ≤ Cd, bleiben also ≤ Cd. ∎

### 5.4 R0 > 1: Der Zustand ohne Infektion ist nicht stabil

Wähle ε ∈ (0, 1) mit (1 − ε)R0 > 1. Für λ ≥ 0 sei

```
K(λ)_ij = (1 − ε) x°_i [ W^A_ij/(r_j + λ) + W^I_ijα_j/((r_j + λ)(ρ_j + λ)) ] .
```

K(λ) ist irreduzibel, sein Spektralradius hängt stetig von λ ab, ist bei λ = 0 größer als 1 und geht für λ → ∞ gegen 0. Also gibt es **λ > 0 mit Spektralradius 1**. Sei u > 0 mit uK(λ) = u, und

```
θ^Y_j = (1 − ε)Σ_i u_ix°_iW^I_ij/(ρ_j + λ) ,        ℒ = u · a + θ^Y · y .                                       (4)
```

uK(λ) = u heißt (r_j + λ)u_j = (1 − ε)Σ_i u_ix°_iW^A_ij + α_jθ^Y_j. Daraus folgt durch Einsetzen

```
ℒ' = Σ_i u_iF_i( x_i − (1 − ε)x°_i ) + λℒ ≥ λℒ ,       solange überall x_i ≥ (1 − ε)x°_i ist.                       (5)
```

Angenommen, der Zustand ohne Infektion wäre stabil. Dann gibt es eine Umgebung, aus der heraus gestartete Lösungen für alle t ≥ 0 x_i ≥ (1 − ε)x°_i erfüllen und beschränkt bleiben. In jeder Umgebung liegt ein erlaubter Start mit a_i > 0: Man verschiebt überall einen kleinen Teil von x° nach a. Dafür ist ℒ(0) > 0, also ℒ(t) ≥ ℒ(0)e^(λt), unbeschränkt. Widerspruch. ∎

(θ^Y_j ist positiv genau dann, wenn das zweite Stadium von Stadt j irgendwo ansteckt. ℒ > 0 heißt also genau „mit Infizierten“. (5) gilt ebenso in N₀ und wird in 4c, Schritt 1, benutzt.)

### 5.5 Lösungen, die ohne Infizierte starten

„Ohne Infizierte“ heißt: überall a_i(0) = 0, und y_i(0) > 0 nur, wo W^I_ki = 0 für alle k ist. Dann ist a ≡ 0, y_i = y_i(0)e^(−ρt) mit den Lösungen x, z von

```
x' = μ(1 − p) − (μ + ν)x + δz ,        z' = μp + γy + νx − ez                                                 (6)
```

eine Lösung von (1), denn überall ist F_i = 0. Nach 5.1 ist es die einzige. y geht gegen 0.
*μ > 0:* Die Matrix von (6) hat die Spur −(μ + ν + e) < 0 und die Determinante (μ + ν)e − δν = μe + ν(μ + η) > 0, also Eigenwerte mit negativem Realteil. (x, z) läuft gegen das Gleichgewicht (x°, z°).
*μ = 0:* z = 1 − x − y, also x' = δ(1 − y) − (δ + ν)x mit δ > 0, und x → δ/(δ + ν) = x°, z → 1 − x° = z°. ∎

Dasselbe gilt für (6) mit Störungen: Gehen sie gegen 0, dann läuft (x, z) weiter gegen (x°, z°). Sind sie und der Startabstand höchstens d, dann bleibt der Abstand ≤ Cd. Das Vorzeichen von z wird nicht benutzt.

## 6. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser. `sh run_all.sh`, etwa eine halbe Minute, Ausgaben in `results/`. Nur `identities.py` ist exakt, der Rest ist Gleitkommarechnung, also ein Hinweis und kein Beweis.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identities.py` | (2), x° = σX°, G₀ (Zähler und Nenner nur positive Glieder), Determinante, ℒ' in 5.3 und 5.4 | stimmt | zwei absichtlich falsche fallen auf |
| `network.py`, Teil 1 | 360 Netze mit 1 bis 4 Städten, (A), (B), (C), (D) und geschlossene gemischt, 263 davon mit (D) und p > 0 in einer Stadt; je drei Starts, zwei davon mit z = 0, also z < z_m | alle Starts enden im vorhergesagten Zustand (Abstand unter 10⁻⁷). Das Gleichgewicht ist getrennt berechnet, nicht aus der Simulation | keine |
| `network.py`, Teil 2 | (5) und die Gleichung in (3) an zufälligen Zuständen in 12.000 Netzen mit beliebigen Raten | nie verletzt | λ um 5 % zu groß: verletzt in 3993 Fällen |

## 7. Was offen bleibt

In einer Stadt mit Todesfällen (nicht (A)) und δ > 0:

1. **ν > 0 und η > 0.** Auch das Aussterben bei R0 ≤ 1 ist dort nicht gezeigt, nur dass es kein Gleichgewicht mit Infizierten gibt.
2. **ν > 0, η = 0, γ > 0, und (I₁) und (I₂) beide verletzt.**
3. **γ = 0** (und μ > 0). Hier ist bei ν = 0 oder η = 0 das Aussterben für R0 ≤ 1 gezeigt, für R0 > 1 fehlt die Konvergenz.

Außerdem: Ansteckung nach Anteilen (dort gibt es Gegenbeispiele oder andere Bedingungen, [E]), mehr als zwei Stadien, mehr als eine Immunstufe, Umzüge zwischen Städten, Raten, die von der Zeit abhängen.

## 8. Schwache Stellen

1. **Abschnitt 4b, 4c und 5 hat nur eine KI-Sitzung gegengelesen**, dasselbe Modell wie der Verfasser. Die Herleitungen in 5.2, 5.4 und 5.5 folgen derselben Idee wie die Skizzen im Prüfbericht zum Entwurf der Lean-Aussage `Statement-v2.lean` (Abschnitt 4 dort) und sind hier ausgeschrieben. Der Schritt in 5.4 mit λ ist genauer als die Skizze, weil die einfache Summe nicht exponentiell wachsen muss, wenn nur das zweite Stadium ansteckt. 5.3 folgt [P], Abschnitt 2.
2. Satz 1 ist nur so sicher wie [T], [D], [P] und [E]. Am heikelsten sind dort die Stadtungleichungen.
3. In 4c, Schritt 3, steht, was [D] von einem Verlauf benutzt. Das habe ich durch Lesen zusammengestellt. Der Leser hält die Liste für vollständig.

## 9. Änderungen nach der Prüfung

Gegenüber der gelesenen Fassung 66bb6686…, 24.12.2026. Satz und Beweisschritte sind unverändert.

- **Abschnitt 1, zweiter offener Fall:** Die Umschreibung „durch Genesung oder Tod deutlich schneller heraus“ war falsch. Beispiel dagegen: α = 10, κ = 2, γ = 1, δ = 8, d_a = 0, d_y = 3/2, ν = 1, η = 0. Dort sind (I₁) und (I₂) verletzt, aber durch Genesung oder Tod verlässt man das erste Stadium mit Rate 2 und das zweite mit Rate 5/2. Aus der Verletzung folgt nur α + κ + d_a > γ + d_y und δ > γ + d_y, also kürzere mittlere Dauer.
- **4b (iv):** die benötigte Zusatzbedingung genannt.
- **Abschnitt 2:** „läuft dorthin“, „stabil“ und „nicht stabil“ erklärt.
- **Kopf und Abschnitt 8:** Fassungen und Prüfstand nachgetragen, einheitlich 4b, 4c und 5.
- **Kopf:** Verweis auf den Lean-Beweis und seine Prüfung. Die gelesene Fassung bezog sich auf den Entwurf `Statement-v2.lean` (003f344c…), von dem sich `Statement.lean` nur in zwei Kommentaren unterscheidet.
- **Programme:** Abschnittsnummern in Kommentaren und Ausgaben berichtigt, Rechnungen unverändert.
