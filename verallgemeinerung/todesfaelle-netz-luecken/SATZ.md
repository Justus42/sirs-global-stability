# Netzsatz mit Todesfällen: die drei offenen Fälle

Stand 24.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**, alles hier. Eine andere Sitzung desselben KI-Modells hat den Stand `903ac2c` nachgeleitet und nachgerechnet und keine Lücke gefunden (`pruefungen/pr-219.md`, Pull Request 223). Ihre Befunde sind hier eingearbeitet (Abschnitt 11). Von keinem Mathematiker gelesen. Neuheit: **unbekannt**, nicht gesucht. In Lean steht davon nur ein Teil (Abschnitt 12).

Eine Seite in einfachem Deutsch: `KURZ.md`. Gescheiterte Ansätze: `versuche/todesfaelle-netz-luecken.md`.
Kürzel: **[G]** `../todesfaelle-netz-gesamt/SATZ.md`, **[T]** `../todesfaelle-netz/SATZ.md`, **[D]** `../todesfaelle-netz-schnelle-genesung/SATZ.md`, **[K]** `../impfung-netz-kappa-gross/SATZ.md`, **[E]** `../todesfaelle-zwei-stadien/BERICHT.md`, **[Z]** `../ohne-ordnung/grenzuebergang/BEWEIS.md`.

## 1. Antwort

In allen drei Fällen lässt die Immunität nach (δ > 0), und es gibt Todesfälle.

| Offener Fall ([G], Abschnitt 1) | Ergebnis | Wo |
|---|---|---|
| **1. Impfung nach der Geburt, und Immune sterben häufiger als Gesunde** (ν > 0, η > 0) | Sterben Immune **nicht häufiger als Kranke**, dann ist das nur eine andere Schreibweise für eine Stadt mit η = 0. Der Netzsatz gilt dann wie dort, auch das Aussterben bei R0 ≤ 1. Ohne eine solche Bedingung ist er **falsch**: Es gibt Netze, in denen eine Welle ewig umläuft | 3, 7 |
| **2. Impfung nach der Geburt, erstes Stadium und Immunität beide deutlich kürzer als das zweite Stadium** ((I₁) und (I₂) verletzt) | Der Satz gilt, wenn **schnell genug geimpft** wird (Bedingung (F), Schwelle ν* ausdrücklich) **und (M) gilt**, zum Beispiel weil Immune nicht häufiger sterben als Kranke. Offen bleibt unter (M) 0 < ν < ν*. Ohne (M) ist er im Allgemeinen falsch | 5 |
| **3. Aus dem zweiten Stadium genest niemand** (γ = 0) | Der Satz gilt, wenn ν = 0 oder η = 0 ist, oder wenn Immune nicht häufiger sterben als Kranke im ersten Stadium. Keine Bedingung an die übrigen Raten. Ohne eine solche Voraussetzung ist er im Allgemeinen falsch | 4 |

**Die drei Fälle überschneiden sich.** Eine Stadt mit ν > 0 und η > 0 kann zugleich (I₁) und (I₂) verletzen oder γ = 0 haben. Mit leicht geänderten Raten liegen die Städte M des Gegenbeispiels also auch in Fall 2 oder in Fall 3, und der Beweis geht unverändert durch (Zusatz in 7c). **Kein Gegenbeispiel bekannt** ist nur für Netze, in denen jede Stadt mit δ > 0 und Todesfällen (M) erfüllt, für γ = 0 stattdessen f₁ < m, insbesondere für ν = 0 oder η = 0. Offen ist davon nach Abschnitt 6 nur noch: γ > 0, (M), (I₁) und (I₂⁺) verletzt, 0 < ν < ν* (und der Rand f₁ = m bei γ = 0).

**Das Gegenbeispiel widerspricht keinem Satz in Lean.** `FatalTheorem` verlangt in Städten mit nachlassender Immunität und Impfung nach der Geburt η = 0, `UnconditionalTheorem` behauptet für R0 > 1 kein Einpendeln. Hinfällig ist damit der Begleitsatz, man kenne kein Gegenbeispiel. Er steht an vier Stellen: `palomar-netzsatz/formalization.yaml` Zeile 18, `palomar-netzsatz/EXPLAINER.md` Zeile 54, `palomar-netzsatz/KURZFASSUNG.md` Zeile 16 und im Kommentar von `lean/ChallengeNetworkSAIRS.lean` Zeile 61 bis 62. Ebenso in [G], Abschnitt 1. Hier ist nichts davon geändert.

**Wie sicher ist das Gegenbeispiel?** Der Beweis in 7c zeigt, dass es solche Netze gibt, nennt aber keine Raten. Das Zahlenbeispiel in 7b ist Gleitkommarechnung, von zwei getrennt geschriebenen Programmen. Einen strengen Nachweis **für bestimmte Raten**, wie ihn das Protokoll für ein Gegenbeispiel verlangt, gibt es hier nicht. **Nachtrag:** Für andere feste Raten und 400 Städte ist inzwischen in Lean bewiesen und geprüft, dass ein Verlauf mit Infektion gegen keinen Zustand läuft (`../todesfaelle-gegenbeispiel-lean/BEWEIS.md`, `pruefungen/pr-232.md`).

## 2. Bezeichnungen

Modell wie [G], (1), nach [G], 4a, mit p = 0 (geimpfte Neugeborene ändern nichts):

```
x' = Λ − (μ + ν)x + δz − J ,   a' = J − r a ,   y' = αa − ρy ,   z' = κa + γy + νx − e_z z
```

r̂ = α + κ + d_a, ρ̂ = γ + d_y, ê = δ + η, r = r̂ + μ, ρ = ρ̂ + μ, e_z = ê + μ. Eine Stadt mit Todesfällen ist offen, also μ > 0. s = x/x*, e = a/a*, j = J/J*, h(q) = q − 1 − ln q, Einheit so, dass J* = 1 ist, ℓ = x*, g = 1 − s, **p = d/dt + μ** (ab hier immer so, nicht der Anteil geimpfter Neugeborener). Verläufe, Filter f_λ, Lemma 1 und Lemma 2 wie in [D], Abschnitt 3 und 4 (hier „[D]-Lemma“).

Gesucht ist je Stadt ein U, nach unten beschränkt, mit

```
U' ≤ T := [ ln s + j/s − j ] − ℓ h(s)' + h(j/e) .                                                             (1)
```

Elimination von a, y, z gibt für beliebige Raten

```
j − 1 = ℓ G g ,   G = R D/N ,   R = (p + r̂)(p + ρ̂) ,   N = (p + ê)R − δ( κ(p + ρ̂) + αγ ) ,                     (2)
D = (p + ν)(p + ê) − δν = p² + (δ + η + ν)p + ην = (p + f₁)(p + f₂) ,   0 ≤ f₁ < f₂ .                            (3)
```

**f₁** ist die kleinere Nullstelle von q² − (δ + η + ν)q + ην. Es ist f₁ = 0 genau für ην = 0, und dann ist f₂ = δ + η + ν. Aus D(−η) = −δη und D(−ν) = −δν folgt für ν, η, δ > 0: f₁ < min(ν, η).
**l₁** ist die kleinste Nullstelle von q ↦ N(−q). Für αγδ > 0 ist 0 ≤ l₁ < ρ̂, denn N(0) = ηr̂ρ̂ + δ(d_aρ̂ + αd_y) ≥ 0 und N(−ρ̂) = −δαγ < 0.
Anschaulich: Ohne Infektion klingt eine Störung von x und z mit der Rate μ + f₁ ab. Wird jeder Empfängliche sofort wieder angesteckt, klingt die Größe der Stadt mit μ + l₁ ab.

**(M)** f₁ ≤ l₁.   Für γ, δ > 0 gleichwertig: f₁ < ρ̂ und N(−f₁) ≥ 0. (Für γ = 0 oder δ = 0 kann f₁ = l₁ = ρ̂ sein, etwa bei γ = η = d_y = 0.)
*Denn* es ist f₁ < ê (für ην > 0 wegen f₁ < η). In 0 ≤ q < min(ê, ρ̂) ist N(−q)/(ρ̂ − q) = (ê − q)(r̂ − q) − δκ − δαγ/(ρ̂ − q). Das fällt streng, solange q < r̂ ist, und ist für q ≥ r̂ negativ. Links von l₁ ist N(−q) dort also ≥ 0, rechts davon < 0.

**Wann gilt (M)?** Immer für ν = 0 und für η = 0. Und immer für

> **η ≤ d_a und η ≤ d_y:** Immune sterben nicht häufiger als Kranke im ersten und im zweiten Stadium.

*Beweis.* N = (p + η)R + δ[ (p + α + d_a)(p + ρ̂) − αγ ]. Für p = −q mit 0 ≤ q ≤ η ist das Erste ≥ 0 und (α + d_a − q)(γ + d_y − q) ≥ αγ. Für q < η ist q < d_a und q < d_y, also das Zweite > 0. Damit l₁ ≥ η > f₁ (für ν, η > 0). ∎

## 3. Fall 1: Umrechnen auf η = 0

**Lemma 1.** Sei ν, η, δ, α, γ > 0 und (M). Setze

```
μ~ = μ + f₁ ,  ν~ = ν − f₁ ,  δ~ = δ + η − f₁ ,  η~ = 0 ,  κ~ = κδ/δ~ ,
d_a~ = 0 ,     α~ = r̂ − f₁ − κ~ ,   γ~ = δαγ/(δ~α~) ,   d_y~ = ρ̂ − f₁ − γ~ .
```

Alle sind ≥ 0, und δ~, ν~, α~, γ~ sind > 0. In den Einheiten **y~ = (α~/α) y, z~ = (δ/δ~) z** und mit W^I·α/α~ statt W^I (in Spalte j mit α_j/α~_j der Stadt j, von der die Ansteckung ausgeht) sind die Gleichungen der Stadt genau die Gleichungen einer Stadt mit den neuen Raten und demselben Λ. x, a, J und R0 ändern sich nicht.

*Beweis.* *Vorzeichen.* f₁ < min(ν, η) gibt ν~ > 0 und δ~ > δ. Es ist N(−f₁) = δ~(r̂ − f₁)(ρ̂ − f₁) − δκ(ρ̂ − f₁) − δαγ, also α~δ~(ρ̂ − f₁) = N(−f₁) + δαγ > 0 und wegen f₁ < ρ̂ auch α~ > 0. Division gibt d_y~·α~·δ~ = N(−f₁) ≥ 0.
*Gleichungen.* Die Summen μ + ν, r, ρ und e_z = δ + η + μ ändern sich nicht, und δ~z~ = δz. Also bleiben die Gleichungen für x und a. y~' = α~a − ρy~ ist klar. Für z~ mal δ/δ~: κδ/δ~ = κ~, γy·δ/δ~ = γ~y~ nach Definition von γ~, und νδ/δ~ = ν~, denn D(−f₁) = 0 heißt (ν − f₁)(δ + η − f₁) = δν.
*R0:* α~·(W^Iα/α~) = αW^I, und x° ist das x des Gleichgewichts ohne Infektion, das dieselben Gleichungen löst. Im Netz bleibt damit jeder Eintrag der Matrix der nächsten Generation gleich. ∎

Geimpfte Neugeborene (Anteil p) stören nicht: z~ bekommt den Zustrom μpδ/δ~ ≥ 0, das ist wieder ein Modell mit einem neuen Anteil. Danach wird jede Stadt nach [G] mit ihrer Größe c = Λ~/μ~ gemessen. Erst dabei ändern sich auch x, a und J (Faktor 1/c), und die Matrix der nächsten Generation wird zu einer ähnlichen, R0 bleibt also gleich.

**Die beiden Ungleichungen** werden in den neuen Raten zu (I₁) unverändert, κ(r̂ − ρ̂) ≤ αγ, und **(I₂⁺) κ(δ + η − ρ̂) ≤ αγ**. (α~γ~ = αγδ/δ~, κ~ = κδ/δ~, und r̂ − ρ̂, ê − ρ̂ verschieben sich nicht.) Ist f₁ = l₁, dann ist d_y~ = 0, die neue Stadt hat gar keine Todesfälle und erfüllt (A).

**Folgerung.** Eine Stadt mit γ > 0, (M) und [ν = 0 oder (I₁) oder (I₂⁺)] ist nach Umrechnung eine Stadt nach (A) oder (B°). **`FatalTheorem` gilt also wörtlich auch für Netze mit solchen Städten.** Für das Aussterben bei R0 ≤ 1 genügt nach `UnconditionalTheorem` in jeder Stadt δ = 0 oder (M) (für γ > 0; γ = 0 steht in Abschnitt 4).

## 4. Fall 3: γ = 0

Aus dem zweiten Stadium genest niemand. y wirkt dann nicht auf x, a, z zurück. In (2) kürzt sich p + ρ̂. Sei δ > 0, α > 0 und

```
(p + ê)(p + r̂) − δκ = (p + m)(p + l) ,       0 < m < min(ê, r̂) ≤ max(ê, r̂) < l     (für κ > 0) .
```

(m > 0, weil êr̂ − δκ = δ(α + d_a) + ηr̂ > 0 ist.)

**Voraussetzung: f₁ < m.** Sie gilt für ν = 0 oder η = 0 (dann f₁ = 0) und für **η ≤ d_a**, denn für q ≤ η ist (ê − q)(r̂ − q) − δκ ≥ δ(α + d_a − η) > 0, also m > η ≥ f₁.

**Auf η = 0 oder ν = 0 zurückführen.** Für ν, η > 0 rechnet man nur z um wie in Lemma 1. Es ist δ~(r̂ − f₁ − κ~) = (ê − f₁)(r̂ − f₁) − δκ > 0. y bleibt, es braucht nur y' = αa − ρy mit ρ > 0. Ab hier darf man also **ν = 0 oder η = 0** annehmen, dann ist D = p(p + E) mit E = ê + ν.

**Zerlegen.** Für c = δκ und b₁ = m(r̂ − m)/(l − m) > 0, b₂ = l(l − r̂)/(l − m) > 0 ist

```
G = p(p + E)(p + r̂)/((p + m)(p + l)) = p + c p/((p + m)(p + l)) + ν[ 1 − b₁/(p + m) − b₂/(p + l) ] .              (4)
```

*Impfung.* Die letzte Klammer ist (p(p + r̂))/((p + m)(p + l)), bei p = μ also positiv. Wie in [D], 5b, folgt mit [D]-Lemma 1 und X_m = f_{m+μ}s, X_l = f_{l+μ}s

```
νℓ( [..]g )(1/s − 1) ≥ ( νℓ[ b₁h(X_m)/(m + μ)² + b₂h(X_l)/(l + μ)² ] )' .                                        (5)
```

*Das Paar.* Der Rest ist ℓpg + ξ − 1 mit ξ − 1 = k p/((p + m)(p + l)) g und **k = ℓc**. Das ist [D], 5c, wörtlich, mit denselben Formeln für Y_m, Y_l, M₀, β, M, d, q, B, S. Dort wird von den Raten nur ξ > 0 und M ≥ s gebraucht. Aus (2) ist g = (p + m)(p + l)/(ℓp(p + E)(p + r̂)) (j − 1), also

```
ξ = 1 + c K₁(j − 1) ,  K₁ = 1/((p + r̂)(p + E)) ;      M − s = β + (1/ℓ)K₂(j − 1) ,  K₂ = (p + βk)/((p + r̂)(p + E)) .
```

Wegen βk ≥ l > r̂ sind K₁ und K₂ Mittelungen über die Vergangenheit mit Gewichten ≥ 0, und sie fallen in p ≥ 0. Mit j > 0 und cK₁(μ) < c/(r̂E) < 1, K₂(μ)/ℓ < βk/(ℓr̂E) = βc/(r̂E) < β folgt ξ > 0 und M > s. (c = δκ < êr̂ ≤ Er̂.)

**Ergebnis:** (1) gilt mit U = S + νℓ[ b₁h(X_m)/(m + μ)² + b₂h(X_l)/(l + μ)² ] ≥ 0, sogar ohne das Glied h(j/e). Gleichheit gibt s = 1 ([D]-Lemma 2). Für κ = 0 fällt das Paar weg (S = 0), in (4) bleibt G = p + ν[1 − ê/(p + ê)], und Gleichheit gibt s = 1, weil das Glied h(1/s) übrig bleibt. ∎

## 5. Fall 2: (I₁) und (I₂) verletzt

Sei γ > 0, δ > 0, (M), und (I₁), (I₂⁺) seien verletzt. Nach Lemma 1 darf man η = 0 annehmen (ν > 0, sonst (B°)), und dass es Todesfälle gibt (sonst (A)). Dann ist D = p(p + E), E = δ + ν, und N = (p + l₁)(p + l₂)(p + l₃) mit

```
0 < l₁ < ρ̂ < l₂ < r̂ < l₃ ,       l₂ < ê < l₃       (ê = δ) .
```

([D], (4), und N(−ê) = δ(κ(ê − ρ̂) − αγ) > 0 lässt nur das oder ê < l₁ zu, und ê < l₁ < ρ̂ widerspräche der Verletzung von (I₂).)

**Bedingung (F):**

```
(f₂ − l₂)(r̂ − l₁)(ρ̂ − l₁) ≥ (δ + η − l₂)(l₂ − l₁)(l₃ − l₁) .
```

(So geschrieben gilt sie auch vor der Umrechnung, weil nur Differenzen vorkommen.) Für η = 0 ist f₂ = δ + ν, und (F) heißt: Es wird schnell genug geimpft,

```
ν ≥ ν* := (δ − l₂)[ (l₂ − l₁)(l₃ − l₁)/((r̂ − l₁)(ρ̂ − l₁)) − 1 ] .
```

Gilt (I₂⁺), aber nicht (I₁), dann ist (F) von selbst erfüllt.
*Denn* dann ist δ + η ≤ l₂ ([D], Abschnitt 3, Fall II). Setze P₁ = (r̂ − l₁)(ρ̂ − l₁) und P₂ = (l₂ − l₁)(l₃ − l₁). Der Bruch R/((p + l₂)(p + l₃)) wächst für p > −ρ̂ und geht für p → ∞ gegen 1, bei p = −l₁ ist er P₁/P₂. Also 0 < P₁ < P₂. Mit f₂ ≥ δ + η folgt (δ + η − l₂)P₂ ≤ (δ + η − l₂)P₁ ≤ (f₂ − l₂)P₁. ∎

Beispiel: α = 10, κ = 2, γ = 1, δ = 8, d_y = 3/2, d_a = η = 0 gibt ν* ≈ 0,958 (gerundet).

**Beweis der Stadtungleichung unter (F).** Setze n₁ = E − l₂ > 0, c₃ = (l₃ − r̂)(l₃ − ρ̂) > 0 und b_i = l_i(r̂ − l_i)(ρ̂ − l_i)/Π_{k≠i}(l_k − l_i) > 0. Dann ist

```
G = p + c₃ p/((p + l₁)(p + l₃)) + C(p) ,
C(p) = ν − (n₁b₁ − (ê − l₂)l₁)/(p + l₁) − n₁b₂/(p + l₂) − n₁b₃/(p + l₃)                                         (6)
     = p/(p + l₁) · [ n₁R/((p + l₂)(p + l₃)) − (ê − l₂) ] .
```

*(F) sagt genau: Das erste Gewicht n₁b₁ − (ê − l₂)l₁ ist ≥ 0.* Der Bruch R/((p + l₂)(p + l₃)) = (p + ρ̂)/(p + l₂) · (p + r̂)/(p + l₃) wächst für p > −ρ̂. Bei p = −l₁ ist die eckige Klammer nach (F) schon ≥ 0, also ist C(μ) ≥ 0. Mit w₁, w₂, w₃ ≥ 0 für die drei Gewichte und λ_i = l_i + μ, X_i = f_{λ_i}s ist Cg = C(μ)(1 − s) + Σ(w_i/λ_i)(X_i − s), und [D]-Lemma 1 gibt ℓ(Cg)(1/s − 1) ≥ (ℓ Σ w_ih(X_i)/λ_i²)'.

*Das Paar* ist wieder [D], 5c, mit m = l₁, l = l₃, k = ℓc₃ und

```
K₁ = (p + l₂)/(R(p + E)) ,       K₂ = (p + l₂)(p + βk)/(R(p + E)) .
```

Beide haben Gewichte ≥ 0, weil l₂ > ρ̂ und βk ≥ l₃ > r̂ ist. Zu zeigen bleibt c₃K₁(μ) < 1 und K₂(μ)/ℓ < β, beides folgt aus **c₃l₂ < r̂ρ̂E**. Es ist

```
c₃l₂ = r̂ρ̂l₂ − l₁l₂l₃ + (ê − l₂)l₂l₃ .                                                                         (7)
```

Weil der Bruch oben wächst, gibt (F) auch bei p = 0: (ê − l₂) ≤ n₁r̂ρ̂/(l₂l₃). Also c₃l₂ < r̂ρ̂(l₂ + n₁) = r̂ρ̂E.

**Ergebnis:** (1) gilt mit U = S + ℓ Σ w_ih(X_i)/λ_i² ≥ 0, wieder ohne h(j/e). Gleichheit gibt s = 1. ∎

**Offen bleibt 0 < ν < ν\*.** Dort ist das Gewicht w₁ negativ. Eine gezielte Suche fand keine Stadt, in der (1) unmöglich wäre (Abschnitt 8). Das ist ein Hinweis, kein Beweis.

## 6. Satz für Netze

> **Satz (behauptet).** Es gelte (V) aus [G], Abschnitt 2, und jede Stadt erfülle mindestens eine Zeile, verschiedene Städte auch verschiedene:
> - (A) keine Todesfälle, oder (C) δ = 0,
> - γ > 0, (M) und eines von: ν = 0, (I₁), (I₂⁺), Bedingung (F) aus Abschnitt 5 („schnell genug geimpft“),
> - γ = 0 und f₁ < m (Abschnitt 4).
>
> Dann gilt Satz 1 aus [G]: Bei R0 ≤ 1 läuft alles in den Zustand ohne Infektion. Bei R0 > 1 läuft jede Lösung mit Infizierten in das eine Gleichgewicht mit Infizierten, und es ist stabil.
>
> (M) gilt, wenn ν = 0 oder η = 0 ist oder Immune nicht häufiger sterben als Kranke (η ≤ d_a und η ≤ d_y). f₁ < m gilt für ν = 0, η = 0 oder η ≤ d_a.

*Beweis.* Rechne jede Stadt mit ν, η, δ > 0 nach Abschnitt 3 oder 4 um. Das ist eine lineare Umrechnung von y und z mit positiven Faktoren, sie erhält erlaubte Zustände, Gleichgewichte, Stabilität und Konvergenz. Danach ist in jeder Stadt ν = 0, η = 0 oder δ = 0.
*R0 ≤ 1:* Satz 2 in [G]. (Bei γ = 0 kann ρ̂ − f₁ negativ werden. Der Beweis in [G], 5.3, und [E], Aussage A, braucht aber vom zweiten Stadium nur y' = αa − ρy, y ≥ 0, ρ > 0, und dass x + a + z die Ungleichung S' ≤ Λ − μ~S erfüllt. Für S = x + a + z gilt sie, weil γ = 0 ist und a die Rate α + d_a ≥ 0 nur verliert.)
*R0 > 1:* Wie [G], 4c. Die Städte aus Abschnitt 4 und 5 zählen dort wie „(D), Fall II“: U_i ≥ 0 hängt über Filter mit festen Raten von der Vergangenheit ab, die Ungleichung (1) gilt je Stadt für jedes J > 0, und Gleichheit gibt s = 1. Dann ist j = 1 nach (2), und a, y, z sind als beschränkte Lösungen für alle Zeiten konstant. Gebraucht werden volle beschränkte Verläufe mit x ≥ x_min > 0 und J > 0, das ist [G], 4c, Schritt 1 bis 3. Eindeutigkeit und Stabilität des Gleichgewichts gibt [E], Aussage L, für alle Raten mit α > 0, γ ≥ 0. ∎

## 7. Fall 1 ohne (M): Gegenbeispiel

### 7a. Woher es kommt

Entlang eines periodischen Verlaufs einer Stadt ist ∮T = ∮h(j/s) − ∮h(e), denn aus a' = r a*(j − e) folgt ∮j = ∮e und ∮j/e = 1. Ist ∮h(e) > ∮h(j/s), dann gibt es für diese Stadt kein U mit (1), und nach dem Muster von Eintrag 1 ist in großen Netzen eine Welle zu erwarten.

Sei in Stadt M die Infektion kurz, die Immunität noch viel kürzer, und werde so schnell geimpft, dass fast alle nicht Angesteckten gerade immun sind. Steigt der Ansteckungsdruck φ, dann sind viele krank und wenige immun. Sterben nur Immune, dann **schrumpft die Stadt ohne Infektion und erholt sich mit ihr**. Die Größe n der Stadt folgt dann n' = m(1 − n/φ). Das ist genau das Grenzmodell aus [Z], in dem bei beliebigen Sterberaten eine Welle umläuft. Dort starben die Empfänglichen häufiger, hier sind es die Immunen.

### 7b. Zahlenbeispiel (nur gerechnet)

Ring aus 300 Paaren, 600 Städte. C_{j−1} steckt M_j an, M_j steckt C_j an, sonst niemand. Nur das erste Stadium steckt an, p = 0, d_a = d_y = 0.

| | μ | ν | κ | α | γ | δ | η |
|---|---|---|---|---|---|---|---|
| M | 10⁻⁴ | 6·10⁸ | 10⁴ | 1 | 10⁴ | 10¹⁰ | 10³ |
| C | 10⁻⁶ | 0 | 10⁴ | 1 | 10⁴ | 0 | 0 |

W^A(M_j, C_{j−1}) = 3·10¹⁶, W^A(C_j, M_j) = 20,88. R0 ≈ 102,2.

- `wave.py` findet eine Lösung, bei der nach T ≈ 0,38587 jedes Paar genau dort steht, wo vorher das vorige stand (Rest unter 10⁻¹⁰, T auf drei Gittern 0,385884, 0,385873, 0,385872). Die Infiziertenzahl in den Städten M schwankt dabei zwischen dem 0,0215- und dem 1,54-Fachen des Gleichgewichts, Faktor 72.
- `forward.py`, getrennt geschrieben, rechnet die 2.400 ursprünglichen Gleichungen von diesem Start aus vorwärts. Nach 1, 2 und 5 T stimmt der Zustand mit dem um 1, 2, 5 Paare verschobenen Start überein (größter relativer Unterschied 6·10⁻⁶, 1·10⁻⁵, 3·10⁻⁵).
- **Die Welle ist instabil (nur Gleitkomma).** Es gibt eine kleine Störung, die je Schritt T um den Faktor 1,032 wächst, also um rund 3 %, und über 300 T auf mehr als das 10.000-Fache. Das hat die Prüfung gefunden (`pruefungen/pr-219.md`, Befund 5, Pull Request 223). `multiplier.py` gibt im langsamen Modell (8) mit den Raten von hier 1,033. Dazu passt, dass die Übereinstimmung mit dem verschobenen Start nach einem ganzen Umlauf (300 T) verloren war, Unterschiede bis zum 14-Fachen. Eingependelt hatte sich das Netz bis dahin nicht (größte Infiziertenzahl in den Städten M geteilt durch die kleinste: 68, `results/forward_long.txt`). Was danach aus solchen Verläufen wird, ist nicht untersucht. Dass die Welle selbst eine Lösung ist, berührt die Instabilität nicht.
- (M) ist weit verfehlt: f₁ ≈ 56,6, l₁ ≈ 0,001.

**Keine Krankheit hat solche Raten.** Dauert eine Infektion im Mittel eine Woche, dann hält in M die Immunität etwa eine halbe Sekunde, und jeder Empfängliche wird im Schnitt nach zehn Sekunden geimpft.

### 7c. Beweis, dass es solche Netze gibt (ohne bestimmte Raten)

> **Aussage (behauptet).** Es gibt Netze aus 400 Städten, die (V) aus [G] erfüllen, mit R0 > 1, η > 0 und ν > 0 in 200 Städten und δ = 0 in den anderen, und mit einer positiven, periodischen, nicht konstanten Lösung mit Infizierten.

Ring wie in 7b mit n = 200 Paaren, m = 399/2000, c = 2847/10⁶. Für kleines b > 0 und großes K sei L = 1/b, n₁ = 1/b², D₀ = 1/b³ und

- M: μ = b, ν = n₁K, δ = D₀K, κ = γ = K, α = 1, d_a = d_y = 0, η > 0 unten,
- C: μ = b, κ = γ = K, α = 1, ν = δ = η = d_a = d_y = 0,
- W^A so, dass im Gleichgewicht der Ansteckungsdruck auf M gleich LK und auf C gleich c ist.

*R0 > 1:* Im Gleichgewicht ist a = xF/r, einmal um ein Paar herum also W^A(M,C)W^A(C,M)x*_Mx*_C = r_Mr_C. Somit ist R0² = (x°_M/x*_M)(x°_C/x*_C), und x° > x* in beiden ([G], 5.2).

**Schritt 1, K → ∞ bei festem b.** Schnell (Raten der Größe K) sind in M x, a, y, z bei fester Größe S = x + a + y + z, und in C ist es a. Langsam sind S_j und P_j = x_C/x*_C. In C wirken y und z nicht zurück, sie kommen erst am Ende dazu.
Für festes S und festen Druck LKφ ist das schnelle Gleichgewicht x : a : y : z = 1 : Lφ : 0 : (n₁ + Lφ)/D₀. Mit β = (D₀ + n₁)/((D₀ + 1)L), n = S/S*, e = a/a* und V = a_C/a_C* heißt das

```
e = n·(1 + β)φ/(φ + β) ,        z/S = θ(φ) := (n₁ + Lφ)/(D₀ + n₁ + (D₀ + 1)Lφ) ,        V = P e ,   φ_j = V_{j−1} .
```

Aus S' = μ(1 − S) − ηz wird mit **η := (m − b)/θ(1)** das langsame Modell

```
n' = m(1 − n k_b(φ)) ,   k_b = (b + ηθ(φ))/m ,        P' = c(1 − Pe) + b(1 − P) ,       φ_j = P_{j−1}e_{j−1} .        (8)
```

*Die schnellen Größen klingen ab.* Eine Störung der schnellen Größen mit e^{sKt}, Re s ≥ 0, S und P fest, erfüllt in M (y klingt für sich ab, dann δz = −δx − δa)

```
δa/a = H(s) δφ/φ ,       H(s) = (s + D₀ + n₁)/( (s + E₀)(s + 1) + D₀Lφ ) ,    E₀ = D₀ + n₁ + Lφ ,
```

und in C δV/V = (δe/e)/(s + 1). Für s = iω ist das Betragsquadrat des Nenners

```
ω⁴ + ω²(1 + E₀² − 2D₀Lφ) + (E₀ + D₀Lφ)² > ω² + (D₀ + n₁)² ,
```

weil E₀² > (D₀ + Lφ)² ≥ 4D₀Lφ ist. Also |H(iω)| < 1, und weil H rechts keinen Pol hat und für große |s| gegen 0 geht, |H(s)| < 1 für Re s ≥ 0. Einmal um den Ring multipliziert kann eine Störung ≠ 0 nicht zu sich selbst zurückkommen. Es gibt also keinen Eigenwert mit Re s ≥ 0.
Nach dem Satz von Fenichel über normal anziehende Mannigfaltigkeiten hat das volle System für großes K über jedem kompakten Bereich des langsamen Modells mit φ > 0 eine invariante Fläche. Der Fluss darauf ist in C¹ eine Störung der Größe O(1/K) von (8). Schneidet man die Gleichungen außerhalb des Bereichs auf eine Weise ab, die mit der Drehung R des Rings verträglich ist, dann ist auch die Fläche drehsymmetrisch.

**Schritt 2, b → 0.** Es ist β = b(1 + b)/(1 + b³) → 0, θ(φ)/θ(1) = (1 + bφ)(1 + β)/((1 + b)(φ + β)). Für φ ≥ φ₀ > 0 gehen also e/n → 1 und k_b(φ) → 1/φ, glatt in b und φ. Der Ring φ_j = P_{j−1}e_{j−1} ist in ln φ zusammenziehend mit Faktor β/(φ + β), hat also genau eine Lösung, glatt in n, P, b. Bei b = 0 bleibt

```
n_j' = m(1 − n_j/(P_{j−1}n_{j−1})) ,       P_j' = c(1 − P_jn_j) :      genau das Grenzmodell aus [Z] mit ζ = n .
```

**Schritt 3, die Welle ist nicht entartet.** In Lean steht für m = 399/2000, c = 2847/10⁶ und 200 Paare ein Zertifikat (`lean/SIRS/Unordered/Counterexample/Certificate.lean`, `exists_certificate`). Mit einem solchen Zertifikat zeigt [Z], Abschnitt 7, dass die Newton-Abbildung (ξ, τ) ↦ (ξ, τ) − A·F(ξ, τ), F = (Endzustand − Rξ, ℓ(ξ − X̄(0))), auf einer kleinen Kugel in sich geht und Abstände verkleinert. (Dort steht das mit den schnellen Größen des dortigen Modells. Für das Grenzmodell allein fallen deren Beiträge weg, die Schranken werden nur besser.)
Der Faktor ½ in [Z] benutzt in (Z3) die Schranke 10⁻⁶. Lean beweist nur 10⁻⁵ (`V_defect`). Mit den Schranken aus Lean ist der Faktor höchstens 0,7 (exakt mit Brüchen gerechnet in der Prüfung, `pruefungen/code/pr-219/grenz.py`: 0,699), und die Kugel vom Radius 5·10⁻⁸ geht weiter in sich. Gebraucht wird nur ein Faktor unter 1. Es gibt also eine Welle mit F = 0, und dort ist ‖1 − A·DF‖ ≤ 0,7, somit **DF umkehrbar**.

**Schritt 4, zurück.** F hängt in C¹ stetig von b ab. Nach dem Satz über implizite Funktionen hat (8) für ein kleines b > 0 eine Nullstelle von F nahe der Welle, wieder mit umkehrbarem DF, und auf ihr bleibt φ > 0. Dieses b hält man fest. Wegen Schritt 1 gilt dasselbe für das volle System bei großem K. Das ist eine Lösung, deren Zustand nach einer Zeit T die Drehung des Anfangs ist. Sie hat also die Periode 200T.
*Nicht konstant:* Sonst wären alle n_j(0) gleich, nach (Z6) in [Z] liegen sie aber um mehr als 10⁻³ auseinander (in ln), und die Störung ist klein. *Positiv:* n, P, φ sind positiv, also auch x, a, z in M und x, a in C. y in M und y, z in C lösen lineare Gleichungen mit positivem periodischem Antrieb und positiver Abklingrate, haben also genau eine periodische Lösung, und die ist positiv. ∎

Dass (M) hier verletzt ist, folgt aus Abschnitt 6, denn (I₁) gilt: κ(r̂ − ρ̂) = K·1 = αγ.

**Zusatz: dasselbe in Fall 2 und Fall 3.** Das zweite Stadium spielt im Beweis keine Rolle. Es genügt, dass y in M mit einer Rate der Größe K abklingt und S durch y nur O(1/K) verliert.

- *Fall 2:* γ = K/2 statt K in M, sonst alles gleich. y klingt mit K/2 ab, S verliert durch y nichts. Jetzt ist κ(r̂ − ρ̂) = K(K/2 + 1) > K/2 = αγ und κ(δ − ρ̂) = K(D₀K − K/2) > αγ. (I₁) und (I₂) sind also beide verletzt.
- *Fall 3:* γ = 0, d_y = K und α = 1/K in M, sonst alles gleich. y klingt mit K ab, es ist y = O(1/K²), und S verliert durch y nur d_y·y = O(1/K).

Die schnellen Gleichungen im Grenzwert K → ∞, das langsame Modell (8) und H bleiben dieselben, ebenso die Schritte 2 bis 4 und R0 > 1. Bei festen Raten, nur Gleitkomma: 7b mit γ = 5·10³ in M (`net_case2.json`) und mit γ = 0, d_y = 10⁴, α = 10⁻⁴ in M (`net_case3.json`) haben fast dieselbe Welle, T ≈ 0,38589 und 0,38436.

### 7d. Wo die Grenze liegt

Offen. (M) ist hinreichend, wahrscheinlich nicht nötig: Bei der Suche in einer Stadt kam es für (μ + f₁)/(μ + l₁) ≤ 15 nie zu ∮h(e) > ∮h(j/s), bei weit größerem Verhältnis deutlich (im Beispiel 7b ist es rund 50.000). Offen ist auch, ob es bei verletztem (M) schon in einer einzelnen Stadt schiefgehen kann, und ob die Infektion bei R0 ≤ 1 dann immer ausstirbt.

## 8. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie die Beweise. `sh run_all.sh` (rund zwei Minuten) und `sh run_search.sh` (rund zwei Minuten). Bis auf `identities.py` Gleitkommarechnung, also Prüfung und kein Beweis.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identities.py` | exakt: (2), (3), Lemma 1 mit allen vier Gleichungen, (4), (6), (7), ξ' und M₀', in 7c θ, β, H und der Nenner | stimmt | drei absichtlich falsche fallen auf |
| `params.py` | 400.000 Raten-Sätze: neue Raten ≥ 0 unter (M), η ≤ d_a, d_y gibt (M), (I₂) gibt (F) | stimmt | ohne (M) immer eine negative Rate |
| `city.py` | (1) mit den neuen U auf echten Verläufen in den ursprünglichen Raten: 100 Städte, 48.000 Zustände, dazu ein längerer Lauf (`results/city_long.txt`): 450 Städte, 216.000 Zustände | nie verletzt, ξ > 0 und M > s immer | S weg, Impfteil weg, (F) verletzt: jedes Mal schlägt es an |
| `wave.py`, `forward.py`, `multiplier.py` | Zahlenbeispiel 7b | siehe 7b | ohne Verschiebung ist der Unterschied rund 1; der Faktor 1 für die Zeitverschiebung kommt heraus |
| `search.py` | sucht in einer Stadt Raten und periodische Drücke mit ∮h(e) > ∮h(j/s) | (M) über η ≤ d_a, d_y, γ = 0, (I₁) und (I₂) verletzt: nichts gefunden | findet es bei übersterblichen Empfänglichen und nahe 7b |

Von den zufälligen Raten-Sätzen mit η = 0 verletzen 18 % beide Ungleichungen, von diesen erfüllt etwa ein Viertel (F). Die Zahlen hängen von der willkürlichen Verteilung ab.

**Nicht gerechnet:** V' in gemischten Netzen mit den neuen Städten, Simulationen einzelner Städte ohne (M).

## 9. Schwache Stellen

1. Gegengelesen hat es nur eine andere Sitzung desselben KI-Modells. Am heikelsten: in 5 die Vorzeichen von C und (7), in 4 und 5 die Übernahme von [D], 5c, und in 7c Schritt 1 (Fenichel mit Drehsymmetrie) und Schritt 3 (Umkehrbarkeit aus [Z] herausgelesen, nicht als eigener Satz in Lean).
2. 7c nennt keine Raten. Für bestimmte Raten wäre ein neues Zertifikat und eine Abschätzung wie in [Z], Abschnitt 3 bis 7, nötig.
3. Der Satz in 6 stützt sich auf [G], 4c, [D], [K], Abschnitt 5, und [E], Aussage L. Die Folgerung in 3 braucht nur Lemma 1 und die Sätze in Lean.

## 10. Zum fremden Beweis von Bakeas (Ross-Macdonald)

Gelesen, nicht nachgeprüft: `Bakeas/ross-macdonald-global-stability`, `main.tex` v3.2.0 vom 22.12.2026, Abschnitt „No recovery: ρ₁ = 0“. Ist dort eine Genesungsrate null, dann nimmt die Zahl der Immunen nur noch exponentiell ab. Ihr Rückfluss ist also insgesamt endlich, und die klassische Logarithmus-Funktion mit einem Zusatz genügt.
**Übertragbar ist das auf Fall 3 nur, wenn auch κ = 0 und ν = 0 ist.** Dann entstehen gar keine Immunen, und der Fall ist ohnehin einfach. Für κ > 0 genesen Menschen aus dem ersten Stadium und werden wieder empfänglich, der Rückfluss hört nie auf. Der Beweis in Abschnitt 4 benutzt die Idee nicht.

## 11. Änderungen nach der Prüfung

24.12.2026, nach `pruefungen/pr-219.md` (Pull Request 223). Alle sieben Befunde waren berechtigt, keiner betrifft ein Ergebnis.

- **Befund 1, 6 und 7:** `KURZ.md` berichtigt (Fall 2 nur „teilweise“, die Raten im Beispiel gelten nur für die Hälfte der Städte, Bedingung für „ohne Lücke“ genau gesagt).
- **Befund 2:** alle Stellen mit dem überholten Begleitsatz genannt (Abschnitt 1 und `KURZ.md`).
- **Befund 3:** 7c, Schritt 3, mit den Schranken aus Lean, Faktor 0,7 statt ½.
- **Befund 4:** Begründung in Abschnitt 5 ergänzt.
- **Befund 5:** 7b, die Welle ist instabil (Gleitkomma). `multiplier.py` ist neu.
- **Zwei Nachträge der Prüfsitzung:** Die drei Fälle überschneiden sich (Abschnitt 1, Zusatz in 7c mit zwei neuen Zahlenbeispielen), und in der Tabelle in Abschnitt 1 stand (M) in Zeile 2 nicht.

## 12. Änderungen nach dem zweiten Gegenlesen

25.12.2026, nach `pruefungen/gegenlesen-antigravity-umrechnung.md` (Pull Request 250, Antigravity, laut Justus mit Gemini 4 Helium, nur Abschnitt 1 bis 3). Es fand keinen Fehler im Ergebnis, aber kleine Lücken im Text. Nachgerechnet, alle berechtigt, in Abschnitt 2 und 3 ergänzt: die zweite Form von (M) gilt nicht für γ = 0, q < d_y fehlte, gemeint ist die Spalte von W^I, und x, a, J bleiben nur bis zum Messen in der neuen Größe gleich.

**Lean:** Unter η ≤ d_a und η ≤ d_y sind inzwischen in Lean ausgeführt (`../todesfaelle-lockern-lean/BEWEIS.md`, Prüfung in `pruefungen/pr-252.md`): die Umrechnung auf η = 0, das Aussterben bei R0 ≤ 1 (auch für γ = 0) und für R0 > 1 der Fall γ > 0 mit ν = 0, (I₁) oder (I₂⁺). Die Umrechnung ist dort etwas anders verteilt. **Nicht in Lean:** (M) allgemein, Bedingung (F) und γ = 0 bei R0 > 1.

Die Prüfung von Pull Request 252 fand außerdem, dass die zweite Form von (M) auch δ > 0 braucht. Beispiel: δ = 0, α = κ = γ = ν = 1, η = 2, d_a = d_y = 0 gibt f₁ = l₁ = ρ̂ = 1. In Abschnitt 2 ergänzt.
