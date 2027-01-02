# Gemischte Schutzdauern und Krankheitstote: Einpendeln bei R0 bis 3, wenn keine Gruppe im Mittel über achtmal so lange braucht wie der Durchschnitt

27.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, kein Lean. Teilergebnis zu Vermutung 8 in [V] = `../schutzverlauf-verstaerkung/SATZ.md`. Die ganze Vermutung hat seit dem 1.1.2027 einen Handbeweis ohne Schranke für R0 (`../schutzverlauf-mischungen-alle/SATZ.md`), dieser Text wird dafür nicht gebraucht. Neuheit nicht behauptet, Suche: `../../literatur/2026-12-27_schutzmischungen-neuheit.md`. [Q] = `../schutzverlauf-klasse/SATZ.md`, [C] = `../schutzverlauf-sirs/SATZ.md`. Kurzfassung: `BERICHT.md`.

**Zwei Fassungen.** Die erste (Stand `55f1e5a`: R0 ≤ 2 mit Λ = 8, 3/2 mit 20, 5/4 mit 50) hat eine andere Sitzung gelesen (`../../pruefungen/pr-396.md`: trägt). Diese zweite ist stärker und enthält die erste. Neu sind (3), (4), Lemma 4 bis 6 und die Zahlen in Satz 1. Auch sie hat eine andere Sitzung desselben KI-Modells gelesen, Stand `f56e645` (`../../pruefungen/pr-400.md`: trägt), aber kein Mathematiker. Modell, Folgerung 3 und Abschnitt 4 sind bis auf Zahlen und erläuternde Sätze unverändert. *Nachtrag 1.1.2027:* `ERWEITERUNG.md` enthält mit anderer Hilfsgröße eine Fassung bis R0 = 10. Sie ist in Lean bewiesen und geprüft (`../schutzverlauf-mischungen-lean/BEWEIS.md`), Satz 1 in dieser Datei nicht.

## 1. Modell und Aussage

Wie in [Q] 1, eine Bevölkerung: ζ ist die Zeit von der Ansteckung bis zur Rückkehr der Empfänglichkeit, P(t) = P(ζ > t), T = E ζ, S = 1 − P∗J, J = S·F, F = λ̄∗J, R0 = ∫λ̄.

**Klasse.** ζ = I + D, I exponentiell mit Mittel 1 (das legt die Zeiteinheit fest). Unabhängig davon wird eine Rate γ ∈ (0, ∞] nach einer Verteilung π gezogen, und D ist exponentiell mit Rate γ. γ = ∞ heißt D = 0. γ und I werden **nach jeder Ansteckung neu** gezogen, es sind keine festen Gruppen von Menschen. „Gruppe“ meint hier alle, die gerade dieselbe Rate gezogen haben. Für die Gruppe mit Rate γ ist die mittlere Dauer von Ansteckung und Schutz zusammen τ_γ = 1 + 1/γ, und T = ∫τ_γ dπ.

**Zusatzannahme (Λ).** Keine Gruppe hat eine mittlere Dauer τ_γ über Λ·T: Die längste ist höchstens das Λ-Fache des Durchschnitts.

> **Satz 1.** *Es gelte (Λ) mit einem der Paare*
>
> | R0 höchstens | 3 | 2 | 3/2 | 5/4 |
> |---|---|---|---|---|
> | Λ | 8 | 20 | 80 | 300 |
>
> *und R0 > 1. Dann läuft für jeden zulässigen Verlauf der Ansteckungskraft λ̄ (beschränkt, integrierbar, von beschränkter Schwankung, höchstens ein Vielfaches von P, siehe [Q] 1 und 4) jeder Start mit Infektion (wie in [Q] 4, „Start“) ins Gleichgewicht.*

> **Satz 2 (die Ungleichung).** *Sei J auf ganz ℝ definiert, 0 < c0 ≤ J ≤ C, c0 ≤ S = 1 − P∗J, ζ aus der Klasse, ρ = ⟨J⟩/⟨J/S⟩. Gilt 1/ρ ≤ 1 + X und (Λ) mit (X, Λ) = (2, 8), (1, 20), (1/2, 80) oder (1/4, 300), dann gilt (∗): ⟨J/S⟩·e^{⟨ln S⟩} ≥ ⟨J⟩, mit Gleichheit nur für konstantes S und J.*

**Folgerung 3 (Geburten, Todesfälle, lebenslanger Schutz, Krankheitstote).** Zustrom μ·1 an Empfänglichen, jeder stirbt mit Rate μ > 0, Ansteckung nach Anzahl (J = SF). Die ansteckende Zeit endet mit Rate c. Danach stirbt ein Anteil q an der Krankheit, ein Anteil w_∞ ist lebenslang geschützt, ein Anteil w_k ist mit Rate γ_k geschützt (q + w_∞ + Σw_k = 1). Dann gilt Satz 1 mit

```
Dauer τ_max = 1/(c+μ) + 1/μ  (falls q + w_∞ > 0) ,      Anteile dazu:  c(q+w_∞)/(c+μ) ,                       (1)
```

die übrigen Gruppen haben Rate γ_k + μ und Anteil c·w_k/(c+μ), und der Anteil μ/(c+μ) hat D = 0.

**Was (Λ) dann bedeutet.** T ist mindestens Anteil mal Dauer der längsten Gruppe. (Λ) gilt also sicher, wenn **mindestens der Anteil 1/Λ der Angesteckten in der Gruppe mit der längsten Dauer landet**: 1 von 8 bei R0 ≤ 3, 1 von 20 bei R0 ≤ 2, 1 von 80 bei R0 ≤ 1,5, 1 von 300 bei R0 ≤ 1,25. In (1) zählen dabei lebenslang Geschützte und Krankheitstote zusammen.

**Nicht erfasst:**

- R0 über 3,
- seltene Gruppen mit sehr langem Schutz (zum Beispiel nur 1 Prozent Krankheitstote, sonst kurzer Schutz, bei R0 = 2),
- **Mischungen ohne längste Gruppe** (Raten γ beliebig nahe bei 0): Sie erfüllen (Λ) für kein Λ und bleiben für jedes R0 > 1 offen. Mit Sterblichkeit kommt das nicht vor, dort sind alle Raten mindestens μ,
- Netze: Dort ist ρ_i = ⟨J_i⟩/⟨F_i⟩ nicht 1/R0. Satz 2 gilt je Stadt, solange 1/ρ_i ≤ 1 + X ist. Eine einfache Bedingung, die das sichert, habe ich nicht.

**Konstante Raten: dort ist mehr bekannt.** Bei gleich bleibender Ansteckungskraft während I folgt die Aussage samt Krankheitstoten für **jedes** R0 > 1 und ohne (Λ) aus dem Kriterium von Thieme und van den Driessche 1999 (Theorem 3.1), siehe auch Stech und Williams 1981 und [Q] Satz 5. Dass das Kriterium mit Geburten und Todesfällen alle Mischungen erfasst, ist seit dem 1.1.2027 an der frei zugänglichen Autorenfassung nachgesehen (Literaturbericht, Abschnitt 2). Satz 1 ist dort also schwächer als das Bekannte. Er betrifft den beliebigen Verlauf von λ̄. Unter anderen Bedingungen gibt es dazu Gripenberg 1981 und Enatsu, Nakata, Muroya 2012 (Einzelheiten im Literaturbericht).

*Sättigung:* Mit J = S·g(F) wie in [V] Abschnitt 3 und einer Bevölkerung ist ⟨J/S⟩ = ⟨g(F)⟩ ≤ g'(0)⟨F⟩, also 1/ρ ≤ g'(0)∫λ̄ = R0. Satz 2 greift also ebenso, und der Beweis von [V] Satz 7 geht damit für eine Bevölkerung durch (dort Voraussetzungen 2 bis 6).

## 2. Größen und eine Identität

⟨·⟩ ist der Mittelwert wie in [C]. Setze y = e^{−·}∗J, also y' = J − y, und

```
β = (1/ρ − 1)/T ,   y* = ρβ = (1−ρ)/T ,   v = y/y* ,   u_γ(t) = γ∫_0^∞ e^{−γa} v(t−a) da  (u_∞ = v) ,
u = ∫u_γ dπ ,   θ = ∫dπ/γ = T − 1 ,   G = ∫(u_γ − 1)/γ dπ ,   s = S/ρ .
```

(ρ < 1 wegen S < 1.) u_γ ist das gleitende Mittel von v über die Schutzdauer. Alle diese Größen sind positiv, und v und u_γ liegen zwischen festen positiven Schranken. Nach (Λ) ist 1/γ ≤ ΛT, also G beschränkt. Es gilt

```
u_γ' = γ(v − u_γ) ,   G' = v − u ,   S' = r − J mit r = y*·u ,   s = 1 + β(1 − v − G) .                   (2)
```

*Zur letzten Formel:* P(t) = ∫P(I + D_γ > t)dπ gibt P∗J = y + ∫(y*u_γ/γ)dπ = y*(v + G + T − 1), denn ∫dπ/γ = θ = T − 1. Also S = 1 − y*T + y*(1 − v − G), und 1 − y*T = ρ.

Sei a(x) = x − 1 − ln x und b(x) = x ln x − x + 1. Beide sind ≥ 0 und nur bei x = 1 null, b(x) = x·a(1/x), b ist konvex mit b' = ln x. Definiere

```
N = β∫ln u_γ·(v − u_γ)dπ + β∫(1/γ)(u_γ − 1)(v − u_γ)dπ − β·G·(v − u) .                                  (3)
```

**⟨N⟩ = 0.** Für γ < ∞ ist ln u_γ·(v − u_γ) = (1/γ)(u_γ ln u_γ − u_γ)' und (u_γ − 1)(v − u_γ) = (1/γ)((u_γ − 1)²/2)'. Für γ = ∞ ist beides 0. Und G(v − u) = (G²/2)'. (Fubini: 1/γ ≤ ΛT und alles beschränkt.)

> **Identität.** *Punktweise ist*
> ```
> ln s − u(1 − 1/s) − N = u(s−1)²/s − a(s) + β∫[ v·a(u_γ) + b(u_γ) ] dπ + β∫(1/γ)(u_γ − 1)² dπ  =: 𝓡 .    (4)
> ```

*Beweis.* Es ist v·a(w) + b(w) = (v−1)(w−1) − (v−w)ln w und (w−1)² = (v−1)(w−1) − (w−1)(v−w). Die beiden Integrale rechts sind mit β zusammen also β(v−1)(u−1+G) − N − βG(v−u). Weiter ist u(s−1)²/s − a(s) = ln s − u(1−1/s) − (1−u)(s−1), und nach (2) (1−u)(s−1) = β(1−u)(1−v) − β(1−u)G. Die rechte Seite ist also ln s − u(1−1/s) − N plus β mal

−(1−u)(1−v) + (1−u)G + (v−1)(u−1) + (v−1)G − G(v−u) = 0. ∎

**Satz 2 folgt aus 𝓡 ≥ 0.** Wie in [C] 4 hat (S − ρ ln S)' = (1 − ρ/S)(r − J) Mittelwert 0, und ⟨(1−ρ/S)J⟩ = ⟨J⟩ − ρ⟨J/S⟩ = 0. Also ⟨r(1−ρ/S)⟩ = 0, das heißt ⟨u(1−1/s)⟩ = 0. Mit (4) und ⟨N⟩ = 0 ist ⟨ln(S/ρ)⟩ = ⟨𝓡⟩. Ist 𝓡 ≥ 0, dann ist ⟨ln S⟩ ≥ ln ρ, und das ist (∗). Zu zeigen bleibt:

> **Lemma 4.** *Unter den Voraussetzungen von Satz 2 ist 𝓡 ≥ 0 zu jeder Zeit, und 𝓡 = 0 nur, wenn s = 1 und u_γ = 1 für π-fast alle γ ist.*

*Gleichheit in (∗):* Dann ist 𝓡 = 0 fast überall, also (Stetigkeit und Fubini) S = ρ konstant und u = 1, also J = r = y* konstant.

## 3. Beweis von Lemma 4

Sei X' = βT = 1/ρ − 1 ≤ X ≤ 2, L = −ln s und c = βv ≥ 0. Aus (2) folgt βG = 1 − s + β − c, und βθ = X' − β. Benutzt werden

- **Jensen:** ∫a(u_γ)dπ ≥ a(u), ∫b(u_γ)dπ ≥ b(u).
- **Cauchy-Schwarz:** β∫(1/γ)(u_γ−1)²dπ ≥ βG²/θ = (βG)²/(X' − β), falls θ > 0. Ist θ = 0, dann ist G = 0 und X' = β.
- **Tangente:** a(w) ≥ L − w(1−s)/s für alle w > 0 (Tangente bei w = s).
- **(Λ):** 1/γ ≤ ΛT − 1, also G + θ = ∫u_γ/γ dπ ≤ (ΛT − 1)u.

### Fall A: 0 < s < 1

Sei d = 1 − s ∈ (0, 1) und **x = d − c ≤ d**. Dann ist βG = x + β, und −a(s) = d − L.

**x ≤ 0:** Es ist c ≥ d. Lass alles mit b und (u_γ−1)² weg: 𝓡 ≥ u d²/s + d·a(u) + d − L ≥ dL + d − L = d − sL = b(s) > 0, mit der Tangente bei s.

**0 < x ≤ d:** Dann ist G > 0, also θ > 0 und β < X'. Cauchy-Schwarz gibt (x+β)²/(X'−β) ≥ x²/X'. Aus (Λ) folgt β(G+θ) = X' + x ≤ (ΛX' − β)u, also u ≥ (1 + x/X')/Λ. Beide Schranken werden kleiner, wenn man X' durch X ersetzt. Mit der Tangente für c·a(u) = (d−x)a(u) ist

```
𝓡 ≥ u d²/s + (d−x)(L − u d/s) + d − L + x²/X = u·x·d/s + b(s) − xL + x²/X
  ≥ b(s) − xL + x²/X + (1+x/X)·x·d/(Λs) .                                                                 (6)
```

s-mal die letzte Zeile ist, wegen sL = d − b(s), genau

```
P(d,x) = (1−d+x)·b(1−d) + (1−d)·x²/X − x·d·(1 − (1+x/X)/Λ) .                                              (7)
```

> **Lemma 5.** *P(d,x) > 0 für 0 < x ≤ d < 1 und (X, Λ) = (2, 8), (1, 20), (1/2, 80), (1/4, 300).*

*Beweis (exakte Rechnung mit Brüchen, `lemma_check.py`).* b(1−d) = Σ_{n≥2} d^n/(n(n−1)) ist mindestens jede Teilsumme. Mit x = f·d ist P also mindestens d² mal ein Polynom q(d, f) mit rationalen Koeffizienten. [0,1]² wird in höchstens 19 Rechtecke geteilt. Auf jedem sind alle Bernstein-Koeffizienten von q ≥ 0, und auf keiner Kante sind alle null. Also ist q > 0 bis auf höchstens Ecken. Die einzige Ecke mit Wert 0 ist d = 1, f = 0, und die gehört nicht zum Bereich. ∎

### Fall B: s > 1

Sei q = s − 1 > 0. Wegen S ≤ 1 ist s ≤ 1/ρ, also q ≤ X' ≤ 2. (Λ) wird hier nicht gebraucht. Es ist −βG = q − β + c und a(s) = q − ln s. Das Minimum von u q²/s + βb(u) über u > 0 ist β(1 − e^{−q²/(βs)}). Also, wenn man c·a(u) ≥ 0 weglässt,

```
𝓡 ≥ β(1 − e^{−q²/(βs)}) + β∫(1/γ)(u_γ−1)²dπ − (q − ln s) .                                               (8)
```

> **Lemma 6.** *Für 0 < q ≤ 2, 0 < k ≤ 1 und E = q/(k(1+q)) ist*
> ```
> k(1 − e^{−E})/q + (1−k)²/(2−kq) > (q − ln(1+q))/q² ,
> ```
> *wobei der zweite Summand für k = 1 als 0 zu lesen ist.*

**β ≥ q:** β(1 − e^{−q²/(βs)}) wächst in β, ist also mindestens q(1 − e^{−q/s}). Lemma 6 mit k = 1 gibt 𝓡 > 0.

**β < q:** Dann ist −βG ≥ q − β > 0, also θ > 0, und das Integral ist mindestens (q−β)²/(X'−β) ≥ (q−β)²/(2−β). Mit k = β/q ist (8) mindestens q² mal die Differenz der beiden Seiten in Lemma 6. Also 𝓡 > 0.

*Beweis von Lemma 6.* e^E ≥ 1 + E + E²/2 gibt 1 − e^{−E} ≥ 1 − 1/(1+E+E²/2). Und ln(1+q) ≥ 3q(2+q)/(6+6q+q²), denn bei q = 0 sind beide 0, und die Ableitung der Differenz ist q⁴/((1+q)(6+6q+q²)²). Die rechte Seite ist also höchstens (3+q)/(6+6q+q²). *Fall (k, q) = (1, 2):* E = 2/3, links mindestens (8/17)/2 = 4/17, rechts höchstens 5/22, und 4·22 > 5·17. *Sonst* ist 2 − kq > 0. Nach Malnehmen mit den positiven Nennern bleibt eine Polynomungleichung in (q, k) auf [0,2]×[0,1]. Alle Bernstein-Koeffizienten sind ≥ 0, und auf keiner Kante sind alle null (`lemma_check.py`). Der Wert 0 kommt nur in den Ecken (q, k) = (0, 0) und (2, 1) vor. ∎

### Fall C: s = 1

𝓡 = β∫[v·a(u_γ) + b(u_γ)]dπ + β∫(1/γ)(u_γ−1)²dπ ≥ 0, und 0 nur, wenn b(u_γ) = 0, also u_γ = 1 für π-fast alle γ ist. ∎

## 4. Von der Ungleichung zum Einpendeln

**Satz 1.** Bei einer Bevölkerung ist J/S = F und ⟨F⟩ = R0⟨J⟩, also ρ = 1/R0. Auf den Grenzverläufen sind J und S nach unten durch positive Konstanten beschränkt ([Q] 4). Satz 2 gibt ⟨ln S⟩ ≥ −ln R0, [Q] (3) gibt ⟨ln S⟩ ≤ −ln R0. Also Gleichheit, S und J sind konstant, und jedes invariante Maß sitzt auf dem Gleichgewicht. Der letzte Schritt in [Q] 5 braucht nur Re P̂(iω) ≥ 0 ([Q] Satz 4). Das gilt hier: Für jede Gruppe ist Re P̂_γ(iω) = E sin(ωζ_γ)/ω = (1 + 1/γ)/((1+ω²)(1+ω²/γ²)) > 0, und P̂ ist das Mittel über π. ∎

**Folgerung 3.** Sei M der Fehlbestand durch Krankheitstote, also N = 1 − M die Zahl der Lebenden. Aus N' = μ − μN − cq·y folgt M' = cq·y − μM. Der Fehlbestand verhält sich also wie eine Gruppe, in die der Anteil q der Genesenden eintritt und die sie mit Rate μ verlässt, genau wie die lebenslang Geschützten (z_∞' = cw_∞y − μz_∞). Weiter ist y' = J − (c+μ)y, z_k' = cw_ky − (γ_k+μ)z_k und S = 1 − y − Σz_k − z_∞ − M. Das ist S = 1 − P∗J bis auf Anfangsterme, die wie e^{−μt} abklingen, mit ζ = I + D: I hat Rate c + μ, danach gelten die Anteile und Raten aus (1). Wer in der ansteckenden Zeit natürlich stirbt, wird sofort durch einen Neugeborenen ersetzt (D = 0). In der Zeiteinheit 1/(c+μ) ist das die Klasse aus Abschnitt 1. λ̄ rechnet Tod und Genesung ein, bleibt also unter einem Vielfachen von e^{−(c+μ)t} ≤ P(t). Ist N(0) ≠ 1, gilt das zu [C] Folgerung 3 (iii) Gesagte, der Start ist wie dort. ∎

**Beispiele** (Lebenserwartung 75 Jahre, ansteckend im Mittel eine Woche, sonst Schutz im Mittel ein Jahr):

| Gruppe mit längster Dauer | längste Dauer / Durchschnitt | Satz 1 gilt für |
|---|---|---|
| 20 % lebenslang geschützt | 4,7 | R0 ≤ 3 |
| 5 % lebenslang geschützt | 16 | R0 ≤ 2 |
| 2 % sterben an der Krankheit | 30 | R0 ≤ 1,5 |
| 0,5 % sterben an der Krankheit | 55 | R0 ≤ 1,5 |

Keines davon ist durch [C] oder [Q] Satz 1 erfasst: Dort müsste die ansteckende Zeit lang sein ([C] Beispiel 3) oder das Risiko, den Schutz zu verlieren, von Anfang an fallen.

## 5. Wie weit reicht dieser Weg?

- **Was gegenüber der ersten Fassung neu ist.** Dort stand in (3) überall ln u_γ, mit Gewicht 1 + 1/γ. Hier steht beim Anteil 1/γ stattdessen u_γ − 1. In (4) wird dadurch aus (1/γ)(v·a + b) der Term (1/γ)(u_γ−1)², der nahe am Gleichgewicht doppelt so groß ist wie b und nicht von v abhängt.
- **Λ ist fast ausgereizt.** Mit dieser Größe N trägt der Weg nach der Rechnung (`reach.py`, Raster) bis etwa Λ = 8,5 bei R0 = 3, 24 bei R0 = 2, 84 bei R0 = 1,5.
- **Über R0 = 3 hinaus** (berichtigt am 1.1.2027): Mit genau dieser Größe endet der Weg bei R0 ≈ 3,76, die Zahl zu R0 = 4 in `results/reach.txt` ist zu günstig (Raster). Mit einem Vorfaktor vor dem Anteil mit ln u_γ reicht er nach der Rechnung bis R0 = 10, mit kleinerem Λ. Nicht bewiesen, siehe `VORPRUEFUNG.md`.
- **Die Hürde bei seltenen Gruppen mit sehr langem Schutz:** Fast alle sind in dieser Gruppe, kaum jemand ist infiziert, S ist winzig. Dann ist −ln s in (4) groß, und nichts gleicht es aus. Weitere Versuche: `../../versuche/schutzverlauf-mischungen.md`.

## 6. Rechnungen (`sh run_all.sh`, etwa acht Minuten Rechenzeit, auf vier Kernen drei)

Nur `lemma_check.py` gehört zum Beweis, es rechnet exakt. Alles andere ist Gleitkomma und nur Hinweis.

| Datei | Was | Ergebnis |
|---|---|---|
| `lemma_check.py` | Lemma 5 und 6 | bewiesen. Kontrollen: mit Λ = 9, 26, 90 und für q bis 4 schlägt die Prüfung wie erwartet fehl |
| `check.py` | (4) an Zufallspunkten, 𝓡 ≥ 0 für alle vier Paare an Zufallspunkten, ⟨ln s⟩ = ⟨𝓡⟩ an zufälligen periodischen Verläufen | keine Abweichung, keine Verletzung. Kontrolle mit Λ = 500: 𝓡 wird negativ |
| `reach.py` | Reichweite von (4) | siehe Abschnitt 5 |
| `mixsearch.py` | Suche nach Verletzungen von (∗) ohne (Λ) und mit R0 weit über 3, auch kurze Perioden | keine in 5 000 Fällen. Wenig empfindlich: Im falschen Kontrollfall findet sie nur 80 von 2 500 |
| `focus.py` | gezielte Suche: kleine Gruppe mit sehr langem Schutz, alle anderen fast sofort wieder empfänglich, F bis 10 000 | keine Verletzung. Eine Scheinverletzung auf dem groben Gitter verschwindet beim Nachrechnen mit der Differentialgleichung |
| `extend_check.py` | Wege über R0 = 3 hinaus (`VORPRUEFUNG.md`), nicht Teil des Beweises | hält bis R0 = 10 mit kleinerem Λ, Kontrollen schlagen fehl |
| `slow_limit.py` | Grenzfall: seltene Gruppe mit sehr langem Schutz, sehr langsame Wellen | keine Verletzung |

## 7. Schwache Stellen

1. Lemma 5 und 6 hängen an Rechnungen mit dem Computer. Der Prüfer hat beide mit einem eigenen, anders gebauten Programm streng bestätigt (`../../pruefungen/pr-400.md`, Abschnitt 3).
2. Fall A: die Schranke u ≥ (1 + x/X')/Λ und das Ersetzen von X' durch X.
3. Fall B: die Aufteilung nach β und das Vorzeichen −βG = q − β + c.
4. Satz 1 stützt sich ganz auf [Q] 4 und 5, Folgerung 3 zusätzlich auf [C] Folgerung 3.
5. Die Literatursuche hat Lücken (Abschnitt 6 dort), Thieme und van den Driessche 1999 ist an der Autorenfassung nachgesehen, nicht am gedruckten Aufsatz, und der Beweis dort ist nicht nachgeprüft.
