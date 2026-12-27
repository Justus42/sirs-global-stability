# Gemischte Schutzdauern und Krankheitstote: Einpendeln bei R0 bis 2

27.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, kein Lean, noch von niemandem gelesen. Neuheit nicht behauptet und nicht gesucht. Teilergebnis zu Vermutung 8 in [V] = `../schutzverlauf-verstaerkung/SATZ.md`. [Q] = `../schutzverlauf-klasse/SATZ.md`, [C] = `../schutzverlauf-sirs/SATZ.md`. Kurzfassung: `BERICHT.md`.

## 1. Modell und Aussage

Wie in [Q] 1, eine Bevölkerung: ζ ist die Zeit von der Ansteckung bis zur Rückkehr der Empfänglichkeit, P(t) = P(ζ > t), T = E ζ, S = 1 − P∗J, J = S·F, F = λ̄∗J, R0 = ∫λ̄.

**Klasse.** ζ = I + D, I exponentiell mit Mittel 1 (das legt die Zeiteinheit fest). Unabhängig davon wird eine Rate γ ∈ (0, ∞] nach einer Verteilung π gezogen, und D ist exponentiell mit Rate γ. γ = ∞ heißt D = 0. Für die Gruppe mit Rate γ ist die mittlere Dauer von Ansteckung und Schutz zusammen τ_γ = 1 + 1/γ, und T = ∫τ_γ dπ.

**Zusatzannahme (Λ).** Keine Gruppe hat eine mittlere Dauer τ_γ über Λ·T: Die längste ist höchstens das Λ-Fache des Durchschnitts.

> **Satz 1.** *Es gelte (Λ) mit einem der Paare*
>
> | R0 höchstens | 2 | 3/2 | 5/4 |
> |---|---|---|---|
> | Λ | 8 | 20 | 50 |
>
> *und R0 > 1. Dann läuft für jeden zulässigen Verlauf der Ansteckungskraft λ̄ jeder Start mit Infektion (wie in [Q] 4, „Start“) ins Gleichgewicht.*

> **Satz 2 (die Ungleichung).** *Sei J auf ganz ℝ definiert, 0 < c0 ≤ J ≤ C, c0 ≤ S = 1 − P∗J, ζ aus der Klasse, ρ = ⟨J⟩/⟨J/S⟩. Gilt 1/ρ ≤ 1 + X und (Λ) mit (X, Λ) = (1, 8), (1/2, 20) oder (1/4, 50), dann gilt (∗): ⟨J/S⟩·e^{⟨ln S⟩} ≥ ⟨J⟩, mit Gleichheit nur für konstantes S und J.*

**Folgerung 3 (Geburten, Todesfälle, lebenslanger Schutz, Krankheitstote).** Zustrom μ·1 an Empfänglichen, jeder stirbt mit Rate μ > 0, Ansteckung nach Anzahl (J = SF). Die ansteckende Zeit endet mit Rate c. Danach stirbt ein Anteil q an der Krankheit, ein Anteil w_∞ ist lebenslang geschützt, ein Anteil w_k ist mit Rate γ_k geschützt (q + w_∞ + Σw_k = 1). Dann gilt Satz 1 mit

```
Dauer τ_max = 1/(c+μ) + 1/μ  (falls q + w_∞ > 0) ,      Anteile dazu:  c(q+w_∞)/(c+μ) ,                       (1)
```

die übrigen Gruppen haben Rate γ_k + μ und Anteil c·w_k/(c+μ), und der Anteil μ/(c+μ) hat D = 0.

**Was (Λ) dann bedeutet.** T ist mindestens Anteil mal Dauer der längsten Gruppe. (Λ) gilt also sicher, wenn **mindestens der Anteil 1/Λ der Angesteckten in der Gruppe mit der längsten Dauer landet**: 1 von 8 bei R0 ≤ 2, 1 von 20 bei R0 ≤ 1,5, 1 von 50 bei R0 ≤ 1,25. In (1) zählen dabei lebenslang Geschützte und Krankheitstote zusammen.

**Nicht erfasst:** R0 über 2, seltene Gruppen mit sehr langem Schutz (zum Beispiel nur 1 Prozent Krankheitstote, sonst kurzer Schutz, bei R0 = 2), und Netze: Dort ist ρ_i = ⟨J_i⟩/⟨F_i⟩ nicht 1/R0. Satz 2 gilt je Stadt, solange 1/ρ_i ≤ 1 + X ist. Eine einfache Bedingung, die das sichert, habe ich nicht.

*Sättigung:* Mit J = S·g(F) wie in [V] Abschnitt 3 und einer Bevölkerung ist ⟨J/S⟩ = ⟨g(F)⟩ ≤ g'(0)⟨F⟩, also 1/ρ ≤ g'(0)∫λ̄ = R0. Satz 2 greift also ebenso, und der Beweis von [V] Satz 7 geht damit für eine Bevölkerung durch (dort Voraussetzungen 2 bis 6).

## 2. Größen und eine Identität

⟨·⟩ ist der Mittelwert wie in [C]. Setze y = e^{−·}∗J, also y' = J − y, und

```
β = (1/ρ − 1)/T ,   y* = ρβ = (1−ρ)/T ,   v = y/y* ,   u_γ(t) = γ∫_0^∞ e^{−γa} v(t−a) da  (u_∞ = v) ,
u = ∫u_γ dπ ,   G = ∫(u_γ − 1)/γ dπ ,   s = S/ρ .
```

(ρ < 1 wegen S < 1.) u_γ ist das gleitende Mittel von v über die Schutzdauer. Alle diese Größen sind positiv, und v und u_γ liegen zwischen festen positiven Schranken. Nach (Λ) ist 1/γ ≤ ΛT, also G beschränkt. Es gilt

```
u_γ' = γ(v − u_γ) ,   G' = v − u ,   S' = r − J mit r = y*·u ,   s = 1 + β(1 − v − G) .                   (2)
```

*Zur letzten Formel:* P(t) = ∫P(I + D_γ > t)dπ gibt P∗J = y + ∫(y*u_γ/γ)dπ = y*(v + G + T − 1), denn ∫dπ/γ = T − 1. Also S = 1 − y*T + y*(1 − v − G), und 1 − y*T = ρ.

Sei a(x) = x − 1 − ln x und b(x) = x ln x − x + 1. Beide sind ≥ 0 und nur bei x = 1 null, b(x) = x·a(1/x), b ist konvex mit b' = ln x. Definiere

```
N = β∫τ_γ ln u_γ·(v − u_γ)dπ − β·G·(v − u) .                                                            (3)
```

**⟨N⟩ = 0.** Für γ < ∞ ist ln u_γ·(v − u_γ) = (1/γ)(u_γ ln u_γ − u_γ)', für γ = ∞ ist es 0, und G(v − u) = (G²/2)'. (Fubini: τ_γ/γ ≤ (ΛT)² und alles beschränkt.)

> **Identität.** *Punktweise ist*
> ```
> ln s − u(1 − 1/s) − N = u(s−1)²/s − a(s) + β∫τ_γ [ v·a(u_γ) + b(u_γ) ] dπ  =: 𝓡 .                      (4)
> ```

*Beweis.* v·a(x) + b(x) = (v−1)(x−1) − (v−x)ln x und ∫τ_γ(u_γ − 1)dπ = (u − 1) + G. Also ist das Integral rechts, mit β, gleich β(v−1)(u−1+G) − β∫τ_γ ln u_γ(v−u_γ)dπ. Weiter ist u(s−1)²/s − a(s) = ln s − u(1−1/s) − (1−u)(s−1), und nach (2) (1−u)(s−1) = β(1−u)(1−v) − β(1−u)G. Zusammen ist die rechte Seite

ln s − u(1−1/s) − β∫τ_γ ln u_γ(v−u_γ)dπ + β·[ −(1−u)(1−v) + (1−u)G + (v−1)(u−1) + (v−1)G ],

und die eckige Klammer ist G(v − u). ∎

**Satz 2 folgt aus 𝓡 ≥ 0.** Wie in [C] 4 hat (S − ρ ln S)' = (1 − ρ/S)(r − J) Mittelwert 0, und ⟨(1−ρ/S)J⟩ = ⟨J⟩ − ρ⟨J/S⟩ = 0. Also ⟨r(1−ρ/S)⟩ = 0, das heißt ⟨u(1−1/s)⟩ = 0. Mit (4) und ⟨N⟩ = 0 ist ⟨ln(S/ρ)⟩ = ⟨𝓡⟩. Ist 𝓡 ≥ 0, dann ist ⟨ln S⟩ ≥ ln ρ, und das ist (∗). Zu zeigen bleibt:

> **Lemma 4.** *Unter den Voraussetzungen von Satz 2 ist 𝓡 ≥ 0 zu jeder Zeit, und 𝓡 = 0 nur, wenn s = 1 und u_γ = 1 für π-fast alle γ ist.*

*Gleichheit in (∗):* Dann ist 𝓡 = 0 fast überall, also (Stetigkeit und Fubini) S = ρ konstant und u = 1, also J = r = y* konstant.

## 3. Beweis von Lemma 4

Sei X' = βT = 1/ρ − 1 ≤ X ≤ 1, L = −ln s, M = ∫τ_γu_γdπ = T + (u−1) + G und **x = β(M − T)**. Aus (2) folgt

```
βv = (1 − s) − x + βu ,      M/T = 1 + x/X' .                                                             (5)
```

Benutzt werden

- **Jensen:** ∫a(u_γ)dπ ≥ a(u), β∫τ_γ b(u_γ)dπ ≥ βT·b(M/T) = X'b(1 + x/X').
- **Tangenten:** a(w) ≥ L − w(1−s)/s für alle w > 0 (Tangente bei w = s), b(w) ≥ (1−w)ln s − e(s) mit e(s) = ln s − 1 + 1/s = a(1/s) (Tangente bei w = 1/s).
- **(Λ):** M ≤ ΛT·u, also **u ≥ (1 + x/X')/Λ**.
- **Monotonie in X':** X' ↦ X'b(1+x/X') fällt, denn die Ableitung ist ln(1+x/X') − x/X' ≤ 0. Für x ≥ 0 darf man X' also in beiden Ausdrücken durch X ersetzen: X'b(1+x/X') ≥ X b(1+x/X) und u ≥ (1+x/X)/Λ.

### Fall A: 0 < s < 1

Sei d = 1 − s ∈ (0, 1). Wegen τ_γ ≥ 1 ist ∫τ_γa(u_γ)dπ ≥ a(u), und −a(s) = d − L.

**x ≤ 0:** Nach (5) ist βv ≥ d. Also 𝓡 ≥ u d²/s + d·a(u) + d − L ≥ dL + d − L = d − sL = b(s) > 0, mit der Tangente bei s.

**0 < x ≤ d:** βv ≥ d − x ≥ 0. Mit derselben Tangente ist 𝓡 ≥ u d²/s + (d−x)(L − u d/s) + d − L + X b(1+x/X) = u·x d/s + b(s) − xL + X b(1+x/X), und mit der Schranke für u

```
𝓡 ≥ b(s) − xL + X·b(1+x/X) + (1+x/X)·x·d/(Λs) .                                                          (6)
```

s-mal die rechte Seite ist, wegen sL = d − b(s), genau

```
P(d,x) = (1−d+x)·b(1−d) + (1−d)·X·b(1+x/X) − x·d·(1 − (1+x/X)/Λ) .                                        (7)
```

> **Lemma 5.** *P(d,x) > 0 für 0 < x ≤ d < 1 und (X, Λ) = (1, 8), (1/2, 20), (1/4, 50).*

*Beweis (exakte Rechnung mit Brüchen, `lemma_check.py`).* b(1−d) = Σ_{n≥2} d^n/(n(n−1)) ist mindestens jede Teilsumme. b(1+r) ≥ r²/(2(1+r/3)) für r ≥ 0 (Bernsteins Ungleichung: Die Differenz und ihre Ableitung sind bei 0 null, die zweite Ableitung ist 1/(1+r) − 1/(1+r/3)³ ≥ 0, weil (1+r/3)³ ≥ 1+r). Mit x = f·d und nach Malnehmen mit 1 + x/(3X) > 0 ist P mindestens d² mal ein Polynom q(d, f) mit rationalen Koeffizienten. Alle Bernstein-Koeffizienten von q sind ≥ 0, für X = 1 auf dem ganzen Quadrat [0,1]², sonst auf vier Teilquadraten, und auf keiner Kante sind alle null. Also ist q > 0 bis auf höchstens Ecken. Die einzige Ecke mit Wert 0 ist d = 1, f = 0, und die gehört nicht zum Bereich. ∎

**x > d:** Lass den Term mit βv ≥ 0 weg: 𝓡 ≥ u d²/s + d − L + X b(1+x/X) mit u ≥ (1+x/X)/Λ. Beides wächst in x, also ist das größer als der Wert bei x = d. Der ist die rechte Seite von (6) bei x = d, denn b(s) − dL = d − L. Nach Lemma 5 ist er > 0.

### Fall B: s > 1

Sei q = s − 1 > 0. Wegen S ≤ 1 ist s ≤ 1/ρ, also q ≤ X' ≤ 1 < s. Lass v·a(u_γ) ≥ 0 weg und zerlege τ_γ = 1 + 1/γ:

```
𝓡 ≥ u q²/s + β·b(u) + β∫b(u_γ)/γ dπ − (q − ln s) .                                                        (8)
```

Das Minimum von u q²/s + βb(u) über u > 0 ist β(1 − e^{−E}) mit E = q²/(βs).

**(i) E ≥ ln s.** Mit der Tangente an b bei 1/s und −βG = q − β + βv ≥ q − β aus (2) ist
β∫b(u_γ)/γ dπ ≥ −βG ln s − β(T−1)e(s) ≥ (q−β)ln s − (X'−β)e(s). Einsetzen, mit (q+1)ln s − q = b(s) = s·e(s) und e(s) − ln s = 1/s − 1:

```
𝓡 ≥ (s − X')·e(s) + β(1/s − e^{−E}) ≥ (s − X')·e(s) > 0 .
```

**(ii) E < ln s,** also β > β0 := q²/(s ln s). Lass das Integral in (8) weg. β(1 − e^{−q²/(βs)}) wächst in β, also

```
𝓡 > β0(1 − 1/s) − (q − ln s) = q³/(s² ln s) − (q − ln s) .
```

Das ist ≥ 0, wenn ln s·(q − ln s) ≤ q³/s² ist. Für 0 < q ≤ 1 ist ln s ≥ 2q/(2+q) ≥ q/2, und ℓ(q−ℓ) fällt für ℓ ≥ q/2. Also ist die linke Seite höchstens 2q³/(2+q)², und 2(1+q)² ≤ (2+q)² gilt wegen q² ≤ 2. ∎

### Fall C: s = 1

𝓡 = β∫τ_γ[v·a(u_γ) + b(u_γ)]dπ ≥ 0, und 0 nur, wenn b(u_γ) = 0, also u_γ = 1 für π-fast alle γ ist. ∎

## 4. Von der Ungleichung zum Einpendeln

**Satz 1.** Bei einer Bevölkerung ist J/S = F und ⟨F⟩ = R0⟨J⟩, also ρ = 1/R0. Auf den Grenzverläufen sind J und S nach unten durch positive Konstanten beschränkt ([Q] 4). Satz 2 gibt ⟨ln S⟩ ≥ −ln R0, [Q] (3) gibt ⟨ln S⟩ ≤ −ln R0. Also Gleichheit, S und J sind konstant, und jedes invariante Maß sitzt auf dem Gleichgewicht. Der letzte Schritt in [Q] 5 braucht nur Re P̂(iω) ≥ 0 ([Q] Satz 4). Das gilt hier: Für jede Gruppe ist Re P̂_γ(iω) = E sin(ωζ_γ)/ω = (1 + 1/γ)/((1+ω²)(1+ω²/γ²)) > 0, und P̂ ist das Mittel über π. ∎

**Folgerung 3.** Sei M der Fehlbestand durch Krankheitstote, also N = 1 − M die Zahl der Lebenden. Aus N' = μ − μN − cq·y folgt M' = cq·y − μM. Der Fehlbestand verhält sich also wie eine Gruppe, in die der Anteil q der Genesenden eintritt und die sie mit Rate μ verlässt, genau wie die lebenslang Geschützten (z_∞' = cw_∞y − μz_∞). Weiter ist y' = J − (c+μ)y, z_k' = cw_ky − (γ_k+μ)z_k und S = 1 − y − Σz_k − z_∞ − M. Das ist S = 1 − P∗J bis auf Anfangsterme, die wie e^{−μt} abklingen, mit ζ = I + D: I hat Rate c + μ, danach gelten die Anteile und Raten aus (1). Wer in der ansteckenden Zeit natürlich stirbt, wird sofort durch einen Neugeborenen ersetzt (D = 0). In der Zeiteinheit 1/(c+μ) ist das die Klasse aus Abschnitt 1. λ̄ rechnet Tod und Genesung ein, bleibt also unter einem Vielfachen von e^{−(c+μ)t} ≤ P(t). Ist N(0) ≠ 1, gilt das zu [C] Folgerung 3 (iii) Gesagte, der Start ist wie dort. ∎

**Beispiele** (Lebenserwartung 75 Jahre, ansteckend im Mittel eine Woche, sonst Schutz im Mittel ein Jahr):

| Gruppe mit längster Dauer | längste Dauer / Durchschnitt | Satz 1 gilt für |
|---|---|---|
| 20 % lebenslang geschützt | 4,7 | R0 ≤ 2 |
| 5 % lebenslang geschützt | 16 | R0 ≤ 1,5 |
| 2 % sterben an der Krankheit | 30 | R0 ≤ 1,25 |
| 0,5 % sterben an der Krankheit | 55 | nicht erfasst |

Keines davon ist durch [C] oder [Q] Satz 1 erfasst: Dort müsste die ansteckende Zeit lang sein ([C] Beispiel 3) oder das Risiko, den Schutz zu verlieren, von Anfang an fallen.

## 5. Warum nicht weiter

- **Λ ist für diesen Beweis fast ausgereizt.** (6) wird bei R0 = 2 für Λ über etwa 8,7 negativ (Gleitkomma).
- **Mehr R0 geht mit dieser Hilfsfunktion nur wenig.** Multipliziert man N mit einem Faktor κ, bleibt nur κ = 1 übrig (`kappa_range.py`, Raster). Damit scheint noch R0 ≤ 2,5 mit Λ = 5, R0 ≤ 3 mit Λ = 4 und R0 ≤ 4 mit Λ = 2 zu gehen, ab R0 = 5 nichts mehr. Das ist nicht bewiesen. In Fall B braucht man dafür (Λ) zusätzlich.
- **Für großes R0 ist eine andere Hilfsfunktion nötig.** Weitere Versuche: `../../versuche/schutzverlauf-mischungen.md`.

## 6. Rechnungen (`sh run_all.sh`, etwa sieben Minuten Rechenzeit, auf vier Kernen zwei)

Nur `lemma_check.py` gehört zum Beweis, es rechnet exakt. Alles andere ist Gleitkomma und nur Hinweis.

| Datei | Was | Ergebnis |
|---|---|---|
| `lemma_check.py` | Lemma 5 | alle drei Paare bewiesen. Kontrolle: mit Λ = 9, 24, 75 schlägt die Prüfung wie erwartet fehl |
| `check.py` | (4) an Zufallspunkten, 𝓡 ≥ 0 an etwa 6 Millionen Punkten, ⟨ln s⟩ = ⟨𝓡⟩ an zufälligen periodischen Verläufen | keine Abweichung, keine Verletzung. Kontrolle mit Λ = 500: 𝓡 wird negativ |
| `kappa_range.py` | Reichweite der Hilfsfunktion | siehe Abschnitt 5 |
| `mixsearch.py` | Suche nach Verletzungen von (∗) ohne (Λ) und mit R0 weit über 2, auch kurze Perioden | siehe `BERICHT.md` |
| `focus.py` | gezielte Suche: kleine Gruppe mit sehr langem Schutz, alle anderen fast sofort wieder empfänglich, F bis 10 000 | keine Verletzung. Eine Scheinverletzung auf dem groben Gitter verschwindet beim Nachrechnen mit der Differentialgleichung |
| `slow_limit.py` | Grenzfall: seltene Gruppe mit sehr langem Schutz, sehr langsame Wellen | keine Verletzung |

## 7. Schwache Stellen

1. Lemma 5 hängt an einem Programm des Verfassers. Ein zweites, unabhängiges fehlt.
2. Fall B (i): Vorzeichen von −βG = q − β + βv und die Zusammenfassung.
3. Satz 1 stützt sich ganz auf [Q] 4 und 5, Folgerung 3 zusätzlich auf [C] Folgerung 3.
4. Literatur zu Mischungen und Krankheitstoten bei beliebigem λ̄ wurde für dieses Teilergebnis nicht gesucht.
