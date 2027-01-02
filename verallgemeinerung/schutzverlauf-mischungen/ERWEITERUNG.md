# Erweiterung von Satz 1 auf R0 bis 10

*Nachtrag 1.1.2027:* Ohne Schranke für R0 und ohne (Λ') geht es mit anderen Hilfsgrößen und ohne Rechnerhilfe, `../schutzverlauf-mischungen-alle/SATZ.md`.

1.1.2027, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis. Satz 4 samt Folgerung 3 ist auch in Lean bewiesen und **geprüft** (`../schutzverlauf-mischungen-lean/BEWEIS.md`). „Behauptet“ bleibt, was nur hier steht, also Satz 5 und die Bemerkungen. Gelesen von einer anderen Sitzung desselben KI-Modells, Stand `d44c9c8` (`../../pruefungen/pr-427.md`: trägt, danach nur Textänderungen), aber von keinem Mathematiker. Modell, Bezeichnungen und alles nicht neu Erklärte wie in `SATZ.md`. Neuheit nicht behauptet.

## 1. Aussage

> **Satz 4.** *Es sei 1 < R0 ≤ 10, und für jede Gruppe gelte*
> ```
> (τ_γ/T − 1)·(R0 − 1) ≤ 9 ,     also τ_γ ≤ Λ·T mit Λ = 1 + 9/(R0−1) .                                (Λ')
> ```
> *Dann läuft für jeden zulässigen Verlauf λ̄ jeder Start mit Infektion ins Gleichgewicht. Folgerung 3 aus `SATZ.md` (Geburten, Todesfälle, lebenslanger Schutz, Krankheitstote) gilt ebenso mit (Λ').*

> **Satz 5 (die Ungleichung).** *J, S, ζ, ρ wie in Satz 2. Ist 1/ρ ≤ 10 und gilt (Λ') mit 1/ρ statt R0, dann gilt (∗), mit Gleichheit nur für konstantes S und J.*

(Λ') ist sicher erfüllt, wenn mindestens der Anteil **(R0−1)/(R0+8)** der Angesteckten in der Gruppe mit der längsten Dauer landet, denn T ≥ Anteil·τ_max:

| R0 | 1,25 | 1,5 | 2 | 3 | 4 | 5 | 7 | 10 |
|---|---|---|---|---|---|---|---|---|
| Mindestanteil nach Satz 4 | 2,7 % | 5,3 % | 10 % | 18 % | 25 % | 31 % | 40 % | 50 % |
| zum Vergleich Satz 1 | 0,33 % | 1,25 % | 5 % | 12,5 % | – | – | – | – |

An seinen vier Stellen R0 = 1,25, 1,5, 2 und 3 ist Satz 1 stärker, dazwischen je nach R0 der eine oder der andere, über 3 sagt Satz 1 nichts. Beide gelten nebeneinander.

*Satz 4 aus Satz 5:* wörtlich wie in `SATZ.md` Abschnitt 4, dort wird von Satz 2 nur (∗) mit dem Gleichheitsfall und ρ = 1/R0 benutzt.

## 2. Die neue Hilfsgröße

Sei X = 1/ρ − 1 = βT ∈ (0, 9], Y = X − β = βθ ≥ 0, und setze

```
κ = 3/(3+β) ,   δ = 1 − κ = β/(3+β) ,   κ2 = 3/20 ,   κ1 = κ − κ2 ,      H(x) = κ1(x−1) + κ2(1 − 1/x) ,
N = β∫H(u_γ)(v−u_γ)dπ + β∫(1/γ)(u_γ−1)(v−u_γ)dπ − βG(v−u) .                                          (1)
```

κ und δ sind Konstanten, weil β eine ist. Wegen β ≤ 9 ist κ ≥ 1/4, also κ1 > 0. Statt ln u_γ in (3) steht hier H(u_γ).

**⟨N⟩ = 0** wie in `SATZ.md`: H(u_γ)(v−u_γ) ist für γ < ∞ die Ableitung von (1/γ)·(Stammfunktion von H)(u_γ), beschränkt, da u_γ zwischen positiven Schranken liegt und 1/γ beschränkt ist. Für γ = ∞ ist es 0.

Schreibe h = βG, c = βv ≥ 0 und q = s − 1. Nach (2) in `SATZ.md` ist h = β − q − c. Es ist

```
𝓡 := ln s − u(1−1/s) − N = ln s − uq/s + h(1−u) + β∫(1/γ)(u_γ−1)²dπ + β∫H(u_γ)(u_γ−v)dπ ,            (2)
```

denn −β∫(1/γ)(u_γ−1)(v−u_γ)dπ = β∫(1/γ)(u_γ−1)²dπ − β(v−1)G, und −β(v−1)G + βG(v−u) = βG(1−u).

Wie in `SATZ.md` ist ⟨𝓡⟩ = ⟨ln(S/ρ)⟩, und Satz 5 folgt aus 𝓡 ≥ 0 samt dem Gleichheitsfall.

**Untere Schranke.** −H ist konvex, und x·H(x) = κ1·x(x−1) + κ2(x−1) ist konvex. Mit Jensen und v ≥ 0 also ∫H(u_γ)(u_γ−v)dπ ≥ H(u)(u−v). Mit Cauchy-Schwarz β∫(1/γ)(u_γ−1)²dπ ≥ h²/Y. Ist θ = 0, dann ist h = Y = 0, und der Term h²/Y ist hier und im Folgenden 0. Mit i = 1 − u (jedes Vorzeichen) und a(s) = q − ln s ergibt Ausmultiplizieren

```
𝓡 ≥ 𝓕 := uq²/s − a(s) + κ2·c·i²/u + κ1·β·i² + δ·i·(h+q) + h²/Y .                                     (3)
```

*Nachrechnen:* βu − c = h + q − βi, H(u) = −i(κ1 + κ2/u) und κ1 + κ2/u = κ + κ2·i/u. Also (βu−c)H(u) = −i(h+q)κ − i(h+q)κ2·i/u + βi²κ1 + βi²κ2/u, und darin ist κ2(i²/u)(β−h−q) = κ2·c·i²/u. Und ln s − uq/s + h·i − κi(h+q) = [ln s − uq/s − iq] + δi(h+q), mit ln s − uq/s − iq = uq²/s − a(s).

**Nebenbedingungen.** Alles Folgende benutzt nur u > 0 und

```
c = β − q − h ≥ 0 ,     −1 < q ≤ X ≤ 9 (wegen 0 < S ≤ 1) ,     β, Y ≥ 0, β + Y ≤ 9 ,     h ≥ −Y ,
Y·i ≤ 9u − h ,     und: aus Y = 0 folgt h = 0 .                                                         (4)
```

(4) ist (Λ'): 1/γ ≤ ΛT − 1 gibt G + θ = ∫u_γ/γ dπ ≤ (ΛT−1)u, mal β also h + Y ≤ (ΛX−β)u = (Y+9)u. Und h ≥ −Y ist G + θ ≥ 0. Y = 0 heißt θ = 0, dann ist auch G = 0. Die letzte Bedingung wird in Fall 2 und 3 gebraucht, wo aus h ≠ 0 auf Y > 0 geschlossen wird.

> **Lemma 7.** *𝓕 > 0 für s ≠ 1. Für s = 1 ist 𝓕 ≥ 0, und 𝓕 = 0 nur für u = 1.*

*Gleichheitsfall in Satz 5:* 𝓡 = 0 fast überall. Dann ist nach Lemma 7 s = 1 und u = 1, für s = 1, u = 1 ist 𝓕 = h²/Y, also h = 0 und c = β, v = 1. Also sind S = ρ und y = y* konstant, und J = y' + y = y* auch.

## 3. Beweis von Lemma 7

### Fall 1: u ≥ 1 (jedes s), oder 1 ≤ s und q ≤ 1,4·β

Lass den Term mit κ2 weg. Es ist δih + h²/Y ≥ −δ²Y i²/4, und uq²/s − a(s) = a1 − iq²/s mit a1 = ln s − q/s ≥ 0. Mit q/s − δ = κ − 1/s = (3q−β)/(s(3+β)) also

```
𝓕 ≥ a1 − i·q·(3q−β)/(s(3+β)) + B0·i² ,        B0 = κ1β − δ²Y/4 .                                      (5)
```

Wegen Y ≤ 9 − β ist B0 ≥ β·𝒢(β)/(3+β)² mit 𝒢 = 3(3+β) − (3/20)(3+β)² − β(9−β)/4 = 153/20 − 3β/20 + β²/10 > 0.

- **u ≥ 1 und q ≤ 0, oder u ≥ 1 und 3q ≥ β:** Der mittlere Term ist ≥ 0 (i ≤ 0, und q(3q−β) ≥ 0). Also 𝓕 ≥ a1 + B0i², und a1 > 0 für s ≠ 1.
- **0 < q ≤ 1,4β:** Dann ist β > 0. Es genügt, dass die Diskriminante negativ ist: q²(3q−β)²/(s²(3+β)²) < 4a1·B0. Für 0 < q ≤ 9 ist
  ```
  a1 ≥ (q²/s²)(1/2 + q/8) .                                                                            (6)
  ```
  Also genügt (3q−β)² < 4(1/2+q/8)·β𝒢(β). Die Funktion (3q−β)²/(1/2+q/8) ist konvex in q. Es genügen daher die Enden q = 0 und q = 1,4β, das sind β < 2𝒢 und 10,24·β < (2 + 0,7β)𝒢. Beides gilt auf [0, 9] (`extended_check.py`).

  Ist u ≥ 1 und q > 0, so ist 3q ≥ β oder q < β/3 ≤ 1,4β. Damit ist Fall 1 vollständig.
- **q = 0 (s = 1):** 𝓕 ≥ B0i². Für β > 0 ist das nur bei u = 1 null. (β = X/T ist immer > 0.)

*Zu (6):* Die Differenz g(q) = ln(1+q) − q/(1+q) − q²(4+q)/(8(1+q)²) hat g(0) = 0 und g'(q) = q²(5−q)/(8(1+q)³). Sie wächst bis q = 5 und fällt danach, und g(9) = ln 10 − 0,9 − 0,81·1,625 > 0. ∎

### Fall 2: u < 1 und q > 1,4·β (also s > 1)

Setze g = −h und r = q − β > 0. Aus c ≥ 0 folgt g ≥ r > 0, also auch Y > 0. Nach (4) ist Y·i ≤ 9u + g, also h²/Y ≥ i·g²/(9u+g). Für jede Zahl a ist g²/(9u+g) ≥ 2ag − a²(9u+g). Mit κ2·c·i²/u ≥ 0 folgt

```
𝓕 ≥ uq²/s − a(s) + κ1βi² + δi(q−g) + i[ (2a−a²)g − 9a²u ] .
```

Wähle **a = 5r/(12+6r)** ∈ (0, 1). Der Faktor vor g ist i(2a−a²−δ) = i(κ − (1−a)²). Er ist ≥ 0: a wächst in r, und r ≥ 0,4β, also genügt κ ≥ (1−a)² bei r = 0,4β, das ist 3(12+2,4β)² ≥ (3+β)(12+0,4β)² und gilt auf [0, 9]. Also darf man g durch r ersetzen. Mit u = 1 − i und uq²/s − a(s) = a1 − iq²/s ist

```
𝓕 ≥ a1 − M·i + (κ1β + 9a²)·i² ,       M = q²/s − δβ − (2a−a²)r + 9a² .                                 (7)
```

Das ist > 0 für alle i, wenn M² < 4a1(κ1β + 9a²). Darin stehen nur noch q und β, mit 0 ≤ β ≤ 5q/7, 0 < q ≤ 9. Für ln(1+q) in a1 genügen untere Schranken:

- q ≤ 2: ln(1+q) ≥ 3q(2+q)/(6+6q+q²) (`SATZ.md`, Beweis von Lemma 6),
- q ≥ 2: ln(1+q) = ln 3 + ln(1+z) ≥ 1,098 + 3z(2+z)/(6+6z+z²) mit z = (q−2)/3.

Nach Malnehmen mit den positiven Nennern und Teilen durch eine Potenz von q bleibt je eine Polynomungleichung in q und β/q auf [0,2]×[0,5/7] und [2,9]×[0,5/7]. In beiden sind alle Bernstein-Koeffizienten ≥ 0, und auf keiner Kante sind alle null. Der Wert 0 kommt nur in der Ecke q = β/q = 0 des ersten Kastens vor, und q > 0 schließt sie aus (`extended_check.py`). ∎

### Fall 3: u < 1 und s < 1

Setze d = −q = 1 − s ∈ (0, 1), L = −ln s und c' = d − h. Dann ist −a(s) = −(L − d), c = β + c' und

```
𝓕 = ud²/s − (L−d) + κ2(β+c')i²/u + κ1βi² − δ·i·c' + h²/Y .
```

**h > d.** Dann ist c' < 0, also −δic' ≥ 0, und κ2·c·i²/u ≥ 0. Wegen h > 0 ist Y > 0, und (4) gibt 9u > h und h²/Y ≥ h²i/(9u−h). Das wächst in h für 0 < h < 9u, ist also ≥ d²i/(9u−d) ≥ d²i/(9u). Also

𝓕 ≥ d²[u/s + (1−u)/(9u)] − (L−d) ≥ d²[2/(3√s) − 1/9] − (L−d).

**h ≤ d.** Dann ist c' ≥ 0. Wegen κ2β/u ≥ κ2β und κβ = 3δ ist κ2βi²/u + κ1βi² ≥ 3δi².

*Erster Teil, 0 ≤ h ≤ d:* 3δi² − δic' ≥ −δc'²/12 ≥ −c'²/16, da δ ≤ 3/4. Und h²/Y ≥ h²i/(9u), nach (4) wie oben (für h = 0 klar). Mit i²/u = 1/u − 2 + u und i/u = 1/u − 1:

𝓕 ≥ u(d²/s + κ2c') + (κ2c' + h²/9)/u − 2κ2c' − h²/9 − c'²/16 − (L−d)
 ≥ 2√( (d²/s + κ2c')(κ2c' + h²/9) ) − 2κ2c' − h²/9 − c'²/16 − (L−d).

*Zweiter Teil, h < 0:* Sei h = −η. Dann ist c' = d + η ≥ d, Y > 0 und h²/Y ≥ η²/9. Es ist δiη ≤ η²/9 + 9δ²i²/4 ≤ η²/9 + (27/16)δi², und (21/16)δi² − δid ≥ −(4/21)δd² ≥ −d²/7. Zusammen 3δi² − δic' + h²/Y ≥ −d²/7. Also

𝓕 ≥ ud²/s + κ2·d·i²/u − d²/7 − (L−d) ≥ 2√( (d²/s + κ2d)κ2d ) − 2κ2d − d²/7 − (L−d).

**Schluss.** Sei t = √s ∈ (0, 1). Es ist L = 2 ln(1/t) ≤ (1−t)(1+5t)/(t(2+t)), denn ln z ≤ (z−1)(z+5)/(4z+2) für z ≥ 1 (bei z = 1 Gleichheit, die Ableitung der Differenz rechts minus links ist (z−1)³/(z(2z+1)²)). Setzt man das ein und quadriert, bleiben drei Polynomungleichungen: in (t, h/d) auf [0,1]² für den ersten Teil und in t allein auf [0,1] für die beiden anderen. Nach Teilen durch eine Potenz von 1 − t sind alle Bernstein-Koeffizienten ≥ 0, für den ersten Teil auf fünf Rechtecken, und nirgends im Bereich 0 < t < 1 ist der Wert null (`extended_check.py`). Also 𝓕 > 0. ∎

Die Fälle sind vollständig: u ≥ 1 ist Fall 1. Bei u < 1 und s ≥ 1 ist es Fall 1 für q ≤ 1,4β und Fall 2 sonst. Bei u < 1 und s < 1 ist es Fall 3.

## 4. Bemerkungen

- **Warum H statt ln.** H ist rational, und 𝓕 enthält als einzigen Logarithmus ln s. Außerdem ist der erlaubte Bereich für κ viel breiter als bei ln (gerechnet), deshalb reichen einfache Schranken.
- **Die 9 ist für diesen Weg fast ausgereizt.** Fall 3 mit h > d braucht für kleines d die Ungleichung 2/√K − 1/K ≥ 1/2 mit K statt 9, also K ≤ 11,6. Für größeres R0 scheint derselbe Weg noch zu gehen (gerechnet bis etwa R0 = 30 mit κ und κ2 passend gewählt), Fall 1 und 2 müssten dann neu eingestellt werden. Nicht verfolgt.
- **Nicht erfasst** bleiben sehr seltene Gruppen mit sehr langem Schutz, Mischungen ohne längste Gruppe und mehrere Städte, wie bei Satz 1.

## 5. Rechnungen

| Datei | Was | Ergebnis |
|---|---|---|
| `extended_check.py` | die Polynomungleichungen in Fall 1 bis 3, exakt mit Brüchen | bewiesen. Kontrollen (12 oder 16 statt 9, κ2 = 1/4, κ2 = 1/10) schlagen wie erwartet fehl |
| `extended_num.py` | (2) an Zufallspunkten, Suche nach 𝓡 < 0 bei drei Gruppen, ⟨ln s⟩ = ⟨𝓡⟩ an zufälligen periodischen Verläufen (Gleitkomma, nur Hinweis) | keine Abweichung, keine Verletzung. Kontrollen (25 statt 9, κ = 1) werden negativ |

## 6. Schwache Stellen

1. Die Rechnungen in Fall 2 und 3 hängen am Computer.
2. Fall 2: die Richtung von (4) und das Ersetzen von g durch r.
3. Fall 3, zweiter Teil: die Aufteilung von 3δi².
4. (3): Jensen für x·H(x) und −H(x), und die Umformung danach.
