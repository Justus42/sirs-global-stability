# Zwei Infektionsstadien mit Impfung auf mehreren Städten: κ ≤ γ und lebenslange Immunität, alle Raten

Stand 23.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Beweis von Hand, nicht in Lean. Eine zweite Sitzung desselben KI-Modells hat ihn am Stand `2c18663` geprüft und keine Lücke gefunden (`pruefungen/pr-166.md`, Änderungen seither in Abschnitt 12), kein Mathematiker.
Neuheit: für δ = 0 bei gleichen Raten **bekannt** (Abschnitt 1), sonst **unbekannt**, nicht neu gesucht.
Vorgänger: **[L]** = `verallgemeinerung/impfung-netz-langsam/SATZ.md`, **[N]** = `verallgemeinerung/impfung-netz/SATZ.md`, **[I]** = `verallgemeinerung/impfung/SATZ.md`. Was der Beweis daraus benutzt, steht mit Fundstelle dabei.

## 1. Antwort

Gefragt war: Läuft im Netz aus n Städten mit Impfung und zwei ansteckenden Stadien (SAIRS) bei R0 > 1 jeder Verlauf mit Infizierten ins Gleichgewicht, ohne die Bedingungen (d) und (e) aus [L]?

**Ja, wenn man in jeder Stadt aus dem zweiten Stadium mindestens so schnell genest wie aus dem ersten (κ ≤ γ). Dauer der Immunität, Impfrate und R0 sind beliebig. (d), (e) und die älteren Zeilen für κ ≤ γ entfallen.**
**Bei lebenslanger Immunität (δ = 0) gilt es auch für κ > γ.** Dieser Teil ist im Kern **nicht neu**: Ottaviano, Sensi, Sottile, arXiv 2202.02993v2, Theorem 14, beweisen ihn, wenn α, κ und γ in allen Städten gleich sind, ohne Bedingung an κ und γ. Impfrate, Geburtenrate und Ansteckungsraten dürfen dort je Stadt verschieden sein.
Hier kommt nur dazu, dass auch α, κ und γ je Stadt verschieden sein dürfen (der Beweis dort geht dafür nach Lesart des Prüfers genauso), dass Städte mit und ohne lebenslange Immunität im selben Netz liegen dürfen und dass Neugeborene geimpft werden dürfen.

Offen bleibt hier: κ > γ mit nachlassender Immunität, soweit [N] das nicht abdeckt.
**Nachtrag 24.12.2026:** Auch dieser Rest ist erledigt durch `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md` (behauptet). Damit gilt der Satz ohne Bedingung an die Raten.

α Übergang ins zweite Stadium, κ und γ Genesung im ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Geburten und Sterbefälle.

**Was gegenüber [L] dazukommt:** (1) Das logarithmische Glied L bekommt θ = γ/r statt min(1, γ/r) und unterhalb einer Schwelle eine Tangente. Oberhalb der Schwelle ist das die größte Reserve, die eine Funktion von e/v allein liefern kann. Darunter gäbe eine kleinere Schwelle mehr, gebraucht wird das nicht.
(2) Der Verlust, den [L] mit einer Bedingung an δ abfing, ist dadurch höchstens gNΘ, für alle Raten. (3) Für mehr Immune als im Gleichgewicht nimmt man eine andere Steigung g, die für ν ≤ Γ beschränkt bleibt.

## 2. Satz

Modell (1) aus [N], Abschnitt 3, beziehungsweise [I], Abschnitt 3 und 4, jede Stadt mit eigenen Raten. Voraussetzungen in jeder Stadt: α > 0, γ + μ > 0, alle übrigen Raten ≥ 0, und der Anteil X der Empfänglichen ohne Infektion ist positiv (von selbst, wenn δ > 0 ist; bei δ = 0 heißt es μ(1 − p) > 0, p Anteil geimpfter Neugeborener).
W^A + W^I ist irreduzibel (bei einer Stadt: positiv).

> **Satz.** Sei R0 > 1, und in jeder Stadt gelte **κ ≤ γ oder δ = 0**. Dann läuft jeder Verlauf, der mit Infizierten startet, in das eine Gleichgewicht mit Infizierten, und dieses ist stabil gegen kleine Störungen.

Verschiedene Städte dürfen verschiedene Fälle erfüllen. **Zusatz:** Einzelne Städte dürfen stattdessen eine Bedingung aus der Tabelle in [N], Abschnitt 1, erfüllen (für κ > γ ist das Zeile (a) oder die dritte). „Mit Infizierten“ heißt wie in [N].

R0 ≤ 1 ist [I], Teil C (dort für δ > 0 formuliert).

## 3. Bezeichnungen

**Ab hier sind Geburten eingerechnet:** κ, γ, ν stehen für κ + μ, γ + μ, ν + μ. Dann ist in jeder Stadt A := ν + δ > 0, und nach Teilen durch X ([N], Abschnitt 3; der Stadtindex fehlt meist)

```
x' = A(1 − x) − δ(a + y) − J ,   a' = J − r a ,   y' = α a − γ y ,     r = α + κ ,  m = α + γ ,  Γ = r γ/m .
```

`*` ist das Gleichgewicht mit Infizierten. **Einheiten je Stadt** wie in [L], Abschnitt 3: Zeit so, dass Γ = 1, Menge so, dass a* + y* = 1. Dann ist J* = 1, m = rγ, a* = 1/r, y* = α/m, κa* + γy* = 1, r ≥ 1. Setze

```
H = A/(1 + δ) ,  P = 1/x* − 1 in den alten Einheiten ,  R = 1 + P ,  p = P/R ,  ℓ = x* = 1/(HP) ,  n = νℓ ,  b = 1 + n
s = x/x* ,  u = s − 1 ,  e = a/a* ,  v = y/y* ,  T = e/v − 1 > −1 ,  N = a + y ,  j = J ,  h(q) = q − 1 − ln q ≥ 0
δ > 0:   z = A/δ − x − a − y (das A/δ in den neuen Einheiten),   z* = b/δ ,   Q = z − z* ,      D = nu − δQ       (δ = 0:  D = nu)
```

Wie in [L] ist x' + J = 1 − D, und für δ > 0

```
N = 1 − ℓu − Q = v(1 + a*T) ,        z' = N − 1 + D − (1 − κ)a* vT .                                             (1)
```

**κ ≤ γ gibt** κ ≤ 1 ≤ γ, denn r(γ − 1) = γ − κ. Benutzt werden nur Zustände mit a, y > 0, 0 < s ≤ R und (für δ > 0) z > 0.

**Was je Stadt zu zeigen ist** ([I], Formel (3), [L], Abschnitt 4): Es genügt eine Funktion U ≥ 0 mit

```
U' ≤ h(1/s) + (1 − 1/s) D + h(j/e) .                                                                          (2)
```

## 4. Die Reserve, größer als bisher

Sei **θ = γ/r** (darf größer als 1 sein), t = θT > −θ und ε ∈ (0, 1/2]. Setze

```
w(t) = t/(1 + t)  für t ≥ −1 + ε ,     w(t) = −(1 − ε)/ε  für t < −1 + ε ,        L = (1/r) ∫₁^{e/v} w(θ(ρ − 1)) dρ/ρ .
```

w ist stetig, < 1, beschränkt und hat das Vorzeichen von T. Also ist L stetig differenzierbar in (a, y) und **L ≥ 0, mit L = 0 nur für e = v**.

**Lemma 1.** h(j/e) − L' ≥ E(t), wobei E(t) = h(1 + t) für t ≥ −1 + ε ist und darunter die Tangente daran im Punkt −1 + ε. E ist konvex, ≥ 0 und nur für t = 0 null.

*Beweis.* Aus e'/e = r(j/e − 1) und v'/v = γT folgt L' = w·(j/e − 1) − w t. Für w < 1 ist h(j/e) − w(j/e − 1) ≥ w + ln(1 − w). Also ist h(j/e) − L' ≥ w + ln(1 − w) + wt. Für w = t/(1 + t) ist das t − ln(1 + t) = h(1 + t).
Darunter ist w konstant, der Ausdruck also linear in t, mit Steigung w = −(1 − ε)/ε. Das ist die Ableitung von h(1 + t) bei t = −1 + ε, und w ist stetig. ∎

**Lemma 2.** Sei κ ≤ γ, c ≥ 0 und ε ≤ 1/(1 + c). Für T < 0 sei τ = −T ∈ (0, 1) und Θ = θτ. Dann ist

```
(1 − κ)a* v τ ≤ N Θ ,        E(−Θ) − cΘ ≥ −(c − ln(1 + c)) .                                                   (3)
```

*Beweis.* Es ist θ = γa*, also a*τ = Θ/γ und nach (1) v = N/(1 − Θ/γ). Die linke Seite ist also N(1 − κ)Θ/(γ − Θ). Und es ist Θ ≤ θ = γ/r ≤ γ − 1 + κ, denn γ − 1 = (γ − κ)/r gibt γ − 1 + κ − γ/r = κ(1 − 1/r) ≥ 0. Also 1 − κ ≤ γ − Θ. (Der Nenner ist positiv, weil Θ/γ = a*τ < 1 ist.)
Zur zweiten Ungleichung: E(−Θ) − cΘ ist konvex in Θ und hat bei Θ = c/(1 + c) ≤ 1 − ε die Ableitung −1 + 1/(1 − Θ) − c = 0. Dort ist der Wert −Θ − ln(1 − Θ) − cΘ = −c + ln(1 + c). ∎

## 5. Lebenslange Immunität, δ = 0, κ beliebig

U = L mit ε = 1/2. Dann ist die rechte Seite von (2) minus U' mindestens **F = h(1/s) + nu²/s + E(θT) ≥ 0**, und null nur für s = 1, T = 0. ∎

## 6. Speicherfunktion für κ ≤ γ, δ > 0

U = L + S(z), ε = 1/(2 + ℓ + z*), S(z) = ∫ von z* bis z über g, mit

| Bereich | ν ≤ 1 (= Γ) | ν > 1 |
|---|---|---|
| Q > 0 | **g = Hp·δQ/(1 + δQ)** | **g = Q/z** |
| −1/δ < Q ≤ 0 | g = cQ/z, c = b/(ℓR) ≤ 1 | g = Q/z |
| Q ≤ −1/δ | g = Q/z | g = Q/z |

Für Q ≤ 0 ist das genau [L], Abschnitt 5. g hat das Vorzeichen von Q, S ist ≥ 0, null nur für z = z*, stückweise glatt, und S → ∞ für z → 0. (Bei Q = 0 passen für ν ≤ 1 auch die Steigungen von g zusammen, der einzige Sprung liegt bei Q = −1/δ und ν < 1.) Nach Lemma 1 bleibt zu zeigen:

```
F := h(1/s) + (u/s) D − g z' + E(θT) ≥ 0 .                                                                    (4)
```

**Behauptung.** Für κ ≤ γ und δ > 0 ist F ≥ 0 in allen benutzten Zuständen, und F = 0 nur für s = 1, T = 0, z = z*. An der Sprungstelle gilt das mit beiden einseitigen Werten von g.

**Q = 0:** F = h(1/s) + nu²/s + E(θT).

**Q < 0:** Das ist [L], Abschnitt 6 und 7 (Lemma 2, 3 und 4 dort). Dort wird nur κ ≤ γ gebraucht, keine Bedingung an δ. Die Reserve kommt dort nur in Lemma 2 vor: für T ≤ 0 nur als Zahl ≥ 0, für T > 0 als h(1 + θ₀T) mit θ₀ = min(1, γ/r) ≥ a*. Hier steht h(1 + θT) mit θ = γa* ≥ a* da, und nur θ ≥ a* wird benutzt.
Lemma 4 dort ist nur für bq < 1 formuliert (q = −Q/z*, wie in [L]). An der Sprungstelle Q = −1/δ, also bq = 1, gilt sein Beweis für den Wert g = cQ/z wörtlich, denn benutzt wird nur nq ≤ ζ = 1 − q, und dort ist nq = ζ.

**Q > 0:** Abschnitt 7.

## 7. Mehr Immune als im Gleichgewicht: Q > 0

Sei q := δQ > 0, φ(c) := c − ln(1 + c), also 0 ≤ φ(c) ≤ c²/2, φ wachsend und φ' < 1. Es ist g > 0, und N > 0.

**Schritt 1, T verschwindet.** Es ist

```
F ≥ Ψ := h(1/s) + (u/s) D + g(1 − D − N) − φ(gN) .                                                            (5)
```

*Beweis.* Nach (1) ist −gz' = g(1 − D − N) + g(1 − κ)a*vT. Für T ≥ 0 ist das letzte Glied ≥ 0, und E, φ ≥ 0. Für T < 0 ist es nach Lemma 2 mindestens −gNΘ, und (3) mit c = gN gibt (5).
Die Voraussetzung an ε stimmt: x + a + y + z = ℓ + 1 + z*, also N < 1 + ℓ + z*, und g < 1 (für ν ≤ 1 ist H ≤ 1 und p < 1). Also ist 1 + gN < 1/ε. ∎

**Schritt 2, ν ≥ 1.** (Für ν = 1 kann man beide Schritte nehmen.) Sei ζ = z/z* > 1, also g = 1 − 1/ζ ∈ (0, 1), und X = ζ/s. Es ist 1 − D = bζ − ns und h(1/s) + (u/s)D = ln s + (1/s − 1)(1 − D). Ausgerechnet ist

```
Ψ = h(X) + n(X − 1)²/X − ln(1 − g) − [ 2gN − ln(1 + gN) ] .                                                   (6)
```

(Denn (1/s − 1/ζ)(bζ − ns) = b(X − 1) + n(1/X − 1) = X − 1 + n(X − 1)²/X, und ln s = ln ζ − ln X, ln ζ = −ln(1 − g).) Die letzte Klammer wächst in N mit einer Steigung zwischen 0 und 2g.

- *N ≤ 1:* −ln(1 − g) + ln(1 + g) − 2g > 0. Also ist Ψ > 0.
- *N > 1:* Aus N = 1 − ℓu − Q folgt u = −w mit 0 < w < 1 und N − 1 < ℓw. Gegenüber N = 1 wächst die Klammer also um höchstens 2gℓw. Dagegen ist
  n(X − 1)²/X = n(ζ − 1 + w)²/(ζs) ≥ 4n(ζ − 1)w/(ζs) = 4ngw/s ≥ 4ℓgw, weil n = νℓ ≥ ℓ ist. Also ist Ψ > 0. ∎

**Schritt 3, ν ≤ 1.** Sei ϑ = q/(1 + q) ∈ (0, 1), also q = ϑ/(1 − ϑ) > ϑ und g = Hpϑ. Sei **y := u/s** (nur in diesem Schritt, kein Infektionsstadium). s ≤ R heißt y ≤ p < 1. Es gilt

```
H ≤ 1 ,     n ≤ 1/P = (1 − p)/p ,     gℓ = (1 − p)ϑ ,
Ψ = h(1/s) + nuy + ϑ[ −u(p − y) − nHpu + q( p(1 + ν/δ) − y ) ] − φ(gN) .                                       (7)
```

(n = ν(1 + δ)/((ν + δ)P) ≤ 1/P wegen ν ≤ 1. Für (7): 1 − D − N = (1 − ν)ℓu + (1 + 1/δ)q, H(1 + δ)/δ = 1 + ν/δ, ν(1 − p) = nHp und u − uy = y.)

*Fall u ≤ 0,* w = −u ∈ [0, 1). Dann ist y ≤ 0, und alle Glieder in (7) außer φ sind ≥ 0. Es ist h(1/s) ≥ w²/2 und ϑqp ≥ ϑ²p. Wegen N ≤ 1 + ℓw ist gN ≤ pϑ + (1 − p)ϑw, also, weil das Quadrat konvex ist, φ(gN) ≤ ½ϑ²(p + (1 − p)w²). Zusammen

```
Ψ ≥ ½w²(1 − (1 − p)ϑ²) + ½pϑ² > 0 .
```

*Fall u > 0.* Dann ist 0 < y ≤ p, N < 1, φ(gN) ≤ ½p²ϑ². Außerdem ist u = y/(1 − y) ≥ y und h(1/s) = −y − ln(1 − y) > y²/2. Aus (7) wird mit H ≤ 1 und ν/δ ≥ 0

```
Ψ ≥ h(1/s) + nu(y − ϑp) + ϑ(p − y)(q − u) − ½p²ϑ² .                                                           (8)
```

*(i) y ≥ ϑp.* Das Glied mit n ist ≥ 0. Der Rest ist bei festem y und ϑ konkav in p, es genügen die Enden von y ≤ p ≤ 1.
Bei p = y bleibt h(1/s) − ½y²ϑ² > 0. Bei p = 1 ist (1 − y)(q − u) = (1 − y)q − y, es bleibt −y − ln(1 − y) + (1 − y)ϑ²/(1 − ϑ) − yϑ − ½ϑ². Die Ableitung nach y ist 1/(1 − y) − 1/(1 − ϑ), das Minimum liegt bei y = ϑ und ist −ln(1 − ϑ) − ϑ − ½ϑ² > 0.

*(ii) y < ϑp.* Das Glied mit n ist negativ, der schlimmste Wert ist n = (1 − p)/p. Damit wird die rechte Seite von (8) zu

```
h(1/s) + (1 − p)uy/p − ϑy + (p − y)ϑ²/(1 − ϑ) − ½p²ϑ² ,
```

denn −(1 − p)u − (p − y)u = −(1 − y)u = −y. Mit h(1/s) ≥ y²/2, u ≥ y und y = pξ, 0 < ξ < ϑ, ist das mindestens p·K mit

```
K = ξ²(1 − p/2) − ϑξ + (1 − ξ)ϑ²/(1 − ϑ) − ½pϑ² .
```

K ist linear in p. Bei p = 1 ist K = ½ξ² − ϑξ + (1 − ξ)ϑ²/(1 − ϑ) − ½ϑ². Das fällt in ξ auf [0, ϑ] und ist bei ξ = ϑ null, also K ≥ 0. Bei p = 0 ist K ≥ ξ² − ϑξ + ϑ² > 0, weil 1 − ξ ≥ 1 − ϑ ist. Für p < 1 ist also K > 0. ∎

Damit ist die Behauptung aus Abschnitt 6 gezeigt.

## 8. Konvergenz

Wie [L], Abschnitt 9, und [N], Abschnitt 8, auf der ω-Limesmenge Ω eines Verlaufs mit Infizierten. Mit den Gewichten c_i > 0, v_a = c_iJ_i* > 0, v_y ≥ 0 des Infektionsteils ist in den alten Einheiten

```
V = Σ_i { c_i𝒢(x_i) + (v_a/F_a)𝒢(a_i) + (v_y/F_y)𝒢(y_i) + c_iJ_i* U_i } ,      𝒢(q) = q − q* − q* ln(q/q*) ,
U_i = L_i + S_i/Γ_i  (κ ≤ γ, δ > 0) ,     U_i = L_i  (δ = 0) .
```

In L_i stehen die alten Raten r_i, γ_i. S_i ist S mit z_i/(a_i* + y_i*), δ_i/Γ_i, ν_i/Γ_i, P_i. In Städten nach dem Zusatz in Abschnitt 2 ist U_i das von dort.

1. **Auf Ω** ist x ≤ 1 (denn x' ≤ A(1 − x)), also s ≤ R, und x ist nach unten beschränkt. Ω enthält einen Punkt mit Infizierten, und auf dem ganzen Verlauf von −∞ bis ∞ durch ihn sind alle a_i, y_i, J_i > 0 ([I], Schritt 4, und [N], Abschnitt 8, Punkt 1 und 2).
   Das gilt auch bei δ = 0: [I], (6), benutzt δ nicht, und wo x = 0 ist, ist x' = A − δN ≥ 0 wie dort, bei δ = 0 sogar x' = A > 0.
2. Für δ_i > 0 ist dort auch z_i > 0, weil z_i(t) = ∫₀^∞ e^{−δτ}(κa + γy + νx)(t − τ)dτ ist.
3. V ist dort endlich, ≥ 0 und fällt, nach (2), (4) und Abschnitt 5. (S hat höchstens einen Knick, [L], Abschnitt 9, Punkt 3.) V hält jedes a_i von 0 fern, damit y_i und z_i.
4. Verschiebt man den Verlauf um t_n → ∞, konvergiert eine Teilfolge gegen einen Verlauf in Ω, auf dem V konstant ist.
5. Dort ist in jeder Stadt nach unserem Satz F = 0, also immer s = 1 und T = 0. *δ > 0:* Auch z = z*, also a + y = a* + y*, und e = v gibt e = v = 1. *δ = 0:* x ist konstant, also J = A(1 − x*) = J*. a' = J* − ra ist für alle Zeiten beschränkt, also a = a*, und e = v gibt v = 1.
   Städte nach dem Zusatz sind im Gleichgewicht nach [N], Abschnitt 8. Das Gleichgewicht liegt also in Ω.
6. **Stabil.** Gilt in jeder Stadt κ ≤ γ oder δ = 0, dann ist V in einer Umgebung des Gleichgewichts stetig (dort ist s < R, weil x* < 1 ist), fällt dort und ist nur im Gleichgewicht null: 𝒢(x_i) gibt x_i, 𝒢(a_i) gibt a_i, L_i gibt dann y_i. Also ist es stabil. Mit dem Zusatz nimmt man [I], Teil D.
   Der Beweis von Teil D gilt auch für δ = 0: Dort ist A(r + δ) + ω² − δα = Ar + ω² > 0.
7. Der Verlauf kommt dem Gleichgewicht beliebig nahe und bleibt dann dort. ∎

Existenz und Eindeutigkeit des Gleichgewichts bei R0 > 1: [I], Abschnitt 5. Auch das gilt für δ = 0, denn x_i = 1 − T_iJ_i mit T_i > 0 braucht nur A_i > 0.

## 9. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, etwa 30 Sekunden, Ausgaben in `results/`. Bis auf `identities.py` Gleitkommarechnung, also Prüfung und kein Beweis.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identities.py` | (1), θ ≤ γ − 1 + κ, (6), (7), die Endpunkte in Schritt 3, Lemma 1, exakt | stimmt | ein falsches Vorzeichen fällt auf |
| `inequality.py` | F ≥ 0 für κ ≤ γ in 22,7 Millionen Zuständen, Raten bis e^±8, P bis e^(−16), auch Q < 0 | nie verletzt | g = 0, halbes g, ohne L, altes L: jedes Mal verletzt, beim alten L nur 351 von 3,8 Millionen |
| `network.py` | V' ≤ 0, aus dem Modell und den Ableitungen von V in den alten Raten, 800 Netze, 1 bis 4 Städte, auch mit δ = 0 und κ > γ und mit nur einem ansteckenden Stadium | nie positiv | ohne S: 240 von 800 Netzen positiv. Ohne L: 12 von 800, **schwache Kontrolle** |
| `network.py` | 120 simulierte Netze | alle am Ende im Gleichgewicht | keine |

## 10. Was offen bleibt

1. **κ > γ mit δ > 0**, soweit [N] nicht greift. (Nachtrag 24.12.2026: erledigt durch `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md` (behauptet).) Dann ist κ > 1 > γ, das Glied mit T in (1) wechselt das Vorzeichen, und die Reserve ist klein (θ < 1). Diese Funktion trägt dort nicht.
2. Mehr als zwei Stadien, mehr als eine Immunstufe, Todesfälle durch die Krankheit.

## 11. Schwache Stellen

1. **Nur eine zweite Sitzung desselben KI-Modells hat den Beweis geprüft**, kein Mathematiker. Am heikelsten: Lemma 2 (auch für θ > 1), der Übergang zu (5), Schritt 3 (ii) und ob [L], Abschnitt 6 und 7, wirklich nichts über δ voraussetzt.
2. Der Teil für Q < 0 steht nicht hier, sondern in [L]. Er ist dort von einer zweiten Sitzung geprüft (`pruefungen/pr-153.md`).
3. δ = 0 im Netz: Die benutzten Stellen aus [I] und [N] sind dort für δ > 0 formuliert. Warum sie auch für δ = 0 gelten, steht in Abschnitt 8.

## 12. Änderungen

**Seit dem geprüften Stand `2c18663`** (Befunde aus `pruefungen/pr-166.md`, Abschnitt 2). Satz und Beweis sind gleich geblieben.

- Befund 1, Abschnitt 1: Theorem 14 aus arXiv 2202.02993v2 ist genannt, der Fall δ = 0 erscheint nicht mehr als neu. Am Original nachgelesen.
- Befund 2, Abschnitt 1: „größte Reserve“ gilt nur oberhalb der Schwelle.
- Befund 3, Abschnitt 6: Halbsatz zur Sprungstelle Q = −1/δ.
- Befund 4, `network.py`: auch Netze, in denen nur das zweite Stadium ansteckt. Neue Ausgaben, neue Zahlen in Abschnitt 9.
- Befund 5: Hinweis auf diesen Satz in [L], [N] und [I], dort sonst nichts geändert.
- Kopf und Abschnitt 11: Prüfstand.
