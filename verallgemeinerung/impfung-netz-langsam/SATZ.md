# Langsame Impfung und zwei Infektionsstadien auf mehreren Städten

Stand 23.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Beweis von Hand. Kein Mathematiker hat das gelesen. Neuheit: **unbekannt**, Suche in `literatur/2026-12-23_vermutung-15-netz-langsame-impfung.md`.
**Teilweise in Lean:** Der Satz aus Abschnitt 2 für Städte mit (d) oder (e) ist dort bewiesen und geprüft (`lean/SIRS/VaccinatedNetwork/`, Beweisweg in `verallgemeinerung/impfung-netz-langsam-lean/BEWEIS.md`, Prüfung in `pruefungen/pr-160.md`). **Nicht in Lean** sind die älteren Bedingungen aus der Tabelle in `verallgemeinerung/impfung-netz/SATZ.md`, die der Satz hier ebenfalls zulässt. Dieser Teil bleibt behauptet. Der Lean-Beweis geht an mehreren Stellen einen anderen Weg als der Handbeweis unten.
Eine zweite Sitzung desselben KI-Modells hat den Stand `30be0d6` und dann die Erweiterung (e) am Stand `8e023f1` geprüft und keine Beweislücke gefunden (`pruefungen/pr-153.md`, Pull Request 155). Der Anstoß zu (e) kam vom Prüfer selbst, für Abschnitt 8a wiegt die Prüfung deshalb weniger.
Danach sind nur seine Textbefunde eingearbeitet, der Beweis ist unverändert. Alle Änderungen stehen in Abschnitt 13.
Vorgänger: **[N]** = `verallgemeinerung/impfung-netz/SATZ.md`, **[I]** = `verallgemeinerung/impfung/SATZ.md`. Was der Beweis daraus benutzt, steht mit Fundstelle dabei.

## 1. Antwort

Gefragt war: Läuft im Netz aus n Städten mit Impfung und zwei ansteckenden Stadien (SAIRS) bei R0 > 1 jeder Verlauf mit Infizierten ins Gleichgewicht, auch bei langsamer Impfung?

**Ja, wenn man aus dem zweiten Stadium mindestens so schnell genest wie aus dem ersten (κ ≤ γ) und die Immunität nicht zu kurz ist. Dann für jede Impfrate, auch beliebig kleine. Bei langsamer Impfung (ν + μ ≤ Γ) darf die Immunität oft auch viel kürzer sein, siehe (e). Für den Rest ist es offen, ein Gegenbeispiel wurde nicht gefunden.**

**Nachtrag 23.12.2026:** Für κ ≤ γ entfallen (d) und (e) nach `verallgemeinerung/impfung-netz-alle-raten/SATZ.md` (behauptet). Offen ist danach nur noch κ > γ mit δ > 0 (Abschnitt 11, Punkt 2). Nachtrag 24.12.2026: Auch das ist erledigt durch `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md` (behauptet).

α Übergang ins zweite Stadium, κ und γ Genesung im ersten und zweiten, δ Verlust der Immunität, ν Impfung, μ Geburten und Sterbefälle. Γ = (γ + μ)(α + κ + μ)/(α + γ + μ), 1/Γ ist die mittlere Dauer der Infektion.

> **(d)**  κ ≤ γ,  δ(γ − κ) ≤ Γ · min(α + κ + μ, γ + μ),  und falls ν + μ > Γ ist, zusätzlich δ ≤ Γ.

**(d) gilt für jede Impfrate ν ≥ 0, sobald κ ≤ γ, δ ≤ Γ und δ(γ − κ) ≤ Γ(α + κ + μ) ist** (δ ≤ Γ gibt schon δ(γ − κ) ≤ Γ(γ + μ)). In Worten: Die Immunität hält im Mittel mindestens so lange wie die Infektion,
und, wenn die Zeit der Ansteckbarkeit viel kürzer ist als die Latenzzeit, noch um den Faktor (γ − κ)/(α + κ + μ) länger. R0, Zahl der Städte, Kontakte und die Verteilung der Ansteckung auf beide Stadien sind beliebig.

| Beispiel (κ = μ = 0) | mittlere Dauer 1/Γ | (d) gilt für jede Impfrate, wenn die Immunität im Mittel mindestens so lange hält |
|---|---|---|
| Latenz 5 Tage, ansteckend 7 Tage | 12 Tage | 12 Tage |
| Latenz 5 Tage, ansteckend 1 Tag | 6 Tage | 30 Tage |

**Erweiterung für langsame Impfung (Abschnitt 8a).** Sei ν + μ ≤ Γ, Λ = δ(γ − κ)/(Γ · min(α + κ + μ, γ + μ)) und x* der Anteil der Empfänglichen im Gleichgewicht, geteilt durch den Anteil X ohne Infektion. (d) heißt dann Λ ≤ 1. Es genügt auch κ ≤ γ und die schwächere, von x* abhängige Bedingung **(e)** aus Abschnitt 8a.
(e) folgt insbesondere aus jeder der beiden Zeilen:

> **(e')**  κ ≤ γ,  ν + μ ≤ Γ,  Λ ≤ 1 + δ/Γ  und  δ²(Γ + δ) ≤ 4Γ(ν + μ)(ν + μ + δ).
>
> **(e'')**  κ ≤ γ,  ν + μ ≤ Γ,  γ ≤ α + κ  und  x* ≤ 1/2.

x* ist in einem Netz das Gleichgewicht des ganzen Netzes, nicht das der Stadt für sich allein. (e') hängt nur von den Raten ab. (e'') verlangt **nichts** über die Dauer der Immunität, wohl aber, dass die Infektion die Zahl der Empfänglichen im Gleichgewicht mindestens halbiert und das zweite Stadium im Mittel mindestens so lange dauert wie das erste (ohne Sterbefälle gerechnet).

Zeile (b) aus [N] verlangte bei Latenz 5 Tage, ansteckend 7 Tage und Immunität 1 Jahr noch eine Impfung mindestens alle 2 Jahre. Mit (M), Zeile (c), reichten numerisch schon knapp 3 Jahre (`pruefungen/pr-123.md`, Abschnitt 5). **Diese Bedingungen entfallen.**
Bei zufälligen Raten mit κ ≤ γ, deren Immunität länger hält als die Infektion, steigt der Anteil abgedeckter Städte von 96 bis 98 % (alte Zeilen und (b) aus [N], ohne (M)) auf 99,6 bis 99,9 % (`coverage.py`). Diese Anteile hängen von der Auswahl ab.
Die alten Fälle deckten langsame Impfung mit κ < ν nur teilweise ab, das war die eigentliche Lücke. Bei kurzer Immunität deckt (d) dagegen viele Städte nicht ab, die [N] schon hatte.

**Der Grund:** Für jede Stadt gibt es eine Hilfsfunktion aus zwei Teilen. Der eine hängt nur von der Zahl der Immunen ab und nimmt den Schub auf, den nachlassende Immunität verspätet liefert. Der andere hängt von beiden Infektionsstadien ab
und gleicht aus, dass die Genesungen davon abhängen, wie sich die Infizierten auf die Stadien verteilen. Beide werden gebraucht.

## 2. Satz

**Satz.** Seien in jeder Stadt α, δ, γ + μ > 0 und alle übrigen Raten ≥ 0, W^A + W^I irreduzibel (bei einer Stadt: positiv) und R0 > 1. Erfüllt jede Stadt (d) oder (e) oder eine der Bedingungen aus der Tabelle in [N], Abschnitt 1, dann läuft jeder Verlauf,
der mit Infizierten startet, in das eine Gleichgewicht mit Infizierten. Es ist auch stabil gegen kleine Störungen.

Verschiedene Städte dürfen verschiedene Bedingungen erfüllen. Das Modell ist (1) aus [N], Abschnitt 3. „Mit Infizierten“ heißt wie dort.

## 3. Bezeichnungen

**Ab hier sind Geburten eingerechnet:** κ, γ, ν stehen für κ + μ, γ + μ, ν + μ. δ und α bleiben, γ − κ auch. Alle Größen einer Stadt sind durch X geteilt ([N], Abschnitt 3), der Stadtindex fehlt meist. `*` ist das Gleichgewicht mit Infizierten.

```
x' = A(1 − x) − δ(a + y) − J ,   a' = J − r a ,   y' = α a − γ y ,      A = ν + δ ,  r = α + κ ,  m = α + γ ,  Γ = r γ/m
```

Definiere z := A/δ − x − a − y. (Bei μ = 0 und Rechnung mit z sind das genau die Immunen.) Dann ist

```
x' = −νx + δz − J ,        z' = κa + γy + νx − δz .
```

**Einheiten je Stadt.** Zeit so, dass Γ = 1. Menge so, dass a* + y* = 1. Dann ist J* = 1, a* = γ/m = 1/r, y* = α/m, κa* + γy* = 1. (Jede Stadt wird für sich behandelt, verschiedene Einheiten stören nicht.) Setze

```
P = 1/x* − 1 in den alten Einheiten ,  R = 1 + P ,  H = A/(1 + δ) ,  ℓ = x* = 1/(HP) ,  n = νℓ ,  b = 1 + n = δz*
s = x/x* ,  u = s − 1 ,  e = a/a* ,  v = y/y* ,  j = J ,  T = e/v − 1 ,  N = a + y ,  Q = z − z*
D = ν(x − x*) − δQ = nu − δQ ,      h(q) = q − 1 − ln q ≥ 0 ,      θ = min(1, γ/r) .
```

Dann gilt (alles in `symbolic.py` nachgerechnet)

```
N = 1 − ℓu − Q ,    x' + J = 1 − D ,    γ − 1 = (γ − κ)/r ,    (1 − κ)a* = (γ − 1)y* ,
z' = κa + γy − 1 + D = −(1 − ν)ℓu − (1 + δ)Q + (γ − 1)y*(v − e) .
```

**κ ≤ γ gibt:** r ≤ m, also κ ≤ 1 ≤ γ und a* = γ/m ≤ θ. **(d) lautet jetzt:** κ ≤ γ, δ(γ − 1) ≤ θ, und für ν > 1 auch δ ≤ 1. (Denn δ(γ − κ) ≤ min(r, γ) heißt δ(γ − 1) ≤ min(1, γ/r).)
Benutzt werden nur Zustände mit a, y > 0, z > 0 und s ≤ R, also u ≤ P. Das Letzte heißt x ≤ 1 in den alten Einheiten.

## 4. Was je Stadt zu zeigen ist

**Der Infektionsteil.** Nach [I], Formel (3), und [N], Abschnitt 7, genügt es, in jeder Stadt eine Funktion U zu finden mit

```
U' ≤ h(1/s) + (1 − 1/s) D + h(j/e) .
```

(Dort steht im Infektionsteil je Stadt das Glied −c_iJ_i* h(j/e) mit vollem Gewicht c_iJ_i* (in [N] heißt es B), weil jede Infektion im ersten Stadium beginnt. Weitere Glieder ≥ 0, etwa für das zweite Stadium, werden weggelassen.)

**Lemma 1 (die Reserve h(j/e)).** Sei L = [ln((1 − θ)v + θe) − (1 − θ)ln v − θ ln e]/((1 − θ)r), für θ = 1 der Grenzwert L = h(v/e)/r. Dann ist L ≥ 0 und

```
h(j/e) − L' ≥ h(1 + θT) .                                                                                   (2)
```

*Beweis.* Das ist Schritt 3 in `infektionsverlauf/SATZ.md`, hier auch für θ = 1. L ≥ 0, weil ln konkav ist. Aus e'/e = r(j/e − 1) und v'/v = γT folgt mit t = θT > −1 und w = t/(1 + t) < 1: L' = w(j/e − 1) − (γ/r)wT.
Es ist h(j/e) − w(j/e − 1) ≥ w + ln(1 − w) = t/(1 + t) − ln(1 + t), und wegen wT ≥ 0 und γ/r ≥ θ ist (γ/r)wT ≥ t²/(1 + t). Die Summe ist t − ln(1 + t) = h(1 + t). ∎

Mit U = L + S(z) und g = S' bleibt also für jeden Zustand der Stadt zu zeigen:

```
F := h(1/s) + (u/s) D − g(z) z' + h(1 + θT) ≥ 0 .                                                            (1)
```

Das ist eine Ungleichung ohne Zeit, ohne J und ohne die anderen Städte.

## 5. Die Speicherfunktion

S(z) = ∫ von z* bis z über g, mit

| Bereich | ν ≤ 1 (= Γ) | ν > 1 |
|---|---|---|
| Q ≥ 1 | g = 0 | g = 0 |
| 0 ≤ Q < 1 | g = ρQ, ρ = δ²P/((1 + δ)R) | g = ρQ, ρ = δ²/(nR) |
| −1/δ < Q < 0 | g = c Q/z, c = b/(ℓR) = (HP + ν)/R | g = Q/z |
| Q ≤ −1/δ | g = Q/z | g = Q/z |

g hat das Vorzeichen von Q, also S ≥ 0. S ist stetig, stückweise glatt, und S → ∞ für z → 0. An den Sprungstellen von g gilt (1) mit beiden einseitigen Werten.

**Behauptung.** Unter (d) ist F ≥ 0. Ist F = 0, dann ist s = 1 und T = 0.

**Q ≥ 1.** Aus N > 0 folgt ℓu < 1 − Q ≤ 0, also u < 0 und D < 0. Alle Glieder von F sind ≥ 0, und h(1/s) > 0. **Q = 0:** g = 0 und (u/s)D = nu²/s ≥ 0, also F ≥ h(1/s) + h(1 + θT). Es bleiben Q < 0 (Abschnitt 6 und 7) und 0 < Q < 1 (Abschnitt 8).

## 6. Weniger Immune als im Gleichgewicht: Vorbereitung

Sei Q < 0, q = −Q/z* ∈ (0, 1), ζ = 1 − q, und g = cQ/z = −cq/ζ mit 0 < c ≤ 1. Setze β = cq/ζ. Dann ist D = nu + bq, N = 1 − ℓu + bq/δ.

**Lemma 2.** Für jedes β ≥ 0 ist β(κa + γy) + h(1 + θT) ≥ ln(1 + βN). Also ist

```
F ≥ E := (w/s − β)(1 − D) + ln( s(1 + βN) ) ,      w := −u = 1 − s .                                           (3)
```

*Beweis.* f := κa + γy = N − (γ − 1)y*(e − v) = N − (1 − κ)a*(e − v). Ist T ≤ 0, dann ist f ≥ N, und βN ≥ ln(1 + βN). Sei T > 0. Dann ist N = v(1 + a*T), also f = N[1 − (1 − κ)a*T/(1 + a*T)] ≥ NY mit Y = 1/(1 + a*T) ≤ 1.
Für Y ≤ 1 ist h(1/Y) ≥ h(Y), und θ ≥ a* gibt h(1 + θT) ≥ h(1/Y) ≥ h(Y). Schließlich ist βNY + Y − 1 − ln Y ≥ ln(1 + βN), das Minimum über Y liegt bei Y = 1/(1 + βN).
(3) folgt, weil −gz' = β(f − 1 + D) und h(1/s) + (u/s)D = (w/s)(1 − D) + ln s ist. ∎

**Lemma 3 (g = Q/z).** Sei c = 1. Dann ist F > 0, falls u ≤ 0, falls D ≥ 1 und u > 0, oder falls ν ≥ 1 ist.

*Beweis.* *u ≤ 0:* Dann ist N ≥ 1. Exakt ist

```
1/s − 1 + (u/s)D − β(1 − D) = ζ/s − 1 + n(q + u)²/(ζs) .                                                       (4)
```

Also E ≥ ζ/s − 1 + ln s + ln(1 + βN) ≥ ln ζ + ln(1 + q/ζ) = 0, denn ζ/s + ln s ist bei s = ζ am kleinsten.
Streng: Ist T ≤ 0, dann war βf ≥ βN > ln(1 + βN). Ist T > 0, dann ist Y < 1 und h(1/Y) > h(Y).

*u > 0, D ≥ 1:* −gz' = β(f − 1 + D) ≥ 0, (u/s)D ≥ 0 und h(1/s) > 0.

*u > 0, ν ≥ 1:* Aus −ln X ≤ 1/X − 1 mit X = s(1 + βN) folgt E ≥ [M₂ − ζ/M₁]/s mit

```
M₁ = ζ(1 + βN) ,        M₂ = 1 + uD − sβ(1 − D) .                                                             (5)
```

(Denn (w/s)(1 − D) = 1/s − 1 + (u/s)D.) Es genügt also M₁M₂ > ζ. Für c = 1 ist M₁ = 1 + q(N − 1) ≥ 1 − ℓqu und M₂ = ζ + n(u + q)²/ζ. Setze X' = 1 − M₁ und Z' = M₂ − ζ. Wegen N ≥ 0 ist M₁ ≥ ζ, also
M₁M₂ − ζ = −X'ζ + M₁Z' ≥ ζ(Z' − X'), und Z' − X' ≥ n(u + q)² − ℓqu ≥ (4ν − 1)ℓqu > 0. ∎

**Damit ist Q < 0 für ν > 1 erledigt, und für ν ≤ 1 der Bereich Q ≤ −1/δ:** Dort ist für u > 0 auch D ≥ −δQ ≥ 1.

## 7. Weniger Immune als im Gleichgewicht: ν ≤ 1 und −1/δ < Q < 0

**Lemma 4.** Sei κ ≤ γ, ν ≤ 1, bq < 1 und c = b/(ℓR). Dann ist F > 0. (Die Bedingung an δ wird hier nicht gebraucht.)

*Größen.* Setze k = (1 + P/(1 + δ))/R, g₀ = (1 − ν)k und K = c/δ + 1/R. Dann ist

```
1 − c = g₀ ,     K = (1 + ν/δ) k ,     also  0 ≤ g₀ ≤ k ≤ K ,  1/R ≤ k ≤ 1 ,  0 < c ≤ 1 ,     und  nq < ζ .
```

Das Letzte ist bq < 1. Mit η := w − q, also s = ζ − η, ist D = q − nη und 1 − D = ζ + nη.

**(i) w ≥ q, also η ≥ 0.** Exakt ist

```
E = h(ζ/s) + g₀q + nη( w/s − cq/ζ ) + ln( 1 − g₀q + bKq² + bqη/R ) .                                           (6)
```

Wegen w/s ≥ q/ζ ≥ cq/ζ ist E ≥ g₀q + ln(1 − X₀) mit X₀ = g₀q − bKq² < 1. Ist X₀ ≤ 0, dann ist E > 0: Für g₀ > 0 ist es das erste Glied, für g₀ = 0 ist X₀ < 0. Ist X₀ > 0, dann ist −ln(1 − X₀) < X₀/(1 − X₀), und X₀/(1 − X₀) ≤ g₀q
heißt g₀q − bKq² ≤ g₀q − g₀qX₀, also g₀X₀ ≤ bKq. Das stimmt wegen X₀ ≤ g₀q und g₀² ≤ g₀ ≤ K.

**(ii) w < q.** Wie bei (5) genügt M₁M₂ ≥ ζ, und zwar „>“ oder s(1 + βN) ≠ 1 für die Strenge. Setze ε = q − w > 0, also u = ε − q. Exakt ist

```
M₁ = 1 − g₀q + bq(Kq − ε/R) ,       M₂ = ζ(1 + g₀q) + g₀(1 − n)qε + nε²(1 + cq/ζ) .
```

**(ii a) 0 ≤ w < q.** Wegen K ≥ k ≥ 1/R ist Kq − ε/R ≥ kw ≥ g₀w. Setze X = g₀q(1 − w) ≤ q. Mit ζ + ε = 1 − w folgt

```
M₁ ≥ 1 − X + n g₀qw > 0 ,          M₂ ≥ ζ + X + nε(ε − g₀q) .
```

Außerdem ist q − X = q(1 − g₀ + g₀w) ≥ qw ≥ g₀qw, denn (1 − g₀)(1 − w) ≥ 0. Es ist (1 − X)(ζ + X) − ζ = X(q − X) ≥ 0.

*Fall ε ≥ g₀q:* Dann ist der letzte Summand in M₂ ≥ 0 und M₁M₂ ≥ (1 − X)(ζ + X) ≥ ζ.

*Fall ε < g₀q,* also w > (1 − g₀)q ≥ 0. Die untere Schranke für M₂ ist auch hier ≥ 0, denn nε ≤ nq ≤ ζ und g₀q − ε ≤ 1. Man darf die beiden Schranken also multiplizieren:

```
M₁M₂ − ζ ≥ X(q − X) + n g₀qw(ζ + X) − nε(g₀q − ε)(1 − X) − n² g₀qw ε(g₀q − ε) .
```

Es ist g₀q − ε = w − (1 − g₀)q ≤ g₀w (weil w ≤ q). Im letzten Glied ist nε ≤ nq ≤ ζ und g₀q − ε ≤ w, es ist also höchstens n g₀qw·ζw. Im vorletzten ist ε(g₀q − ε) ≤ (q − w)g₀w. Zusammen

```
M₁M₂ − ζ ≥ X(q − X) − n g₀w q · d ,      d = q − w(1/q − 1 + q) − (2q − w) g₀(1 − w) .
```

(Denn q·d = (q − w)(1 − X) − q[ζ(1 − w) + X].) Zu zeigen ist nur etwas für d > 0. Wegen nq ≤ ζ ist n g₀wq·d ≤ ζg₀w·d.
- *q ≤ 1/2:* Aus g₀ > 1 − w/q und 2q − w ≥ q folgt (2q − w)g₀(1 − w) ≥ (q − w)(1 − w), also d ≤ w(2 − 1/q − w) ≤ 0.
- *q ≥ 1/2:* Es ist d ≤ q − w(1/q − 1 + q) ≤ q(1 − w), also ζg₀w·d ≤ ζg₀wq(1 − w). Und X(q − X) = g₀q²(1 − w)(1 − g₀ + g₀w) ≥ g₀q²(1 − w)w. Wegen ζ ≤ q reicht das.

*Streng:* In (5) gilt „>“, sobald s(1 + βN) ≠ 1 ist. Für w = 0 ist s(1 + βN) = 1 + βN > 1 (Fall ε = q ≥ g₀q). Für 0 < w < q und g₀ > 0 ist X(q − X) > 0. Im Fall ε ≥ g₀q ist damit M₁M₂ > ζ. Im Fall ε < g₀q ist für d ≤ 0 dasselbe richtig.
Für d > 0 ist q > 1/2, also ζ < q, und die letzte Abschätzung ist streng. Für g₀ = 0 (ν = 1) ist X = 0, und M₁ > 1, weil Kq − ε/R ≥ kw > 0 ist.

**(ii b) w < 0, also u > 0, ε = u + q.** Wegen N ≥ 0 ist M₁ ≥ ζ. Sei X' = 1 − M₁ und Z' = M₂ − ζ. Es ist

```
X' ≤ g₀q + bqu/R ,          Z' ≥ g₀q(ζ + ε) + nε(ε − g₀q) ≥ g₀q(1 + u) + nu(u + q) ,
```

denn K ≥ 1/R, ζ + ε = 1 + u und ε − g₀q ≥ u. Mit 1 − 1/R = P/R folgt

```
Z' − X' ≥ qu( g₀ − 1/R + nP/R ) + nu² = (qu/R)[ (1 − ν)P/(1 + δ) − ν + ν(1 + δ)/(ν + δ) ] + nu² ≥ 0 ,
```

weil ν + δ ≤ 1 + δ ist. Wie in Lemma 3 ist M₁M₂ − ζ ≥ ζ(Z' − X') ≥ 0. Streng, weil s(1 + βN) > 1 ist. ∎

## 8. Etwas mehr Immune als im Gleichgewicht: 0 < Q < 1

Hier ist g = ρQ > 0. Ist T ≥ 0, also v ≤ e, dann hilft das Glied −g(γ − 1)y*(v − e) ≥ 0. Sonst sei τ = −T ∈ (0, 1) und Θ = θτ ∈ (0, 1). Es ist y*(v − e) = yτ ≤ Nτ und, für Θ ∈ (0, 1), h(1 − Θ) > Θ²/2. Nach (d) ist δ(γ − 1)τ ≤ Θ. Der Verlust ist also

```
g(γ − 1)y*(v − e) ≤ (ρ/δ) QΘN .                                                                               (7)
```

Setze Θ = 0 für T ≥ 0. Dann gilt immer h(1 + θT) − g(γ − 1)y*(v − e) ≥ Θ²/2 − (ρ/δ)QΘN, streng für T ≠ 0. Weiter ist ψ := s h(1/s) = 1 − s + s ln s, für s ≥ 1 ist sψ ≥ u²/2 (die Differenz hat Wert und Ableitung null bei s = 1 und die Ableitung 2(1 − s + s ln s) ≥ 0),
und für s < 1 ist h(1/s) ≥ u²/2 (Reihe).

**Fall ν ≤ 1**, ρ = δ²P/((1 + δ)R). Dann ist, mit K₁ = 1 − s(1 − ν)δ/(RA),

```
(u/s)D + ρQ[(1 − ν)ℓu + (1 + δ)Q] = nu²/s − δuQK₁/s + (δ²P/R)Q² .                                              (8)
```

- *u > 0:* Aus 1 ≤ s ≤ R folgt 0 ≤ K₁ ≤ bP/R ≤ 1 (bP/R ist der Wert bei s = 1). Also ist
  (δuQK₁/s)² ≤ δ²u²Q²·bP/(Rs²) ≤ 4 · (ψ + nu²)/s · δ²PQ²/(2R), weil 2s(ψ/u² + n) ≥ 1 + 2n ≥ b ist. Damit deckt h(1/s) + nu²/s zusammen mit der Hälfte des letzten Glieds in (8) das gemischte Glied. Übrig ist δ²PQ²/(2R) + Θ²/2.
  Der Verlust (7) ist wegen N ≤ 1 höchstens (P/R)δQΘ ≤ Θ²/2 + (P/R)²δ²Q²/2, und das ist höchstens, was übrig ist.
  **F > 0:** Für T ≠ 0 war schon (7) mit h streng. Für T = 0 bleibt δ²PQ²/(2R) > 0.
- *u ≤ 0,* w = −u: K₁ > 0, das gemischte Glied hilft. Es ist N ≤ 1 + ℓw, und ρℓ/δ = δ/(AR) ≤ 1/R. Der Verlust ist mit Q < 1 also höchstens (P/R)δQΘ + wΘ/R.
  Dagegen steht w²/2 + Θ²/2 + (δ²P/R)Q². Wegen 1/R = 1 − P/R reicht wΘ ≤ (w² + Θ²)/2 mit Gewicht 1/R und δQΘ ≤ Θ²/2 + δ²Q² mit Gewicht P/R. **F > 0:** Für T ≠ 0 wieder wegen h. Für T = 0 bleibt (δ²P/R)Q² > 0.

**Fall ν > 1**, also δ ≤ 1 nach (d), und ρ = tδ² mit t = 1/(nR). Es ist t(1 + δ) = (1 + δ/ν)P/R und t ≤ 1, denn ν + δ ≤ ν(1 + δ). Weiter ist ρ(ν − 1)ℓ ≤ ρn = δ²/R.
- *u > 0:* Das gemischte Glied ist höchstens δuQ(1/s + δ/R) = (δuQ/s)(1 + δσ) mit σ = s/R ∈ [1/R, 1]. Sein Quadrat ist höchstens 4 · (ψ + nu²)/s · ρ(1 + δ)Q²/2, falls (1 + δσ)² ≤ (1 + 2ns)t(1 + δ) ist (wieder sψ ≥ u²/2).
  Rechts steht t(1 + δ) + 2σ(1 + δ) ≥ P/R + 2σ + 2δσ ≥ 1 − σ + 2σ + 2δσ, denn P/R = 1 − 1/R ≥ 1 − σ. Und das ist ≥ 1 + 2δσ + δ²σ² wegen δ, σ ≤ 1. Übrig ist ρ(1 + δ)Q²/2 + Θ²/2.
  Der Verlust ist höchstens tδQΘ ≤ Θ²/2 + t²δ²Q²/2, und t² ≤ t(1 + δ).
- *u ≤ 0,* w = −u: Es hilft das Glied (u/s)(−δQ) = δwQ/s ≥ δwQ, auch −ρQ(ν − 1)ℓu ≥ 0. Der Verlust ist höchstens tδQΘ(1 + ℓw). Wegen tℓ = 1/(νR) < 1 und Θ ≤ 1 ist tδQΘℓw ≤ δwQ. Und tδQΘ ≤ Θ²/2 + tδ²Q²/2, während Θ²/2 + ρ(1 + δ)Q² zur Verfügung steht.

In beiden Unterfällen bleibt wegen t² < t(1 + δ) und Q > 0 ein Rest, also F > 0. ∎

Damit ist die Behauptung aus Abschnitt 5 gezeigt. F = 0 kommt nur bei Q = 0 vor (bei Q ≥ 1 ist h(1/s) > 0), dort mit s = 1 und T = 0.

## 8a. Erweiterung: ν ≤ 1 und 0 < Q < 1 unter einer schwächeren Bedingung

(d) wurde bei ν ≤ 1 nur in Abschnitt 8 benutzt. Hier wird dieser Fall mit **derselben** Funktion, ρ = δ²P/((1 + δ)R), unter weniger Voraussetzungen gezeigt. Der Anstoß kam vom Prüfer (`pruefungen/pr-153.md`, Abschnitt 2). Setze

```
Λ = δ(γ − 1)/θ ,    B = bP/R = [PA + ν(1 + δ)]/(AR) ∈ (0, 1] ,    Ξ = Λ²P/((1 + δ)²R) ,

(e)      κ ≤ γ ,   ν ≤ 1 ,   Ξ ≤ 2 − B    und    Λδ/(AR) ≤ δB + √( (1 + 2n)(1 − Ξ/2) ) .
```

**Lemma 5.** Unter (e) ist F > 0 für 0 < Q < 1.

*Beweis.* Θ und K₁ wie in Abschnitt 8, Θ = 0 für T ≥ 0. Nach Definition von Λ ist jetzt δ(γ − 1)τ = ΛΘ, der Verlust ist also höchstens (ρ/δ)ΛQΘN. Es ist (ρ/δ)Λ = δ√(ΞP/R) und ρℓ/δ = δ/(AR). (8) gilt unverändert, denn dort kommt (d) nicht vor.

- *u > 0:* Es ist 0 ≤ K₁ ≤ B. Wegen 2s(ψ + nu²) ≥ bu² und bP/R = B ist

  ```
  4 · (ψ + nu²)/s · (B/2)(δ²P/R)Q² ≥ 4 · bu²/(2s²) · (B/2)(δ²P/R)Q² = (δuQB/s)² ≥ (δuQK₁/s)² .
  ```

  Das gemischte Glied in (8) ist also durch h(1/s) + nu²/s und den Anteil B/2 des letzten Glieds gedeckt. Übrig ist (1 − B/2)(δ²P/R)Q² + Θ²/2. Wegen N ≤ 1 ist der Verlust höchstens δ√(ΞP/R)QΘ ≤ Θ²/2 + (Ξ/2)(δ²P/R)Q², und Ξ/2 ≤ 1 − B/2.
- *u ≤ 0,* w = −u: Es ist s ≤ 1, also K₁/s = 1/s − (1 − ν)δ/(RA) ≥ K₁|_{s=1} = B. Mit h(1/s) ≥ w²/2 und nu²/s ≥ nw² stehen zur Verfügung

  ```
  (1/2 + n)w² + Θ²/2 + δBwQ + (δ²P/R)Q² .
  ```

  Wegen N ≤ 1 + ℓw ist der Verlust höchstens δ√(ΞP/R)QΘ + (Λδ/(AR))wΘQ. Teile Θ²/2 in die Anteile Ξ/2 und 1 − Ξ/2, beide sind ≥ 0 wegen Ξ ≤ 2 − B < 2. Der erste gibt (Ξ/4)Θ² + (δ²P/R)Q² ≥ δ√(ΞP/R)QΘ.
  Der zweite gibt (1/2 + n)w² + (1/2)(1 − Ξ/2)Θ² ≥ wΘ√((1 + 2n)(1 − Ξ/2)). Wegen Q, Θ ≤ 1 ist wΘ ≥ wΘQ und wQ ≥ wΘQ, und die zweite Hälfte von (e) deckt den Rest.

*Streng:* Für T < 0 ist h(1 − Θ) > Θ²/2. Für T ≥ 0 ist der Verlust ≤ 0, und (1 − B/2)(δ²P/R)Q² > 0 beziehungsweise (δ²P/R)Q² > 0 bleibt übrig. ∎

**Folge.** Für ν ≤ 1 darf in der Behauptung aus Abschnitt 5 (d) durch (e) ersetzt werden. Alles andere (Q ≥ 1, Q = 0, Abschnitt 6 und 7) braucht dort nur κ ≤ γ. Abschnitt 9 gilt wörtlich.

**Was (e) enthält** (jeweils κ ≤ γ und ν ≤ 1):

- **(d), also Λ ≤ 1.** Es ist Ξ ≤ P/R ≤ 1 ≤ 2 − B, und Λδ/(AR) ≤ 1/R = 1 − P/R ≤ √(1 − P/(2R)) ≤ √(1 − Ξ/2).
- **Die Bedingung des Prüfers,** Λ ≤ min((1 + δ)√(R/P), P(ν + δ) + ν(1 + δ)). Die erste Hälfte ist Ξ ≤ 1, die zweite ist Λδ/(AR) ≤ δB.
- **(e'):** Λ ≤ 1 + δ und δ²(1 + δ) ≤ 4ν(ν + δ). Es ist Ξ ≤ P/R ≤ 1, also (1 + 2n)(1 − Ξ/2) ≥ 1/2 + n ≥ n = ν(1 + δ)/(AP). Und (Λδ/(AR))² ≤ δ²(1 + δ)²/(A²R²) ≤ ν(1 + δ)/(AP), denn das heißt δ²(1 + δ)P ≤ νAR², und es ist R² = (1 + P)² ≥ 4P.
- **(e''):** γ ≤ r und P ≥ 1. Dann ist θ = γ/r, also Λ = δ(γ − κ)/γ ≤ δ. Damit ist Ξ < 1, und Λδ/(AR) ≤ δ²/(AR) ≤ δPA/(AR) ≤ δB wegen A ≥ δ.

In Abschnitt 1 stehen (e') und (e'') in den ursprünglichen Raten: δ wird zu δ/Γ, ν zu (ν + μ)/Γ. P ≥ 1 heißt x* ≤ 1/2, r ≥ γ heißt α + κ ≥ γ (μ steht auf beiden Seiten).

## 9. Konvergenz

Wie [N], Abschnitt 8, auf der ω-Limesmenge Ω eines Verlaufs mit Infizierten. Mit den Gewichten c_i > 0 des Infektionsteils ([N], Abschnitt 7, dort γ_i) und V_inf = Σ_i { c_i𝒢(x_i) + (v_a/F_a)𝒢(a_i) + (v_y/F_y)𝒢(y_i) } von dort ist, **in den alten Einheiten**,

```
V = V_inf + Σ_i c_i J_i* U_i ,        U_i = L_i + S_i/Γ_i    in Städten mit (d) oder (e) .
```

L_i ist die Formel aus Lemma 1 mit den alten Raten r_i, γ_i. S_i ist S aus Abschnitt 5, gebildet mit z_i/(a_i* + y_i*), δ_i/Γ_i, ν_i/Γ_i und P_i. Der Faktor 1/Γ_i kommt von der Zeiteinheit: In L steckt er schon in 1/r, S ist dagegen eine reine Zahl. Γ_i ist je Stadt verschieden. In Städten nach [N] ist U_i das von dort.

1. Auf Ω ist x ≤ 1, also s ≤ R, und x ist nach unten beschränkt. Ω enthält einen Punkt mit Infizierten, und auf dem ganzen Verlauf (von −∞ bis ∞) durch ihn sind alle a_i, y_i, J_i > 0 ([N], Abschnitt 8, Punkt 1 und 2).
2. Auf ihm ist auch z > 0: Ein beschränkter Verlauf für alle Zeiten erfüllt z(t) = ∫₀^∞ e^{−δτ}(κa + γy + νx)(t − τ)dτ. (Das ist der Grund, z so zu definieren. z enthält bei Geburten mehr als die Immunen, das stört nicht.)
3. V ist dort endlich und ≥ 0. S(z(t)) ist lokal Lipschitz, seine Ableitung ist fast überall g(z)z': An einer Sprungstelle von g ist z' = 0 oder die Zeit ist isoliert. Also fällt V nach Abschnitt 4 bis 8.
   V hält alle a_i von 0 fern (Gewicht c_iJ_i* > 0 vor dem Logarithmus), damit y_i, und dann auch z_i nach der Formel in 2 (für t ≥ 0 aus z' ≥ −δz + Zufluss).
4. Verschiebt man den Verlauf um t_n → ∞, konvergiert eine Teilfolge auf beschränkten Zeiträumen gegen einen Verlauf in Ω, auf dem V konstant ist (V ist auf dem kompakten Bereich stetig, für Städte nach [N] wie dort).
5. Dort ist in jeder Stadt mit (d) oder (e) F = 0 für fast alle Zeiten, also z = z*, s = 1, T = 0, aus Stetigkeit immer. x und z sind konstant, also auch a + y = 1, und e = v gibt dann e = v = 1. Städte nach [N] sind dort ebenfalls im Gleichgewicht ([N], Abschnitt 8).
6. Das Gleichgewicht liegt also in Ω. Es ist für alle Raten lokal asymptotisch stabil ([I], Teil D). Der Verlauf läuft hinein. ∎

## 10. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, etwa eine Minute, Ausgaben in `results/`. Bis auf `symbolic.py` ist alles Gleitkommarechnung, also Prüfung und kein Beweis.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `symbolic.py` | alle Identitäten aus Abschnitt 3 bis 8, exakt | stimmt | zwei absichtlich falsche fallen auf |
| `inequality.py` | F ≥ 0 unter (d), 32 Millionen Zustände, Raten bis e^±8, viele Städte genau am Rand von (d) | nie verletzt | ohne U, halbe und doppelte Steigung g, (d) um Faktor 20 verletzt: jedes Mal verletzt |
| `steps.py` | die einzelnen Abschätzungen aus Abschnitt 4 bis 8a, auch Lemma 3 für u > 0, (7) und die Schlussabschätzungen für ν > 1, je 3 Millionen Parametersätze | nie verletzt | neun absichtlich falsche: alle verletzt |
| `steps.py` | (e) folgt aus (d), aus der Bedingung des Prüfers und aus (e') | nie verletzt | eine der neun |
| `inequality.py extended` | F ≥ 0 unter (e) in Städten, die (d) verletzen, 16 Millionen Zustände | nie verletzt | erste oder zweite Hälfte von (e) um mehr als Faktor 4 verletzt: 510 und 110 verletzte Zustände |
| `network.py extended` | V auf 450 Netzen, in jedem mindestens eine Stadt mit (e), aber ohne (d) | steigt nie | ohne S und L: 110 von 450 steigen. Ohne L: 7, **schwache Kontrolle** |
| `network.py` | V auf 450 Netzen, 1 bis 4 Städte, beliebige Starts mit x ≤ 1, z > 0 | steigt nie | ohne S und L: 107 von 450 steigen. Ohne L: 4 von 450, **schwache Kontrolle** |

In `network.py` waren einzelne Netze am Ende der Rechenzeit noch weit weg (Abstand bis 0,49 in x/x*). V fiel dort durchgehend, sie sind also langsam und kein Widerspruch.

**Suche nach Gegenbeispielen außerhalb des Satzes** (`search.py`, `sh run_all.sh search`): Kann eine einzelne Stadt eine periodische Ansteckungswelle von außen verstärken? Gesucht wird über den Verlauf der Welle und die Raten zugleich.
Positivkontrolle bestanden: Eine Kette mit 4 Immunstufen wird gefunden, eine mit 2 nicht.

| Bereich | Läufe | I < 0 (Verstärkung) | kleinster Wert I/Größe |
|---|---|---|---|
| Kontrolle, 4 Immunstufen | 488 | **43** | −0,011 |
| Kontrolle, 2 Immunstufen | 530 | 0 | +0,0014 |
| κ < γ, (d) verletzt, 5δ > 6ν (enthält auch Städte mit (e)) | 1.705 | 0 | +0,0028 |
| κ > γ, (a) aus [N] verletzt | 1.755 | 0 | +0,00012 |

Die kleinsten Werte liegen am Rand der zugelassenen Raten (Faktor bis e^±5). Bei κ > γ ist der Abstand zu 0 klein, dort sagt die Suche am wenigsten. Netze mit κ ≤ γ und langer Immunität, die (d) erfüllen, sind durch den Satz erledigt.

**Das ist ein Hinweis, kein Beleg.**

## 11. Was offen bleibt

Für mehrere Städte:

1. **κ ≤ γ mit sehr kurzer Immunität,** soweit keine Zeile aus [N] greift. (Nachtrag: erledigt durch `verallgemeinerung/impfung-netz-alle-raten/SATZ.md` (behauptet).) Genau sind das zwei Bereiche, Λ wie in Abschnitt 1:
   - **ν + μ ≤ Γ und (e) verletzt.** Dann ist immer Λ > 1, also δ(γ − κ) > Γ · min(α + κ + μ, γ + μ). Ist γ ≤ α + κ, dann ist außerdem x* > 1/2 und δ > Γ. Es geht also um kurze Immunität bei schwacher Durchseuchung, oder um ein erstes Stadium, das im Mittel länger dauert als das zweite.
   - **ν + μ > Γ und (δ > Γ oder Λ > 1).** Hier ist nichts Neues dazugekommen.

   Gebraucht werden die Bedingungen nur im Bereich 0 < Q < 1. Für Q < 0 gilt der Beweis für alle Raten mit κ ≤ γ.
   Mit diesem g ist (1) außerhalb für **manche** Städte wirklich falsch (Kontrollen in `inequality.py`), für andere gilt sie trotzdem. Beispiel des Prüfers: α = γ = 1, κ = μ = 0, ν = 1/4, δ = 10, x* = 1/2 verletzt (d) um den Faktor 20, und (1) gilt. Diese Stadt fällt jetzt unter (e'').
   Für die Städte, in denen (1) falsch ist, bräuchte man eine andere Funktion, vermutlich mit y.
2. **κ > γ, wenn (a) aus [N] und die alte Bedingung verletzt sind.** Hier trägt die Funktion nicht (Lemma 2 braucht a* ≤ θ und κ ≤ 1).
3. Mehr als zwei Stadien, mehr als eine Immunstufe, Todesfälle durch die Krankheit.

**Wie viel (e) bringt** (`coverage.py`, zufällige Raten mit κ ≤ γ, ν ≤ Γ, Immunität kürzer als die Infektion, x* zwischen 0,05 und 0,95): Von den Städten, die [N] ohne (M) nicht abdeckt, erreicht (d) 5 bis 20 %, mit (e') und (e'') sind es 45 bis 51 %, mit (e) 80 bis 91 %. Die Anteile hängen von der Auswahl ab.

Ein lineares Programm fand für alle rund 450 geprüften Raten in 1 und 2 eine passende Funktion aus einer größeren Familie, siehe `versuche/impfung-netz-langsam.md`. Das spricht dafür, dass die Aussage auch dort stimmt, ist aber kein Beleg.

## 12. Schwache Stellen

1. **Nur eine zweite Sitzung desselben KI-Modells hat den Beweis geprüft.** Für Abschnitt 8a kam der Anstoß von ihr, sie empfiehlt dort eine dritte, frische Lesung. Am heikelsten: Lemma 4 (ii a) mit den Schranken für d, Lemma 2, die Fälle in Abschnitt 8 und 8a und der Übergang von [N] zu (1) mit dem Glied h(j/e).
2. Abschnitt 4 und 9 stützen sich auf [I], Formel (3), Schritt 4 und Teil D, und auf [N], Abschnitt 7 und 8. Diese Texte haben nur Sitzungen desselben KI-Modells geprüft.
3. Ob das Ergebnis neu ist, wurde nicht gesucht.

## 13. Änderungen

**Von `8e023f1` zum jetzigen Stand** (nur Text und eine Beschriftung, Befunde aus `pruefungen/pr-153.md`, Abschnitt 7):

- Abschnitt 1: Im Kasten stehen bei (e') und (e'') jetzt auch κ ≤ γ und ν + μ ≤ Γ. Neuer Satz, welches x* im Netz gemeint ist.
- `steps.py`: Die Kontrolle „without delta w Q“ sagt jetzt, dass sie auch den Verlust in w 30-mal so groß macht. Dieselbe Zeile in `results/steps.txt`. Gerechnet wird dasselbe.
- Abschnitt 4 und 9: Das Gewicht heißt c_iJ_i* statt B, B ist jetzt nur noch bP/R in Abschnitt 8a.
- Abschnitt 14: Hinweis, dass die Schätzung nicht geprüft ist. Kopf und Abschnitt 12: Prüfstand.

**Von `30be0d6` zu `8e023f1`:**

**Unverändert:** Abschnitt 3 bis 8 (der ganze Beweis für (d)) und die Konvergenz in Abschnitt 9, bis auf die Formel für V.

| Wo | Was |
|---|---|
| Abschnitt 8a, neu | Lemma 5 mit Beweis, Bedingung (e), (e') und (e'') |
| Abschnitt 1 und 2 | (e), (e') und (e'') in den ursprünglichen Raten, „oder (e)“ im Satz |
| Abschnitt 1 | Befund 4: Der Grund nennt jetzt beide Teile der Funktion. Befund 5: „mindestens alle 2 Jahre“ gilt für Zeile (b), mit (M) knapp 3 Jahre |
| Abschnitt 9 | Befund 3: V als Formel in den alten Einheiten, mit dem Faktor 1/Γ_i. In Punkt 5 „oder (e)“ |
| Abschnitt 10 | Befund 2: Die fehlenden Abschätzungen sind in `steps.py` ergänzt. Neue Läufe zu (e) |
| Abschnitt 11, Punkt 1 | Befund 1: „für manche Städte falsch“ statt „wirklich falsch“. Offener Rest genau angegeben |
| Kopf, Abschnitt 12, 13, 14 | Prüfstand, diese Liste, Lean-Abschätzung |
| Programme | `city.py`, `steps.py`, `inequality.py`, `network.py`, `coverage.py`, `run_all.sh` erweitert. Die alten Ausgaben kommen Zeichen für Zeichen wieder heraus, in `steps.txt` und `coverage.txt` mit neuen Zeilen dahinter oder dazwischen |

## 14. Aufwand für einen Beweis in Lean

**Schätzung des Verfassers, weder erprobt noch geprüft:** etwa 2.500 bis 4.000 neue Zeilen. Zum Vergleich: `lean/SIRS/TwoStage/` (dasselbe Netz ohne Impfung) hat rund 2.700 Zeilen, `lean/SIRS/VaccinatedStages/` (eine Stadt mit Impfung) rund 6.500. Nur Dateinamen, Kopftexte und Aussagen angesehen, nichts gebaut.

| Teil | Vorhanden | Neu |
|---|---|---|
| Modell, Lösungen, Positivität | `TwoStage/Statement`, `Dynamics`: Netz ohne Impfung. `VaccinatedStages/Dynamics`: Impfung, eine Stadt | beides zusammenführen, mittlerer Aufwand, wenig Risiko |
| Gleichgewicht, R0 | `TwoStage/Reduction`, `Unified/Equilibrium`. `Unified` erlaubt schon Impfung im Netz, aber nur ein Stadium | Umrechnung für zwei Stadien mit Impfung |
| Infektionsteil über das Netz | `TwoStage/LyapunovV`: `Vdot_eq`, `infectionLoss_add_mixLoss_ge` (das ist Lemma 1 mit anderem θ), `exists_weights` | θ austauschen, Fall θ = 1 ergänzen oder durch θ knapp unter 1 vermeiden |
| Ungleichung (1) | nichts Passendes, `VaccinatedStages/Normal` hat ähnliche Einheiten | Lemma 2 bis 5, reine Ungleichungen in reellen Zahlen. **Hauptarbeit** |
| Funktion S mit Knicken | nichts Passendes | S hat bis zu zwei Knicke (Q = 1 und Q = −1/δ). `tendsto_of_strictLyapunov` verlangt aber eine Ableitung und eine **stetige** Schranke dafür. Der Baustein muss verallgemeinert oder g geglättet werden. **Größtes technisches Risiko** |
| x ≤ X | `VaccinatedStages/Dynamics`: `exists_x_lt`, `x_lt_of_lt` für eine Stadt | für alle Städte zugleich. (1) gilt nur für x ≤ X, das muss erst erreicht werden |
| Konvergenz, Stabilität, R0 ≤ 1 | `Dynamics/Convergence` (`tendsto_of_strictLyapunov`), `Threshold/Stability` (`stable_of_antitone`), `TwoStage/Main` | V braucht keine Vorgeschichte, das passt zu diesen Bausteinen. Teil D aus [I] wird dann nicht gebraucht |

**Empfehlung:** Zuerst Lemma 4 (ii a) und S mit den Knicken. Gelingen die beiden, ist der Rest Fleißarbeit. Nur Städte mit (d) und (e) nehmen: Die Zeilen (b) und (c) aus [N] brauchen die Vorgeschichte und wären deutlich teurer.
