# Beliebige Infektionsverläufe: Wann läuft jeder Verlauf ins Gleichgewicht?

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweise von Hand, nicht in Lean. Ein Prüfer hat sie gelesen und keinen Fehler gefunden
(`pruefungen/pr-046.md`, Stand `8cc6bb7`). Danach sind zwei seiner Befunde zum erklärenden Text eingearbeitet, diese Änderungen hat er nicht gelesen. Kein Mathematiker hat das gelesen. Neuheit ist
**nicht** geprüft (Abschnitt 8). Rechnungen in Gleitkomma sind Hinweise, keine Belege. Das Gegenbeispiel ist exakt gerechnet.

## 1. Antwort

Gefragt war: beliebig viele Städte, **eine** Immunstufe, die Infektion läuft durch beliebig viele Stadien mit eigener Dauer, Ansteckungskraft und direkter Genesung.
Läuft bei R0 > 1 jeder Verlauf mit Infizierten in das eine Gleichgewicht?

| Infektionsverlauf | Ergebnis |
|---|---|
| Ganz beliebig, ab **drei** Stadien | **Nein.** Exaktes Gegenbeispiel, schon in einer Stadt |
| Reine Kette mit **zwei** Stadien, Ansteckungskraft beliebig | **Ja**, ohne Zusatzbedingung |
| Zwei Stadien¹, direkte Genesung aus dem ersten höchstens so schnell wie aus dem zweiten (κ ≤ γ) | **Ja**, die alte Bedingung (K) aus `erweiterung/SATZ.md` entfällt |
| Zwei Stadien¹, κ > γ | **Ja**, falls δκ < γ(α + κ). **Sonst offen** |
| Beliebig viele Stadien und Verzweigungen, Ansteckungskraft beliebig, in jedem Stadium **dieselbe** direkte Genesungsrate | **Ja**, ohne Zusatzbedingung |
| Mehrere Schweregrade, jeder davon wie in der Zeile darüber | **Ja**, wenn die Immunität im Mittel mindestens so lange hält wie die Infektion beim langwierigsten Schweregrad. Schärfer: Bedingung (P) |

¹ Jede Infektion beginnt im ersten Stadium, und es gibt keinen Weg vom zweiten zurück ins erste. Zwei Stadien ohne diese Einschränkung sind nur abgedeckt, soweit sie unter die letzten beiden Zeilen fallen.

Verschiedene Städte dürfen verschiedene der Ja-Zeilen erfüllen.

**Warum es ab drei Stadien scheitert:** Ein spätes Stadium, das kaum noch ansteckt, wirkt wie eine weitere Immunstufe. Die Zeit bis zur nächsten Ansteckbarkeit wird
dadurch scharf getaktet, und das erzeugt Wellen. Es ist also der bekannte Effekt mehrerer Immunstufen in anderer Gestalt.

## 2. Modell

Der Stadtindex i fehlt, wo nur eine Stadt vorkommt. S_i ist die endliche Menge der Infektionsstadien in Stadt i, I_q der Anteil in Stadium q.

```
x'   = μ(1 − x) + δz − J                    J_i = x_i Σ_q W_iq I_q      (Summe über die Stadien aller Städte)
I_q' = b_q J + Σ_p t_pq I_p − R_q I_q       R_q = ρ_q + μ + Σ_p t_qp
z'   = Σ_q ρ_q I_q − (δ + μ) z              x + Σ_q I_q + z = 1
```

b_q: Anteil der Neuinfizierten, der in q beginnt (Summe 1). t_pq: Übergangsrate von p nach q. ρ_q: direkte Genesungsrate. μ: Geburten und Todesfälle, Neugeborene sind
empfänglich, die Krankheit tötet nicht.

**Voraussetzungen.** δ > 0, alle anderen Größen ≥ 0. Jedes Stadium ist von einer Neuansteckung aus erreichbar, und aus jedem Stadium genest man irgendwann.
Sei K_ij die erwartete Zahl der Ansteckungen, die ein Neuinfizierter aus j in einem ganz empfänglichen i verursacht. K ist irreduzibel (bei einer Stadt: positiv).
R0 ist der Spektralradius von K. **Start mit Infizierten** heißt: Jemand ist in einem Stadium, aus dem man noch anstecken kann oder dorthin gelangt.

Das Gleichgewicht bei R0 > 1 existiert, ist eindeutig und positiv. Der Beweis in `erweiterung/SATZ.md`, Abschnitt 5, Punkt 1 benutzt nur, dass im Gleichgewicht alle Anteile
Vielfache von J_i sind. Das gilt hier ebenso. `*` bezeichnet dieses Gleichgewicht.

**Typ I (zwei Stadien, SAIRS).** Stadien a und y, a' = J − ra, y' = αa − gy, z' = κa + γy − dz mit r = α + κ + μ, g = γ + μ, d = δ + μ, α, γ > 0 und **0 ≤ κ ≤ γ**.
Enthalten ist SEIRS (κ = 0 und a nicht ansteckend).

**Typ II (Schweregrade).** Ein Neuinfizierter gehört mit Wahrscheinlichkeit m_k > 0 zu Schweregrad k = 1, …, K. Innerhalb eines Schweregrads sind Stadien, Übergänge und
Ansteckungskraft beliebig, zwischen Schweregraden gibt es keine Übergänge. In jedem Stadium von k ist die direkte Genesungsrate dieselbe, r_k > 0, mit r_1 < r_2 < … < r_K.
Verlangt wird

```
(P)   δ ≤ r_1    oder    r_1 < δ < r_2  und  Σ_k m_k r_k/(δ − r_k) > 0        (r_2 = ∞ bei K = 1)
```

Bei K = 1 gilt (P) immer. Die Dauer der Infektion ist in Typ II ohne Sterbefälle eine Mischung von Exponentialverteilungen.

## 3. Satz

**Satz.** Gilt R0 > 1 und ist jede Stadt von Typ I oder von Typ II mit (P), dann läuft jeder Verlauf, der mit Infizierten startet, in das endemische Gleichgewicht.
Es ist auch stabil gegen kleine Störungen.

**Folgerung (SAIRS mit κ > γ).** Der Satz gilt auch für Städte vom Aufbau wie Typ I mit κ > γ, wenn **δκ < γ(α + κ)** ist.

*Beweis der Folgerung.* Das ist Typ II mit zwei Schweregraden: m_1 = α/(α + κ − γ), r_1 = γ, Stadien a_1 und y, Übergang a_1 → y mit Rate α + κ − γ. Dazu
m_2 = (κ − γ)/(α + κ − γ), r_2 = α + κ, ein Stadium a_2. a_1 und a_2 stecken an wie a. Startet man mit a_1 = m_1 a und a_2 = m_2 a, dann bleibt das so, denn beide klingen mit
Rate r ab. y' und z' stimmen: (α + κ − γ) m_1 = α und γm_1 + (α + κ)m_2 = κ. Jeder SAIRS-Verlauf ist also ein Verlauf dieses Modells. Für γ < δ < α + κ ist (P) gleichbedeutend mit
αγ(α + κ − δ) > (κ − γ)(α + κ)(δ − γ), ausmultipliziert δκ < γ(α + κ). Für δ ≤ γ gilt beides, für δ ≥ α + κ keines von beiden. ∎

**Beginnt jede Infektion im ersten Stadium und gibt es keinen Weg zurück, dann bleibt bei zwei Stadien nur κ > γ und δκ ≥ γ(α + κ) offen:** Man genest aus dem ersten Stadium schneller, und die Immunität ist
sehr kurz (insbesondere δ > γ). Beginnen manche Infektionen im zweiten Stadium oder führt ein Weg zurück, dann ist mehr offen. Beispiel des Prüfers: zwei Schweregrade mit je einem Stadium, m = (1/2, 1/2),
Genesungsraten 1 und 2, δ = 10. Das ist nicht Typ I, und (P) ist verletzt.

## 4. Beweis

h(r) = r − 1 − ln r ≥ 0, G(q) = q − q* − q* ln(q/q*), s = x/x*, u = z/z*, e_q = I_q/I_q*, j = J/J*, D = cδz*. Größen ohne Index gehören zu einer Stadt.

### Schritt 1. Der Infektionsteil, für jeden Verlauf

Sei F_q = R_q I_q* der Durchfluss, π_q0 = b_q J*/F_q, π_qp = t_pq I_p*/F_q. Dann ist π_q0 + Σ_p π_qp = 1 und

```
e_q' = R_q ( π_q0 j + Σ_p π_qp e_p − e_q ) .
```

Sei β_iq = c_i x_i* W_iq I_q*, B_i = c_i J_i* = Σ_q β_iq und Q_q = Σ_i β_iq. c > 0 ist so gewählt, dass Σ_{q in S_i} Q_q = B_i in jeder Stadt gilt (wie im Hauptsatz, K ist irreduzibel).
Sei v die Lösung von v_q = Q_q + Σ_p v_p π_pq. Sie existiert und ist ≥ 0, weil jedes Stadium von der Ansteckung aus erreichbar ist, π also Spektralradius < 1 hat. Summiert man
über q in S_i, folgt Σ_q v_q π_q0 = B_i. Setze

```
V_inf = Σ_i c_i G(x_i) + Σ_q (v_q/F_q) G(I_q) .
```

Der zweite Teil hat je Stadt die Ableitung Σ_q v_q (1 − 1/e_q)(π_q0 j + Σ_p π_qp e_p − e_q). Die linearen Glieder geben Bj − Σ_q Q_q e_q. Im Rest schreibt man r = 1 + h(r) + ln r, die
Logarithmen geben −B ln j + Σ_q Q_q ln e_q. Also

```
Bj − ΣQ_q e_q − B ln j + ΣQ_q ln e_q − Σ_q v_q [ π_q0 h(j/e_q) + Σ_p π_qp h(e_p/e_q) ] .
```

Sei φ = j/s = Σ_q β_iq e_q/B_i. Der erste Teil gibt c(1 − 1/s)x' = −Bj + Σ_q β_iq e_q + cμ(1 − 1/s)(1 − x*s) + Du(1 − 1/s). Beim Summieren über die Städte heben sich Σ β_iq e_q und
Σ Q_q e_q auf, und Σ Q_q ln e_q wird zu Σ β_iq ln e_q. Mit B = cμ(1 − x*) + D verteilt man −B ln s auf die beiden letzten Glieder und erhält

```
V_inf' = − Σ_i { N_i + D_i [ ln s_i − u_i + u_i/s_i ] }                                                       (1)

N = Σ_q v_q [ π_q0 h(j/e_q) + Σ_p π_qp h(e_p/e_q) ] + [ B ln φ − Σ_q β_iq ln e_q ] + cμ [ h(1/s) + x* h(s) ]  ≥ 0 .
```

Die mittlere Klammer ist ≥ 0, weil ln konkav ist (φ ist das gewichtete Mittel der e_q). **(1) gilt für jeden Verlauf der Infektion.** Alles Weitere betrifft nur noch die Rückkehr aus der
Immunität, und zwar jede Stadt für sich.

### Schritt 2. Eine Umformung

Für jede Zahl n > 0 ist, wegen x* = x/s,

```
ln s − n + n/s + (1 − 1/n)( n − 1 + x − x* n ) = H(n) ,   H(n) = (1 − x)( h(n/s) + h(1/n) ) + x h(1/s) ≥ 0 .  (2)
```

Beide Seiten sind bei festem s und n linear in x und stimmen für x = 0 und x = 1 überein.

### Schritt 3. Rückkehr bei Typ I

Hier heißen die normierten Stadien ε = a/a*, v = y/y*. Weiter M = a* + y*, p = κa*/(κa* + γy*), θ = a*/M − p, k = θM, T = ε/v − 1, τ = v/u, t = θT. Setze

```
V_i = kD/(g y*) G(y) + DM/(d z*) G(z) + B/((1 − θ) r) · [ ln((1 − θ)v + θε) − (1 − θ) ln v − θ ln ε ] .
```

Das dritte Glied ist ≥ 0, weil ln konkav ist. Zu θ: κ ≤ γ gibt p ≤ a*/M, also θ ≥ 0. Außerdem ist θ ≤ a*/M = g/(g + α) ≤ g/r, denn r = α + κ + μ ≤ α + γ + μ = α + g.
Also 0 ≤ θ < 1 und **θ ≤ g/r**.

*Die ersten zwei Glieder* zusammen mit −D[ln s − u + u/s] geben −D[ H(u) − kT(τ − 1) ]. Das ist Schritt 2 aus `erweiterung/SATZ.md`, dort mit R − q h(ρ) bezeichnet.

*Das dritte Glied* hat die Ableitung (Bθ/r) (ε − v)/((1 − θ)v + θε) · (ε'/ε − v'/v). Mit ε'/ε = r(j/ε − 1), v'/v = gT und w = t/(1 + t) < 1 ist das

```
B [ w (j/ε − 1) − (g/r) w T ] .
```

Dagegen steht in N das Glied B h(j/ε), denn für a ist π_a0 = 1 und v_a = B. Das Maximum von w(R − 1) − h(R) über R > 0 liegt bei R = 1/(1 − w) und ist −w − ln(1 − w) =
ln(1 + t) − t/(1 + t). Wegen wT ≥ 0 und g/r ≥ θ ist (g/r)wT ≥ t²/(1 + t). Zusammen

```
B [ w(j/ε − 1) − h(j/ε) − (g/r)wT ] ≤ B [ ln(1 + t) − t/(1 + t) − t²/(1 + t) ] = −B h(1 + t) ≤ −D h(1 + θT) ,
```

denn B = cμ(1 − x*) + D ≥ D. Der Beitrag der Stadt zu V' ist also höchstens −D·E mit

```
E = h(1 + θT) + H(u) − kT(τ − 1) .
```

**E ≥ 0.** Aus Schritt 3 in `erweiterung/SATZ.md` übernehmen wir, was dort ohne Bedingung (K) gilt:

- *T < 0 und τ < 1:* Es gibt g' mit 0 < g' < 1, H(u) ≥ h(1 − g') und kT(τ − 1) ≤ θg'|T|. Für 0 ≤ r < 1 ist h(1 − r) ≥ r²/2, für r > 0 streng, also
  E > g'²/2 + (θT)²/2 − θg'|T| ≥ 0.
- *T > 0 und τ > 1:* Dort ist H(u) − kT(τ − 1) ≥ −[ln(1 + t) − t/(1 + t)] und ln(1 + t) − t/(1 + t) ≤ t − ln(1 + t) = h(1 + t), für t > 0 streng. Also E ≥ 0.
- *Sonst* sind alle drei Glieder von E ≥ 0.

**E = 0 nur bei s = u = 1:** Im ersten Fall ist E > 0, im zweiten für θ > 0 auch. Bleibt H(u) = 0, und wegen 0 < x < 1 heißt das u = 1 und s = 1.

### Schritt 4. Rückkehr bei Typ II

Sei A_k der Anteil aller Infizierten von Schweregrad k und N = 1 − x = ΣA_k + z. Dann ist A_k' = m_k J − (r_k + μ)A_k und z' = Σ r_k A_k − (δ + μ)z. Welche Stadien es gibt, spielt keine Rolle mehr.

*Gute Kombinationen.* Sei f(P) = 1 − δ Σ_k m_k/(P − r_k). f steigt zwischen je zwei Polen von −∞ nach +∞ und hinter r_K von −∞ nach 1. Es hat also genau K Nullstellen,
r_1 < P_1 < r_2 < P_2 < … < r_K < P_K. **(P) heißt genau P_1 > δ:** Für δ ≤ r_1 ist das klar, für r_1 < δ < r_2 heißt es f(δ) < 0, und δ/(δ − r_k) − 1 = r_k/(δ − r_k). Setze

```
ℓ_l = P_l/(P_l − δ) · [ Σ_k ( 1 − δ/(P_l − r_k) ) A_k + z ] .      Dann ist   ℓ_l' = P_l N − (P_l + μ) ℓ_l .     (3)
```

Nachrechnen: J fällt heraus, weil Σ_k m_k(1 − δ/(P_l − r_k)) = f(P_l) = 0 ist. Die Vorfaktoren von A_k und z stimmen einzeln.

*z ist ein Mittel davon.* Sei S_l = Σ_k m_k/(P_l − r_k)². Es ist f'(P_l) = δS_l, und Partialbruchzerlegung gibt 1/f(P) = 1 + Σ_l 1/(δS_l (P − P_l)). An der Stelle P = r_k ist 1/f = 0,
also Σ_l 1/(δS_l(P_l − r_k)) = 1. Vergleich für P → ∞ gibt Σ_l 1/(δS_l) = δ. Daraus folgt

```
z = Σ_l c_l ℓ_l    mit  c_l = (P_l − δ)/(δ² S_l P_l) > 0 .
```

Im Gleichgewicht ist ℓ_l* = P_l N*/(P_l + μ) > 0. Mit n_l = ℓ_l/ℓ_l* und λ_l = c_l ℓ_l*/z* > 0 heißt das

```
u = Σ_l λ_l n_l ,   Σ_l λ_l = 1 ,   n_l' = (P_l + μ)( N/N* − n_l ) .                                          (4)
```

*Die Funktion.* V_i = D Σ_l λ_l N*/(P_l + μ) · (n_l − 1 − ln n_l), solange alle n_l > 0 sind. Ihre Ableitung ist −D Σ_l λ_l (1 − 1/n_l)(n_l − 1 + x − x*n_l). Da
ln s − u + u/s = Σ_l λ_l [ln s − n_l + n_l/s] ist, gibt (2) zusammen

```
−D[ ln s − u + u/s ] + V_i' = −D Σ_l λ_l H(n_l) ≤ 0 ,   gleich 0 nur bei s = 1 und allen n_l = 1 .
```

*Alle n_l werden positiv.* ℓ_l kann anfangs negativ sein. Aus (3) folgt ℓ_l(t) = e^{−(P_l+μ)t}[ ℓ_l(0) + P_l ∫_0^t e^{(P_l+μ)τ} N(τ) dτ ]. Wegen N' = J − μN − δz ≥ −(μ + δ)N ist
N(τ) ≥ N(0)e^{−(μ+δ)τ}. Der Integrand ist also mindestens N(0)e^{(P_l−δ)τ}, und das Integral wächst wegen **P_l > δ** über alle Grenzen, sobald N(0) > 0 ist. Ab einer endlichen Zeit ist
ℓ_l > 0 und bleibt es.

Bei K = 1 ist P_1 = r_1 + δ und n_1 = u, die Funktion also schlicht G(z).

### Schritt 5. Schluss

*Alles wird positiv.* Von einem Start mit Infizierten aus erreicht die Ansteckung jede Stadt (K irreduzibel) und dort jedes Stadium. Danach sind auch z und x positiv. Wie in
`erweiterung/SATZ.md`, Abschnitt 5, Punkt 2.

*V fällt.* Sei V = V_inf + Σ_i V_i. Ab einer Zeit t_0 ist V endlich, und nach (1) und den Schritten 3 und 4 ist V' ≤ 0. Alle Anteile sind beschränkt, und jede Größe, die in V vorkommt,
hat dort einen Logarithmus mit positivem Gewicht. (Das dritte Glied bei Typ I ist ≥ 0 und stört nicht. Ist θ > 0, dann kommt y in V vor.) Diese Größen bleiben also von 0 entfernt. Alle Häufungspunkte des Verlaufs liegen damit in einem kompakten Bereich, in dem V
stetig ist. In der Formel für V' stehen nur Größen, die in V vorkommen. Nach LaSalle liegt jeder Häufungspunkt auf einem ganzen Verlauf (für alle Zeiten von −∞ bis ∞) mit V' = 0.

*Dort ist man im Gleichgewicht.* V' = 0 gibt in jeder Stadt s = 1 und u = 1, zu allen Zeiten. Aus x' = 0 folgt J = μ(1 − x*) + δz* = J*, also j = 1. Dann ist e_q' = R_q(π_q0 + Σπ_qp e_p − e_q).
Das ist ein lineares System, dessen Lösungen gegen e = 1 streben. Eine Lösung, die für alle Zeiten beschränkt ist, ist also e = 1.

*Stabil gegen kleine Störungen:* V ist eine Summe nichtnegativer Glieder. Bleibt V klein, dann bleiben s und alle Größen in V nahe 1, damit auch j. Stadien, die in V nicht vorkommen
(v_q = 0), folgen dem linearen System und bleiben ebenfalls nahe 1. ∎

## 5. Das Gegenbeispiel

Eine Stadt, keine Geburten, reine Kette von K Stadien mit Raten r, Ansteckungskraft β je Stadium, δ = 1.

| K | β | r | R0 | instabile Eigenwerte (Näherung) |
|---|---|---|---|---|
| 3 | 321, 0, 0 | 300, 1, 1 | 1,07 | 0,0140 ± 2,693 i |
| 3 | 321, 1/50000, 1/50000 | 300, 1, 1 | 1,07 | 0,0088 ± 2,692 i |
| 4 | 110, 0, 0, 0 | 100, 1, 1, 1 | 1,1 | 0,0311 ± 1,617 i |
| 4 | 110, dreimal 1/5000 | 100, 1, 1, 1 | 1,1 | 0,0071 ± 1,614 i |

**Exakt gezeigt** (`counterexample.py`, nur Brüche): Das charakteristische Polynom hat genau zwei Nullstellen mit positivem Realteil und keine auf der imaginären Achse. Es ist auf zwei Wegen
berechnet, aus der Matrix und aus der Formel 1 − a(λ) + f*S(λ) = 0, und mit Hurwitz-Determinanten und Routh-Schema ausgewertet. Nach dem Satz über die stabile Mannigfaltigkeit liegen alle Starts, die ins Gleichgewicht laufen,
in einer Menge vom Maß null. **Fast kein Verlauf läuft also dorthin.** Dass sie stattdessen dauerhaft schwingen, zeigt nur die Simulation (x zwischen 0,907 und 0,963 in Zeile 1).

Für K = 3 lautet das Polynom in Zeile 1: λ⁴ + (2724 λ³ + 9066 λ² + 19864 λ)/901 + 21.

**Zwei Stadien sind die Grenze** bei reinen Ketten: Für K = 2 ist κ = 0 ≤ γ, der Satz gilt also immer, für alle Städte und jede Ansteckungskraft. Mit K = 3 gilt er im Allgemeinen nicht mehr.

## 6. Was das medizinisch heißt

Abgedeckt sind genau die Verläufe von Typ I, von Typ II mit (P) und aus der Folgerung. Die Punkte der Liste darf man **nicht** beliebig kombinieren.

- **Abgedeckt:** eine Latenzzeit mit einem latenten und einem ansteckenden Stadium. Oder ohne Latenzzeit zwei ansteckende Stadien, vor und mit Symptomen, auch wenn manche nie
  Symptome bekommen (bei κ > γ nur mit der Bedingung der Folgerung). Schweregrade mit eigener Dauer, wenn innerhalb eines Schweregrads in jedem Stadium dieselbe direkte Genesungsrate gilt und (P) erfüllt ist.
- **Nicht abgedeckt:** die Kette latent, vor Symptomen, mit Symptomen, bei der man erst am Ende genest. Das sind drei Stadien. Ebenso eine Latenzzeit ohne Genesung, an die sich verschieden lange Schweregrade
  anschließen. Für beide Fälle ist hier weder Konvergenz noch ein Gegenbeispiel mit realistischen Werten gezeigt.
- **Lange Immunität schützt nicht allgemein.** Dass die Immunität länger hält als die Infektion, hilft im Beweis nur bei Typ II und in der Folgerung. Der Prüfer hat exakte Fälle mit drei Stadien, in denen das Gleichgewicht instabil ist,
  obwohl die Immunität 10- oder 100-mal so lange hält wie die Infektion: β = (1100, 0, 0), r = (1000, 2, 2), δ = 1/10 und β = (11000, 0, 0), r = (10000, 2, 2), δ = 1/100, beide mit R0 = 1,1
  (`pruefungen/code/pr-046/long_immunity.py`). Die ansteckende Phase ist dort extrem kurz, 0,1 % und 0,01 % der Infektionsdauer.
- In den Gegenbeispielen aus Abschnitt 5 fehlt den späten Stadien die Ansteckungskraft fast völlig. In einer Rastersuche (`results/hints_late.txt`) fand sich Instabilität bei 3 späten Stadien
  nur bis 0,1 % der Ansteckungen aus diesen Stadien, bei 10 und 20 späten Stadien bis 3 %. Das ist eine Gleitkommasuche, keine Grenze.

## 7. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, unter einer Minute, Ausgaben in `results/`.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `counterexample.py` | Abschnitt 5, exakt | instabil | K = 2 und gleichmäßige Ansteckung: stabil. 225 exakte Fälle mit K = 2: alle stabil |
| `theorem1.py` | Typ I: V' direkt aus dem Modell, 1.500 Netze, 4,2 Mio. Zustände. Formel mit 40 Stellen | nie > 0 | ohne das Logarithmusglied 26 Netze > 0, halbes Gewicht an G(z) 183, κ > γ 1.499 |
| `theorem2.py` | Typ II, 700 Netze, 1 bis 4 Städte, 0,5 Mio. Zustände | nie > 0, Formel stimmt | (P) verletzt: 500 Netze > 0 |
| `theorem2.py` | gemischte Netze aus Typ I und II | nie > 0 | halbes Gewicht an G(z): 27 Netze > 0 |
| `theorem2.py` | Folgerung: Rückführung von κ > γ auf Typ II, 20.000 Fälle | stimmt | beide Fassungen von (P) stimmen überall überein |

**Hinweise zu dem, was offen ist** (`hints.py`, Gleitkomma):

- *Offener Fall bei zwei Stadien:* 300 Zufallsnetze liefen alle ins Gleichgewicht. Vermutlich gilt der Satz auch dort. Warum der Beweis fehlt, steht in
  `versuche/infektionsverlauf-kurze-immunitaet.md`.
- *Netze können schwingen, obwohl jede Stadt allein es nicht tut:* Bei einer sehr scharfen Latenzzeit (40 gleiche latente Stadien, dann ein ansteckendes) blieb eine Stadt in der Suche immer stabil. Im
  Ring aus 12 gleichen Städten, in dem jede nur von der nächsten angesteckt wird, ist das Gleichgewicht instabil (größter Realteil 0,00012, bei 60 Stadien 0,0015, mit 40 Stellen nachgerechnet, nicht bewiesen).
  Eine Regel „eine Stadt stabil, also auch jedes Netz“ ist damit unwahrscheinlich.
- *Gleichmäßige Ansteckungskraft über alle Stadien einer reinen Kette:* keine Instabilität gefunden, auch nicht im Ring, bis 30 Stadien. Das wäre der nächste lohnende Fall. Der Satz deckt ihn nicht ab.

## 8. Was bekannt ist

[T] Teile gelesen, [A] nur Abstract oder Suchauszug. Kurze Suche, kein MathSciNet, zbMATH oder Google Scholar.

- **Dass viele Stadien Schwingungen erzeugen, ist bekannt.** Hethcote, Stech, van den Driessche 1981 (mehrere Immunstufen) [A]. Röst und Tekeli 2020 (Appl. Math. Comput. 380, 125259) [A]: Bei einem
  mehrstufigen SIS-Modell ist das Gleichgewicht bis n = 3 Stadien stabil, darüber kann es instabil werden. Das passt zu unserem Fall mit 3 Infektionsstadien und einer Immunstufe und könnte ihn
  enthalten. Scarabel, Coldwell, Cassidy, arXiv 2511.09196 [T]: nachlassende Ansteckungskraft erzeugt Schwingungen, nahezu gleichmäßige nicht. **Das Gegenbeispiel ist also nicht als neu anzusehen.**
- **SAIRS:** Ottaviano, Sensi, Sottile, arXiv 2109.05122 [T]: Vermutung 15, das Gleichgewicht sei bei R0 > 1 immer global stabil. Bewiesen dort bei gleichen Genesungsraten und gleicher Ansteckungskraft, für β_A < δ_I, oder ohne
  Immunitätsverlust. arXiv 2202.02993 [T], viele Städte: nur gleiche Genesungsraten und eine Zusatzbedingung, der Rest heißt dort offen. Ihr Modell enthält eine Impfung. Unser Satz betrifft **nur den Fall ohne Impfung** und löst die
  Vermutung deshalb nicht.
- Eine Arbeit von 2023, „Global stability of an SAIRS epidemic model with vaccinations, transient immunity and treatment“ (ScienceDirect S1468121823000573) [A], beweist etwas unter Bedingungen. Volltext nicht gelesen. **Wichtigste Lücke.**
- Die Glieder G im Infektionsteil (Schritt 1) sind das übliche Verfahren (Guo, Li, Shuai, `erweiterung/SATZ.md` Abschnitt 8). Zum Logarithmusglied in Schritt 3 und zu den Kombinationen in Schritt 4 habe ich keine Quelle
  gefunden, aber auch nicht gezielt genug gesucht, um etwas daraus zu schließen.

## 9. Lohnt sich Lean?

- **Typ I: ja.** Mittlerer Aufwand. Auf dem SEIRS-Aufbau neu sind die Ansteckung aus a, die Rate κ und ein Logarithmusglied. Der Ersatz der Bedingung (K) durch κ ≤ γ macht die Aussage kurz und verständlich.
- **Typ II mit K = 1: ja, danach.** Beliebig viele Stadien, aber die einfachste Rückkehr (V enthält nur G(x), G(I_q), G(z)). Aufwand steckt in den Gewichten v und in der Positivität aller Stadien.
- **Gegenbeispiel: ja, falls nur Instabilität des Polynoms.** Das sind Brüche. Die Folgerung „fast kein Verlauf“ braucht den Satz über die stabile Mannigfaltigkeit und lohnt nicht.
- **Typ II mit K > 1: vorerst nein.** Nullstellen P_l und Partialbrüche machen viel Arbeit.

## 10. Schwache Stellen

1. Nur ein Prüfer, ebenfalls Claude Opus 5.6, hat die Beweise gelesen. Am heikelsten sind Schritt 3 (Maximum und θ ≤ g/r), Schritt 4 (Positivität der n_l) und in Schritt 5 LaSalle, wenn manche Stadien in V fehlen.
2. Schritt 3 stützt sich auf Teile von `erweiterung/SATZ.md`. Dass dort (K) an diesen Stellen nicht gebraucht wird, hat der Prüfer eigens bestätigt.
3. Existenz und Eindeutigkeit der Lösungen, LaSalle, Perron-Frobenius und die stabile Mannigfaltigkeit sind benutzt, nicht bewiesen.
4. Todesfälle durch die Krankheit, Impfung, Wanderung und δ = 0 sind nicht enthalten.
5. Der Fall R0 ≤ 1 ist hier nicht behandelt.
