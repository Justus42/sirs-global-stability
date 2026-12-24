# Netzsatz mit geimpften Neugeborenen und mit Reisenden: was trägt und was nicht

Stand 24.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**. Beweise von Hand, nicht in Lean, von keinem Mathematiker gelesen. Eine andere Sitzung (gleiches Modell) hat die erste Fassung (sha256 71a012d2…) geprüft, ohne schweren Befund; ihre drei mittleren und fünf leichten Befunde sind hier eingearbeitet, die Änderungen hat dieselbe Prüfsitzung nachgelesen (Stand e05e14c3…). Neuheit: nicht belegt, kurze Suche in Abschnitt 8.
Grundlage: `EveryNetworkTheorem` (`impfung-netz-alle-raten-lean/BEWEIS.md`), hier **der Netzsatz**, und seine Handbeweise **[I]** = `impfung/SATZ.md`, **[N]** = `impfung-netz/SATZ.md`, **[A]** = `impfung-netz-alle-raten/SATZ.md`, **[K]** = `impfung-netz-kappa-gross/SATZ.md`.

## 1. Antwort

| Fall | Ergebnis | Aufwand in Lean (Schätzung) |
|---|---|---|
| **1. Ein Teil der Neugeborenen wird geimpft**, je Stadt verschieden | **Geht**, solange neue Empfängliche entstehen (nur p = 1 zusammen mit δ = 0 ist ausgeschlossen). Nur Umrechnen der Raten (Satz A) | klein |
| **2. Pendler**, die in ihre Stadt zurückkehren und deren Reisen fest sind und nicht vom Gesundheitszustand abhängen | **Geht, steckt schon im Netzsatz** (Abschnitt 3) | keiner |
| **3. Die Infektion wird von außen eingeschleppt**, durch Kontakt mit Fremden oder durch infizierte Zuwanderer | **Geht**, wenn die Einschleppung jede Stadt erreichen kann, direkt oder über andere Städte (Q), und überall neue Empfängliche entstehen (3). Sonst keine Bedingung an die Raten. Keine Schwelle mehr: Jeder Verlauf läuft in dasselbe Gleichgewicht mit Infizierten (Sätze B und C) | mittel |
| **4. Menschen ziehen zwischen den Städten um** | **Geht im Allgemeinen nicht.** Fünf Städte genügen für ein instabiles Gleichgewicht (Abschnitt 6) | entfällt |
| Zugabe: Netze, die nicht zusammenhängen oder nur in einer Richtung verbunden sind | **Geht** (Satz D, folgt aus B) | mittel |

## 2. Modell für die Fälle 1 und 3

Je Stadt i, der Index fehlt meist. Zuzug und Geburten zusammen haben die Rate μ, ebenso Wegzug und Tod, unabhängig vom Gesundheitszustand. Die Bevölkerung jeder Stadt bleibt also gleich groß. Von den Neuen ist der Anteil p immun, ε^a und ε^y sind infiziert (erstes und zweites Stadium), der Rest ist empfänglich, ε = ε^a + ε^y, p + ε ≤ 1.

```
x' = μ(1 − p − ε) − (μ + ν)x + δz − x(f + h)      f_i = Σ_j ( W^A_ij a_j + W^I_ij y_j ) ,   h_i ≥ 0 fest
a' = με^a + x(f + h) − (α + κ + μ)a
y' = με^y + αa − (γ + μ)y                         x + a + y + z = 1
z' = μp + κa + γy + νx − (δ + μ)z                                                                        (1)
```

h ist die feste Ansteckungskraft durch Fremde (Besucher, die wieder gehen, oder Ansteckung auf Reisen). Voraussetzungen wie im Netzsatz: α > 0, γ + μ > 0, übrige Raten ≥ 0. Statt δ + μ > 0 braucht man δ + μ(1 − p) > 0 (Satz A und B), siehe (3) für Satz C.

## 3. Satz A: geimpfte Neugeborene. Pendler

> **Satz A.** Sei ε = 0, h = 0, δ + μ(1 − p) > 0 in jeder Stadt und W^A + W^I unzerlegbar. Dann gilt der ganze Netzsatz, mit R0 = Spektralradius von
> K_ij = X_i ( W^A_ij/(α_j+κ_j+μ_j) + W^I_ij α_j/((α_j+κ_j+μ_j)(γ_j+μ_j)) ), X_i = (δ_i + μ_i(1 − p_i))/(δ_i + μ_i + ν_i).

*Beweis.* Wegen x + a + y + z = 1 ist μp = μp(x + a + y + z). Dass ein Anteil p der Neugeborenen geimpft ist, ist also dasselbe, als ginge jeder Mensch zusätzlich mit Rate μp zu den Immunen über. (1) ist damit **genau** das Modell des Netzsatzes mit

```
μ° = μ(1 − p) ,   κ° = κ + μp ,   γ° = γ + μp ,   ν° = ν + μp ,   α, δ, W unverändert.                     (2)
```

α > 0 und γ° + μ° = γ + μ > 0 bleiben, δ + μ > 0 wird zu δ + μ(1 − p) > 0. In K ändern sich α + κ + μ und γ + μ nicht, und X° = X. ∎ (`identities.py`)

Ist δ + μ(1 − p) = 0, kommen nie neue Empfängliche nach. Diesen Fall schließt der Netzsatz auch bisher aus.

Der Handbeweis [I] hatte p für δ > 0 schon im Modell, [A] auch für δ = 0. In Lean fehlt es. **Lean:** Zustand ist dort (a, y, z), x ist als 1 − a − y − z definiert. Die Vektorfelder sind also nach (2) identisch, und Satz A ist eine Folgerung ohne neue Analysis.

**Pendler.** Verbringen Bewohner von i den festen Zeitanteil m_ik in Stadt k, mit Ansteckungsrate β_k dort (Ansteckung nach Anteil der gerade Anwesenden), dann ist mit den Bevölkerungen N_j

```
W_ij = Σ_k β_k m_ik m_jk N_j / Σ_l m_lk N_l ,
```

also fest und ≥ 0. Das ist der Netzsatz unter diesen Bedingungen: Die Zeitanteile ändern sich nicht mit der Zeit und sind für Gesunde und für Infizierte beider Stadien gleich, niemand stirbt an der Krankheit, und das so entstehende Netz W hängt zusammen (sonst Satz D). Bichara und Iggidr (arXiv 1703.04554v2) nennen die globale Stabilität des Gleichgewichts mit Infizierten für ihr SEIRS-Modell mit solchen Pendlern noch in Arbeit. Der Fall gleicher Reisen ohne Krankheitstod (dort Modell (7)) gehört zum Netzsatz (κ = 0, W^A = 0, konstante Bevölkerung), falls das Netz zusammenhängt.

## 4. Satz B: feste Ansteckung von außen

**(Q)** Jede Stadt i hat h_i > 0, oder die Infektion kann von einer Stadt mit h > 0 nach i gelangen (über Einträge von W^A + W^I). Unzerlegbar muss das Netz nicht sein.

> **Satz B.** Sei ε = 0, δ + μ(1 − p) > 0 in jeder Stadt und (Q). Dann gibt es genau ein Gleichgewicht. In jeder Stadt gibt es dort Infizierte. Es ist stabil, und **jeder** Verlauf läuft dorthin, auch einer ohne Infizierte am Anfang.

*Beweis.* Nach (2) sei p = 0.

**Schritt 1, Gleichgewicht.** Sei J = x(f + h). Im Gleichgewicht sind a, y Vielfache von J und x = X(1 − TJ) mit X, T > 0. Also J_i = G_i(J) := X_i F_i/(1 + X_i T_i F_i), F = h + M̂J, M̂ ≥ 0. G ist wachsend und beschränkt. Die Folge 0, G(0), G(G(0)), … wächst gegen eine Lösung J*, nach (Q) mit allen J_i* > 0. Dazu gehören x*, a*, y* > 0 und z* ≥ 0 mit Summe 1. Eindeutigkeit folgt aus Schritt 3.

**Schritt 2, Gewichte.** Sei M_ij = x_i*(W^A_ij a_j* + W^I_ij y_j*), also J_i* = x_i*h_i + Σ_j M_ij, und P_ij = M_ij/J_i*. Die Zeilensummen von P sind ≤ 1, und nach (Q) kommt man von jeder Zeile zu einer mit Summe < 1. Also ist der Spektralradius von P kleiner als 1, und b := (1, …, 1)(I − P)^(−1) hat Einträge ≥ 1. Setze c_i = b_i/J_i*. Dann ist

```
Σ_j c_j M_ji = c_i J_i* − 1 .
```

(Ohne Einschleppung steht rechts c_i J_i*. Das ist der einzige Unterschied im Aufbau.)

**Schritt 3, V fällt.** Sei h(r) = r − 1 − ln r (nur in dieser Bedeutung mit Argument), G(v) = v − v* − v* ln(v/v*), s, e, v die Verhältnisse von x, a, y zum Gleichgewicht, j = J/J*, φ = j/s und q_i = Σ_j c_j x_j* W^I_ji y_i* ≤ c_i J_i*. Setze

```
V = Σ_i { c [ G(x) + G(a) ] + q/(α a*) · G(y) + c U }
```

mit der Zusatzfunktion U der Stadt aus [I], [N], [A] oder [K]. Nachrechnen gibt je Stadt

```
V_i' = { c(1 − 1/s)(x' + J) − cJ* ln s + cU' − cJ* h(j/e) }  −  q h(e/v)  +  cJ* h(φ) − cJ* h(e) + q h(e) − q h(v) .
```

Die geschweifte Klammer ist ≤ 0, mit Gleichheit nur im Gleichgewicht der Stadt. Das ist die Ungleichung **einer einzelnen Stadt** aus den vier Handbeweisen. Dort ist J ≥ 0 eine beliebige Funktion der Zeit. Woher die Ansteckung kommt, geht nicht ein, nur J* > 0.
Weiter ist φ_i = [ x_i*h_i · 1 + Σ_j x_i*(W^A_ij a_j* e_j + W^I_ij y_j* v_j) ]/J_i* ein gewichtetes Mittel, und h(1) = 0. Weil h(·) konvex ist, gilt also c_iJ_i* h(φ_i) ≤ c_i Σ_j x_i*( W^A_ij a_j* h(e_j) + W^I_ij y_j* h(v_j) ). Summiert über i bleibt mit Schritt 2

```
V' ≤ Σ_i {…}_i − Σ_i q_i h(e_i/v_i) − Σ_i h(e_i) ≤ 0 .
```

**Schritt 4, Konvergenz.** Der Fluss zur Zeit 1 bildet die kompakte Menge aller Zustände in eine kompakte Menge ab, auf der nach (Q) alle x, a, y > 0 sind. Die ω-Limesmenge Ω jedes Verlaufs ist also kompakt und invariant mit x, a, y > 0. Auch die Rechengröße z der Handbeweise ist auf Ω positiv (dort sind Geburten eingerechnet, in ihrer Gleichung steht (γ + μ)y mit γ + μ > 0, bei Städten nach [I], Teil B, (κ − ν)a + (γ − ν)y mit κ, γ > ν; auf dem Verlauf selbst kann sie bei Städten nach [I], Teil B, anfangs negativ sein). V ist damit auf Ω stetig und beschränkt.
Schritt 3 gilt auf Ω, nicht unbedingt auf dem Verlauf selbst. Dass V auf Ω konstant ist, folgt deshalb nicht sofort, sondern so: Nimm einen Verlauf in Ω, er besteht für alle Zeiten. V fällt auf ihm und ist beschränkt. Auf seiner Limesmenge für t → −∞ ist V also konstant. Diese Menge liegt in Ω und ist invariant, dort ist V' = 0, also e = 1 in allen Städten und jede Klammer null: Sie ist {E}. V startet demnach bei V(E) = 0, fällt und ist ≥ 0, ist also überall 0. Damit ist V' = 0 auf dem ganzen Verlauf und er ist E. Also Ω = {E}. Für ein zweites Gleichgewicht wäre Ω dieses selbst, es gibt also nur eines.

**Stabil:** wie [I], Schritt 6. Mit den Bezeichnungen dort steht links λ + r + F*H(λ) mit der ganzen Kraft F* = f* + h und Re H > 0, rechts für die Stadt mit größtem |â_i|/a_i* höchstens (J_i* − x_i*h_i)/a_i* · |â_i| ≤ r|â_i|. Also ist kein Eigenwert mit Re λ ≥ 0 möglich. Für δ = 0 gilt dasselbe H mit δ = 0. ∎

## 5. Satz C: infizierte Zuwanderer. Satz D: beliebige Netze

**Umrechnung.** Ziehe von a, y, z den festen Bestand ab, den die infizierten Neuen für sich allein ergeben:

```
a_m = με^a/(α + κ + μ) ,  y_m = (με^y + αa_m)/(γ + μ) ,  z_m = (κa_m + γy_m)/(δ + μ) ,  T = 1 − a_m − y_m − z_m .
```

Dann erfüllen x, ã = a − a_m, ỹ = y − y_m, z̃ = z − z_m **genau** das Modell ohne infizierte Zuwanderer, mit Gesamtmenge T, Anteil p/T immuner Neuer und der festen Kraft

```
h°_i = h_i + Σ_j ( W^A_ij a_m,j + W^I_ij y_m,j ) .
```

(`identities.py`. Neue Empfängliche: μ(T − p) = μ(1 − p − ε) + δz_m ≥ 0, also p/T ≤ 1.) Infizierte Zuwanderer wirken also wie eine feste Ansteckung von außen. Gebraucht wird

```
in jeder Stadt:   μ(1 − p − ε) + δ( z_m + T ) > 0  und  T > 0 .                                              (3)
```

Das gilt immer, wenn μ(1 − p − ε) > 0 ist, also wenn unter den Neuen auch Empfängliche sind.

> **Satz C.** Es gelte (3), und (Q) mit h° statt h. Dann gilt für (1) dasselbe wie in Satz B. Bei unzerlegbarem W^A + W^I genügt dafür: In einer einzigen Stadt ist h > 0 oder με^a > 0.

*Beweis.* ã' ≥ −(α + κ + μ)ã, ebenso für ỹ und z̃, sobald die vorigen ≥ 0 sind. Also liegt Ω in K̃ = {x, ã, ỹ, z̃ ≥ 0}. K̃ ist kompakt und vorwärts invariant, und nach Teilen durch T (und W_ij·T_j) gilt dort Satz B: E ist stabil und zieht alles an, auf dem kompakten Ω also gleichmäßig. Jeder Punkt q in Ω ist für jedes t das Bild eines Punktes aus Ω zur Zeit t, liegt also beliebig nahe an E. Also Ω = {E}. Die Eigenwerte ändern sich durch die Verschiebung nicht, also ist E im ganzen Raum stabil. ∎

(Ist h° = 0 in allen Städten, etwa weil nur Infizierte zuziehen, die niemanden mehr anstecken, dann gilt mit T der Netzsatz mit Schwelle.)

> **Satz D.** Für (1) unter (3), mit **beliebigen** W^A, W^I ≥ 0, läuft jeder Verlauf in ein Gleichgewicht.

*Beweis.* Nach der Umrechnung sei ε = 0. Zerlege das Netz in seine größten unzerlegbaren Teile C und ordne sie so, dass Ansteckung nur von früheren auf spätere geht. Zeige der Reihe nach, dass C konvergiert. Auf Ω sind die früheren Teile konstant, also löst C dort das Modell mit fester Kraft h^∞ ≥ 0.
- h^∞ ≠ 0: Satz B gilt für C, und Ω ist dort wie eben ein Punkt.
- h^∞ = 0, R0(C) ≤ 1: Netzsatz (für eine Stadt ohne Ansteckung in sich: linear). Der krankheitsfreie Zustand ist stabil und zieht alles an, Ω ist dort wie eben ein Punkt.
- h^∞ = 0, R0(C) > 1: Liegt in Ω ein Zustand, in dem C Infizierte hat, die noch anstecken, dann enthält Ω das Gleichgewicht E_C. Der Verlauf kommt E_C also zu beliebig späten Zeiten beliebig nahe. Die früheren Teile konvergieren schon, C löst deshalb das Modell ohne Kraft von außen mit einer Störung, die gegen 0 geht. Für dieses ist E_C exponentiell stabil, also läuft C dorthin. (Die früheren Teile selbst müssen dafür nicht stabil sein, sie sind es bei R0 = 1 oder ohne Infizierte auch nicht immer.) Sonst läuft C in den krankheitsfreien Zustand. Das geht nur, wenn C nie solche Infizierten hatte: Sonst wäre die Größe L aus [I], (6), positiv und ab einem Zeitpunkt nicht mehr fallend, denn L' ≥ Σℓ_i f_i(R0 x_i − 1) mit x_i → 1.
  L ≥ 0 gilt, obwohl ã und ỹ nach der Umrechnung anfangs negativ sein können: Wegen h^∞ = 0 ist in C a_m = 0, und y_m > 0 kommt nur in Städten vor, deren zweites Stadium in C niemanden ansteckt, also in L nicht zählt. Die Kraft aus früheren Teilen ist, mit deren a_m und y_m zusammengezählt, ebenfalls ≥ 0. ∎

Welches Gleichgewicht es wird, hängt nur davon ab, welche Teile am Anfang oder über frühere Teile Infizierte bekommen.

**Lean für B bis D:** Die Funktionen je Stadt (`Cert`, der schwere Teil) bleiben voraussichtlich, wie sie sind, aber q_i ist dort fest an W gebunden, und `sum_flow`, die Gewichte, die Existenz des Gleichgewichts und der Schluss in `Assembly.lean` müssten für h verallgemeinert werden. Das ist geschätzt, nicht ausprobiert.

## 6. Umzug zwischen den Städten: im Allgemeinen falsch

Ziehen Menschen mit Raten um, die nicht vom Gesundheitszustand abhängen, dann kommen für die Anteile Glieder Σ_j M_ij(x_j − x_i) dazu, ebenso für a, y, z. Schon das einfache SIRS-Modell verliert dann die Stabilität, und damit auch das Modell mit zwei Stadien: Bei κ = γ und W^A = W^I erfüllen x, a + y, z genau das SIRS-Modell mit demselben Umzug.

**Grund.** Zieht eine Gruppe im Kreis durch Städte mit verschiedener Ansteckung, erlebt sie wechselnde Ansteckungsraten, als gäbe es Jahreszeiten. Von solchen Modellen sind dauerhafte Wellen bekannt.

**Beispiel (exakt gerechnet, `movement_exact.py`).** Ring aus n Städten, gleich groß, alle ziehen mit derselben Rate M in die nächste, angesteckt wird nur in der eigenen Stadt, γ = 1.

| | 5 Städte | 20 Städte |
|---|---|---|
| δ, M | 0,00069 und 0,1415 | 0,0023 und 0,369 |
| β | 0,0164 / 3,0305 / 2,9026 / 2,7410 / 1,1735 (gerundet) | etwa 2,68·(1 + 0,36 cos(2πi/20)) |
| Eigenwerte mit positivem Realteil | **2** | **2** |
| führendes Paar | 0,00072 ± 0,0337 i | 0,00995 ± 0,0466 i |
| Kontrolle: gleiche Städte | 0 | |

Die y_i* sind vorgegebene Brüche, x*, z* und β folgen exakt. Die Zahl der instabilen Eigenwerte kommt aus dem Routh-Schema in Brüchen und unabhängig aus Fehlerschranken für alle Eigenwerte. **Damit ist das Gleichgewicht mit Infizierten instabil, der Netzsatz überträgt sich nicht.** Beide Wege stehen in einem Programm vom selben Verfasser. Der Prüfer hat das Beispiel mit fünf Städten mit einem unabhängig geschriebenen Programm und strengem Nachweis bestätigt. Den Status setzt der Koordinator.

- Für 20 Städte zeigt eine eigene Simulation in absoluten Zahlen (`movement_simulate.py`, β genau nach der Kosinusformel) dauerhafte Wellen. Mit gleichen Städten, mit 10 Städten oder mit 50-mal schnellerem Umzug läuft derselbe Start ins Gleichgewicht. Numerik, kein Beweis.
- In echten Einheiten wäre das zweite Beispiel: eine Woche krank, gut 8 Jahre immun, 2 bis 3 Wochen je Stadt, etwa ein Jahr für die ganze Runde. Die Raten sind nicht extrem, aber dass alle im Kreis ziehen, ist es.
- Eine kleine Ansteckung zwischen allen Städten ändert nichts (Eigenwerte hängen stetig davon ab). Dass W^A + W^I hier nicht unzerlegbar ist, ist also nicht der Grund.
- **Für 2, 3 und 4 Städte** fand eine kurze Suche (`movement_search.py`, je 45 Sekunden) nichts Instabiles. Das ist kein Beleg. Ob der Satz für zwei Städte gilt, ist offen.
- Positiv bekannt ist hier nur: Sind alle Raten in allen Städten gleich und wird nur in der eigenen Stadt angesteckt, ist das Gleichgewicht bei jedem Umzug auf dem Ring stabil gegen kleine Störungen (Umzug verschiebt die Eigenwerte nach links).

## 7. Nachgerechnet

`sh run_all.sh`, rund eine Minute, Ausgaben in `results/`. Programme vom selben Verfasser wie der Beweis.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `identities.py` | (2) und die Umrechnung in Abschnitt 5, exakt | stimmt | κ, γ nicht mit umgerechnet: stimmt nicht |
| `lyapunov_import.py` | V' ≤ 0 mit den Gewichten aus Schritt 2, direkt aus dem Modell, 1.500 Netze, 1 bis 4 Städte, nur κ = γ und ν < γ | nie > 0 | c = 1/J* statt b/J*: 17 Netze > 0 |
| `simulate_import.py` | (1) mit allem zugleich, 180 Netze, auch zerlegbare, h > 0 überall, je drei Starts | immer dasselbe Ende | keine |
| `simulate_import.py SEED one` | Einschleppung nur durch h = 10^(−6) bis 10^(−1) in **einer** Stadt, 180 zusammenhängende Netze, ein Start ganz ohne Infizierte | immer dasselbe Ende; 2 Netze (R0 fast genau 1) brauchten die 16-fache Zeit | h = 0: verschiedene Enden in 59 Netzen |

Für κ ≠ γ, sehr kleines h und h in nur einer Stadt hat der Prüfer V' ≤ 0 mit einem eigenen Programm gerechnet (800 Netze, nie > 0). Städte nach [N] (a) und [I], Teil B, sind auch dort nicht enthalten.

## 8. Was bekannt ist (kurze Suche am 24.12.2026)

[V] Volltext oder dessen einschlägige Seiten gelesen, [S] nur Suchauszug.

- **Infizierte Zuwanderer, keine Schwelle, global stabil:** für andere Modelle seit Langem bekannt. Brauer und van den Driessche 2001 [S] (eine Gruppe, ohne oder mit lebenslanger Immunität). **Guo und Li 2012**, DCDS-B 17, 2413 [S]: Modelle mit mehreren Stadien und mit mehreren Gruppen, laut Abstract unter „general and biological meaningful conditions“. Nachlassende Immunität erwähnt der Auszug nicht. **Wichtigste Lücke**, die Bedingungen sind nicht gelesen. Cui, Du, Wang 2020, doi 10.1155/2020/7845390 [S]: SIRS, eine Gruppe, mit infizierten Zuwanderern global stabil.
  Der Gedanke ist also **nicht neu**. Für mehrere Städte mit nachlassender Immunität fanden wir nichts.
- **Geimpfte Neugeborene:** für eine Gruppe verbreitet. Ottaviano, Sensi, Sottile 2202.02993v2 [V] impfen nur Empfängliche. Wegen (2) ist das ohnehin dasselbe Modell in anderen Buchstaben. Als eigenes Ergebnis taugt es nicht.
- **Umzug:** Li und Shuai 2009 (SIR, Canad. Appl. Math. Quart. 17, 175) [S] schreiben laut Auszug, die globale Stabilität sei für viele Modelle mit mehreren Orten ungeklärt. Arino und van den Driessche 2003 [S] berichten für ihr Mehrstädtemodell aus Simulationen, R0 sei eine scharfe Schwelle. Instabilität durch Umzug unabhängig vom Gesundheitszustand bei SIRS fanden wir nicht beschrieben, sie liegt aber nahe an bekannten Ergebnissen zu Jahreszeiten.
- **Pendler:** Bichara und Iggidr 2017 [V], siehe Abschnitt 3.

## 9. Lohnt es sich für den Eintrag?

- **Satz A: ja.** Wenig Lean, und der Satz „Neugeborene werden nicht geimpft“ entfällt. Ehrlich dazusagen, dass es eine Umrechnung ist.
- **Pendler: ja, als ein Satz im Erklärtext.** Kein Lean.
- **Sätze B und C: inhaltlich die größte Erweiterung,** weil Einschleppung der Normalfall ist. Erst nach Gegenlesen, und nur, wenn die Zeit für den Umbau in Lean reicht. Sonst eigener späterer Eintrag. Satz D käme dann fast ohne neue Ideen dazu.
- **Umzug: nicht als Satz.** Ein Halbsatz „people do not move between cities; with such movement the statement can fail“ wäre erst nach einer Prüfung des Gegenbeispiels zulässig.

## 10. Schwache Stellen

1. Schritt 3 übernimmt die Ungleichung je Stadt aus vier Handbeweisen und braucht sie für beliebige Ansteckung J(t). Der Prüfer leitet das aus Lean ab: Bettet man die Stadt in ein Netz aus zwei Städten ein, in dem sie nur von der anderen angesteckt wird, ist `Cert.le` genau diese Ungleichung, auch für [N] (a) und [I], Teil B. Das ist ein Argument auf Papier, kein neuer Lean-Beweis. Städte aus [N] (a) benutzen Mittel über die Vergangenheit, dort gilt Schritt 4 nur auf vollständigen Verläufen in Ω.
2. Städte mit κ = γ = ν = p = 0 haben z* = 0 am Rand. Das Argument in Satz C braucht das nicht gesondert, ist dort aber nicht eigens gerechnet.
3. (3) und Satz D sind am wenigsten durchdacht.
