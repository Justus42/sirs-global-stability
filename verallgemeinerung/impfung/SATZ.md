# Impfung der Empfänglichen: Läuft jeder Verlauf ins Gleichgewicht?

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweise von Hand, nicht in Lean. Ein Prüfer aus einer anderen Sitzung hat sie gelesen und keinen Fehler gefunden
(`pruefungen/pr-056.md`, Stand `ddec5d9`). Danach ist nur der Text um die Sätze herum geändert, das hat er nicht gelesen: seine Befunde sind eingearbeitet,
und Befund 1 (eine Stadt durch Theorem 14 erledigt) ist nach `pruefungen/pr-073.md` wieder zurückgenommen (Abschnitt 2). Kein Mathematiker hat das gelesen. Neuheit ist **nicht** geprüft (Abschnitt 9).
Teil B stützt sich zusätzlich auf den Satz aus Pull Request 46 (`verallgemeinerung/infektionsverlauf/SATZ.md`, Kopf `f3440a5`). Auch dessen Beweis hat ein Prüfer bestätigt (`pruefungen/pr-046.md`, Stand `8cc6bb7`, Beweis
seither unverändert), sein Status bleibt behauptet.

## 1. Antwort

Gefragt war: In Stadt i werden Empfängliche mit Rate ν_i ≥ 0 geimpft und wechseln zu den Immunen. Läuft bei R0 > 1 jeder Verlauf mit Infizierten in das eine Gleichgewicht?
Alles gilt für beliebig viele Städte mit beliebigen, verschiedenen Raten.

| Modell | Ergebnis bei R0 > 1 |
|---|---|
| SIRS, mit oder ohne Geburten | **Ja, für jede Impfrate** |
| Mehrere Infektionsstadien mit derselben direkten Genesungsrate, etwa SAIRS mit κ = γ | **Ja, für jede Impfrate** |
| SAIRS mit ν ≤ κ ≤ γ und ν < γ | **Ja** (Teil B) |
| SAIRS mit ν < γ < κ | **Ja**, falls δ(κ − ν) < (γ − ν)(α + κ − ν) (Teil B) |
| SAIRS sonst, insbesondere ν > κ bei κ ≠ γ | **Offen** für mehrere Städte, für eine Stadt nur noch zum Teil (Nachtrag unter der Tabelle). Für eine Stadt mit β_A < γ behauptet es Theorem 14 in arXiv 2109.05122, dessen Beweis hat aber nach unserer Lesart eine Lücke (Abschnitt 2). Teilergebnis für eine Stadt in Pull Request 73 |
| SEIRS (κ = 0) mit ν > 0 | **Offen** für mehrere Städte, für eine Stadt nur noch zum Teil (Nachtrag). Für eine Stadt behauptet es ebenfalls Theorem 14, mit derselben Lücke (Abschnitt 2). Für ν ≤ γ und ν(μ + δ + ν) ≤ α(μ + ν) fehlt nur eine Ungleichung (Abschnitt 7) |
| Impfung nur bei der Geburt, **eine** Immunstufe | **Ja** in jedem Fall, der ohne Impfung mitsamt Stabilität bewiesen ist (Schritt 4, Ende) |

**Nachtrag, nur für eine Stadt:** Für κ ≥ γ gilt das Ergebnis inzwischen bei allen Raten mit α, δ, γ + μ > 0, für κ < γ in weiteren Teilbereichen (behauptet). Was noch offen ist, steht in `verallgemeinerung/vermutung-15-schwelle/STAND.md`. Das geht den Angaben „offen“ in Abschnitt 2 und 7 vor.

**Nachtrag 23.12.2026:** Für beliebig viele Städte gilt das Ergebnis inzwischen bei κ ≤ γ für alle Raten, also auch für SEIRS mit Impfung, und bei δ = 0 für jedes κ, siehe `verallgemeinerung/impfung-netz-alle-raten/SATZ.md` (behauptet).
**Nachtrag 24.12.2026:** Für SAIRS mit α > 0 und γ + μ > 0 gilt es auch im Rest (κ > γ), also für alle Raten, siehe `verallgemeinerung/impfung-netz-kappa-gross/SATZ.md` (behauptet). Das geht den Angaben „offen“ in der Tabelle vor.

β_A ist die Ansteckungsrate des ersten Stadiums bei einer Stadt. Bei SEIRS ist sie 0, also immer kleiner als γ.

Außerdem, für alle diese Modelle ohne Zusatzbedingung: Bei **R0 ≤ 1 stirbt die Infektion aus**. In SAIRS und SEIRS ist das Gleichgewicht **stabil gegen kleine Störungen**. Ein Gegenbeispiel durch
ein instabiles Gleichgewicht gibt es dort also nicht. Gefunden wurde auch sonst keines.

**Vermutung 15 ist damit nur teilweise beantwortet** (Abschnitt 2).

**Der Grund:** Langsame Impfung ist nur eine andere Schreibweise für ein Modell ohne Impfung, mit mehr Geburten und langsamerer Genesung (Abschnitt 4). Erst wenn schneller geimpft als genesen wird,
braucht man eine neue Funktion. Bei nur einer Genesungsrate ist sie sogar einfacher als die alte.

## 2. Was Vermutung 15 sagt

Ottaviano, Sensi, Sottile, „Global stability of SAIRS epidemic models“, arXiv 2109.05122, im Volltext nachgesehen. Ihr Modell (1) ist **eine Gruppe**, SAIRS mit Geburten und Impfung, unser Modell
mit n = 1. Übersetzung: ihr γ ist unser δ, ihr δ_A unser κ, ihr δ_I unser γ.

> Conjecture 15. The endemic equilibrium x* is globally asymptotically stable in Γ̄° for system (1) if R0 > 1.

Weitere Voraussetzungen nennt sie nicht.

| Bereich | Dort bewiesen | Hier |
|---|---|---|
| δ = 0, lebenslange Immunität | ja, Theorem 11 | nicht behandelt |
| κ = γ | bei gleicher Ansteckungskraft, Theorem 12 | **ja, beliebige Ansteckungskraft, jedes ν** |
| β_A < γ | behauptet, Theorem 14. **Der Beweis hat nach unserer Lesart eine Lücke**, siehe unten | **offen**, soweit weder die nächsten Zeilen noch der Teilsatz in Pull Request 73 zutreffen. SEIRS (β_A = κ = 0) gehört hierher, die Arbeit schließt beides nicht aus |
| ν ≤ κ < γ | für β_A < γ nur behauptet (Zeile darüber), sonst nein | **ja** (Teil B) |
| ν < γ < κ | ebenso | **ja unter der Bedingung in Abschnitt 1** (Teil B) |
| κ < ν, κ ≠ γ | ebenso | hier **offen**, Teilsatz in Pull Request 73, Nachtrag in Abschnitt 1 |
| übriger Bereich mit κ > γ | ebenso | hier **offen**, inzwischen behauptet (Nachtrag in Abschnitt 1) |
| lokale Stabilität | ja, Theorem 10 | ja, auch für viele Städte |
| R0 = 1 mit Impfung | nein, nur ν = 0 (Theorem 16) | **ja** |

**Zu Theorem 14 in arXiv 2109.05122.** Der Beweis stützt sich auf ein aus Lu und Lu 2017 zitiertes Kriterium, das für jede Zeile einer Matrix einzeln ein negatives Zeitmittel verlangt. In der dort zitierten Form reicht das nicht, man bräuchte das
Mittel des Maximums der Zeilen. Gegenbeispiele zum Kriterium stehen in `pruefungen/pr-073.md`, Abschnitt 3 (Pull Request 74). **Das Theorem ist damit nicht widerlegt**, seine Aussage kann stimmen. Der Einwand ist unsere eigene Lesart:
Kein Mathematiker hat ihn geprüft, Lu und Lu 2017 lag uns nicht im Original vor, und die Zeitschriftenfassung der Arbeit haben wir nicht gesehen. Die Sätze A bis D benutzen Theorem 14 nicht.

**Was Pull Request 73 davon abdeckt** (`verallgemeinerung/vermutung-15/SATZ.md`, Status behauptet, von einem Prüfer bestätigt): eine Stadt, β_A > 0, jede Impfrate, sofern der Anteil q = αβ_I/((γ + μ)β_A + αβ_I) des zweiten Stadiums
an den Ansteckungen unter einer positiven, nur von den Raten abhängigen Schranke liegt. Das trifft einen Teil des Falls β_A < γ. **SEIRS deckt es nicht ab**, dort ist β_A = 0, also q = 1.

**Viele Gruppen:** arXiv 2202.02993, im Volltext nachgesehen. Dort haben alle Gruppen dieselben Raten α, δ, κ, γ. Global bewiesen sind zwei Fälle, beide mit Impfung: δ = 0, lebenslange Immunität, für beliebige Netze und Raten
(Theorem 14, hier nicht behandelt), und κ = γ unter (μ_i + ν_i)S_i* ≥ δR_i* und γ > ν_i (Theorem 15). Die beiden Bedingungen aus Theorem 15 entfallen hier. Der Fall κ ≠ γ mit δ > 0 heißt dort offen.
Die lokale Stabilität steht dort unter technischen Bedingungen (Theorem 10), die Autoren vermuten, dass man sie lockern kann. Hier entfallen sie.

## 3. Modell

Der Stadtindex i fehlt, wo nur eine Stadt vorkommt. S_i ist die endliche Menge der Infektionsstadien in Stadt i.

```
x'   = μ(1 − p − x) − νx + δz_0 − J          J_i = x_i f_i ,  f_i = Σ_q W_iq I_q      (Stadien q aller Städte)
I_q' = b_q J + Σ_p t_pq I_p − R_q I_q        R_q = ρ_q + μ + Σ_p t_qp
z_0' = μp + νx + Σ_q ρ_q I_q − (δ + μ) z_0   x + N + z_0 = 1 ,  N = Σ_q I_q
```

z_0 sind die Immunen, p ist der Anteil geimpfter Neugeborener, ρ_q die direkte Genesungsrate in Stadium q, b_q der Anteil der Neuinfizierten, der in q beginnt.

**Voraussetzungen.** δ > 0, alle anderen Größen ≥ 0, p ≤ 1. Jedes Stadium ist von einer Neuansteckung aus erreichbar, und aus jedem Stadium genest oder stirbt man irgendwann.

```
A = μ + ν + δ ,     X = (μ(1 − p) + δ)/A       Anteil der Empfänglichen ohne Infektion
```

K_ij ist die erwartete Zahl der Ansteckungen, die ein Neuinfizierter aus j in Stadt i verursacht, wenn dort der Anteil X_i empfänglich ist. K ist irreduzibel (bei einer Stadt: positiv).
**R0** ist der Spektralradius von K. Für eine Stadt mit SAIRS ist das Formel (5) bei Ottaviano u. a. **Start mit Infizierten** heißt: Jemand ist in einem Stadium, aus dem man noch
anstecken kann oder dorthin gelangt.

SIRS ist ein Stadium. SAIRS hat die Stadien a (ρ = κ, Übergang α nach y) und y (ρ = γ), SEIRS ist κ = 0 mit nicht ansteckendem a.

## 4. Der Kern: Umrechnen

Teile in jeder Stadt x und alle I_q durch X_i und ersetze W_iq durch W_iq X_j für q in S_j. Die Zeichen bleiben. Aus z_0 = 1 − x − N wird

```
x' = A(1 − x) − δN − J ,    I_q' wie zuvor.                                                          (1)
```

p steckt nur noch in X, also in W. R0 ist unverändert (K und die neue Matrix sind ähnlich).

**Umrechnung.** Setze z = 1 − x − N. Dann ist (1) dasselbe wie

```
x' = (μ+ν)(1 − x) + δz − J ,     z' = Σ_q (ρ_q − ν) I_q − (δ + μ + ν) z ,      R_q = (ρ_q − ν) + (μ + ν) + Σ_p t_qp .     (2)
```

Das ist das Modell **ohne Impfung** mit Geburtenrate μ + ν und Genesungsraten ρ_q − ν. Es ist zulässig, solange ν ≤ ρ_q in jedem Stadium gilt. (Exakt nachgerechnet, `exact.py`.)
z sind dabei nicht die Immunen, sondern eine Rechengröße. Sie kann anfangs negativ sein.

## 5. Satz

**A.** Hat jede Stadt i in allen ihren Stadien dieselbe direkte Genesungsrate ρ_i, mit ρ_i + μ_i > 0, dann läuft bei R0 > 1 jeder Start mit Infizierten in das eine endemische Gleichgewicht, für alle ν_i ≥ 0.
Es ist auch stabil gegen kleine Störungen.

**B.** Dasselbe gilt, wenn jede Stadt entweder die Bedingung aus A erfüllt oder ν_i ≤ min ρ_q gilt und ihr umgerechnetes Modell (2) eine Stadt vom Typ I oder Typ II mit (P) im Sinne von Pull Request 46 ist.
Für SAIRS heißt das: ν ≤ κ ≤ γ und ν < γ, oder ν < γ < κ mit δ(κ − ν) < (γ − ν)(α + κ − ν).

**C.** Bei R0 ≤ 1 gehen in jedem Modell aus Abschnitt 3 alle Infizierten gegen 0 und die Empfänglichen gegen X.

**D.** In SAIRS und SEIRS (alle Raten beliebig, je Stadt verschieden, α, γ + μ > 0, W^A + W^I irreduzibel, R0 > 1) haben alle Eigenwerte am endemischen Gleichgewicht negativen Realteil.

**Das Gleichgewicht** existiert bei R0 > 1, ist eindeutig und positiv: Alle I_q* sind Vielfache von J_i, also x_i = 1 − T_i J_i mit T_i > 0. Ab da gilt der Beweis in `erweiterung/SATZ.md`, Abschnitt 5, Punkt 1
wörtlich. `*` bezeichnet es.

## 6. Beweis

h(r) = r − 1 − ln r ≥ 0, G(q) = q − q* − q* ln(q/q*), s = x/x*, e_q = I_q/I_q*, n = N/N*, j = J/J*. Alles in den Größen aus (1).

### Schritt 1. Der Infektionsteil

Sei F_q = R_q I_q*, π_q0 = b_q J*/F_q, π_qp = t_pq I_p*/F_q, also π_q0 + Σ_p π_qp = 1. Sei β_iq = c_i x_i* W_iq I_q*, B_i = c_i J_i*, Q_q = Σ_i β_iq, mit c > 0 so, dass Σ_{q in S_i} Q_q = B_i ist
(möglich, weil K irreduzibel ist). v ≥ 0 löst v_q = Q_q + Σ_p v_p π_pq. Dann ist Σ_q v_q π_q0 = B in jeder Stadt. Mit φ = j/s = Σ_q β_iq e_q/B_i gilt

```
Σ_i { −c_i (1 − 1/s_i) J_i + Σ_q (v_q/F_q) (1 − 1/e_q) I_q' }  =  − Σ_i { N_i + B_i ln s_i }                  (3)

N = Σ_q v_q [ π_q0 h(j/e_q) + Σ_p π_qp h(e_p/e_q) ] + [ B ln φ − Σ_q β_iq ln e_q ]  ≥ 0 .
```

Beweis: Der zweite Summand ist je Stadt Bj − ΣQ_q e_q − B ln j + ΣQ_q ln e_q − Σ_q v_q[…], wenn man r = 1 + h(r) + ln r schreibt. Der erste ist −Bj + Bφ. Beim Summieren über die Städte ist
Σ_i B_i φ_i = Σ_q Q_q e_q und Σ_q Q_q ln e_q = Σ_iq β_iq ln e_q. Mit ln j = ln s + ln φ folgt (3). Die letzte Klammer ist ≥ 0, weil ln konkav ist.

Für V enthält jede Stadt c G(x) + Σ_q (v_q/F_q) G(I_q) und dazu einen Zusatz U_i. Es bleibt je Stadt zu zeigen: **c(1 − 1/s)(x' + J) − B ln s + U' ≤ 0.**

### Schritt 2. Impfung langsamer als Genesung, ν ≤ ρ

Nach (2) ist x' + J = (μ+ν)(1 − x) + δz und z' = (ρ − ν)N − Az. Sei zuerst ν < ρ, dann ist z* > 0. Sei u = z/z*, D = cδz*, U = (cδN*/A) G(z).
Es ist B = c(μ+ν)(1 − x*) + D. Verteilt man −B ln s auf die beiden Glieder von x', wird daraus −c(μ+ν)[h(1/s) + x*h(s)] − D[ln s − u + u/s].
Weiter ist z' = Az*(n − u) und N*n = 1 − x − z*u, also U' = D(1 − 1/u)(1 − x − (1 − x*)u). Zusammen steht da

```
− c(μ+ν)[ h(1/s) + x* h(s) ] − D [ (1 − x)( h(u/s) + h(1/u) ) + x h(1/s) ] ,                                  (4)
```

nach der Umformung (2) aus Pull Request 46 (dort Schritt 2, hier in `exact.py` nachgerechnet). x bleibt hier ≤ 1, solange z ≥ 0 ist. Alle Terme sind ≤ 0.

*Sonderfall ν = ρ:* Dann ist z* = 0 und z' = −Az, also z(t) = z(0)e^(−At). Setze U = k|z|. Der Term c(1 − 1/s)δz ist für s ≥ s_0 > 0 höchstens c(1 + 1/s_0)δ|z|, für großes k also durch U' = −kA|z| gedeckt.
Es bleibt −c(μ+ν)[h(1/s) + x*h(s)], und μ + ν = μ + ρ > 0.

### Schritt 3. Impfung schneller als Genesung, ν > ρ

Setze g = ρ + μ und d = δ + g. Dann ist A − d = ν − ρ > 0. Setze **z = A/d − x − N**. Aus (1) und N' = J − gN folgt

```
x' = dz + gN − (ν − ρ)x − J ,        z' = (ν − ρ)x − dz .
```

Im Gleichgewicht ist dz* = (ν − ρ)x* > 0 und J* = gN*, also B = cgN*. Sei u = z/z*, **U = c G(z)**. Die Terme mit d ergeben

```
c dz* [ (1 − 1/s)(u − s) + (1 − 1/u)(s − u) ] = − c dz* (u − s)²/(us) .
```

Die Terme mit g ergeben B(1 − 1/s)n − B ln s = B(1 − 1/s)(n − 1) − B h(1/s), und wegen x + N + z = A/d ist N*(n − 1) = −x*(s − 1) − z*(u − 1). Zusammen

```
− B h(1/s) − cg x* (s − 1)²/s − c z* { d (u − s)²/(us) + g (1 − 1/s)(u − 1) } .                              (5)
```

Wegen d > g ist die geschweifte Klammer mindestens g·P/(us) mit P = (u − s)² + u(s − 1)(u − 1) = su² + (1 − 3s)u + s². **P ≥ 0:** Für s ≤ 1/3 sind alle Koeffizienten ≥ 0. Für s > 1/3 ist die Diskriminante
(1 − 3s)² − 4s³ = −(s − 1)²(4s − 1) ≤ 0. Alle Terme in (5) sind also ≤ 0. Null ist (5) nur bei s = 1 und dann u = 1. ∎

### Schritt 4. Konvergenz bei R0 > 1

*Positivität.* Bei einem Start mit Infizierten sind für t > 0 alle x_i und I_q positiv. Der Anteil x ist ab t = 1 größer als eine Zahl x_0 > 0: Der Fluss zur Zeit 1 bildet
die kompakte Menge aller zulässigen Zustände auf eine kompakte Menge ab, auf der x > 0 ist.

*Die Rechengröße z.* In (2) und in Schritt 3 ist z' ≥ −Cz für eine Konstante C > 0. Die ω-Limesmenge jedes Verlaufs liegt also in Δ = {alle z_i ≥ 0}. Δ ist vorwärts invariant.

*In Δ.* Bei einem Start in Δ mit Infizierten ist für t > 0 auch z_i > 0, außer in Städten mit ν = ρ. V ist dann endlich, fällt und hält x_i, z_i und alle I_q mit v_q > 0 von 0 fern. Nach LaSalle liegt der Limes in der größten invarianten Menge mit V' = 0. Dort
ist überall s = 1, dazu u = 1 oder z = z* = 0, also N = N* fest und J = gN* = J*. Die I_q lösen dann eine lineare stabile Gleichung mit festem Zufluss. Ihre einzige für alle Zeiten beschränkte Lösung ist I*.
Der Verlauf geht also gegen das Gleichgewicht.

*Stabil.* Im Gleichgewicht ist jedes z_i > 0 oder durch k|z_i| erfasst, V ist also in einer ganzen Umgebung definiert und fällt dort. V ist in x, z und den I_q mit v_q > 0 positiv definit, diese
Größen bleiben also nahe am Gleichgewicht, und damit auch J, denn W_iq > 0 gibt Q_q > 0. Die Stadien mit v_q = 0 stecken nicht mehr an. Sie folgen einer linearen stabilen Gleichung, deren Zufluss aus J und den Stadien mit
v_q > 0 kommt und nahe an seinem Gleichgewichtswert bleibt. Also bleiben auch sie nahe.

*Beliebige Starts.* **Die Infektion verschwindet nicht:** Sei ℓ > 0 der linke Perron-Vektor der Matrix K_ij X_j/X_i, also von K in den Größen aus (1). (Ist ℓ° der Vektor von K selbst, dann ist ℓ_i = ℓ°_i X_i.) Sei

```
L = Σ_i ℓ_i · (erwartete Ansteckungen in i, die von allen jetzt Infizierten noch ausgehen, bei x_i = 1) .   Dann ist  L' = Σ_i ℓ_i f_i (R0 x_i − 1) .     (6)
```

Gingen alle I gegen 0, dann ginge x gegen 1. Wegen R0 > 1 wüchse L ab einem Zeitpunkt, obwohl L > 0 ist und gegen 0 geht. Widerspruch. Die Limesmenge enthält also einen Punkt q aus Δ, der einem Start mit Infizierten entspricht,
denn sonst wäre L = 0 auf ihr und alle I gingen gegen 0. Der Verlauf ab q geht ins Gleichgewicht, und die Limesmenge ist abgeschlossen und invariant, enthält es also. Weil es stabil ist, geht der ganze Verlauf dorthin. ∎ (Teil A)

**Impfung nur bei der Geburt (letzte Zeile der Tabelle in Abschnitt 1).** Bei ν = 0 ist (1) das Modell ohne Impfung, nur mit W_iq X_j statt W_iq, und z' = Σ_q ρ_q I_q − Az. Neu sind allein Starts mit z < 0. Wegen z' ≥ −Az liegt die
Limesmenge in Δ. Dort gilt der Satz ohne Impfung, und der Absatz „Beliebige Starts“ schließt den Beweis: Er braucht nur (6), die Konvergenz in Δ und die Stabilität des Gleichgewichts. Weil z = 1 − x − N eine einzige Größe
sein muss, ist das nur für Modelle mit **einer** Immunstufe gezeigt. ∎

**Teil B.** V ist eine Summe über Städte, und (3) gilt für jeden Verlauf. Für Städte vom Typ I oder II nimmt man nach (2) die Funktion aus Pull Request 46 mit Geburtenrate μ + ν und den Raten ρ_q − ν. Bei SAIRS sind das
κ − ν und γ − ν, α bleibt. Ihr z* ist positiv. Schritt 4 gilt, mit einem Zusatz: In Städten vom Typ II ist V nicht sofort endlich, sondern erst ab einer endlichen Zeit, wenn alle ℓ_l aus Pull Request 46 (dort Schritt 4) positiv sind.
Der Beweis dort überträgt sich, weil er nur z ≤ 1 − x braucht, und das gilt auf Δ. ∎

### Schritt 5. R0 ≤ 1 (Teil C)

Aus (1) folgt x' ≤ A(1 − x). Auf der Limesmenge Ω ist also x ≤ 1, und nach (6) ist dort L' ≤ 0. Sei q ein Punkt, in dem L auf Ω am größten ist. Auf dem Verlauf durch q ist L für t ≤ 0 konstant. Dort ist für jede Stadt
f_i = 0, oder es ist R0 = 1 und x_i = 1. Der zweite Fall mit f_i > 0 hält nicht an, denn dann wäre x_i' = −δN_i − f_i < 0. Also ist f = 0 für t ≤ 0. Wäre L(q) > 0, gäbe es zur Zeit −1 jemanden, der noch anstecken wird, und gleich danach wäre f > 0.
Also ist L = 0 auf Ω. Damit ist J = 0 auf Ω, und als beschränkte Lösungen für alle Zeiten bleiben nur I = 0 und x = 1. ∎

*Bemerkung, nicht Teil des Satzes:* Dasselbe Argument, angewandt auf die größte kompakte invariante Menge des ganzen Systems, zeigt, dass sie nur aus dem krankheitsfreien Zustand besteht. Er ist dann auch stabil.

### Schritt 6. Lokale Stabilität (Teil D)

Sei λ mit Re λ ≥ 0 ein Eigenwert, (x̂, â, ŷ) die Abweichung, r = α + κ + μ, g = γ + μ. Aus ŷ = αâ/(λ + g) und (1) folgt x̂ = −H(λ)â und

```
[ λ + r + f* H(λ) ] â_i = x_i* (W^A â + W^I ŷ)_i ,      H = [ λ + r + δ( 1 + α/(λ + g) ) ]/(λ + A) .
```

Auf der imaginären Achse ist Re H · |A + iω|² = A(r + δ) + ω² + δα(Ag − ω²)/(g² + ω²) ≥ A(r + δ) + ω² − δα > 0, denn A ≥ δ und r ≥ α. H ist rechts davon beschränkt und analytisch und geht im Unendlichen gegen 1, also ist dort überall Re H > 0.
Der Faktor links hat deshalb einen Betrag > r. Wegen |ŷ_j|/y_j* ≤ |â_j|/a_j* steht rechts für die Stadt mit dem größten |â_i|/a_i* höchstens r|â_i|. Also ist â = 0, dann ŷ = 0 und x̂ = 0. ∎

**Schon veröffentlicht unter einer Bedingung** (Hinweis vom 23.12.2026, Satz und Beweis sind unverändert): Liu und Jiang, Adv. Contin. Discrete Models 2026:3, doi 10.1186/s13662-025-04042-3, Theorem 2. Dort haben alle Gruppen dieselben α, δ, κ, γ.
In unseren Bezeichnungen ist das endemische Gleichgewicht nach diesem Satz lokal asymptotisch stabil, wenn R0 > 1 und in jeder Gruppe δ < 4(μ_i + ν_i + δ)(γ + μ_i)/α ist. Den Beweis dort haben wir nicht vollständig nachgerechnet. Teil D braucht die Bedingung nicht.

## 7. Was bei SEIRS und schneller Impfung fehlt

Der Fall ist auch für **eine** Stadt nicht ganz geklärt (Nachtrag in Abschnitt 1). Theorem 14 in arXiv 2109.05122 behauptet ihn dort für β_A < γ, SEIRS eingeschlossen, aber der Beweis hat nach unserer Lesart eine Lücke (Abschnitt 2).

Bei zwei verschiedenen Genesungsraten und ν > κ wird z in (2) negativ, und Schritt 3 geht nicht, weil N keine geschlossene Gleichung mehr hat. Drei Anläufe, Einzelheiten in `versuche/impfung-latenzzeit.md`. Der dritte ist nicht widerlegt:

**Vorbereitung.** Sei κ < ν ≤ γ und **(S): (ν − κ)(μ + δ + ν) ≤ α(μ + ν)**. Setze ϱ = 1 − (ν − κ)/α, zähle y mit Gewicht ϱ und setze z = 1 − x − a − ϱy. Dann ist (1) ein Modell ohne Impfung, in dem man aus a auch direkt zu den Empfänglichen zurückkehrt:

```
x' = m(1 − x) + d̂z + e a − J ,   a' = J − (α̂ + m + e)a ,   ŷ' = α̂a − (ĝ + m)ŷ ,   z' = ĝŷ − (d̂ + m)z
ŷ = ϱy ,  α̂ = ϱα ,  d̂ = δ/ϱ ,  m = A − d̂ ≥ 0 ,  e = d̂ − δ ≥ 0 ,  ĝ = γ + μ − m .
```

m ≥ 0 ist (S), und ν ≤ γ heißt e ≤ ĝ.

**Offene Ungleichung.** Sie enthält nur Größen einer einzelnen Stadt, würde aber für beliebig viele Städte reichen. Sei M = a* + ŷ*, θ = a*/M, ρ = ε/v (hier ein Verhältnis, keine Rate), D = d̂z*, Q = D + ea*, B = (α̂ + m + e)a*, x + a + ŷ + z = 1, und s, ε, v, u die Verhältnisse von x, a, ŷ, z zum Gleichgewicht. Gilt immer

```
m[ h(1/s) + x*h(s) ] + D[ ln s − u + u/s ] + ea*[ ln s − ε + ε/s ]
   + QM(1 − 1/u)(u − v) + Qa*(1 − 1/v)(v − ε) + B h(1 + θ(ρ − 1))  ≥ 0 ,   mit Gleichheit nur im Gleichgewicht?
```

**Wenn ja, gilt der Satz auch für SEIRS und SAIRS mit κ < ν ≤ γ unter (S), bei beliebig vielen Städten.** Für SEIRS in einer Stadt wäre die Aussage nicht neu, denn Theorem 14 behauptet sie schon. Bei der Latenzzeit in Tagen und Impfung und Immunität in Monaten ist (S) erfüllt. Die Funktion ist die aus Pull Request 46 für Typ I, mit QM/((d̂+m)z*) vor G(z) und Qa*/((ĝ+m)ŷ*) vor G(y).

**Hinweis, kein Beleg:** In 4.000 Parametersätzen mit gezielter Suche wurde sie nie verletzt. Für e > ĝ, also ν > γ, fällt sie in 714 von 2.000 Sätzen (Kontrolle).

## 8. Nachgerechnet, mit Kontrollen

Programme vom selben Verfasser wie der Beweis. `sh run_all.sh`, etwa eine Minute, Ausgaben in `results/`.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `exact.py` | Umrechnung (2), Schritt 2, P und Diskriminante, Schritt 3, Re H, alles symbolisch | stimmt | keine |
| `check_v.py` | Teil A: V' direkt aus dem Modell mit Impfung, auch bei Geburt, 1.400 Netze, 1 bis 4 Städte, 1 bis 3 Stadien | nie > 0, Formel stimmt auf 4·10^(−8) | mit den echten Immunen statt z: 6 von 700 Netzen > 0 |
| `sairs.py proven` | Teil B für SAIRS mit ν ≤ κ ≤ γ, 600 Netze | nie > 0 | ein Gewicht gedrittelt: 42 Netze > 0 |
| `sairs.py open` | Funktion aus Abschnitt 7, 600 Netze | nie > 0 | ein Gewicht gedrittelt: 33 Netze > 0 |
| `open_inequality.py` | Ungleichung aus Abschnitt 7 | siehe dort | siehe dort |
| `search.py local` | instabiles Gleichgewicht, SAIRS mit Impfung, 1 bis 3 Städte, Raten von e^(−6) bis e^6 | keines, wie nach Teil D zu erwarten | 20 Immunstufen mit Impfung: gefunden |
| `search.py simulate` | 400 Netze außerhalb des Satzes, 1 bis 3 Städte | alle laufen ins Gleichgewicht | keine eigene |

Zustände mit z ≤ 0 lassen `check_v.py` und `sairs.py` aus, weil V dort nicht definiert ist. Die Simulation deckt R0 sehr nahe bei 1 nicht ab (kleinster Wert 1,14).

## 9. Was bekannt ist

Kurze Suche, kein MathSciNet, zbMATH oder Google Scholar. Die Zitatliste bei Semantic Scholar war gesperrt (zu viele Anfragen).

- **2109.05122 und 2202.02993:** siehe Abschnitt 2, einschlägige Teile im Volltext gelesen. SEIRS mit Impfung in einer Stadt ist der Sonderfall β_A = κ = 0 von Theorem 14 der ersten Arbeit. Veröffentlicht als Behauptung ist er also, durch den
  gedruckten Beweis nach unserer Lesart nicht gedeckt (Abschnitt 2). Die Arbeit selbst nennt diesen Fall dort nicht eigens.
- Eine weitere Arbeit mit demselben Kriterium (doi 10.1016/j.amc.2020.125648) behauptet nach `pruefungen/pr-073.md` ebenfalls SEIRS mit Impfung in einer Stadt. Ich habe sie nicht gelesen.
- **„Global stability of an SAIRS epidemic model with vaccinations, transient immunity and treatment“**, Nonlinear Anal. Real World Appl. 73 (2023) 103887: nur Suchauszug. Eine Gruppe, das endemische Gleichgewicht ist laut Abstract „globally stable under certain
  conditions“. Welche Bedingungen, konnte ich nicht lesen. **Lücke.**
- **Fan, Hao, Sun, Wei 2018**, „Global stability of multi-group SEIRS epidemic models with vaccination“ (Int. J. Biomath. 11, 1850006): nur Suchauszug, Bedingungen unbekannt. **Wichtigste Lücke**, denn die Arbeit könnte den hier offenen Fall SEIRS enthalten.
- Eine Arbeit nach 2023, die Vermutung 15 beweist oder widerlegt, wurde nicht gefunden. Das heißt nicht, dass es keine gibt.
- Für eine Stadt mit SIRS ist das Modell nach (1) zweidimensional, dort ist die Aussage mit klassischen Mitteln erreichbar und vermutlich lange bekannt.

## 10. Lohnt sich Lean?

- **SIRS mit Impfung: ja, kleiner Aufwand.** Für ν < ρ genügt die Umrechnung auf den Fall mit Geburten. Für ν > ρ braucht es die Funktion aus Schritt 3, die Ungleichung ist ein quadratisches Polynom. Mehrarbeit machen Starts mit z < 0 und der Sonderfall ν = ρ.
- **R0 ≤ 1 mit Impfung: ja**, wenn die Schwelle ohne Impfung schon in Lean steht.
- **SAIRS mit ν ≤ κ ≤ γ: erst nach Typ I aus Pull Request 46**, dann fast geschenkt.
- **SEIRS mit Impfung: nein.** Der Beweis fehlt, auch für eine Stadt.

## 11. Schwache Stellen

1. Nur ein Prüfer, ebenfalls Claude Opus 5.6, hat die Beweise gelesen (Stand `ddec5d9`). Am heikelsten sind Schritt 4 (Starts mit z < 0, Stabilität bei Stadien mit v_q = 0) und der Sonderfall ν = ρ.
2. Teil B steht und fällt mit Pull Request 46. Dessen Beweis hat ebenfalls nur ein Prüfer desselben Modells bestätigt. Teile A, C und D hängen davon nicht ab, bis auf die nachgerechnete Umformung in Schritt 2.
3. Existenz und Eindeutigkeit der Lösungen, LaSalle und Perron-Frobenius sind benutzt, nicht bewiesen.
4. Geimpfte und Genesene verlieren die Immunität gleich schnell, und die Impfung schützt bis dahin vollständig. Das ist auch bei Ottaviano u. a. so. Todesfälle durch die Krankheit, δ = 0 und Impfung mit fester Dosenzahl je Tag sind nicht enthalten.
