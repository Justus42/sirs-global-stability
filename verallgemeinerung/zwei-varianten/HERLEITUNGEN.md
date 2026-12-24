# Zwei Varianten im Städtenetz: Herleitungen und Zahlen

**Status: behauptet beziehungsweise vermutet, ungeprüft.**

Beilage zu ERGEBNIS.md, für Prüfer. Status aller Aussagen: **behauptet** (nicht gegengelesen), Zahlen: **Hinweis**, außer wo „exakt“ steht.

## Modell
Städte i = 1..n, Infizierte u_i, v_i, Immune p_i, q_i, Empfängliche x_i = 1 − u_i − v_i − p_i − q_i.

    u_i' = x_i Σ_j W_ij u_j − γ1_i u_i     p_i' = γ1_i u_i − δ1_i p_i
    v_i' = x_i Σ_j M_ij v_j − γ2_i v_i     q_i' = γ2_i v_i − δ2_i q_i

W, M ≥ 0 irreduzibel, alle Raten > 0. E1, E2: Gleichgewichte mit nur Variante 1 bzw. 2, Empfängliche dort x¹, x². ρ = Spektralradius, Γ = diag(γ).

## F1 Gleichgewichte wie ohne Immunität
D_k = diag(1/(1+γk/δk)), U = D1⁻¹u, V = D2⁻¹v. Dann x = 1 − U − V, und die Gleichgewichte sind genau die des SIS-Modells mit Erholungsrate 1 und Ã = D1⁻¹Γ1⁻¹W D1, B̃ = D2⁻¹Γ2⁻¹M D2. Aussagen über Zahl und Lage übertragen sich, Aussagen über die Stabilität der Koexistenz **nicht**.

## F2 Eindringen
Variante 2 dringt in E1 ein, wenn ρ(diag(x¹)Γ2⁻¹M) > 1; E1 ist lokal stabil, wenn < 1 (Blockdreiecksform, E1 im Einvariantenmodell stabil). Die eigene Immunitätsdauer ändert, wie gut eine Variante sich **verteidigt**, nicht wie gut sie **eindringt**.
Zahlen: W = [[4,1],[4,1]], M = 0,95·[[1,4],[1,4]], γ = 1. Alle Immunitätsdauern 200: Eindringzahlen 1,053 (Variante 1) und 0,95, Variante 1 im Vorteil. Hält die Immunität nach Variante 1 dagegen 300/150: 1,053 und 1,299, also bleiben beide.

## F3 Beide bleiben
Beide R0 > 1 und beide Eindringzahlen > 1 ⇒ beide Varianten sind gleichmäßig persistent in allen Städten, und es gibt mindestens ein Koexistenzgleichgewicht. Weg: Auf den Randflächen konvergiert alles gegen E0, E1 oder E2 (Satz für eine Variante), diese sind isoliert, azyklisch und stoßen ab; dann Persistenztheorie (Thieme; Smith und Thieme). Vor Verwendung ausschreiben.

## F4 Verdrängung
W ≥ M eintragsweise, γ1_i ≤ γ2_i für alle i, nicht überall Gleichheit, Variante 1 vorhanden ⇒ v → 0. Beweisidee: m(t) = max_i v_i/u_i. Am Maximum i gilt v_j/v_i ≤ u_j/u_i, also

    (ln v_i)' − (ln u_i)' = x_i(Σ M_ij v_j/v_i − Σ W_ij u_j/u_i) − (γ2_i − γ1_i) ≤ 0.

Strenge folgt aus Irreduzibilität (auszuschreiben, mit Persistenz von u bei R0 > 1; sonst sterben beide aus). Benutzt nur, dass beide Varianten dieselben x_i sehen, daher unabhängig von Dauer und Verteilung der Immunität. Danach Konvergenz gegen E1 nach dem Satz für eine Variante. Eine Stadt: (ln u)/γ1 − (ln v)/γ2 hat Ableitung x(β1/γ1 − β2/γ2).
Probe: 40 zufällige Läufe mit 3 Städten, Variante 2 in allen unter 10⁻¹².

## F5 Wann die Immunitätsdauer zählt
Ist γ/δ je Variante in allen Städten gleich, fällt sie aus Gleichgewichten und Eindringzahlen heraus (D_k ist dann ein Vielfaches der Einheitsmatrix). Für die Stabilität der Koexistenz gilt das nicht, siehe Beispiel B.

## F6 Gemeinsamer Faktor
Γ1⁻¹W = kΓ2⁻¹M, k > 1 ⇒ keine Koexistenz, E1 lokal stabil, E2 instabil. Ob das global gilt, wenn γ1 und γ2 verschieden sind, ist mir offen. Probe: 40 von 40 Läufen mit k = 1,15 enden mit Verdrängung.

## F7 Schwache Kopplung
Gewinnt jede Variante lokal in einer anderen Stadt (mit lokalem R0 > 1), sind bei schwacher Kopplung beide Eindringzahlen > 1, also bleiben beide.

## Beispiel A: zwei Städte, Koexistenz instabil
W = [[4,1],[4,1]], M = [[1,4],[1,4]], γ = 1, 1/δ1 = (200, 150), 1/δ2 = (150, 200).
- **Eindeutig:** u_i = x_i(4u_1+u_2) gibt 4x_1+x_2 = 1, ebenso x_1+4x_2 = 1, also x_1 = x_2 = 1/5 und u_i = v_i = 1/440.
- **Beide dringen ein:** In E1 gilt 4x_1+x_2 = 1 und x_1 < x_2 (Immunität in Stadt 1 länger), also x_1 < 1/5 < x_2. Eindringzahl von Variante 2 = x_1+4x_2 > 1 (Zahl: 1,144). Spiegelbildlich für Variante 1.
- **Instabil:** Vertauscht man Stadt und Variante zugleich, bleibt das System gleich. Im antisymmetrischen Teil bleibt mit z = 4u_1+u_2, y = u_1−u_2, s = y+p_1−p_2, λ = 1/88:
  z' = −3λs, y' = −y−2λs, p_1' = (z+y)/5 − p_1/200, p_2' = (z−4y)/5 − p_2/150.
  Charakteristisches Polynom: μ⁴ + (6827/6600)μ³ + (22897/660000)μ² + (1/6000)μ + 1/88000. Hurwitz verlangt a1a2a3 > a3² + a1²a4; hier 5,98·10⁻⁶ < 1,219·10⁻⁵. Verletzt, also zwei Wurzeln rechts.
- **Exakt nachgerechnet** (volle 8×8-Matrix, nur Brüche, Routh-Schema): 2 Wurzeln rechts mit Immunität, 0 ohne.
- **Folge mit F3:** Beide bleiben, Einpendeln ist nur für Startwerte vom Maß null möglich. Dass es ein regelmäßiger Zyklus ist (Periode 488 Wochen), zeigt nur die Simulation.
- Gegenproben (exakt): 160/150 stabil; 150/200 (vertauscht) instabil mit einer Wurzel, auch ohne Immunität.
- Schwelle des Verhältnisses der Immunitätsdauern (150 fest, W = [[k,1],[k,1]], M gespiegelt, Raster): k = 1,5: 1,40; 2: 1,24; 3: 1,18; 4: 1,16; 6: 1,18; 9: 1,20.

## Beispiel B: drei Städte, alle Raten gleich
γ = 1, 1/δ = 200 überall; W, M in `code/beispiel_B.py`. Exakt: 2 Wurzeln rechts mit Immunität, 0 ohne. R0 = 1,43 und 1,49, Eindringzahlen 1,034 und 1,030. Simulation: Wechsel mit etwa 1200 Wochen Periode.

## Suchläufe (Gleitkomma)
Positivkontrollen vorab bestanden: veröffentlichtes SIS-Beispiel (arXiv 2111.06538, Gl. 9) getroffen; bekannte Instabilität einer Variante erst ab 3 Immunstufen getroffen (1 und 2 Stufen: 0). Die Suche galt Gleichgewichten, nicht Bahnen nahe y = 0.
Instabil mit Immunität / stabil ohne, zufällig gezogene Koexistenzgleichgewichte (2 | 3 | 5 Städte):

| γ | δ | 2 | 3 | 5 |
|---|---|---|---|---|
| gleich | gleich | 0/78017 | 34/66949 | 60/35615 |
| frei | gleich | 1/77981 | 17/67133 | 42/35500 |
| gleich | je Variante | 0/77885 | 21/66875 | 74/35636 |
| gleich | je Stadt | 0/78144 | 229/66970 | 329/35636 |
| gleich | frei | 2306/77842 | 3235/67158 | 2365/35554 |
| frei | frei | 2004/77790 | 2572/67009 | 1879/35513 |

Umgekehrt war keines von 42.320 Gleichgewichten, die ohne Immunität instabil sind, mit Immunität stabil (zwei Städte, `suche_zufall.py`).
Die Häufigkeiten hängen an der gewählten Ziehung und sagen nichts über die Wirklichkeit.

## Vorfall fürs Logbuch
24.12.2026, 12:58 bis 12:59 Uhr (Berlin), Auftrag „Zwei Varianten im Städtenetz erkunden“: Eine Websuche nach Dauerschwingungen bei zwei konkurrierenden Varianten in zwei Gebieten wurde vom Sicherheitsfilter gestoppt ([bio]). Nicht wiederholt, nicht umformuliert. Nicht erreichbar waren außerdem aimspress.com (nicht freigegeben) und link.springer.com (Fehler 502). Die Arbeit bei aimspress.com hat Justus später als PDF beschafft, siehe Nachtrag.

## Nachtrag: Li, Wang, Xu, Rong 2022 im Vergleich
Math Biosci Eng 19(5), 4690–4702, 10.3934/mbe.2022218, ganz gelesen (24.12.2026).

**Modell (1.1).** Städte i, Varianten k, Wanderungsraten m_ij > 0:

    S_i'    = λ_i + Σ m_ji S_j − Σ_k β_k I_ik S_i − (d_i + m_i) S_i
    I_ik'   = α Σ m_ji I_jk + β_k I_ik S_i − (μ_k + γ_k + d_i + α m_i) I_ik
    R_i'    = Σ_k γ_k I_ik + Σ m_ji R_j − (d_i + m_i) R_i

Unterschiede zu unserem Modell: Wanderung statt Ansteckung zwischen Städten, Geburten und Todesfälle, kein Rückfluss von R nach S, β_k, μ_k, γ_k ohne Stadtindex, Wanderung für alle Varianten gleich. Keines der beiden Modelle enthält das andere.

| Dort | Inhalt | Verhältnis zu uns |
|---|---|---|
| Satz 1 | alle R0_k < 1 ⇒ krankheitsfreies Gleichgewicht global stabil | nicht unser Thema |
| Satz 2 | alle R0_k > 1 ⇒ für mindestens eine Variante in einer Stadt limsup I_ik ≥ δ* | schwächer als F3; keine Eindringzahlen, keine Koexistenz. S. 4696: gleichmäßige Persistenz (liminf) sei mit der Methode monotoner Systeme nicht erreichbar |
| Satz 3 | β_k = β_l und μ_k+γ_k > μ_l+γ_l, oder β_k < β_l und μ_k+γ_k = μ_l+γ_l ⇒ I_ik → 0 in allen Städten | Gegenstück zu F4 in einem Spezialfall |
| Bemerkung S. 4697 | R0_k < R0_l genügt für den Schluss nicht | passt zu Punkt 3, kein Gegenbeispiel angegeben |
| Abb. 1–3 | Simulationen mit 2 Varianten, 2 Städten, alle laufen in ein Gleichgewicht | nichts zu Dauerwellen |

**Satz 3 und F4.** Gemeinsamer Kern: Beide Varianten sehen dieselben Empfänglichen, also genügt der Vergleich der beiden linearen Gleichungen für I_k und I_l. Der Beweis benutzt von S nur Beschränktheit und Positivität. Nach meiner Lesart ginge er in ihrem Modell deshalb auch mit nachlassender Immunität durch. „Unabhängig von der Immunitätsdauer“ ist also keine eigene Idee von uns. Über Satz 3 hinaus geht F4 bei Raten je Stadt, beliebigen Matrizen W ≥ M, beiden Vorteilen zugleich und Vorteilen, die nur auf einem einzigen Weg bestehen.

**Zwei Stellen im Beweis von Satz 3, die beim Zitieren zu beachten sind** (meine Lesart, ungeprüft; ich halte beide für reparabel):
- Die Lösung wird als exp(∫A(s)ds)·I(t0) geschrieben. Das gilt nur, wenn die A(s) vertauschen, was bei mehreren Städten im Allgemeinen nicht der Fall ist. Der Schluss I_k = e^(−δ(t−t0))·I_l bei gleichen Startwerten folgt aber direkt aus der Differentialgleichung.
- Im zweiten Fall braucht man eine positive untere Schranke für S_i(t). Genannt wird nur die Beschränktheit. Die Schranke folgt aus λ_i > 0 und beschränkten I.

**Dort genannte, hier ungelesene Nachbararbeiten:** Qiu, Kong, Li, Martcheva 2013 (Überträger, mehrere Varianten, Städte; laut S. 4691 Persistenz- und Koexistenzbedingungen, 10.1016/j.jmaa.2013.03.042); Arino, Jordan, van den Driessche 2007 (SEIR, 10.1016/j.mbs.2005.09.002); Marvá u. a. 2012 (SIS mit schneller Wanderung, 10.1016/j.ecocom.2011.09.002).

## Zweite Runde (24.12.2026)

Status: Zu den Beispielen C und D sind Gleichgewicht, Eindeutigkeit, Instabilität, Stabilität ohne Immunität und Eindringzahlen **geprüft** ([Prüfbericht](../../pruefungen/pr-206.md), Pull Request 208; Prüfer ist dasselbe KI-Modell in einer anderen Sitzung). Alles andere ist behauptet, Gleitkommazahlen sind Hinweise. In allen Beispielen dieser Runde ist γ = 1 und δ = 1/T, überall und für beide Varianten gleich. Mit r = p + q hat das System 3n Unbekannte. Die weggelassenen Richtungen (p und q ohne r) klingen mit der Rate δ ab. „Ohne Immunität“ heißt: dasselbe x, U = (1+T)u und V = (1+T)v im System ohne Immunität. Gleich sind dort also die Empfänglichen, nicht die Infizierten.

### Beispiel D: drei Städte, ganze Zahlen
W = [[3,1,1],[0,2,4],[3,0,1]], M = [[2,6,0],[0,5,2],[1,0,0]], T = 100, beide irreduzibel.
- Gleichgewicht: x = (1/6, 1/6, 1/3), u = (4, 6, 6)/1212, v = (6, 4, 2)/1212.
- Eigenwertpaar 0,004717 ± 0,020119 i. Ohne Immunität keine Wurzel rechts.
- Eindringzahlen mindestens 1,085 (Variante 1 in E2) und 1,034 (Variante 2 in E1).
- Einziges gemeinsames Gleichgewicht: x erfüllt det(diag(x)W−1) = det(diag(x)M−1) = 0 und det[U, V, 1−x] = 0. Die Gröbnerbasis lässt für x_3 in (0,1) nur 1/3 und eine Zahl bei 0,2944 zu; dort wäre x_2 ≈ 2,98 > 1 (auf dem ganzen Intervall für x_3 exakt gezeigt).
- Bei denselben Matrizen instabil ab T ≈ 66,1 (Gleitkomma). x hängt nicht von T ab.
- R0 allein: 4,86 (Variante 1) und 5,60 (Variante 2).
- Simulation (Gleitkomma): Periode etwa 355. Zwei verschiedene Starts führen auf dieselben Höchst- und Tiefstwerte. LSODA und Radau weichen über 4.000 Zeiteinheiten höchstens 2·10⁻¹⁰ ab. Die Höchst- und Tiefstwerte stammen aus dem letzten Fünftel von 20.000 Zeiteinheiten und nur von LSODA; der Prüfer hat sie mit DOP853 bestätigt.
- Abbildung `drei_staedte.png`: `code/bild_drei_staedte.py` zeichnet dieselben Kurven (Gestaltung minimal anders als im abgelegten Bild).

### Beispiel C: zwei Städte
W = [[2,994, 0,018], [0,01, 1,47]], M = [[0, 5,4], [0,002, 1,4964]], T = 1000.
- Gleichgewicht: x = (1/3, 2/3), u = (1/6, 1/18)/1001, v = (1/2, 5/18)/1001. Einzige andere Lösung der beiden Determinantengleichungen hat x_1 < 0.
- Eigenwertpaar 0,0004074 ± 0,0268978 i, ohne Immunität keine Wurzel rechts.
- Eindringzahlen mindestens 1,069 und 1,006.
- R0 allein: 2,99 und 1,50. Instabil ab T ≈ 429 (Gleitkomma).
- Simulation (Gleitkomma): Periode etwa 259, zwei Starts mit denselben Höchst- und Tiefstwerten. LSODA und Radau weichen über 30.000 Zeiteinheiten höchstens 8·10⁻⁷ ab. Die Höchst- und Tiefstwerte stammen aus dem letzten Fünftel von 150.000 Zeiteinheiten und nur von LSODA; auch hier vom Prüfer bestätigt. Vom zweiten Start aus fällt ein Anteil zwischendurch auf 4·10⁻¹⁷; mit gröberer Toleranz verschiebt sich die Welle dort zeitlich, deshalb die strengen Toleranzen im Programm.
- Die Null in M ist nicht wesentlich: Der instabile Eigenwert hängt stetig von den Raten ab.

Damit ist die Vermutung „zwei Städte, Verlust nur von der Stadt oder nur von der Variante abhängig, also nie schwingend instabil“ widerlegt (Beispiel C, geprüft). Gleiche Raten sind ein Sonderfall von beidem. Die Nullen in der Tabelle der ersten Runde (zwei Städte) sind also nur Seltenheit: In einer Million weit gestreuter Zufallsziehungen war es einer, bei dem das Gleichgewicht ohne Immunität stabil ist. In einer zweiten Million waren es 55, bei denen es schon ohne Immunität instabil ist. Gezogen wurden relative Größen, keine Netze (`suche_zufall.py`).

### Exakter Nachweis, zwei Programme
- `exakt.py` mit `beispiele_CD.py`: volle 4n×4n-Matrix, charakteristisches Polynom nach Faddejew-Leverrier, Routh-Schema. Ergebnis je 2 Wurzeln rechts.
- `exakt2.py`: 3n×3n-Matrix, Polynom durch Interpolation von Determinanten, dann der Satz, dass ein Polynom vom Grad N eine Nullstelle im Abstand höchstens N·|p(z)/p'(z)| von z hat. Mit einem rationalen z folgt Re > 0 und Im ≠ 0. Außerdem Eindringzahlen über eine rationale Oberlösung und einen positiven Vektor.
Dazu `eindeutig_CD.py` für die Eindeutigkeit. Der Prüfer hat alle fünf Aussagen mit eigenen Programmen bestätigt, damit liegen für jede zwei unabhängig geschriebene Programme vor. Eine Folgerung des Prüfers (fast alle Verläufe mit beiden Varianten pendeln sich in C und D nicht ein, Bericht Abschnitt 4) ist nur behauptet.

### Warum zwei Städte fast immer stabil sind
In relativen Abweichungen, mit a_i = u_iγ/x_i, b_i = v_iγ/x_i, Importanteilen α_i, β_i (Variante 1, 2), α = α_1+α_2, β = β_1+β_2 und h = 1 + γ/(μ+δ) lautet die Eigenwertgleichung

    1 = Σ_i h·[ a_iα_i/(μ+α) + b_iβ_i/(μ+β) ] / ( μ + h(a_i+b_i) ).

Ohne Immunität ist h = 1. Das Gleichgewicht ist dort stabil genau dann, wenn (a_1b_2 − a_2b_1)(α_2β_1 − α_1β_2) > 0. Meine Hoffnung war, dass μ = iω nie eine Lösung ist. Das stimmt nicht, siehe Beispiel C. Die gezielte Suche (`suche.py`) fand für T = 50, 100 und 200 keinen Fall, für T = 300 einen sehr extremen, für T = 500 und 1000 mildere. Je T war es ein Lauf mit einem Startwert, und mehrere beste Treffer liegen am Rand des Suchbereichs. Für andere T sagt das nichts.

### Beispiel der Begleitsitzung
`begleit-drei-staedte.json` (δ = 0,028 überall, γ verschieden), nachgerechnet mit `simulation.py`: eigenes Gleichgewicht mit Residuum 3·10⁻¹⁸, gleich dem angegebenen bis 10⁻¹⁶, Eigenwertpaar 0,003521 ± 0,026861 i (Ableitung numerisch und als Formel gleich), Periode 274, ohne Immunität stabil und Eindringzahlen 1,059 und 1,011 (beides gesondert gerechnet, nicht im Skript), LSODA und Radau weichen über 12.000 Zeiteinheiten höchstens 10⁻⁹ ab. Nur Gleitkomma. **Bestätigt als Hinweis.**

### Zhang 2016 („Epidemic cycling“, PMC4836137), im Volltext
Eine Bevölkerung, in der jeder dieselbe Zahl κ zufälliger Kontaktpartner hat; Paarnäherung mit 35 Gleichungen; zwei gleiche Varianten, Kreuzschutz ψ von 0 bis 1, nachlassende Immunität, Geburten und Todesfälle. Nur Simulation. Dauerwellen gibt es dort schon mit einer Variante (nach Rozhnova und Nunes), zwei Varianten vergrößern den Bereich. Abwechselnde Vorherrschaft bei fehlendem und mittlerem Kreuzschutz; bei vollem Kreuzschutz (ψ = 1) laufen beide im Gleichtakt (Abb. 4f). Keine Städte, keine Unterschiede zwischen den Varianten, kein Satz. Mechanismus und Modell sind also andere als bei uns.
