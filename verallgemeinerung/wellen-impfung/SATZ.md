# Impfen macht das Gleichgewicht nicht instabil, wenn der Schutz nach Infektion allein es nicht tut

Stand 23.12.2026, Claude Opus 5.6. **Status: behauptet.** Handbeweis und exakte Beispiele, kein Lean. Eine andere Sitzung hat eine frühere Fassung geprüft und die drei Sätze für richtig befunden (`pruefungen/pr-163.md`), Text und Beispiel zu Satz 3 sind danach geändert. Kein Mathematiker hat das geprüft.
Ob es neu ist, ist offen (Abschnitt 7). Hintergrund, Quellen und Zahlen zu Krankheiten: `BERICHT.md`.

## 1. Aussage im Klartext

**Satz 1 (eine Stadt).** Man betrachtet, wie lange der Schutz nach einer Infektion bei verschiedenen Menschen hält. Macht diese Schutzkurve das Gleichgewicht mit Infektion ohne Impfung bei keinem R0 instabil
(genau: Bedingung (B) unten), dann ist es auch mit Impfung stabil. Das gilt für jede Impfrate, jede Schutzkurve der Impfung und jedes R0, bei dem die Infektion trotz Impfung bleibt.
Kleine Störungen klingen ab, die Zahl der Infizierten geht auf ihren festen Wert zurück.

**Satz 2 (mehrere Städte).** Für beliebig viele Städte mit beliebigen Ansteckungsraten dazwischen ist das Gleichgewicht ebenso stabil, wenn in jeder Stadt (B) gilt und zusätzlich die Impfung die Bedingung (B_v) erfüllt.
**Anders als in Satz 1 gilt das nicht für jede Impfrate:** (B_v) enthält die Rate. Dieselbe Schutzkurve kann sie bei kleiner Rate erfüllen und bei großer verletzen.

**Satz 3 (Gegenstück).** Ohne (B) kann Impfen das Gleichgewicht instabil machen. In einem Beispiel mit R0 = 3 ist das Gleichgewicht ohne Impfung stabil, bei mittlerer Impfrate instabil und bei hoher wieder stabil.

**Was vorausgesetzt ist**

1. Bevölkerung konstant, keine Geburten, keine Todesfälle, keine Jahreszeiten, keine neuen Varianten, kein Zufall.
2. Wer angesteckt wird, ist sofort ansteckend (**keine Latenzzeit**). Die Ansteckungsdauer ist **exponentiell** verteilt.
3. Nach Infektion und nach Impfung ist man voll geschützt, danach wieder voll empfänglich. Die Dauer ist zufällig, ihre Verteilung beliebig, der Mittelwert endlich. Teilweisen Schutz gibt es nicht.
4. Geimpft werden **nur Empfängliche**, mit fester Rate je Kopf. Wer noch geschützt ist, wird nicht aufgefrischt.
5. Die Aussage ist **lokal**: Sie betrifft kleine Störungen des Gleichgewichts. Über große Störungen sagt sie nichts.

**Was nicht behauptet ist:** nichts zu Latenzzeit, zu Auffrischimpfungen für noch Geschützte (Impfart B in `BERICHT.md`), zu Impfkampagnen mit festen Terminen. Nichts zu Dauerwellen: Auch neben einem stabilen Gleichgewicht kann es Wellen geben, die erst ein größerer Ausbruch auslöst (Abschnitt 6). Satz 3 handelt nur vom Gleichgewicht.

**Wann (B) gilt:** immer, wenn der Schutz am Anfang am schnellsten verloren geht und dann immer langsamer (konvexe Kurve, etwa exponentiell). Ebenso bei Gamma-verteilter Dauer mit Standardabweichung ab 71 % des Mittelwerts.
(B) scheitert, wenn fast alle den Schutz etwa gleichzeitig verlieren und er lange hält.

## 2. Modell

Zeiteinheit ist die mittlere Ansteckungsdauer. P(t) und P_v(t) sind die Anteile, die t Zeiteinheiten nach Genesung und nach Impfung noch geschützt sind: fallend, P(0) = P_v(0) = 1, mit endlichen Integralen T > 0 und T_v > 0 (den mittleren Dauern). p ≥ 0 ist die Impfrate.
s ist der empfängliche, i der ansteckende Anteil, ρ₀(t) der Anteil der Bevölkerung, der bei t = 0 geschützt war und es bei t noch ist. ρ₀ ist fallend und geht gegen 0.

```
i' = R0 s i − i
s(t) = 1 − i(t) − ∫_0^t i(a) P(t−a) da − p ∫_0^t s(a) P_v(t−a) da − ρ₀(t)                                   (M)
```

Für R0 > 1 + pT_v gibt es genau ein Gleichgewicht mit Infektion: s* = 1/R0, i* = (1 − s* − p s* T_v)/(1 + T). Setze F = R0 i* = (R0 − 1 − pT_v)/(1 + T) > 0.

Für Re z ≥ 0 sei P̂(z) = ∫_0^∞ P(t)e^{−zt}dt, ebenso P̂_v, und D(z) = 1 + P̂(z), V(z) = 1 + pP̂_v(z), N(z) = z V(z). Die Bedingungen sind

```
(B)    1 + ∫_0^∞ P(t) cos(ωt) dt > 0      für alle ω > 0,       also  Re D(iω) > 0
(B_v)  1 + p ∫_0^∞ P_v(t) cos(ωt) dt > 0  für alle ω > 0,       also  Re V(iω) > 0
```

Ist X die zufällige Schutzdauer, so ist ∫P(t)cos(ωt)dt = E sin(ωX)/ω. (B) heißt also: E sin(ωX) > −ω für alle ω > 0.

**(B) und „stabil ohne Impfung bei jedem R0“.** Für p = 0 ist nach `../immunstufen/SATZ.md`, Satz 3 (Beweis von Teil 1, 2 und 4), das Gleichgewicht bei jedem R0 > 1 stabil, wenn (B) gilt. Ist die linke Seite von (B) für ein ω negativ, gibt es ein R0 mit instabilem Gleichgewicht.
Offen bleibt nur der Grenzfall, dass ihr Minimum genau 0 ist. Die Sätze 1 und 2 hier brauchen das nicht, sie benutzen nur (B) selbst.

## 3. Zwei Hilfsaussagen

**H1.** Gilt (B), dann ist Re D(z) > 0 für alle z mit Re z ≥ 0. Gilt (B_v), dann ebenso Re V(z) > 0.

*Beweis.* P ist integrierbar. Also ist P̂ auf Re z ≥ 0 stetig und beschränkt und für Re z > 0 analytisch. Re D ist dort harmonisch und beschränkt, also das Poisson-Integral seiner Randwerte Re D(iω). Diese sind > 0 für ω ≠ 0
(gerade Funktion) und gleich 1 + T bei ω = 0. Das Integral positiver Randwerte ist positiv. Für V genauso. ∎

**H2.** Für Re z ≥ 0 ist Re N(z) ≥ 0. Ferner ist V(z) ≠ 0.

*Beweis.* Mit der Impfschutzdauer X_v ist zP̂_v(z) = 1 − E e^{−zX_v}, also N(z) = z + p(1 − E e^{−zX_v}). Wegen |E e^{−zX_v}| ≤ 1 ist Re N ≥ Re z ≥ 0. Weiter ist V(0) = 1 + pT_v > 0.
Wäre V(z) = 0 mit z ≠ 0, dann N(z) = 0 und z + p = p E e^{−zX_v}, also |z + p| ≤ p. Für Re z ≥ 0, z ≠ 0 ist aber |z + p| > p. ∎

## 4. Satz 1

**Satz 1.** Sei R0 > 1 + pT_v und gelte (B). Dann ist das Gleichgewicht mit Infektion lokal asymptotisch stabil: Zu jedem η > 0 gibt es ε > 0, sodass aus |i(0) − i*| < ε und sup_t |f(t)| < ε mit f aus (1)
folgt, dass |i − i*| und |s − s*| immer < η bleiben und gegen 0 gehen.

**Schritt 1, Linearisierung.** Setze x = s − s*, y = i − i*. Ziehe von (M) die Gleichung des Gleichgewichts ab (∗ ist die Faltung über [0, t]):

```
y' = F x + R0 x y ,        x = −y − P∗y − p P_v∗x + f ,
f(t) = i* ∫_t^∞ P + p s* ∫_t^∞ P_v − ρ₀(t) .                                                               (1)
```

f ist beschränkt und geht gegen 0. Es misst, wie weit die Restschutzzeiten der anfangs Geschützten vom Gleichgewicht abweichen. Lösungen y = ŷe^{zt}, x = x̂e^{zt} der linearen Gleichung ohne f, mit Integralen ab −∞, erfüllen zŷ = Fx̂ und Vx̂ = −Dŷ. Das ergibt

```
H(z) = z V(z) + F D(z) = N(z) + F D(z) = 0 .                                                               (2)
```

**Schritt 2, keine Lösung von (2) mit Re z ≥ 0.** Nach H2 ist Re N ≥ 0, nach H1 ist Re D > 0, und F > 0. Also ist Re H(z) ≥ F Re D(z) > 0. **Das ist der ganze Kern des Beweises.**

**Schritt 3, von der linearen zur vollen Gleichung.** Sei ρ die Lösung von ρ + pP_v∗ρ = pP_v. Nach H2 ist 1 + pP̂_v ≠ 0 auf Re z ≥ 0, also ist ρ integrierbar (Satz von Paley und Wiener für Volterra-Gleichungen).
Aus (1) wird

```
x = g − y − k∗y ,   g = f − ρ∗f ,   k = P − ρ − ρ∗P  (integrierbar),   1 + k̂ = D/V ,
y' = −F y − F k∗y + F g + R0 x y .
```

Sei r die Lösung von r' = −F r − F k∗r mit r(0) = 1. Es ist z + F + F k̂(z) = H(z)/V(z) ≠ 0 auf Re z ≥ 0 nach Schritt 2. Also ist r integrierbar und beschränkt und geht gegen 0 (Satz von Grossman und Miller, das Gegenstück für Differentialgleichungen mit Gedächtnis). Damit ist

```
y = r·y(0) + r∗(F g + R0 x y) .                                                                            (3)
```

Seien ‖·‖ die Norm im Raum der integrierbaren Funktionen und |·| das Supremum bis zur Zeit t. Aus |y(0)|, |f| < ε folgt mit Konstanten c, die nur vom Modell abhängen: |x| ≤ c(ε + |y|) und |y| ≤ cε + R0‖r‖|x||y|.
Solange |y| ≤ η₀ für ein festes kleines η₀ und ε klein ist, ist R0‖r‖|x| ≤ 1/2, also |y| ≤ 2cε. Für 2cε < η₀ wird η₀ nie erreicht, die Schranke gilt für alle Zeiten. Das ist die Stabilität.
Für die Konvergenz sei Y = lim sup |y(t)|. In (3) gehen r y(0) und r∗g gegen 0, und eine Faltung mit einer integrierbaren Funktion vergrößert den lim sup höchstens um den Faktor ‖r‖. Also Y ≤ Y/2, das heißt Y = 0. Dann geht auch x = g − y − k∗y gegen 0. ∎

## 5. Satz 2

Stadt j steckt Stadt k mit Rate β_kj ≥ 0 an, γ_k > 0 ist die Genesungsrate, p_k ≥ 0 die Impfrate, P_k und P_v,k sind die Schutzkurven. i_k' = s_k Σ_j β_kj i_j − γ_k i_k, und für s_k gilt die Gleichung aus (M) mit γ_k i_k statt i_k im ersten Integral.
(B) lautet jetzt 1 + γ_k Re P̂_k(iω) > 0 und (B_v) 1 + p_k Re P̂_v,k(iω) > 0.

**Satz 2.** Es gebe ein Gleichgewicht mit i_k* > 0 in allen Städten. In jeder Stadt gelte (B) und (B_v). Dann ist es lokal asymptotisch stabil.

*Beweis.* Setze D_k = 1 + γ_kP̂_k, V_k = 1 + p_kP̂_v,k und λ_k = Σ_j β_kj i_j* > 0. Im Gleichgewicht ist s_k*λ_k = γ_k i_k*. Wie in Schritt 1 ist V_k x̂_k = −D_k ŷ_k, und nach H2 ist V_k ≠ 0. Eine Lösung zu z mit Re z ≥ 0 erfüllt also

```
[ z + γ_k + λ_k D_k(z)/V_k(z) ] ŷ_k = s_k* Σ_j β_kj ŷ_j ,     ŷ ≠ 0 .                                      (4)
```

*Behauptung:* Re(D_k/V_k) > 0. Nach H1 haben D_k und V_k positiven Realteil. Für Im z > 0 ist Im P̂_k(z) = −∫_0^∞ P_k(t)e^{−t Re z} sin(t Im z) dt ≤ 0, denn P_k(t)e^{−t Re z} fällt. Dasselbe gilt für P_v,k.
Also liegen die Winkel von D_k und V_k in (−90°, 0°], ihre Differenz in (−90°, 90°). Für Im z < 0 folgt es durch Konjugation, für reelles z ≥ 0 sind beide Zahlen positiv.

Damit ist der Betrag der Klammer in (4) > γ_k. Sei r = max_k |ŷ_k|/i_k* > 0, angenommen in Stadt k. Die rechte Seite hat höchstens den Betrag r s_k* Σ_j β_kj i_j* = r γ_k i_k* = γ_k|ŷ_k|. Das ist ein Widerspruch.
Der Übergang zur vollen Gleichung geht wie in Schritt 3, mit Matrizen: Die zugehörige Determinante hat nach (4) keine Nullstelle in Re z ≥ 0, und dafür gelten dieselben beiden Sätze. ∎

Ohne Impfung ist das Satz 4 in `../immunstufen/SATZ.md`, von dort stammt auch der Schluss mit dem Maximum. Neu gegenüber dem Repo ist die Impfung.
Für eine Stadt ist (B_v) nicht nötig (Satz 1). In Netzen lässt es sich nicht einfach streichen: Der Prüfbericht gibt in Abschnitt 5 ein exaktes Gegenbeispiel mit vier Städten im Ring. Der Beweis hier braucht nur Re(D_k/V_k) > 0.

**Folgerung.** Sind alle Schutzkurven nach Infektion und Impfung konvex, gelten (B) und (B_v) immer: Für konvexe, fallende, integrierbare P ist ∫P cos(ωt)dt ≥ 0 (bekannt, Pólya).
Bei Gamma-verteilter Dauer mit Form κ und Skala τ ist ∫P cos(ωt)dt = (1 + ω²τ²)^{−κ/2} sin(κ arctan ωτ)/ω. Für κ ≤ 2 bleibt der Winkel unter 180°, der Ausdruck ist positiv. κ ≤ 2 heißt Standardabweichung ≥ 1/√2 des Mittelwerts.

## 6. Satz 3: das exakte Beispiel

**Satz 3.** Sei R0 = 3. Der Schutz nach Infektion und nach Impfung durchlaufe 16 gleiche Stufen von im Mittel je 13/4 Zeiteinheiten (Mittel 52, Streuung 1/4). Die Zahl der Nullstellen von (2) mit positivem Realteil ist

| Impfrate p | Gleichgewicht i* | Nullstellen rechts | Gleichgewicht |
|---|---|---|---|
| 0 | 2/159 ≈ 1,26 % | 0 | stabil |
| 1/43 | 34/6837 ≈ 0,50 % | 2 | **instabil** |
| 1/28 | 1/1113 ≈ 0,09 % | 0 | stabil |

„Stabil“ und „instabil“ meinen kleine Störungen dieses Gleichgewichts, sonst nichts.

*Beweis durch exakte Rechnung* (`exact_example.py`, nur Brüche). Das Modell ist hier ein System von Differentialgleichungen. Sein charakteristisches Polynom vom Grad 17 wird auf zwei Wegen bestimmt, aus (2) und aus der Jacobi-Matrix. Beide stimmen genau überein.
Das Routh-Schema zählt die Nullstellen rechts, kein Eintrag der ersten Spalte ist null, also liegt auch keine auf der imaginären Achse. Stabilität und Instabilität der vollen Gleichung folgen aus dem üblichen Satz über die Linearisierung. ∎

**Was die Simulation dazu zeigt (nur Hinweis, `starts.py`).** Bei 7 Tagen Ansteckungsdauer hält der Schutz im Mittel ein Jahr. p = 1/43 sind rund 40 Impfungen je 100 Personen und Jahr, p = 1/28 rund 62.
Aus je 200 sehr verschiedenen Starts wurde es ohne Impfung und bei p = 1/28 immer ruhig, bei p = 1/43 entstand immer dieselbe Dauerwelle: Periode 65 Zeiteinheiten, Gipfel 3,1 %, Tal 0,004 %.
Das Beispiel ist empfindlich: Schon bei R0 = 2,8 statt 3 gibt es auch ohne Impfung Dauerwellen (`pruefungen/pr-163.md`, Befund 13).

**Warnung: Aus Satz 3 allein folgt nicht, dass Impfen Wellen auslöst.** Das frühere Beispiel hier (R0 = 2, 10 Stufen, Mittel 50, p = 0, 1/200, 9/500) hat dieselbe exakte Zählung 0, 2, 0. Dort gibt es aber nach einem Ausbruch schon ohne Impfung Dauerwellen, mit Gipfel 11,9 %,
und Impfen mit p = 1/200 senkt ihn auf 6,3 %. Der Prüfer hat das gefunden, die Nachrechnung bestätigt es (59 von 60 Starts).

## 7. Einordnung

- **Der Beweis ist sehr kurz.** Schritt 2 ist eine Zeile. Es ist gut möglich, dass die Regel Fachleuten bekannt ist oder als Übungsaufgabe gilt. Gefunden habe ich sie nicht, auch nicht bei einer weiteren gezielten Suche (alphaXiv, 23.12.2026).
  Nicht lesbar war [Nakata u. a. 2014](https://doi.org/10.55937/sut/1424972727), das eine hinreichende Bedingung ohne Impfung enthält. MathSciNet, zbMATH und Google Scholar sind für diese Frage nicht durchsucht.
- **Benutzt, nicht bewiesen:** Poisson-Darstellung beschränkter harmonischer Funktionen, Paley-Wiener und Grossman-Miller für Volterra-Gleichungen (Lehrbuch: Gripenberg, Londen, Staffans, Volterra Integral and Functional Equations, 1990, aus dem Gedächtnis zitiert, nicht nachgeschlagen), Routh-Schema, Satz von Pólya.
- **Änderung gegenüber der Skizze in PR 163:** Der frühere Weg über Winkel und ein wanderndes F ist überflüssig. Die Netz-Aussage war dort nur vermutet, hier steht ein Beweis. Das Beispiel zu Satz 3 ist nach der Prüfung ersetzt.
- **Numerische Gegenprobe (Hinweis, kein Beleg):** Satz 1: 10.268 Zufallsfälle, keine Ausnahme. Satz 2: 483 Fälle, keine Ausnahme (`results/theorem_check.txt`). Verletzt eine Gamma-Kurve (B), fand sich in 300 von 300 Zufallsfällen ein R0 mit Instabilität ohne Impfung (`results/sharpness.txt`).
