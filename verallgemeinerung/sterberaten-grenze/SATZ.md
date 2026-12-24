# Wo liegt die Grenze bei beliebigen Sterberaten?

Stand 24.12.2026, Claude Opus 5.6 (KI). Kein Lean, von keinem Mathematiker gelesen. Neuheit: **unbekannt**, begrenzte Suche in Abschnitt 8.
**Status:** Satz 1 und 2 **behauptet** (Handbeweis). Eine andere Sitzung desselben KI-Modells hat den Stand `5c36c65` geprüft: Beide Sätze halten, k_c und die drei Wellen hat sie mit eigenen Programmen bestätigt. Ihre sieben Befunde sind eingearbeitet (Abschnitt 9). Die Zahl 22,57 und alle Wellen sind **gerechnet, nicht bewiesen**.
Eine Seite in einfachem Deutsch: `KURZ.md`. Was nicht ging: `versuche/sterberaten-grenze.md`.
Kürzel: **[O]** `../ohne-ordnung/SATZ.md`, **[Dp]** `../ohne-ordnung/DOPPELT.md`, **[G]** `../ohne-ordnung/gegenbeispiel/SATZ.md`, **[L]** `../todesfaelle-netz-luecken/SATZ.md`.

## 1. Antwort

Eine einzige Zahl je Stadt entscheidet, jedenfalls wenn Sterben viel langsamer ist als Infektion und Immunitätsverlust („langsamer Grenzfall“):

> **k = D₀/D₁.** D₀ ist die Rate, mit der die Stadt ohne Infektion Menschen verliert, D₁ die Rate, wenn jeder Empfängliche sofort wieder angesteckt wird.

Im Hauptsatz mit beliebigen Sterberaten ist das ohne Impfung und mit μI = μR einfach k = μS/μI. Im Netzsatz mit Todesfällen ist es (μ + f₁)/(μ + l₁) aus [L]. Beide Fragen sind im Grenzfall also **dieselbe**.

| k in den Städten | Was gilt | Art des Belegs |
|---|---|---|
| k ≤ 1; im Hauptsatz auch k ≤ 1 + δ/(δ + ν), ohne Impfung also k ≤ 2 | alles pendelt sich ein, für echte Raten (im Netzsatz unter den Zusatzbedingungen aus [L], Abschnitt 6) | bekannt: (K), (Z) und (M), hier im Grenzfall geschrieben |
| k ≤ 22,5 | im langsamen Grenzfall keine Dauerwelle, in keinem Netz | Satz 1 von Hand, die Zahl gerechnet |
| β ≥ 1/3 (mindestens ein Drittel der Stadt ist im Gleichgewicht nicht im Infektionskreislauf), k beliebig | ebenso | Satz 1, ganz von Hand |
| 22,57 bis rund 3.700 | **offen.** Ab k_c(β) versagt der Beweis Stadt für Stadt mit dem Vergleich h (Satz 2). Eine Welle kennen wir nicht | |
| 3.702 | es gibt im langsamen Grenzfall ein Netz mit Dauerwelle | gerechnet |
| 6.000 und 12.000 | es gibt Netze mit Dauerwelle: feste echte Raten, 1.500 und 800 Städte, ursprüngliches Modell | gerechnet, zwei getrennte Programme |

Bisher lag das mildeste gerechnete Beispiel bei k ≈ 2.300.000 mit 800 Städten ([G], Abschnitt 6), im Netzsatz mit Todesfällen bei etwa 50.000 mit 600 Städten ([L], 7b).

**Folgerung für den Netzsatz mit Todesfällen.** Immer ist im Grenzfall k < 1 + δT, T die mittlere Dauer der Infektion (ohne Todesfälle), 1/δ die der Immunität (Abschnitt 2). Hält die Immunität im Mittel wenigstens ein Einundzwanzigstel so lange wie die Infektion, dann ist k ≤ 22, egal wie geimpft wird und wer woran stirbt.

**Widerspruch zum Netzsatz-Eintrag? Nein.** Alle Beispiele zum Netzsatz haben Städte mit Impfung nach der Geburt **und** zusätzlichen Todesfällen bei Immunen. Netz A und C haben ν = 0, dort sterben aber die Empfänglichen schneller, das kommt im Netzsatz nicht vor.

## 2. Der langsame Grenzfall

Eine Stadt mit x, a, y, z wie in [L] (ein Stadium: a = 0, y wird direkt angesteckt). Alle Sterberaten seien klein gegen die übrigen Raten. Bei fester Größe S = x + a + y + z und festem Druck F stellt sich schnell ein: a und y sind proportional zu Fx, z zu (ν + F)x. Also

```
S = x (A₀ + A₁F) ,     S' = Λ − x (A₀D₀ + A₁D₁F) ,     A₀ = 1 + ν/δ ,     A₁ = T + 1/δ .
```

T = 1/(α + κ) + α/((α + κ)γ), mit einem Stadium T = 1/γ. D₀ = μ + ην/(ν + δ) ist die mittlere Sterberate der nicht Angesteckten. D₁ ist die mittlere Sterberate, wenn man reihum krank und immun ist: Der Anteil der Zeit in Immunität ist f = 1/(1 + δT), also D₁ ≥ μ + ηf, und **k = D₀/D₁ ≤ (μ + η)/(μ + ηf) < 1/f = 1 + δT** (für η > 0). Mit drei Sterberaten und ν = 0 ist D₀ = μS und D₁ das Mittel von μI und μR mit den Gewichten 1/γ und 1/δ.

Teile durch die Werte im Gleichgewicht: ζ = S/S\*, p = x/x\*, φ = F/F\*, v = pφ (Ansteckungen je Zeit, und so viel gibt die Stadt weiter). Mit **β = A₀/(A₀ + A₁F\*)** ∈ (0,1), a = D₀β, b = D₁(1 − β) ist

```
ζ' = a(1 − p) + b(1 − v) ,      ζ = p (β + (1 − β)φ) ,      v = pφ ,      φ_i = Σ_j θ_ij v_j ,  Σ_j θ_ij = 1 , θ irreduzibel.       (1)
```

*Städte vom Typ C* (δ = 0 oder verschwindend, F klein): p' = a(1 − p) + b(1 − v), v = pφ, a ≥ 0, b > 0. Das ist (1) mit β = 1.

„Dauerwelle“ heißt ab hier: periodische, nicht konstante Lösung von (1) mit stetigen φ und allen φ > 0. (Stetigkeit muss man verlangen: In einem Netz nur aus Städten C legt (1) φ nicht fest.)
*Ganz ohne Todesfälle* (D₀ = D₁ = 0) bleibt S fest, also ζ ≡ 1. Auch solche Städte sind erlaubt, siehe das Ende des Beweises in Abschnitt 3.

**(K) und (Z) im Grenzfall.** Mit den Größen aus [Dp] ist hier q₁ = D₁ und 1 − τ = (μR − μI)/(γ + δ). Einsetzen gibt a − τν − D₁ = (D₀ − D₁)(δ + ν)/δ. (K) heißt also k ≤ 1 und (Z) heißt k ≤ 1 + δ/(δ + ν).

**Was der Grenzfall nicht hergibt:** (1) nimmt an, dass sich bei festen Größen S auch das schnelle Netz **als Ganzes** auf seinen Zustand mit Infektion einstellt, nicht nur jede Stadt bei festem F. Das ist hier nicht gezeigt. Für echte Raten folgt daraus kein Satz. (1) sagt auch nichts über Verläufe, in denen die Infektion fast verschwindet.

## 3. Satz 1: keine Dauerwelle

h(q) = q − 1 − ln q, C = β/(1 − β), f(q) = −ln q − C/q auf (0,1], f̂ die kleinste konkave Funktion ≥ f. Setze

```
G(m, ζ) = (ζ(1 − m) + β)/(1 − β) − ln ζ + ln β + f̂(m) ,    ζ_k(m) = (1 + (k − 1)β)/(1 + (k − 1)m) ,
k_c(β) = sup{ k ≥ 1 : G(m, ζ_k(m)) ≤ 0 für alle m ∈ (0,1) } .
```

**Satz 1.** Jede Stadt sei vom Typ C oder erfülle k < k_c(β). Dann hat (1) keine Dauerwelle. Für β ≥ 1/3 ist k_c(β) = ∞, für β < 1/3 ist 1 ≤ k_c(β) < ∞.

**Gerechnet:** min k_c = 22,569 bei β = 0,0199 (`threshold.py`).

| β | 10⁻⁶ | 0,001 | 0,01 | 0,02 | 0,05 | 0,1 | 0,2 | 0,3 | ≥ 1/3 |
|---|---|---|---|---|---|---|---|---|---|
| k_c | 61,7 | 30,6 | 23,3 | 22,6 | 25,1 | 36,7 | 147 | 7.547 | ∞ |

*Beweis.* **Netz.** Sei c > 0 mit Σ_i c_iθ_ij = c_j. h ist konvex, also Σ c_i h(φ_i) ≤ Σ c_i h(v_i). Es genügt daher, für jede Stadt über eine Periode zu zeigen

```
∮ g dt ≥ 0 ,   g = h(φ) − h(v) ,   mit „=“ nur für ζ ≡ 1, φ ≡ 1 .                                                                (2)
```

**Typ C.** g = φ − v + ln p. Aus p' folgen Mittel(ap + bv) = a + b und (nach Teilen durch p) (a + b)·Mittel(1/p) = a + b·Mittel(φ). Also Mittel(φ − v) = Mittel(1/p) − 1 + (a/b)·Mittel(p + 1/p − 2), und Mittel(g) ≥ Mittel(1/p − 1 + ln p) ≥ 0, mit „=“ nur für p ≡ 1. Dann ist v ≡ 1 und φ ≡ 1.

**Von (2) zu festem ζ.** Bei festem ζ sind ζ' und g Funktionen von φ allein. *Behauptung (★):* Ist μ ein Wahrscheinlichkeitsmaß mit endlichem Träger in φ > 0 und ∫ζ' dμ = 0, dann ist ∫g dμ ≥ 0, mit „=“ nur für ζ = 1 und φ = 1.
Aus (★) folgt (2): Sei 1 < k (k ≤ 1 am Ende). Auf dem offenen Intervall I der ζ, für die ζ' beide Vorzeichen annimmt, setze s(ζ) = sup{ g/ζ' : ζ' < 0 }. (★) für zwei Punkte gibt g₁/ζ'₁ ≥ g₂/ζ'₂ für ζ'₁ > 0 > ζ'₂. Also ist s endlich, auf kompakten Teilen von I beschränkt, und g ≥ s(ζ)ζ' für alle φ. (s ist als Supremum stetiger Funktionen messbar.)
Ein periodischer Verlauf bleibt in I, denn wo ζ am größten oder kleinsten ist, ist ζ' = 0. (Für k ≠ 1 ist ζ' streng monoton in φ, eine Nullstelle in φ > 0 heißt also ζ ∈ I.) Wegen ∮ s(ζ)ζ' dt = 0 ist ∮g ≥ 0.
*Gleichheit:* Am größten Wert von ζ ist ζ' = 0, also nach (★) g > 0, außer es ist ζ = 1 und φ = 1. Ist dort g > 0, dann ist g − s(ζ)ζ' auch kurz davor und danach positiv (s ist beschränkt), also ∮g > 0. Dasselbe am kleinsten Wert. Bleibt ζ ≡ 1, also ζ' ≡ 0 und φ ≡ 1.
Für k = 1 ist ζ' = D₀(1 − ζ), also ζ ≡ 1, und (★) genügt direkt. In Städten ohne Todesfälle ist ebenfalls ζ ≡ 1, und ∫g dμ = −∫w dμ ≥ 0 mit w wie unten.

**(★) ausrechnen.** Setze q = β/(β + (1 − β)φ) ∈ (0,1), also φ = C(1 − q)/q und p = ζq/β, v = ζ(1 − q)/(1 − β). Sei m das Mittel von q. Dann ist

```
ζ' = a + b − ζD₁(1 + (k − 1)q) ,      also  ∫ζ'dμ = 0  ⇔  ζ = ζ_k(m) ,
−∫g dμ = ζ(1 − m)/(1 − β) + C − ln ζ + ln β + ∫( −ln q − C/q )dμ  ≤  G(m, ζ_k(m)) .                                              (3)
```

(C = β/(1 − β).) G ist **konvex in ζ**. Wenn k von 1 nach ∞ läuft, läuft ζ_k(m) monoton von 1 nach β/m.

- *Anfang ζ = 1.* −∫g dμ = ∫w dμ mit w(q) = (1 − q + β)/(1 − β) + ln β − ln q − C/q. Es ist w(β) = 0 und (1 − β)q²w'(q) = −(q − β)(q + 1), also w < 0 für q ≠ β. Weil w(q) = f(q) + (affine Funktion) ist, folgt G(m, 1) ≤ 0 und f̂(β) = f(β).
- *Ende ζ = β/m.* Einsetzen gibt G(m, β/m) = f̂(m) − f(m) ≥ 0.
- *β ≥ 1/3.* Dann ist C ≥ 1/2 und f'' = (q − 2C)/q³ ≤ 0 auf (0,1], also f̂ = f, und G ist an beiden Enden ≤ 0. Mit der Konvexität G ≤ 0 für alle k ≥ 1.
- *β < 1/3.* f ist auf (0, 2C) konkav, auf (2C, 1) konvex. Also ist f̂ = f bis zu einem t ∈ [β, 2C) (t ≥ β wegen f̂(β) = f(β)), danach die Sehne von t nach 1. Für m ∈ (t, 1) ist f̂ > f, also G(m, ζ_k(m)) > 0 für großes k. Daher k_c < ∞.
- *Strikt.* Für k = 1 ist ∫g dμ = −∫w dμ > 0, außer q ≡ β. Sei 1 < k < k_c und q nicht ≡ β. −∫g dμ ist für festes μ konvex in ζ und bei ζ = 1 negativ. Wäre es bei ζ_k(m) ≥ 0, dann ist m ≠ β, und es wäre für jedes k' > k positiv, also G(m, ζ_{k'}(m)) > 0, im Widerspruch zu k' < k_c. Also gilt (★).
  (Dass die Menge in der Definition von k_c ein Intervall ist, folgt ebenso aus der Konvexität. Dass k_c(β) deutlich über 1 liegt, ist gerechnet.)

**k < 1.** Hier läuft ζ_k(m) für k von 1 nach 0 monoton von 1 nach (1 − β)/(1 − m). Am Ende k = 0 ist mit X = ∫φ dμ

```
−∫g dμ = 1 − X + ∫ln(1/q)dμ + ln ∫(1 − q)dμ + ln C  ≤  1 − X + ln X  ≤ 0 ,
```

denn X = C∫(1 − q)/q dμ, und mit dem Maß ω = (1 − q)μ/∫(1 − q)dμ ist ln ∫(1/q)dω ≥ ∫ln(1/q)dω ≥ ∫ln(1/q)dμ (Jensen, und 1 − q fällt mit q wie ln(1/q)). Konvexität in ζ gibt wieder (★), strikt weil bei k = 1 strikt. ∎

**Satz 2 (mit dem Vergleich h geht es nicht weiter).** Ist β < 1/3 und k > k_c(β), dann gibt es für diese Stadt einen positiven periodischen Druck φ mit Mittel h(v) > Mittel h(φ). Eine Funktion U(ζ), auch eine unstetige beschränkte oder eine mit weiteren beschränkten Größen, mit U' ≤ h(φ) − h(v) für jeden Druck gibt es dann nicht.
*Beweis.* Es gibt m mit G(m, ζ_k(m)) > 0, und nach (3) ein Maß aus zwei Punkten (Druck φ₁ ein Teil der Zeit, der andere Druck fast 0) mit ∫g dμ < 0 bei ζ = ζ_k(m). Schaltet man sehr schnell zwischen beiden um, bleibt ζ beliebig nahe an ζ_k(m) (dieser Wert zieht an, denn ∫ζ'dμ fällt in ζ). ∎

**Was Satz 2 offen lässt:** Er betrifft nur den Vergleich mit h(q) = q − 1 − ln q. Ein Beweis Stadt für Stadt mit einer anderen konvexen Funktion H statt h ist damit nicht ausgeschlossen. Dass das wohl nicht hilft, ist nur ein Überschlag (`versuche/ohne-ordnung.md`, Punkt 3 und 8).

Am Minimum heißt der Druck: 83 % der Zeit das 0,915-Fache des Gleichgewichts, 17 % der Zeit keiner.

**Zweiter Rechenweg** (`threshold_check.py`): eine Stadt in den ursprünglichen Gleichungen, ν = 0, μI = μR, alle übrigen Raten frei, also **ohne** den Grenzfall, Druck mit zwei Stufen, periodische Antwort über Eigenwerte. Die Suche nach dem kleinsten k endet aus vier Zufallsstarts bei 22,579 und wandert dabei von selbst in den langsamen Grenzfall, bis an den Rand des erlaubten Bereichs (γ = e¹⁸, γ/μS ≈ 3·10⁶). Der Wert ist also durch diesen Rand begrenzt und kein Minimum im Inneren. Schnelleres Sterben macht es dort also nicht schlimmer. Druckverläufe mit mehr Stufen, ν > 0 und μI ≠ μR sind bei echten Raten nicht durchsucht.

## 4. Feste Beispiele im ursprünglichen Modell

Ring aus n gleichen Gliedern. Jede Stadt wird nur von ihrer Vorgängerin angesteckt. Genaue Raten: `networks.py`, F\* ist der Druck im Gleichgewicht, W = F\*/y\*(Vorgängerin).

| Netz | Städte | k in M | M: μS, μI, μR | M: γ, δ, ν, F\* | C: Sterberate, γ, δ, F\* |
|---|---|---|---|---|---|
| **A** (Hauptsatz) | 800 = 400·(M, C) | 12.000 | 2400; 0,2; 0,2 | 2·10⁵; 2·10⁵; 0; 8,2·10⁶ | 0,001; 2·10⁵; 10⁻⁶; 0,85 |
| **C** (Hauptsatz) | 1.500 = 500·(M, C, C) | 6.000 | 1740; 0,29; 0,29 | 2·10⁵; 2·10⁵; 0; 6,5·10⁶ | 0,001; 2·10⁵; 10⁻⁶; 0,49 und 0,48 |
| **B** (Netzsatz mit Todesfällen) | 800 = 400·(M, C) | 12.246 | 0,02; 0,02; 2640,02 | 2·10⁵; 3·10⁹; 3·10¹⁰; 1,8·10⁸ | 0,001; 2·10⁵; 0; 0,85 |

In B ist das ein Stadium. Zwei gleich ansteckende Stadien mit gleicher Genesungsrate geben dieselben Gleichungen für die Summe, B ist also auch ein Netz des Netzsatzes (μ = 0,02, η = 2640).

- `wave.py` löst die Bedingung „jedes Glied macht dasselbe wie das vorige, T/n später“. T = 1,0312 (A), 1,0341 (B), 1,0206 (C), Rest unter 3·10⁻¹⁰, auf je drei Gittern (`results/wave.txt`, `wave_grids.txt`).
- `simulate.py`, getrennt geschrieben, rechnet die Gleichungen aller Städte von diesem Start vorwärts. Der Zustand ist nach T/n, T/4 und T derselbe, um 1, n/4 und n Glieder verschoben (`results/sim_*.txt`). Unterschiede in ln y: höchstens 5·10⁻⁶ nach T/n, höchstens 3·10⁻⁴ nach T/4, rund 1 % nach T. Ohne Verschiebung sind es nach T/4 rund 5.
- Bilanz aus Abschnitt 3: Die Städte M liefern im Mittel h(v) − h(φ) = +0,0026 (A), die Städte C verbrauchen genau so viel.
- **Kontrolle:** Gleicher Start, in M alle Sterberaten 0,2 (k = 1): Die Welle klingt ab, größte durch kleinste Infiziertenzahl fällt in 3T von 110 auf 2,7.
- **Die Wellen sind instabil.** Mit 1 % Zufallsstörung zerfällt A hier in etwa zwei Umläufen und läuft Richtung Gleichgewicht. Auch der ungestörte Lauf weicht nach 2T sichtbar ab. Die Prüfsitzung fand in jedem der drei Netze genau eine wachsende Richtung, Faktor je Umlauf rund 71 (A), 96 (B) und 26 (C). Je nach Richtung der Störung hält A etwa 2 oder 4½ Umläufe (alles Gleitkomma, von mir nicht nachgerechnet). In einer wirklichen Bevölkerung sähe man so eine Welle nicht.

**Medizinisch sinnlos bleibt es:** Dauert die Infektion eine Woche, dann sterben in A in den Städten M Empfängliche nach im Mittel 1,6 Jahren, Kranke und Immune nach rund 19.000 Jahren. In B hält die Immunität in M rund 40 Sekunden.

## 5. Wie klein kann k werden?

`search.py`, langsamer Grenzfall, D₁ und die übrigen Raten so gewählt, dass k möglichst klein wird. Glied = eine Stadt M und danach einige Städte C (dort a = 0).

| Glieder n | 180 | 200 | 250 | 300 | 400 | 500 | 600 | 800 | 1000 | n frei |
|---|---|---|---|---|---|---|---|---|---|---|
| k mit 1 Stadt C | 6,5 Mio. | 212.000 | 35.500 | 18.800 | 10.800 | 8.530 | 7.520 | 6.700 | 6.410 | **6.299** (n ≈ 1.345) |
| k mit 2 Städten C | 56.600 | 29.500 | 13.500 | 9.370 | 6.660 | 5.730 | 5.300 | 4.970 | 4.890 | **4.886** (n ≈ 1.083) |
| k mit 6 Städten C | 17.800 | 12.500 | 7.650 | 5.980 | 4.740 | 4.280 | 4.080 | 3.950 | | **3.939** (n ≈ 908) |

12 Städte C: 3.702. 24 Städte C: rund 3.580 (Suche nicht ganz zu Ende, Lauf **nicht abgelegt**, deshalb steht oben 3.702). Bei einer Stadt C endet die Schar bei n ≈ 177, wie in `versuche/gegenbeispiel-einfacher.md`.
Das sind Minima **in der Nähe der bekannten Welle**. Ganz andere Wellen können kleinere k haben, danach wurde nicht erfolgreich gesucht.

Der frühere Befund „unter 2,4 Millionen kam ich nicht, mehr Paare halfen nur wenig“ lag am Suchweg, nicht am Modell.

## 6. Was offen ist

1. **Zwischen 22,57 und rund 3.700**, bei echten Raten bis 6.000. Satz 2 sagt nur, dass man dort mit dem Vergleich h nicht mehr Stadt für Stadt beweisen kann. Ob es dort Wellen gibt, ist offen.
2. **Echte Raten zwischen (Z) und k = 22.** Satz 1 gilt nur im Grenzfall. Für einen Satz bei echten Raten bräuchte man eine Funktion wie in [Dp] mit drei Größen je Stadt.
3. **Strenger Nachweis der Beispiele** (Intervallrechnung oder Lean). Bisher nur Gleitkomma.

## 7. Schwache Stellen

1. Zuerst angreifen: in Satz 1 den Übergang von (★) zu (2) (s nur messbar und beschränkt), die Formel (3) und die beiden Enden ζ = 1 und ζ = β/m.
2. Abschnitt 2 ist eine Herleitung des Grenzmodells, kein Grenzwertsatz. Die Übereinstimmung mit den echten Raten in Abschnitt 4 ist nur gerechnet.
3. Verfasser und beide Programme je Befund sind dasselbe KI-Modell. `wave.py` und `simulate.py` teilen sich `networks.py` (Raten und Gleichgewicht), `conditions.py` prüft das Gleichgewicht exakt mit Brüchen.

## 8. Literatur

Zwei Websuchen und zwei Suchen über arXiv, bioRxiv und medRxiv am 24.12.2026, zusätzlich zu `literatur/2026-12-23_gegenbeispiel-sterberaten.md` und `2026-12-24_netz-todesfaelle.md`: keine Arbeit mit einer scharfen Bedingung an verschiedene Sterberaten in Mehrgruppen-SIRS und keine mit einer Dauerwelle in diesem Modell. Gelesen wurden nur Titel und Auszüge. Die Methode in Abschnitt 3 (Speicherfunktion je Teilsystem, „dissipative Systeme“, Willems 1972, [doi 10.1007/BF00276493](https://doi.org/10.1007/BF00276493), nicht gelesen) ist allgemein bekannt. „Nicht gefunden“ heißt nicht „neu“.

Nachrechnen: `sh run_all.sh` (rund vier Minuten).

## 9. Änderungen nach der Prüfung

25.12.2026, nach den Befunden der Prüfsitzung zu `5c36c65`. Alle sieben waren berechtigt, keiner trifft Satz 1, Satz 2 oder ein Beispiel.

1. (Z) heißt k ≤ 1 + δ/(δ + ν), nicht k ≤ 2. Das gilt nur ohne Impfung (Abschnitt 1 und 2, `conditions.py`).
2. Satz 2 betrifft nur den Vergleich mit h (Abschnitt 1, 3 und 6).
3. „ab rund 3.600“ ersetzt: 3.702 im Grenzfall (abgelegt), 6.000 mit echten Raten.
4. Instabilität für alle drei Netze mit Zahlen der Prüfsitzung (Abschnitt 4).
5. Abschnitt 2: Einstellung des ganzen schnellen Netzes als Annahme genannt, φ stetig, Städte ohne Todesfälle ergänzt.
6. `KURZ.md` behauptet keine Neuheit mehr, Quelle zu Willems ergänzt.
7. Suchrand in `threshold_check.py` genannt.
