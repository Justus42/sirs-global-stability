# SIRS mit Altersstruktur: eindeutiges Gleichgewicht und Einpendeln bei g ≤ 2w

25.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis. Satz A steht inzwischen in Lean, unter den etwas engeren Voraussetzungen der Arbeit von 2019 (`../altersstruktur-eindeutig-lean/BEWEIS.md`, `../altersstruktur-einpendeln-lean/BEWEIS.md`), das Übrige nicht. Eine andere KI-Sitzung hat den Stand `a2fba4c` geprüft und keinen Fehler im Beweis gefunden (`pruefungen/pr-261.md`, eigener Pull Request), ihre Befunde sind eingearbeitet. Kurzfassung: `BERICHT.md`. Die Rechenschritte mit Nummern prüft `code/identities.py` symbolisch.

## 1. Modell und Aussagen

Höchstalter ω < ∞, π(a) die Überlebenswahrscheinlichkeit ohne Krankheit. Die Krankheit tötet nicht, Neugeborene sind empfänglich, die Bevölkerung ist im Altersgleichgewicht (wie bei Okuwa, Inaba, Kuniya 2019). s, i, r sind die Anteile unter den Menschen des Alters a, s + i + r = 1:

```
(∂t + ∂a) s = −λ s + w(a) r        λ(t,a) = b(a) J(t)
(∂t + ∂a) i =  λ s − g(a) i        J(t) = ∫ h(a) π(a) i(t,a) da
(∂t + ∂a) r =  g(a) i − w(a) r     s = 1, i = r = 0 bei a = 0
```

g Genesungsrate, w Rate des Immunitätsverlusts, b Empfänglichkeit, h Ansteckungskraft, alle ≥ 0, messbar, beschränkt. „Trennbare Kontakte“ heißt: λ ist Produkt aus b(a) und J(t). i(a; J) sei die Lösung bei konstantem J und

```
Φ(J) = (1/J) ∫ h π i(a; J) da,     R0 = Φ(0+) = ∫∫_{τ<a} h(a)π(a) b(τ) exp(−∫_τ^a g) dτ da.
```

Endemische Gleichgewichte sind genau die J > 0 mit Φ(J) = 1. Sei R0 > 0.

**Satz A.** Es gelte **g(a) ≤ 2 w(a)** für fast alle a. b, h, π sind beliebig.
1. Bei R0 > 1 gibt es genau ein endemisches Gleichgewicht J*, bei R0 ≤ 1 keines.
2. Bei R0 > 1 läuft jede Lösung mit J(t) > 0 für alle großen t gegen dieses Gleichgewicht, und die Größe M(t) = max über [t−ω, t] von |ln(J/J*)| steigt nie, sobald alle anfangs Lebenden gestorben sind und seit mindestens ω Zeiteinheiten J > 0 gilt.

Zu jedem Start gibt es genau eine Lösung für alle Zeiten (Okuwa u. a., Proposition 2.2; J ≤ ∫hπ bleibt beschränkt, und auf kurzen Zeiten ist die Abbildung von J auf ∫hπi eine Kontraktion).

**Zusatz (vom Prüfer, `pruefungen/pr-261.md`, Abschnitt 4; vom Verfasser nachvollzogen).** Bei R0 > 0 und t ≥ ω gibt es nur zwei Möglichkeiten: J(t) > 0 für alle großen t, oder J = 0 ab t = ω, und dann ist ab t = 2ω niemand mehr infiziert. Bei R0 > 1 und g ≤ 2w stirbt die Infektion also aus oder läuft gegen das Gleichgewicht.

**Satz B (die 2 ist scharf).** Zu jedem c > 2 und konstanten g = c·w > 0 gibt es b, h, ω, sodass das Modell mindestens drei endemische Gleichgewichte hat.

**Satz C.** Ist **b(a) = w(a)·β(a) mit nicht fallendem β**, dann gibt es höchstens ein endemisches Gleichgewicht. g(a), h, π sind beliebig. Das enthält: w > 0 konstant und b konstant oder mit dem Alter steigend. Ist w = 0 in jedem Alter (lebenslange Immunität), gilt dasselbe für jedes b. Über das Einpendeln sagt Satz C nichts.

**Satz D.** Für beliebige g, w, b, h gibt es höchstens ein endemisches Gleichgewicht mit J·∫b ≤ 1 (im Mittel höchstens eine Ansteckungsgelegenheit im Leben).

## 2. Schlüssellemma

Eine Kohorte: λ(a) ≥ 0 beliebig messbar und beschränkt, σ(a) ∈ [−1, 1] messbar. Störe λ in Richtung σλ und nenne die Ableitungen j = δi, ρ = δr, p = j + ρ = −δs. Dann gilt (alles null bei a = 0)

```
j' = λ(σs − p) − g j,     ρ' = g j − w ρ,     p' = λ(σs − p) − w ρ.              (1)
```

**Lemma 1.** Ist g ≤ 2w fast überall, dann gilt |j(a)| ≤ i(a) für alle a. Sogar |j(a)| < i(a), sobald ∫_0^a λ > 0.

In Worten: Ändert man die Ansteckungskraft in jedem Alter um höchstens x Prozent, nach oben oder unten, dann ändert sich in jedem Alter auch der Anteil der Infizierten um höchstens x Prozent (für kleine x).

**Beweis.** Es ist s > 0, da s' ≥ −λs. Setze D = i − j. Aus (1) folgt

```
D' = λ( s(1−σ) + p ) − g D.                                                       (2)
```

*Schritt 1, Rahmen.* Zunächst sei |σ| ≤ q < 1. Sei T das größte Alter, sodass i − j ≥ 0 und i + j ≥ 0 auf [0, T] gelten. Dort ist |j| ≤ i, also wegen (r ∓ ρ)' = g(i ∓ j) − w(r ∓ ρ) auch

```
|ρ| ≤ r   und   |p| ≤ i + r = 1 − s.                                              (3)
```

*Schritt 2, Schranke für p < 0.* Sei P = −p > 0 und y = P/s. Behauptung: Auf [0, T] gilt, wo p < 0,

```
P² ≤ r P + 2 i s.                                                                 (5)
```

Ist y ≤ 2, also P ≤ 2s, dann P² ≤ P(i + r) ≤ 2si + rP nach (3).
Ist y > 2, betrachte das größte Intervall um a, auf dem y > 2 gilt. An seinem Anfang ist y = 2, also 2s = P ≤ 1 − s, das heißt s ≤ 1/3. Auf dem Intervall gilt

```
(ln s + y)' = −λ(1+σ) + (w/s)(r + ρ − y r) ≤ (w r/s)(2 − y) ≤ 0,                  (4)
```

also s·e^y ≤ e²/3. Weil (2 + y²)e^{−y} fällt (Ableitung −((y−1)²+1)e^{−y}), folgt s(2 + y²) ≤ (e²/3)·6e^{−2} = 2. Mit i = 1 − s − r ist

```
rP + 2is − P² = s( r(y−2) + 2 − s(2 + y²) ) ≥ 0.
```

*Schritt 3, die Größe W.* Sei W = 2sD − p². Nachrechnen ergibt

```
W' = κ W + λ( p² + 2s(1−σ)(s+p) ) + (2w − g) p² + (wP/s)( rP + 2is − P² ),        (6)
κ = −λ − g + w(r + p)/s.
```

Wo p < 0 ist, sind alle Terme nach κW nichtnegativ: Die erste Klammer ist linear in σ, bei σ = 1 gleich p² und bei σ = −1 gleich (p + 2s)² (7). Der zweite Term ist die Voraussetzung g ≤ 2w, der dritte ist (5).
Setze nun Q = 2sD − (min(p,0))². Wo p < 0, ist Q = W. Wo p ≥ 0, ist Q = 2sD, und wegen s' ≥ −λs und (2) ist Q' ≥ −(λ+g)Q + 2sλ(s(1−σ)+p) ≥ −(λ+g)Q. Mit einer Konstanten K gilt also Q' ≥ −KQ, solange Q ≥ 0 ist, genauer Q' ≥ κ̃Q mit beschränktem κ̃ auf ganz [0, T]. Da Q(0) = 0, folgt

```
Q ≥ 0 auf [0, T],   das heißt   2sD ≥ p², wo p < 0.                               (8)
```

*Schritt 4, T ist das Ende.* Angenommen T < ω. Ist D(T) > 0, bleibt D kurz danach positiv. Ist D(T) = 0, dann ist p(T) ≥ 0 nach (8), also s(1−σ) + p ≥ s(1−q) + p > 0 in einer Umgebung rechts von T, und nach (2) bleibt D ≥ 0. Dasselbe gilt für i + j, denn (σ, j, ρ, p) → −(σ, j, ρ, p) lässt alles gleich. Widerspruch zur Wahl von T. Also |j| ≤ i auf [0, ω] für |σ| ≤ q. Da j linear in σ ist, folgt mit q → 1 die Aussage für |σ| ≤ 1.

*Schritt 5, strikt.* Jetzt gelten (3), (5), (6), (8) auf [0, ω] für jedes |σ| ≤ 1. Sei a0 das größte Alter mit ∫_0^{a0} λ = 0. Wegen Q' ≥ κ̃Q bleibt Q positiv, wenn es einmal positiv ist. Angenommen, Q = 0 auf [a0, a0+ε] für ein ε > 0, klein genug, dass dort |p| ≤ s/2 und s ≥ 1/2. Dann verschwinden die nichtnegativen Zusatzterme fast überall. Wo p ≥ 0, heißt das λ(s(1−σ)+p) = 0, wo p < 0, λ(p² + 2s(1−σ)(s+p)) = 0. In beiden Fällen ist λ(1−σ) = 0 und λp = 0. Aus (1) wird p' = λs − wρ, und |ρ| ≤ r ≤ C(a−a0)∫_{a0}^a λ. Also p(a) ≥ (1/2 − C'(a−a0)²)∫_{a0}^a λ > 0 für a nahe a0, daher λ = 0 fast überall auf einem Intervall rechts von a0. Widerspruch zur Wahl von a0. Also Q > 0 und damit D > 0 für alle a > a0. Für i + j ebenso. ∎

**Folgerung 2.** Seien λ1, λ2 zwei Ansteckungsverläufe mit e^{−d}λ1 ≤ λ2 ≤ e^{d}λ1, d > 0, und ∫_0^a λ1 > 0. Dann ist e^{−d} i1(a) < i2(a) < e^{d} i1(a).
*Beweis.* Auf dem Weg λ_θ = λ1^{1−θ}λ2^θ ist ∂_θ λ_θ = d·σ·λ_θ mit |σ| ≤ 1, nach Lemma 1 also |∂_θ ln i_θ(a)| < d. Integrieren über θ ∈ [0, 1]. ∎

## 3. Beweis von Satz A

**Eindeutigkeit.** Seien J1 < J2 zwei Gleichgewichte, d = ln(J2/J1). Nach Folgerung 2 ist J2 = ∫hπ i(·;J2) < e^d ∫hπ i(·;J1) = J2, Widerspruch. **Existenz.** Φ ist stetig, Φ(0+) = R0 > 1 und Φ(J) ≤ ∫hπ/J → 0. **R0 ≤ 1.** Wegen s < 1 ist i(a;J) ≤ J∫_0^a b·exp(−∫g)dτ, strikt sobald ∫_0^a b > 0, also Φ(J) < R0 für J > 0.

**Einpendeln.** Sei J > 0 auf [t1, ∞) und x(t) = ln(J(t)/J*). J ist stetig, für t ≥ t1 + ω sind alle Lebenden nach t1 geboren, und i(t,a) hängt nur von J auf [t−a, t] ab. Der Vergleich mit dem Gleichgewicht (Folgerung 2, λ1 = J*b, λ2(τ) = J(t−a+τ)b(τ)) gibt nach Integration mit hπ

```
|x(t)| < M(t) := max_{[t−ω, t]} |x|,   falls M(t) > 0 und t ≥ t1 + ω.
```

- *M steigt nicht.* Ist M(T) > 0, dann |x(T)| < M(T), also bleibt |x| kurz nach T unter M(T). Ist M(T) = 0, dann bleibt die Lösung im Gleichgewicht. Die Menge der T ≥ t mit M ≤ M(t) auf [t, T] ist daher offen und abgeschlossen.
- *M → 0.* Sei d der Grenzwert von M. J ist gleichgradig stetig (i ist entlang der Kohorten Lipschitz, und Verschieben ist in L¹ stetig). Für eine Folge t_n → ∞ konvergiert J(t_n + ·) also lokal gleichmäßig gegen ein J̃ > 0, das für alle Zeiten eine Lösung liefert und M̃(t) = d für alle t hat. Das Maximum in M̃(0) wird an einer Stelle t' angenommen, |x̃(t')| = d = M̃(t'). Wäre d > 0, widerspräche das |x̃(t')| < M̃(t'). Also d = 0.

Aus J → J* folgt i(t,·) → i(·;J*) gleichmäßig im Alter. ∎

Dass die Infektion nicht ausstirbt, ist mitbewiesen, weil M beschränkt bleibt.

**Zusätze, gleicher Beweis.**
- *Mücken* (Modell von Djaoue u. a. ohne Tod durch die Krankheit, konstante Mückenzahl V, endliches Höchstalter): J' = κ(V − J)H − μ_v J mit H = ∫hπ i. Erreicht x erstmals ein Maximum d > 0 über die Vergangenheit, dann ist H < e^d H* und J'/J < κ(V/J* − e^d)H* − μ_v < κ(V/J* − 1)H* − μ_v = 0. Für −d ebenso mit umgekehrten Zeichen. Also dieselbe Aussage.
- *Viele Gruppen oder Städte*, endlich viele, zwischen denen niemand wechselt, mit λ_k(t,a) = Σ_l b_kl(a) J_l(t) und J_l = ∫h_l π_l i_l da: Mit M = max über l und das Zeitfenster gilt alles wörtlich, wenn g_k ≤ 2w_k in jeder Gruppe, ein Gleichgewicht mit allen J_l* > 0 existiert und alle J_l(t) > 0 sind. Trennbare Kontakte braucht man dann nicht. Dieses Gleichgewicht ist das einzige mit allen J_l > 0.

## 4. Beweis von Satz B

Konstante g = c·w, c > 2. Drei kurze Pulse der Ansteckung („Pulsstärke“ z = ∫λ), σ = 1. Ein Puls der Stärke z wirkt auf (s, i, p, D) so:

```
s → s e^{−z},  p → e^{−z}(p + s z),  D → D + p(1−e^{−z}) + s(1 − e^{−z} − z e^{−z}),   r, ρ bleiben.
```

Puls 1 der Stärke 1, dann eine feste Pause: Danach ist ρ = ρ1 > 0. Puls 2 mit z2 → ∞: s, p → 0, also j → −ρ1. Dann eine Pause der Länge t. Aus (1) mit λ = 0 folgt p(t) = e^{−wt}(ρ1 − ρ1 g/(g−w)) + O(e^{−gt}) = −C e^{−wt} + O(e^{−gt}) mit C = ρ1 w/(g−w) > 0, bei endlichem großem z2 mit fast demselben C. Zugleich ist D(t) ≤ 2e^{−gt}. Puls 3 mit z = P/s macht daraus

```
D_neu = D(t) − s( e^{−z} − 1 + z ),   und  e^{−z} − 1 + z ≈ z²/2 ≈ C² e^{−2wt}/2.
```

Da g > 2w, ist D_neu < 0 für großes t. Dasselbe gilt für hinreichend kurze Pulse endlicher Höhe (stetige Abhängigkeit), also für ein beschränktes b. Wähle h nur kurz nach Puls 3 positiv. Wegen Φ'(J) = −J^{−2}∫hπD ist Φ' > 0 an einer Stelle, es gibt also J1 < J2 mit Φ(J1) < Φ(J2) < Φ(0+). Skaliert man h so, dass 1 zwischen Φ(J1) und Φ(J2) liegt, hat Φ = 1 wegen Φ(∞) = 0 mindestens drei Lösungen. ∎

Exakt mit Intervallen nachgerechnete Beispiele: Abschnitt 6.

## 5. Beweis der Sätze C und D

**Satz C.** λ = wβ (J steckt in β), σ = 1. Setze m = βs + j und e = r − ρ. Dann ist

```
m' = β's + wβ(e + s) + gβs − (wβ + g) m        p' = w m − w(β+1) p
D' = wβ p − g D                                 e' = g D − w e                    (9)
```

(β' ≥ 0 als Maß, Sprünge nach oben sind erlaubt). Das System ist linear, alle Kopplungen und Zuflüsse sind nichtnegativ, und die Startwerte m = β(0), p = D = e = 0 auch. Also sind alle vier nichtnegativ. p ≥ 0 heißt: Mehr Ansteckung bedeutet in jedem Alter weniger Empfängliche. D ≥ 0 gibt Φ' ≤ 0. Φ ist auf (0, ∞) reell-analytisch, Φ(0+) = R0 > 0 und Φ(∞) = 0, also nicht konstant und damit streng fallend.

*Lebenslange Immunität, w = 0:* Dann ist s = exp(−∫_0^a λ), also p = s·∫_0^a λ ≥ 0, und (2) mit σ = 1 gibt D ≥ 0. Der Rest ist gleich. ∎

**Satz D.** Sei Λ(a) = ∫_0^a λ, und ersetze λ durch kλ. S = e^{kΛ}s, I = e^{kΛ}i, R = e^{kΛ}r erfüllen S' = wR, I' = kλS + (kλ−g)I, R' = gI + (kλ−w)R. Alle Koeffizienten wachsen mit k und die Kopplungen sind nichtnegativ, also wächst S mit k: p ≤ Λs. Ist Λ ≤ 1, dann p ≤ s. Mit P(a,τ) ∈ [0,1] als Wahrscheinlichkeit, bei Ansteckung im Alter τ und ohne weitere Ansteckung im Alter a nicht empfänglich zu sein, ist p(a) = ∫_0^a λ(s−p)P(a,τ)dτ ≥ 0. Nach (2) mit σ = 1 ist D ≥ 0, also Φ' ≤ 0, solange J∫b ≤ 1, und wie eben streng. ∎

## 6. Rechnerische Gegenproben

| Datei in `code/` | Was | Ergebnis |
|---|---|---|
| `identities.py` | alle Formeln (2), (4) bis (7), (9) symbolisch | stimmen |
| `adversary.py` | gezielte Suche nach Verletzungen von Lemma 1, Gleitkomma, g(a) ≤ c·w(a) mit wechselndem g | c = 1 und 2: keine. c = 2,5, 4, 10: Verletzungen. c = 2,2: keine gefunden, weil die Suche die Pausen begrenzt. Der Prüfer fand dort mit eigener Suche welche |
| `simulate.py` | 40 Zufallsfälle mit g ≤ 2w, je 3 Starts | Φ fällt immer, alle Verläufe enden in J*, M steigt nie |
| `certificate.py` | Beispiele mit konstantem g > 2w, Intervallrechnung | Φ steigt nachweislich bei g/w = 10, 4 und 100. Vom Prüfer mit eigenem Programm bestätigt, samt je drei Gleichgewichten |

Das Beispiel mit g/w = 100 stammt aus dem Auftrag „Gegenbeispiel“ und ist hier mit einem eigenen Programm bestätigt: Φ(20)/Φ(5) = 1,01325…

## 7. Was nicht gilt oder offen ist

- **Tod durch die Krankheit.** Hängt die Todesrate δ vom Alter ab, reicht g + δ ≤ 2w nicht. Beispiel D in `certificate.py`: Φ(4)/Φ(1) = 3,21… (Intervalle). Grund ist eine Auslese: Wer früh infiziert war, ist im gefährlichen Alter geschützt und überlebt. *Übertragung auf das Mückenmodell:* Man nimmt eine konstante natürliche Sterberate μ > 0, ersetzt h durch h·e^{μa} und setzt h = 0 nach der letzten Stufe. Φ bleibt gleich, Gleichgewichte sind die Lösungen von Φ(J) = μ_v/(κ(V − J)). Für große V ist die rechte Seite auf jedem festen Bereich fast konstant, also gibt es bei passendem κ auch dort drei. Für V = 1000 hat der Prüfer sie streng eingeschlossen. Bei konstantem δ fand eine kurze Suche kein Beispiel, offen.
- **Unendliches Höchstalter** mit Sterberate μ(a) ≥ μ0 > 0 (Annahme bei Djaoue u. a.): Eindeutigkeit folgt genauso. Das Einpendeln ist dafür nicht ausgeführt.
- **Allgemeine Kontakte β(a,a')**, die sich nicht auf endlich viele Gruppen zurückführen lassen: nicht ausgeführt.
- **Einpendeln unter Satz C** ist offen. Ohne g ≤ 2w ist es nicht zu erwarten: Bei lebenslanger Immunität sind Wellen durch Altersstruktur seit Thieme 1991 bekannt (hier nicht nachgelesen).
- **Fallendes β bei g > 2w** ist offen. In der Suche war dort „mehr Ansteckung, weniger Empfängliche“ knapp verletzt.
