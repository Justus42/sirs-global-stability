# SIRS mit Altersstruktur: zwei stabile Niveaus bei R0 > 1

25.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, kein Lean. Eine andere Sitzung desselben KI-Modells hat den Stand `0358080` geprüft und keinen falschen Schritt gefunden (`pruefungen/pr-275.md`, eigener Pull Request), ihre Befunde sind eingearbeitet. Eine Gegenlese mit einem fremden Werkzeug (Antigravity, `pruefungen/gegenlesen-antigravity-alter.md`) fand kleine Lücken, sie sind danach geschlossen. Kein Mathematiker hat ihn geprüft. Kurzfassung: `BERICHT.md`. Die Zahlenschranken im Text prüft `check_exact.py` nur mit Brüchen. Die Lage der drei Gleichgewichte kommt aus `equilibria.py` (Fehlerschranken).

**Die Raten sind künstlich. Aus den Sätzen folgt nichts über echte Krankheiten oder Programme.**

## 1. Modell

Höchstalter ω. Anteile unter den Menschen des Alters a, s + i + r = 1, Neugeborene sind empfänglich, die Krankheit tötet nicht:

```
(∂t + ∂a) s = −b(a)J s + w(a) r,   (∂t + ∂a) i = b(a)J s − g(a) i,   (∂t + ∂a) r = g(a) i − w(a) r
J(t) = V(t) := ∫_0^ω H(a) i(t,a) da
```

b Empfänglichkeit, g Genesung, w Schutzverlust, H = Ansteckungskraft mal Zahl der Menschen im Alter a. Alle ≥ 0 und beschränkt. Kontakte sind trennbar. Zu jedem Start gibt es genau eine Lösung (Okuwa, Inaba, Kuniya 2019, Proposition 2.2; mit einem beschränkten messbaren Faktor θ(t) wie in Abschnitt 8 geht derselbe Beweis, weil die Abbildung Lipschitz-stetig bleibt). V ist immer stetig. Damit ist J ohne Maßnahme stetig und ebenso bei J = min(V, 1/20). Springt θ, springt auch J, nach dem Ende der Maßnahme ist J = V wieder stetig. Gleichgewichte mit Infektion sind die Lösungen J > 0 von G(J) = J, wobei G(J) der Wert von V bei zeitlich konstantem Druck J ist.

## 2. Das Beispiel

Sieben Altersstufen, Grenzen 0 = a_0 < a_1 < … < a_7 = ω. In jeder Stufe ist höchstens eine Rate von null verschieden. Es zählt nur ihr Integral über die Stufe, Länge der Stufe und Verlauf darin sind frei.

| Stufe | aktiv | Integral | Beispiel (Jahre) | Bedeutung |
|---|---|---|---|---|
| 1 | b | 1 | 0–20, b = 1/20 | mäßige Ansteckung |
| 2 | g | 8 | 20–21, g = 8 | Genesung, danach Schutz |
| 3 | b | 400 | 21–22, b = 400 | sehr starke Ansteckung |
| 4 | w, dazu ∫H = 1/40 | 8 | 22–23, w = 8 | Schutz geht verloren |
| 5 | g | 8 | 23–24, g = 8 | Genesung, danach Schutz |
| 6 | b | 1 | 24–44, b = 1/20 | mäßige Ansteckung |
| 7 | nur ∫H = 4 | – | 44–70, H = 4/26 | steckt andere an |

**Idee.** Stufen 2 bis 5 vertauschen „empfänglich“ und „geschützt“. Wer in Stufe 1 krank war, ist in Stufe 3 geschützt, verliert den Schutz in Stufe 4 und ist in Stufe 6 wieder empfänglich. Wer in Stufe 1 verschont blieb, wird in Stufe 3 sicher krank und geht geschützt in Stufe 6. Zum großen Beitrag aus Stufe 7 trägt also fast nur bei, wer in Stufe 1 **und** in Stufe 6 angesteckt wird. Bei kleinem J ist das etwa 4J², bei großem J etwa 4. Der kleine, sofort gesättigte Beitrag 1/40 aus Stufe 4 hält die Infektion auf dem unteren Niveau am Leben.

**Formeln.** Für eine Kohorte sei x = ∫bJ über Stufe 1, y über Stufe 3, z über Stufe 6. Sei ε = e^{−8}, σ = (1−ε)². Dann ist i in Stufe 4 konstant gleich P, in Stufe 7 konstant gleich Q:

```
P = ε(1−e^{−x}) + e^{−x}(1−e^{−y}),    S = e^{−x−y} + σ(1−e^{−x}),    Q = εP + S(1−e^{−z}).      (1)
```

S ist der Anteil Empfänglicher nach Stufe 4. (Stufe 1: s = e^{−x}. Stufe 2: i = ε(1−e^{−x}), r = (1−ε)(1−e^{−x}). Stufe 3: s = e^{−x−y}, i = P. Stufe 4: s = e^{−x−y} + (1−ε)r. Stufe 5: i = εP. Stufe 6 gibt Q.)

Liegt J, während die Kohorte die Stufen durchläuft, immer in [L, U], so ist x, z ∈ [L, U] und y ∈ [400L, 400U]. Weil P, Q < 1 sind, gilt stets V < 4,025.

## 3. Zwei Fenster

**Lemma 1 (Fenster halten).** Lag J in den letzten ω Zeiteinheiten im Fenster, dann gilt

```
Fenster A = [1/50, 1/20]:   0,0237 < V < 0,0365          Fenster B = [3, 5]:   3,6 < V < 4,025
```

*Beweis.* A unten: V ≥ P/40 ≥ e^{−1/20}(1−e^{−8})/40 > 0,0237. A oben: P ≤ 1, S ≤ x + e^{−y} ≤ 1/20 + e^{−8}, also V ≤ 1/40 + 4(ε + (1/20 + e^{−8})/20) < 0,0365. B unten: S ≥ σ(1−e^{−x}), also V ≥ 4σ(1−e^{−3})² > 3,6. (P und Q stehen hier als Mittelwerte über die Kohorten in Stufe 4 und 7. Die Schranken gelten für jede einzeln.) ∎

**Lemma 2 (Fenster ziehen zusammen).** Seien J¹, J² zwei Verläufe, die in den letzten ω Zeiteinheiten im selben Fenster lagen, und δ = sup|J¹ − J²| in dieser Zeit. Dann ist |V¹ − V²| ≤ qδ mit **q = 0,46** in A und **q = 0,41** in B.

*Beweis.* Verbinde J¹ und J² linear. Entlang der Strecke ist |dx|, |dz| ≤ δ und |dy| ≤ 400δ. Aus (1):

```
|∂P/∂x| ≤ e^{−x},   |∂P/∂y| = e^{−x−y},   |∂S/∂x| ≤ e^{−x},   |∂S/∂y| = e^{−x−y}.
```

Mit η = 400e^{−400L} ist |dP| ≤ e^{−L}(1+η)δ, |dS| ebenso, und |dQ| ≤ [ε + (1−e^{−z})]·e^{−L}(1+η)δ + S e^{−z}δ. In A setze e^{−L} ≤ 1, 1−e^{−z} ≤ 1/20, S ≤ 1/20 + e^{−8} ein:
q ≤ (1+η)/40 + 4[(ε + 1/20)(1+η) + 1/20 + e^{−8}] < 0,46. In B setze 1−e^{−z} ≤ 1, S ≤ 1, e^{−z} ≤ e^{−3} ein:
q ≤ e^{−3}(1+η)/40 + 4[(1+ε)e^{−3}(1+η) + e^{−3}] < 0,41. ∎

## 4. Satz 1: zwei Niveaus, jedes mit einem Einzugsbereich

**Satz 1.** Für jede Wahl von Stufengrenzen und Verläufen wie in Abschnitt 2 gilt:
1. R0 = 14,53…, und es gibt **genau drei** Gleichgewichte mit Infektion: J_A ≈ 0,028821 in A, J_M ≈ 0,321907, J_B ≈ 3,825449 in B.
2. Liegt J eine Lebensspanne ω lang in A, so bleibt J für immer in A und läuft exponentiell schnell gegen J_A. Ebenso für B und J_B. Auch die Altersverläufe s, i, r laufen gleichmäßig gegen die des Gleichgewichts.
3. J_M ist linearisiert instabil: Die am Gleichgewicht linearisierte Gleichung hat eine exponentiell wachsende Lösung.

*Beweis von 2.* J liege auf [t_0−ω, t_0] in A. Nach Lemma 1 ist J(t_0) = V(t_0) im Inneren von A. Sei T das Supremum der Zeiten, bis zu denen J in A bleibt. Wäre T endlich, läge J(T) = V(T) nach Lemma 1 wieder im Inneren, und J bliebe wegen der Stetigkeit noch etwas länger in A. Widerspruch. Nach Lemma 1 bildet G das Fenster in sich ab, und nach Lemma 2 zieht G es zusammen, also gibt es dort genau ein Gleichgewicht J_A. Lemma 2 mit J² ≡ J_A gibt

```
|J(t) − J_A| ≤ q · sup_{[t−ω, t]} |J − J_A|   für t ≥ t_0.                                    (2)
```

Sei E_n das Supremum von |J − J_A| auf [t_0+(n−1)ω, t_0+nω]. Aus (2) folgt E_{n+1} ≤ q·max(E_n, E_{n+1}), also E_{n+1} ≤ qE_n. Der Abstand schrumpft pro Lebensspanne mindestens auf weniger als die Hälfte. Die Altersverläufe folgen, weil sich zwei Kohorten mit den Drücken J und J_A in s, i, r höchstens um 402·sup|J − J_A| unterscheiden (Abschnitt 6, (4)). B ebenso. ∎

*Beweis von 1.* Je genau eines in A und B ist schon gezeigt. Oberhalb von 5 gibt es keines, weil G < 4,025. Mit u = e^{−J}, e = e^{−400J} ist

```
G(J) = (1/40 + 4ε)(ε + u(1−ε−e)) + 4σ(1−u)² + 4u(1−u)e.                                    (3)
```

- **(0, 1/50]:** G(J)/J ≥ e^{−J}(1−e^{−400J})/(40J). Das fällt in J und ist bei 1/50 größer als 1,22. Also G > J.
- **[1/20, 1/5]:** Wegen 1−u ≤ J und e ≤ e^{−20} ist G − J ≤ 1/40 + 4ε + 4J² − J + 10^{−8}. Das ist konvex und an beiden Enden kleiner als −0,013. Also G < J.
- **[1/5, 9/5]:** G' − 1 ≥ 8σu(1−u) − 1 − (1/40+4ε)u − 10^{−6}, denn von den Termen mit e ist der aus der ersten Klammer (401(1/40+4ε)ue) positiv, und der aus 4u(1−u)e ist mindestens −404e^{−80} > −10^{−6}. Der Ausdruck ist konkav in u und an beiden Enden größer als 0,09. Also wächst G − J dort streng.
- **[9/5, 3]:** G ≥ 4σ(1−u)² ist ab 9/5 größer als 2,78 und ab 2,7 größer als 3,47. Also G > J.

Zwischen 1/5 und 9/5 liegt damit genau ein weiteres Gleichgewicht J_M, und dort ist G'(J_M) > 1. Die Näherungswerte (mit Fehlerschranken) stehen in `results/equilibria.txt`. R0 = G'(0) = (ε+400)/40 + 4(ε(ε+400)+1). ∎

*Beweis von 3.* Die linearisierte Gleichung ist δJ(t) = ∫_0^ω k(u) δJ(t−u) du mit integrierbarem k und ∫k = G'(J_M) > 1. Die Funktion ζ ↦ ∫k(u)e^{−ζu}du ist stetig, bei ζ = 0 größer als 1 und geht für ζ → ∞ gegen 0. Also ist sie für ein ζ > 0 gleich 1, und δJ = e^{ζt} ist eine Lösung. Dass die volle Gleichung sich ebenso verhält, ist hier nicht ausgeführt. ∎

## 5. Satz 2: Stabilität gegen kleine Störungen des Zustands

Zustand zur Zeit 0: messbare s_0, i_0, r_0 ≥ 0 mit Summe 1 in jedem Alter. Sei Δ(a) der halbe L¹-Abstand zum Altersverlauf des Gleichgewichts, Δ = ½(|s_0−s*| + |i_0−i*| + |r_0−r*|), und

```
ρ = sup_{0≤t≤ω} ∫_t^ω H(a) Δ(a−t) da     (≤ 4,025·sup Δ  und  ≤ max H · ∫Δ).
```

**Satz 2.** Ist ρ ≤ 1/250 (bei J_A) oder ρ ≤ 2/5 (bei J_B), dann bleibt |J(t) − J*| ≤ ρ/(1−q) für alle t ≥ 0, und J läuft exponentiell gegen J*. Beide Gleichgewichte sind also asymptotisch stabil im Zustandsraum L¹, mit ausdrücklichem Einzugsbereich.

Bei J_B genügt es zum Beispiel, wenn der Anfang in jedem Alter um höchstens 9,9 Prozentpunkte abweicht, bei J_A um höchstens 0,099 Prozentpunkte.

*Beweis.* Für eine Kohorte ist der Übergang von einem Alter zum nächsten bei gegebenem J eine Markow-Kette. Sie vergrößert den L¹-Abstand nicht. Sei T der letzte Zeitpunkt, bis zu dem J ab 0 im Fenster bleibt, und E = sup_{[0,t]}|J − J*| für t ≤ T. Zerlege die Abweichung einer Kohorte, die bei 0 schon lebte: Der Unterschied im Anfangszustand trägt zu i höchstens Δ bei. Der Rest ist der Unterschied zweier Kohorten mit den Drücken „J* vor 0, danach J“ und „immer J*“, beide im Fenster. Mit Lemma 2 folgt |V(t) − J*| ≤ ρ + qE, also E ≤ ρ/(1−q). Das ist nach `check_exact.py` kleiner als der Abstand von J* zum Rand des Fensters, also ist T = ∞. Nach der Zeit ω greift Satz 1. ∎

## 6. Satz 3: Die Nullen sind nicht nötig

**Satz 3.** Seien b̃, g̃, w̃, H̃ ≥ 0 beliebige beschränkte messbare Raten mit

```
5∫|b̃−b| + ∫|g̃−g| + ∫|w̃−w| ≤ 10^{−5}   und   ∫|H̃−H| ≤ 10^{−5}.
```

Dann gibt es auch für sie in A und in B je genau ein Gleichgewicht, Teil 2 von Satz 1 gilt mit q = 0,52, beide sind asymptotisch stabil im Sinn von Satz 2 (mit etwas anderen Zahlen), und R0 > 1.

Es gibt also auch Beispiele mit glatten und überall positiven Raten.

*Beweis.* Sei η = 10^{−5}. Zwei Kohorten mit verschiedenen Raten, aber demselben Druck J ≤ 5, haben höchstens den halben L¹-Abstand

```
∫ ( |b̃−b|J s + |g̃−g| i + |w̃−w| r ) da ≤ η.                                                  (4)
```

(Variation der Konstanten, die Markow-Kette vergrößert Abstände nicht. Ebenso für verschiedene Drücke: höchstens ∫b|J¹−J²| ≤ 402·sup|J¹−J²|.) V ändert sich also um höchstens 4,025η + 10^{−5}, weniger als der Spielraum in Lemma 1.

Zu Lemma 2: Die Ableitung von i(a) in Richtung einer Änderung des Drucks ist ∫_0^a b(τ)s(τ)κ(a,τ)·dJ(τ) dτ. Dabei ist κ(a,τ) der Unterschied der Wahrscheinlichkeiten, im Alter a infiziert zu sein, je nachdem ob man mit τ infiziert oder empfänglich war. Es ist |κ| ≤ 1, |s̃−s| ≤ η, |κ̃−κ| ≤ 2η. Mit ∫b = 402 ändert sich der Faktor q um höchstens 4,025·(1 + 3·402)·10^{−5} + (402 + 10^{−5})·10^{−5} < 0,053. Also q < 0,52. Der Rest geht wie bisher.

R0 > 1 (b, g, H stehen hier für die geänderten Raten): Sei J > 0 ein Gleichgewicht und τ_0 das größte Alter mit ∫_0^{τ_0} b = 0. Es ist

```
i(a) = J∫_0^a b(τ)s(τ)exp(−∫_τ^a g)dτ ≤ J∫_0^a b(τ)exp(−∫_τ^a g)dτ.
```

Aus s' ≥ −bJs folgt s > 0. Für jedes a > τ_0 ist ∫_0^a b > 0, also i(a) > 0 und damit s(a) < 1. Deshalb ist die Ungleichung für jedes a > τ_0 streng. Für a ≤ τ_0 ist i(a) = 0. Wegen J = ∫H i > 0 ist H auf einer Menge positiven Maßes oberhalb von τ_0 positiv, also bleibt die Ungleichung nach Integration mit H streng: J < J·R0. ∎

**Okuwa, Inaba, Kuniya 2019.** Alle Voraussetzungen, auch 3.3 und 3.8, sind mit folgender Wahl erfüllt: ω = 70, g und w aus der Tabelle, b̃ = max(b, 10^{−8}). Sterberate 0 bis 44, danach 1/(70−a), also Überleben ℓ = 1 bis 44 und ℓ = (70−a)/26 danach. Geburtenrate 1/57 in jedem Alter (∫ℓ = 57). β(a,a') = b̃(a)β2(a') mit β2 = 1/(40B) auf (22, 23), β2 = 4/(13B) auf (44, 70), sonst 0, B die Geburtenzahl. Dann ist ∫H über Stufe 7 gleich 4/13·∫ℓ = 4. Die Ältesten stecken jeden an, weil b̃ ≥ 10^{−8} und β2 dort konstant positiv ist. Der Abstand ist 5·70·10^{−8} < 10^{−5}. (Zu den Voraussetzungen im Einzelnen siehe `../altersstruktur-gegenbeispiel/BEWEIS.md`, Abschnitt 5.)

## 7. Satz 4: mit Mücken

Modell von Djaoue, Richard, Perasso, Damakoa (arXiv 2603.15201) ohne Tod durch die Krankheit, Mückenzahl im Gleichgewicht M = Λ_v/μ_v. J ist die Zahl infizierter Mücken. Mit H = Λ_h β_h ℓ M/μ_v lautet die Gleichung

```
J' = μ_v [ V(1 − J/M) − J ].                                                                  (5)
```

**Satz 4.** Sei M ≥ 1000, μ_v > 0 beliebig, b, g, w bis Alter 70 wie in der Tabelle, H = 0 nach Alter 70 (die übrigen Raten dort beliebig, beschränkt). Dann ist R0² = 14,53… nach der Zählung der Arbeit, und in A und in B liegt je genau ein Gleichgewicht. Lag J eine Zeit ω = 70 lang in einem der Fenster, bleibt J dort und läuft exponentiell gegen dieses Gleichgewicht. Beide sind lokal asymptotisch stabil.

*Beweis.* Lemma 1 und 2 betreffen nur V. Am unteren Rand L ist V(1−L/M) > L, am oberen Rand U ist V < U. Nach (5) kann J das Fenster nicht verlassen. Gleichgewichte lösen J = ψ(G(J)) mit ψ(v) = v/(1+v/M). ψ hat Steigung höchstens 1, also bleibt die Abbildung zusammenziehend und bildet das Fenster in sich ab. Für e = J − J* und V* = G(J*) gibt (5)

```
e' = μ_v [ (V−V*)(1−J/M) − e(1+V*/M) ],   also   (|e|)' ≤ μ_v ( q·sup_{[t−ω,t]}|e| − |e| ).
```

Wegen q < 1 geht e nach der Ungleichung von Halanay exponentiell gegen 0.

*Lokale Stabilität, auch bei abweichender Zahl von Mücken und Menschen.* Die Mückenzahl ist N(t) = M + (N(0)−M)e^{−μ_v t}. In (5) steht dann N/M statt 1, rechts kommt also der Term μ_v V(N−M)/M hinzu. Bei den Menschen teile man die Dichten durch die Gleichgewichtsdichte Λ_hℓ(a). Die so normierten s, i, r erfüllen dieselben linearen Kohortengleichungen, nur ihre Summe muss bei den anfangs Lebenden nicht 1 sein. Sei Δ' = |s_0−s*| + |i_0−i*| + |r_0−r*| und ρ' wie ρ in Abschnitt 5, mit Δ' statt Δ (Integral bis 70). Wie im Beweis von Satz 2 gilt, solange J im Fenster bleibt, mit E = sup_{[0,t]}|e|:

```
|V(t) − V*| ≤ ρ' + qE   (ab t = 70 ohne ρ', weil dann alle bis Alter 70 nach der Zeit 0 geboren sind).
```

Mit φ = (4,025 + ρ')|N(0)−M|/M ist der Zusatzterm höchstens μ_v φ e^{−μ_v t}. Also (|e|)' ≤ μ_v(ρ' + qE + φ − |e|) und daher

```
E ≤ max( |e(0)|, (ρ' + φ)/(1−q) ).
```

Sind |e(0)|, ρ' und φ klein genug, ist das kleiner als der Abstand von J* zum Rand des Fensters. Dann bleibt J für immer im Fenster, und kleine Störungen bleiben klein. Ab t = 70 gilt

```
(|e|)' ≤ μ_v ( q·sup_{[t−70,t]}|e| − |e| + φe^{−μ_v t} ).
```

Wähle ζ in (0, μ_v) so klein, dass κ = q e^{70ζ} + ζ/μ_v < 1 ist. Für y = e^{ζt}|e| folgt y' ≤ μ_v( q e^{70ζ} sup_{[t−70,t]} y − (1−ζ/μ_v)y + φ ). An einer Stelle, an der y einen neuen Höchstwert erreicht, ist also y ≤ φ/(1−κ). Damit bleibt y beschränkt, und |e| geht exponentiell gegen 0. Die Altersverläufe folgen wie in Satz 1. ∎

Zusammen mit b = 0 in manchen Altern sind die Voraussetzungen 1 und 2 der Arbeit erfüllt (beschränkte Raten ≥ 0, Sterberaten ≥ μ_0 > 0, Ansteckung möglich). Der Abstract dort sagt, Simulationen legten globale Stabilität bei R0 > 1 nahe. Im Allgemeinen gilt das nach Satz 4 nicht. Einem Theorem der Arbeit widerspricht das nicht.

## 8. Satz 5: Eine befristete Maßnahme wirkt für immer

**Das ist eine Aussage über ein künstliches Beispiel, keine Empfehlung für echte Programme.** „Maßnahme“ heißt: Der Druck auf die Empfänglichen ist J = θ(t)V(t) mit einem Faktor θ ≤ 1.

**Satz 5.** Seien zusätzlich die Stufen so gelegt, dass a_6 − a_1 ≥ a_4 (im Beispiel 24 ≥ 23). Bis zur Zeit 0 habe J eine Lebensspanne lang in B gelegen, zum Beispiel genau auf dem oberen Niveau. Ab Zeit 0 wird der Druck auf höchstens 1/20 begrenzt, J = min(V, 1/20), mindestens für die Dauer ω. Dann greift die Begrenzung spätestens ab der Zeit ω nicht mehr ein, und auch nach ihrem Ende läuft J exponentiell gegen das **untere** Niveau J_A.

Ohne Maßnahme wäre J nach Satz 1 für immer in B geblieben. Begrenzt wird genau auf 1/20 und nie tiefer, denn der Beweis braucht J ≥ 1/50. Tieferes Senken ist nicht erfasst: Bei J = 0 über eine Lebensspanne stirbt die Infektion aus.

*Beweis.* Behauptung: J ≥ 1/50 für alle t ≥ 0. Es gelte bis kurz vor t.
- *t ≤ a_6 − a_1:* Wer jetzt in Stufe 7 ist, hat Stufe 1 ganz vor der Zeit 0 durchlaufen, also x ≥ 3. In Stufe 6 war J ≥ 1/50, also z ≥ 1/50. Daher V ≥ 4σ(1−e^{−3})(1−e^{−1/50}) > 0,075 und J = 1/20.
- *t ≥ a_4:* Wer jetzt in Stufe 4 ist, wurde nach der Zeit 0 geboren, also x ≤ 1/20 und y ≥ 8. Daher V > 0,0237 wie in Lemma 1.

Einer der Fälle trifft immer zu, und beide Schranken sind streng. Da J stetig ist (ab 0), gilt die Behauptung für alle t. Ab t = ω liegt J also eine Lebensspanne lang in A, nach Lemma 1 ist V < 0,0365 < 1/20, die Begrenzung ist wirkungslos, und Satz 1 greift. ∎

**Fester Prozentsatz, mit Fehlerschranken gerechnet** (`measure.py`, Beispiel mit 70 Jahren, H in jeder Stufe konstant, Start genau auf dem oberen Niveau). Das Programm schließt J(t) auf Zellen von 1/20 Jahr streng ein, bis J eine volle Lebensspanne lang in A oder B liegt:

| Übertragung um 70 % gesenkt für | danach nachweislich |
|---|---|
| 120 Jahre | für immer unten (in A ab Jahr 198) |
| 100 Jahre | für immer unten (in A ab Jahr 530, mit 80 Zellen je Jahr) |
| 50 Jahre | zurück nach oben (in B ab Jahr 118) |

Bei 100 Jahren kommt der Verlauf dem mittleren Gleichgewicht nahe, deshalb braucht es dort feinere Zellen. Ein zweites, unabhängig geschriebenes Programm des Prüfers bestätigt alle drei Zeilen.

## 9. Nur simuliert (`simulate.py`, Gleitkomma)

- **Anteil Infizierter** (Altersverteilung gleichmäßig 0 bis 70): unten 3,3 %, oben 77,8 %.
- **Einschleppung:** Sind anfangs alle empfänglich und höchstens 1 % infiziert, endet es unten, ab 10 % oben.
- **40 zufällige Starts:** 39 oben, 1 unten. Andere Endzustände kamen nicht vor. Dass jeder Start in einem der drei Gleichgewichte endet, ist nicht bewiesen.
- **Kürzeste gerechnete Dauer, die nach unten führt:** 95 % weniger für 40 Jahre, 90 % für 50, 80 % für 80, 70 % für 100, 50 % für 300. Bei 40 % weniger kehrte es immer nach oben zurück (bis 300 Jahre gerechnet).

## 10. Offen

- Das Verhalten außerhalb der beiden Bereiche, die genaue Grenze zwischen ihnen, Dauerwellen.
- Wie mild die Raten sein dürfen. Das Beispiel ist auf einen kurzen Beweis hin gebaut, nicht auf milde Raten.
- Stabilität im älteren Beispiel mit fünf Stufen (bleibt simuliert).

## 11. Eignung für Lean (Vorschlag, noch kein Lean geschrieben)

Gut geeignet, weil Theorie für partielle Differentialgleichungen, Eigenwerte und LaSalle nicht gebraucht werden. Kern:
1. (1) als Lösung von sieben linearen Gleichungen, je nur eine Exponentialfunktion.
2. Lemma 1 und 2: Ungleichungen für P, S, Q in drei reellen Variablen.
3. Satz 1, Teil 2: Stetigkeit und E_{n+1} ≤ qE_n.
4. Satz 5: Fallunterscheidung nach dem Geburtszeitpunkt.

Vorschlag für die Aussage: Für das Beispiel mit den Jahreszahlen gibt es J_A < J_B, sodass jede Lösung, deren Druck eine Lebensspanne lang in A (in B) lag, gegen J_A (gegen J_B) läuft, dazu Satz 5. Satz 3 und 4 wären ein zweiter Schritt.

## 12. Dateien

`run_all.sh` erzeugt `results/` neu (rund 1 Minute). Nur Brüche: `check_exact.py`. Mit Fehlerschranken: `equilibria.py`, `measure.py`. Nur Gleitkomma: `simulate.py`. Alle stammen von derselben Sitzung.
