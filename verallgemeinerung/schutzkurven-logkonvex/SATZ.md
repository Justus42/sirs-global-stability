# Schutzkurven mit nie steigendem Verlustrisiko: Beweis für jedes Netz

24.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, kein Lean. Stand der Gegenlese: `pruefungen/`. Kurzfassung: `BERICHT.md`.
[S] = `../schutzkurven-vermutung/SATZ.md`. Dieser Text ersetzt dort die Skizze „Zusatz D“ und enthält [S] Satz A als Sonderfall.

**Herkunft.** Den Weg hat Dot (ein anderes KI-Modell) vorgeschlagen, übermittelt von Justus: Mao und Tian, Lemma 2.1, für die Darstellung von 1/P̂ und ein Paley-Wiener-Argument für unendlich viel Gedächtnis. Dots eigene Beweisskizze lag mir nicht vor. Die Ausführung hier ist von mir. Paley-Wiener wird nur im letzten Schritt gebraucht (7).

## 1. Aussage

**Modell** wie in [S]: y_i infiziert, x_i empfänglich, x_i + y_i + (Immune) = 1, F_i = Σ_j W_ij y_j,

```
y_i' = x_i F_i − γ_i y_i,      x_i(t) = 1 − y_i(t) − A_i(t) − γ_i ∫_0^t P_i(t−s) y_i(s) ds .        (M)
```

W ≥ 0 irreduzibel, γ_i > 0, R0 = Spektralradius von diag(γ)^(−1)W > 1. P_i(t) ist der Anteil der Genesenen, der nach der Zeit t noch geschützt ist, P_i(0) = 1. A_i(t) ist der Anteil der **anfangs** Immunen, der zur Zeit t noch geschützt ist.

**Voraussetzung an die Kurven (K).** P_i ist auf (0,∞) positiv, nicht wachsend und log-konvex, und T_i = ∫_0^∞ P_i < ∞.

Log-konvex heißt: Das Risiko −P'/P, den Schutz gerade jetzt zu verlieren, steigt nie mit der Zeit seit der Genesung. Erlaubt sind ein Sprung bei 0 (P(0+) = c < 1, ein Anteil 1−c ist sofort wieder empfänglich) und ein senkrechter Abfall bei 0 (P'(0+) = −∞).

**Zugelassene Starts (Z).** x_i(0), y_i(0) ≥ 0, y(0) ≠ 0. A_i ist stetig, nicht wachsend, A_i(0) = 1 − x_i(0) − y_i(0), und **A_i(t) → 0**. Das gilt von selbst, wenn die anfangs Immunen vor Zeiten a > 0 genesen sind, verteilt nach einem Maß ζ_i, und derselben Kurve folgen: A_i(t) = ∫ P_i(t+a)/P_i(a) ζ_i(da) ist stetig (P_i ist auf (0,∞) stetig) und geht nach majorisierter Konvergenz gegen 0. Wer genau zur Zeit 0 genesen ist, verliert bei P_i(0+) < 1 den Schutz mit Wahrscheinlichkeit 1 − P_i(0+) sofort. Dieser Teil zählt gleich zu x_i(0). Ausgeschlossen sind nur Menschen, die von Anfang an lebenslang geschützt sind.

**Satz.** Unter (K) und R0 > 1 gibt es genau ein endemisches Gleichgewicht (x*, y*) mit y* > 0. Jeder zugelassene Start läuft dagegen: y(t) → y*, x(t) → x*.

**Allgemeinere Fassung.** Statt log-konvex genügt: P_i ist nicht wachsend, integrierbar, und 1/P̂_i ist eine Bernstein-Funktion (Klasse N, siehe 2). Nur das wird ab Abschnitt 3 benutzt. Die Kurven dürfen von Stadt zu Stadt verschieden sein.

**Nicht enthalten:** T_i = ∞, insbesondere ein Rest, der nie abklingt (P_i(∞) > 0). Dort gibt es kein endemisches Gleichgewicht mit y_i > 0: Aus y_i ≥ η auf Dauer folgte γ_iη∫_0^L P_i ≤ 1 für alle L.

## 2. Das Lemma von Mao und Tian

**Lemma 2.1** (Mao, Tian, [arXiv 2611.24348v1](https://arxiv.org/abs/2611.24348v1), im Quelltext gelesen). *Sei g > 0 log-konvex und nicht wachsend auf (0,∞), g(0+) = 1 und G(λ) = ∫_0^∞ g(t)e^{−λt}dt < ∞ für λ > 0. Dann ist 1/G eine Bernstein-Funktion: Es gibt a ≥ 0 und ein Maß μ ≥ 0 auf (0,∞) mit ∫ min(1,u) μ(du) < ∞ und*

```
1/G(λ) = a + λ + ∫ (1 − e^{−λu}) μ(du),   λ > 0 .
```

**Stimmt der Beweis? Ja, ich habe ihn Schritt für Schritt nachvollzogen.** Mit a_0 = 1, a_n = g(nh) sind die Quotienten a_n/a_{n−1} nicht fallend. Setzt man a_n = Σ_{k=1}^n c_k a_{n−k}, folgt induktiv c_n ≥ a_n − (a_n/a_{n−1})Σ_{k<n} c_k a_{n−1−k} = 0 (Kaluza). Für die Potenzreihen gilt C = 1 − 1/A < 1, also Σc_n ≤ 1. Aus G(λ) ≤ hA(e^{−hλ}) ≤ G(λ) + h folgt (1 − C(e^{−hλ}))/h → 1/G(λ). Links stehen Bernstein-Funktionen, und deren punktweise Grenzwerte sind wieder welche. Der Faktor vor λ ist lim 1/(λG(λ)) = 1/g(0+) = 1. Die Verfasser nennen das Lemma selbst eine bekannte Aussage in neuer Normierung (Kaluza 1928, Steutel 1970, Kingman 1972).

**Deckt es (K) ganz ab?**

| Fall | |
|---|---|
| senkrechter Abfall bei 0, g'(0+) = −∞ | ja. μ darf nahe 0 unendliche Masse haben. Darauf muss der Beweis unten Rücksicht nehmen |
| Sprung bei 0, P(0+) = c < 1 | nicht direkt (verlangt g(0+) = 1), aber mit g = P/c: 1/P̂ = (1/c)(1/ĝ). Der Faktor vor λ ist dann b = 1/c |
| Rest, der nie abklingt, allgemein T = ∞ | das Lemma ja, mit a = 0. Der Satz nein, siehe 1 |

Für P_i aus (K) schreibe ich ab jetzt

```
φ(λ) := 1/P̂(λ) = a + bλ + ∫ (1 − e^{−λu}) μ(du),    a = 1/T > 0,  b = 1/P(0+) ≥ 1 .              (2)
```

a = 1/T folgt für λ → 0. Folgerung: Re φ(λ) ≥ 0, also **Re P̂(λ) ≥ 0 für Re λ ≥ 0** (auf der Achse durch Stetigkeit). Kurven aus (K) erfüllen also die Bedingung der Vermutung.

**Folgerung (Kern r).** Es gibt ein endliches Maß r ≥ 0 auf [0,∞) mit r̂ = γP̂/(1+γP̂) und Gesamtmasse |r| = γT/(1+γT).
*Beweis.* r̂ = γ/(γ+φ) = γ∫_0^∞ e^{−γs}e^{−sφ}ds. Mit φ ist e^{−sφ} vollständig monoton, also auch r̂. Nach dem Satz von Bernstein ist r̂ die Laplace-Transformierte eines Maßes ≥ 0, mit Masse r̂(0+) = γ/(γ+a). ∎

## 3. Lösungen, Positivität, dauerhafte Infektion

**Existenz.** (M) ist eine Volterra-Gleichung für y mit lokal Lipschitz-stetiger rechter Seite, also lokal eindeutig lösbar. Setzt man y' in x ein, ist

```
x_i(t) = x_i(0) + R_i(t) − ∫_0^t x_i F_i ds,    R_i(t) = A_i(0) − A_i(t) + γ_i ∫_0^t (1 − P_i(t−s)) y_i(s) ds .
```

Ersetze zunächst in der Gleichung für y das x durch max(x,0). Dann bleibt y ≥ 0, also wächst R_i (1−P_i ist nicht fallend). Wo x_i < 0 wäre, könnte x_i nicht fallen. Also bleibt x ≥ 0, und die Ersetzung war unnötig. Alle Anteile bleiben in [0,1], die Lösung existiert für alle t ≥ 0. Außerdem ist |y_i'| ≤ L := max_i(Σ_j W_ij + γ_i).

**Alle Städte werden infiziert.** y_i > 0 bleibt wegen y_i' ≥ −γ_i y_i erhalten. Aus der Darstellung von x_i folgt: x_i > 0 bleibt erhalten, und spätestens irgendwann ist x_i > 0, denn sonst wüchse R_i nicht, obwohl anfangs Infizierte genesen und den Schutz verlieren und A_i → 0 geht. Wegen Irreduzibilität ist also ab einer Zeit t1 jedes y_i > 0.

**Untere Schranke.** Das Argument in [S] 3 brauchte exponentielles Abklingen. Hier geht es so: Aus y_i(t−u) ≤ min(1, e^{γ_i u}y_i(t)) folgt für jedes ℓ > 0

```
A_i(t) + γ_i ∫_0^t P_i(u) y_i(t−u) du ≤ A_i(t) + γ_i T_i e^{γ_i ℓ} y_i(t) + γ_i ∫_ℓ^∞ P_i .
```

Zu ε > 0 wähle erst ℓ groß, dann t groß und y_i(t) klein: Dann ist x_i(t) ≥ 1−ε. Der Rest wie in [S] 3: Wähle ε so, dass ((1−ε)W − diag γ)p = sp mit s > 0 und einem Vektor p > 0. Für w = min_i y_i/p_i gilt w' ≥ s w, solange w ≤ w0 und t ≥ t0. Also ist **lim inf y_i(t) ≥ η > 0** für alle i, mit einem festen η.

## 4. Kompaktheit: vollständige Verläufe statt endlich vieler Größen

Ein Zustand ist hier die ganze Vorgeschichte. Sei Ω die Menge aller Funktionen ȳ: ℝ → [η,1]^n, die Grenzwert von y(t_k + ·) für eine Folge t_k → ∞ sind, gleichmäßig auf kompakten Intervallen. Weil y Lipschitz-stetig und beschränkt ist, ist Ω nach Arzelà-Ascoli nicht leer und kompakt (metrisierbar), außerdem invariant unter Zeitverschiebung, und die Verschiebung ist stetig.

Für t_k → ∞ geht A_i(t_k+t) → 0 und, weil P_i integrierbar ist, ∫_0^{t_k+t}P_i(u)y_i(t_k+t−u)du → ∫_0^∞P_i(u)ȳ_i(t−u)du. Auf Ω gilt also für alle t ∈ ℝ (Querstrich ab jetzt weggelassen)

```
Z_i(t) = γ_i ∫_0^∞ P_i(u) y_i(t−u) du,   x_i = 1 − y_i − Z_i ≥ 0,   y_i' = x_iF_i − γ_iy_i .
```

y_i ist stetig differenzierbar. Partielle Integration gibt Z_i' = γ_i y_i − ρ_i mit dem Rückfluss

```
ρ_i(t) = γ_i (1−P_i(0+)) y_i(t) + γ_i ∫_{(0,∞)} y_i(t−u) d(−P_i)(u) ≥ γ_i η > 0 ,
```

denn die Gewichte sind ≥ 0 und haben zusammen Masse 1. Mit N_i = 1 − Z_i = x_i + y_i ist N_i' = ρ_i − γ_iy_i und x_i' = ρ_i − x_iF_i. Weil x_i auf ganz ℝ beschränkt ist, folgt x_i ≥ γ_iη/Σ_jW_ij > 0. Alle genannten Größen (zur Zeit 0 ausgewertet) sind stetige Funktionen auf Ω.

Nach Krylov-Bogoljubow trägt jede nicht leere, abgeschlossene, invariante Teilmenge von Ω ein invariantes Wahrscheinlichkeitsmaß. E bezeichnet den Erwartungswert. Für stetig differenzierbares H längs der Verläufe mit stetiger Ableitung ist E[H'] = 0, und E[f(t−u)] = E[f(t)].

## 5. Die Ungleichung für eine Stadt

**Satz 5.1.** Für jedes invariante Maß auf Ω und jede Stadt gilt mit m = E y: **m·E[F/y] ≤ E[F]**, mit Gleichheit nur, wenn y = m fast überall.

[S] 4.1 und 4.2 benutzen nur y' = xF − γy, N' = ρ − γy und die Positivität von x, y, ρ, N − m. Sie gelten also wörtlich und geben

```
E[F] − m E[F/y] ≥ E[ρR] + γ E[(y−m)/(N−m)],    R ≥ 0, null nur bei y = m .
```

Zu zeigen bleiben N > m und das Vorzeichen des letzten Terms.

**N > m.** Es ist y + γP∗y = 1 − x auf ganz ℝ. Für endliche Maße auf [0,∞) gilt (δ_0 − r)∗(δ_0 + γP) = δ_0, weil die Laplace-Transformierten übereinstimmen. Falten mit δ_0 − r (alles absolut konvergent) gibt y = (1−|r|) − x + r∗x, also mit y_e = 1 − |r| = 1/(1+γT)

```
N = x + y = y_e + r∗x ≥ y_e .
```

Mittelwerte: E Z = γT m, also m(1+γT) = 1 − E x, d. h. m = y_e(1−E x). Also N − m ≥ y_e E x > 0, überall auf Ω.

**γy durch Z ausdrücken.** Behauptung: Auf Ω ist

```
γ y(t) = b Z'(t) + a Z(t) + ∫ (Z(t) − Z(t−u)) μ(du) .                                          (3)
```

Das Integral konvergiert absolut, denn Z ist beschränkt und Lipschitz-stetig, also |Z(t)−Z(t−u)| ≤ C min(1,u). Hier zählt, dass μ nahe 0 unendliche Masse haben darf.
*Beweis.* Für S > 0 sei y_S = y auf [−S,∞), sonst 0, und Z_S = γP∗y_S. Z_S ist null bis −S, stetig, und auf Kompakta beschränkt und Lipschitz-stetig mit Konstanten, die nicht von S abhängen (die Ableitung ist γP(0+)y_S minus γ mal Faltung von y_S mit dem Maß −dP auf (0,∞), beides beschränkt). Auf der Halbachse [−S,∞) haben beide Seiten von (3) für (y_S, Z_S) eine Laplace-Transformierte, und nach Fubini ist die rechte φ(λ)Ẑ_S(λ) = γŷ_S(λ). Also gilt (3) für (y_S, Z_S) fast überall auf [−S,∞). Für S → ∞ geht |Z − Z_S|(t) ≤ γ∫_{t+S}^∞P → 0, ebenso die Ableitung (Restmasse von −dP), und das μ-Integral konvergiert majorisiert. Beide Seiten sind stetig in t. ∎

**Vorzeichen.** Erwartungswert von (3): γm = a E Z, denn E[Z'] = 0 und E[Z(t)−Z(t−u)] = 0 (Fubini mit C min(1,u)). Also

```
γ(y−m) = bZ' + a(Z − E Z) + ∫ (Z(t) − Z(t−u)) μ(du) .
```

Sei q(Z) = 1/(1−m−Z) = 1/(N−m), positiv, beschränkt und wachsend, und Q' = q, also Q konvex. Mal q(Z), dann Erwartungswert: E[Z'q(Z)] = 0. E[(Z−E Z)q(Z)] ≥ 0. Und für jedes u ist q(Z(t))(Z(t)−Z(t−u)) ≥ Q(Z(t)) − Q(Z(t−u)), mit Erwartungswert 0. Also **γE[(y−m)/(N−m)] ≥ 0**.

Gleichheit in 5.1 erzwingt E[ρR] = 0, und wegen ρ > 0 also y = m fast überall. ∎

## 6. Netz: jedes invariante Maß sitzt auf dem Gleichgewicht

[S] 5 gilt wörtlich. Mit m_i = E y_i, v_i = y_i/m_i und c_i > 0, sodass β_ij = c_iW_ijm_j gleiche Zeilen- und Spaltensummen hat, gibt 5.1 Σβ_ij E[v_j/v_i] ≤ Σβ_ij. Aus v_j/v_i ≥ 1 + ln v_j − ln v_i folgt „≥“. Also gilt überall Gleichheit, und jedes y_i ist konstant auf dem Träger. Ein konstanter Verlauf in Ω ist ein Gleichgewicht:

```
γ_i y_i = (1 − (1+γ_iT_i) y_i) (W y)_i ,   y_i > 0 .
```

Davon gibt es genau eines ([S] 5, die Gleichung hängt nur von T_i ab). Existenz folgt aus Ω ≠ ∅. Also: **Der konstante Verlauf y* liegt in Ω.**

## 7. Konvergenz

Für endlich viele Größen folgte der Schluss aus Eigenwerten. Mit unendlichem Gedächtnis muss man auch das Abklingen der Vorgeschichte abschätzen. Hier wird Paley-Wiener gebraucht.

**Satz (Paley-Wiener, Matrixfassung).** *Ist k ∈ L¹([0,∞), ℂ^{n×n}) und det(I − k̂(λ)) ≠ 0 für alle Re λ ≥ 0, dann liegt die Resolvente ϱ von k in L¹. Für jedes lokal integrierbare g ist v = g + ϱ∗g die einzige lokal integrierbare Lösung von v = g + k∗v.* Fundstelle: Coti Zelati, Ertzbischoff, Gérard-Varet, [arXiv 2512.17649](https://arxiv.org/abs/2512.17649), dort mit K = −k und Resolvente −ϱ. Theorem C.2 gibt die Integrierbarkeit, Theorem C.1 die Lösungsformel für lokal integrierbares g. Beide stehen dort **ohne Beweis**, übernommen aus dem Buch von Gripenberg, Londen, Staffans (1990), das ich nicht gelesen habe.

**Störung.** Weil y* ∈ Ω liegt, gibt es zu jedem δ > 0 und ℓ > 0 beliebig große t0 mit |y − y*| ≤ δ auf [t0−ℓ, t0]. Setze v = y − y*. Für t ≥ t0 ist

```
x − x* = ξ,   ξ_i = −v_i − γ_i ∫_{t0}^t P_i(t−s) v_i(s) ds + h_i(t),
h_i(t) = −A_i(t) − γ_i ∫_0^{t0} P_i(t−s) v_i(s) ds + γ_i y_i* ∫_t^∞ P_i ,
v' = x*(Wv) − (γ + F*) v − F* γ P∗v + f,      f = F* h + ξ·(Wv)   (Produkte je Stadt, Faltung ab t0) .
```

Es ist |h_i(t)| ≤ A_i(t) + γ_iT_iδ + 2γ_i∫_ℓ^∞P_i für t ≥ t0 ≥ ℓ, also beliebig klein für kleines δ, großes ℓ und t0.

**Bedingung.** Die charakteristische Matrix ist Δ(λ) = diag(λ + γ_i + F_i*(1+γ_iP̂_i(λ))) − (x_i*W_ij). Für Re λ ≥ 0 ist Re P̂_i(λ) ≥ 0 nach (2), die Diagonale hat also Beträge ≥ γ_i + F_i* > γ_i. Aus Δ(λ)v̂ = 0, v̂ ≠ 0 folgte in der Stadt mit größtem |v̂_i|/y_i*: (γ_i+F_i*)|v̂_i| ≤ x_i*Σ_jW_ij|v̂_j| ≤ γ_i|v̂_i|. Widerspruch. Also det Δ(λ) ≠ 0 für Re λ ≥ 0.

**Umschreiben.** Sei B = x*W − diag(γ+F*), K = −diag(F*γP) ∈ L¹, e(t) = e^{−t}. Dann ist v = g + k∗v mit g = e v(t0) + e∗f und k = e(B+I) + e∗K ∈ L¹, und I − k̂(λ) = Δ(λ)/(λ+1). Paley-Wiener gibt mit C0 = 1 + ‖ϱ‖_1

```
sup |v| ≤ C0 (|v(t0)| + sup |f|)   auf jedem Intervall [t0,t] .
```

C0 hängt nicht von t0 ab.

**Klein bleibt klein.** Sei V(t) = sup_{[t0,t]}|v| und H = sup_{t≥t0}|h|. Es ist |ξ| ≤ C1V + H und |f| ≤ C2(H + (V+H)V), also V ≤ C3(δ + H + HV + V²), mit C3 ≥ 1 unabhängig von t0, δ, ℓ. Sind δ und H so klein, dass C3H ≤ 1/4 und 4C3²(δ+H) ≤ 1/4, dann folgte aus V(t) = 4C3(δ+H) sofort V(t) ≤ C3(δ+H) + V(t)/2, also V(t) ≤ 2C3(δ+H). Das stetige V, das mit V(t0) ≤ δ beginnt, erreicht den Wert 4C3(δ+H) also nie. Damit ist |y − y*| ≤ 4C3(δ+H) für **alle** t ≥ t0.

**Schluss.** δ + H lässt sich durch Wahl von δ, ℓ und t0 beliebig klein machen. Also y → y*. Dann geht P_i∗y_i → T_iy_i* und x → x*. ∎

**Tempo.** Über das Tempo sagt der Satz nichts. Klingt P langsamer als exponentiell ab, ist kein exponentielles Einpendeln zu erwarten.

## 8. Was sich gegenüber endlichen Mischungen ändert

| Schritt | [S] | hier |
|---|---|---|
| Zustand | endlich viele Anteile | ganze Vorgeschichte, Ω besteht aus Verläufen auf ℝ |
| untere Schranke für y | exponentielles Abklingen | nur Integrierbarkeit von P |
| r ≥ 0, Darstellung von 1/P̂ | Partialbrüche | Lemma von Mao und Tian, Satz von Bernstein |
| Term mit Q | Jensen für Mittelwerte a_j | direkt für jede Verschiebung u, μ darf bei 0 unendliche Masse haben |
| letzter Schritt | Eigenwerte | Paley-Wiener |
| Starts | jeder infizierte | jeder infizierte, bei dem die anfangs Immunen den Schutz irgendwann verlieren |

## 9. Benutzte Sätze

| Satz | Voraussetzung hier erfüllt, weil | Fundstelle, gelesen? |
|---|---|---|
| Lemma 2.1 | (K), nach Umskalieren mit P(0+) | Mao, Tian, im Quelltext gelesen, Beweis nachvollzogen |
| Bernstein-Funktionen: Darstellung, Grenzwerte, e^{−sφ} vollständig monoton | φ = 1/P̂ | Schilling, Song, Vondraček, *Bernstein Functions* (2012), Thm. 3.2 und Cor. 3.9 laut Mao und Tian, nicht selbst gelesen. Lehrbuchwissen |
| Satz von Bernstein | r̂ vollständig monoton | ebenda, Lehrbuchwissen |
| Paley-Wiener | k ∈ L¹, det Δ ≠ 0 | arXiv 2512.17649, Theoreme C.1 und C.2, dort ohne Beweis aus dem Buch von Gripenberg, Londen, Staffans |
| Arzelà-Ascoli, Krylov-Bogoljubow, Perron-Frobenius | Lipschitz-Schranke, Ω kompakt, W irreduzibel | Lehrbuchwissen, nicht nachgeschlagen |

## 10. Angriff (Gleitkomma, nur Hinweis)

Vor dem Ausschreiben des Beweises begonnen, `run_all.sh` erzeugt `results/` neu.

| Programm | Frage | Ergebnis | Kontrolle |
|---|---|---|---|
| `kernel_check.py` | Ist in der diskreten Form des Lemmas (a_n = P(nh)) wirklich jedes c_n ≥ 0, und der Kern r ≥ 0? | 400 Kurven mit stückweise konstantem, nie steigendem Risiko, 400 Kurven exp(−s·t^q) mit 0,2 < q < 0,95 (senkrechter Abfall bei 0): keine Verletzung über Rundungsfehler (10⁻¹⁶) | Risiko steigt einmal um 20 %: 313 von 400 haben ein negatives c_n. Erst sicherer Schutz: 374 von 400 |
| `../schutzkurven-vermutung/stationary.py` | Gilt 5.1 für zufällige periodische Verläufe? | aus der vorigen Runde: 4.000 Verläufe mit stückweise konstantem, nie steigendem Risiko, nie verletzt | `chain3_control.py` dort |
| `delay_networks.py` | Schwingen Netze mit solchen Kurven? Simulation mit echter Verzögerung, je drei Städte, γT von 0,1 bis rund 2.600, y(0) von 10⁻¹³ bis 0,04, Verläufe mit Tälern bis unter 10⁻⁸⁰ | 1.000 Netze mit 4 Stücken und 600 Netze mit 12 Stücken nahe exp(−(t/s)^q), 0,25 < q < 0,9: alle eingependelt (letzter Zehntelabschnitt schwankt um höchstens 2·10⁻⁶ relativ) | erst sicherer Schutz, dann festes Risiko: 40 von 40 schwingen weiter |

**Grenzen dieser Läufe:** `delay_networks.py` misst nur, ob die Schwankung aufhört, nicht den Abstand zu y*. Kein Lauf startet mit infektionsfreien Städten, und keine Kurve hat einen Sprung bei 0.

## 11. Offen und schwache Stellen, für den Prüfer

1. **Gleichung (3)** und ihr Grenzübergang S → ∞, besonders bei unendlicher Masse von μ nahe 0.
2. **7:** Paley-Wiener ist nur als Zitat geprüft, auch die Quelle beweist es nicht.
3. **3:** Anfangsphase mit x_i(0) = 0 und nur anfangs Immunen in einer Stadt.
4. **Offen bleibt** die Vermutung für Kurven mit Re P̂ ≥ 0, für die 1/P̂ keine Bernstein-Funktion ist, etwa zwei Stufen mit anderen gemischt. Zwei Stufen allein erledigt `../immunstufen/SATZ.md`, Satz 1.
5. **Neuheit:** nicht belegt. Eine erneute Suche über alphaXiv nach SIRS-Netzen mit log-konvexer oder allgemeiner Schutzdauer fand keinen solchen Satz. Für eine Stadt ist das Kriterium von Stech und Williams (1981) bekannt, das Original ist weiter nicht zugänglich.
6. Keine Geburten, keine Todesfälle.
