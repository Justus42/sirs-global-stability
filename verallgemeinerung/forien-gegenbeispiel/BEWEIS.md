# Gegenbeispiele zur Vermutung von Forien, Pang, Pardoux und Zotsa-Ngoufack: Beweise

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis plus Rechnung mit strenger Fehlerkontrolle, kein Lean. Eine andere Sitzung hat die erste Fassung (`abf4225`) gegengelesen und die strengen Rechnungen mit eigenen Programmen bestätigt (`../../pruefungen/pr-333.md`, Pull Request 335). Danach kam Beispiel D ohne Unterschiede zwischen den Menschen dazu (Schritt 1D in 5.3). Der Gedanke stammt vom Prüfer, eine dritte Sitzung hat ihn gelesen und keinen Fehler gefunden (Pull Request 337). Kurzfassung in Alltagssprache: `BERICHT.md`.
Quelle der Vermutung: [arXiv 2210.04667v2](https://arxiv.org/abs/2210.04667v2), Conjecture 4.1 und 4.2. Korrigierte Voraussetzungen **K1** und **K2**: `../forien-voraussetzungen/BEWEIS.md` (Pull Request 329). K1 ersetzt in 4.3 die feste Zeit t_δ durch eine zufällige mit endlichem Mittelwert. K2 streicht zusätzlich die Bedingung mit h in 4.4 und verlangt S(0) > 0.

## 1. Beispiele und Aussagen

λ(t) ist die Ansteckungskraft, γ(t) die Empfänglichkeit zur Zeit t nach der Infektion, η das Ende der Infektion, λ̄ = E λ, R0 = ∫λ̄. In allen Beispielen ist **R0 = 2** und γ(∞) = 1.

| | λ(t) | γ(t) | erfüllt |
|---|---|---|---|
| **A** (Justus) | 2 für t < 1, sonst 0 | 1 ab t = 6, vorher 0 | K2 |
| **C_ε**, 0 < ε ≤ 0,03 | c_ε(1_{t<1} + (ε/2)(1 − t/6)) für t < 6, c_ε = 4/(2+3ε) | wie A | K2, und 4.3 im Wortlaut |
| **D** | 2 für t < η, η ~ Exp(1), sonst 0 | 1 ab t = η + 10, vorher 0 | **K1** |
| **B** | c e^(−t) für t < η, η = 10 + Exp(1), c = 2/(1 − e^(−10)/2) | Γ(t − η), Γ(x) = 10s³ − 15s⁴ + 6s⁵ mit s = x/8 auf [0,8], 0 davor, 1 danach | **K1** |

D ist das übliche SIRS-Modell mit exponentieller Ansteckungsdauer und fester Schutzdauer. In B verliert **jeder einzelne** Mensch den Schutz allmählich, Γ ist zweimal stetig differenzierbar.

- **Satz 1 (Instabilität).** In A, B, D und jedem C_ε hat die charakteristische Gleichung genau zwei Lösungen mit Re z ≥ 0. Sie sind einfach, konjugiert, nicht reell und haben Re z > 0. A: 0,0668 ± 0,7030i. D: 0,0189 ± 0,3865i. B: 0,02746 ± 0,30074i.
- **Satz 2 (erlaubte Starts).** In **B, D und C_ε** gibt es Starts, die alle Voraussetzungen von K1 (B, D) oder K2 (C_ε) erfüllen, auch 4.1(iii), und für die (S(t), F(t)) **nicht** gegen das Gleichgewicht (S\*, F\*) läuft. In der unten angegebenen Startmenge 𝒜 ist das sogar der typische Fall in folgendem Sinn: Die Starts, die einlaufen, bilden eine magere Menge (Baire). Das ist ein topologischer Begriff und sagt nichts über Wahrscheinlichkeiten. **Conjecture 4.1 ist also auch mit den Voraussetzungen K1 und K2 falsch.**
- **Satz 3 (A).** Dasselbe gilt in A, wenn am Anfang auch schon Genesene da sein dürfen (Alter seit der Infektion beliebig verteilt auf [0, 6]). Für die engere Startmenge aus 4.1(iii) (Alter höchstens 1) ist es für genau dieses Beispiel **nicht gezeigt**, nur simuliert. C_ε liegt beliebig nahe an A.
- **Satz 4 (Dauerwelle in A).** In A gibt es eine nicht konstante periodische Lösung von (4.10) mit Periode 10,67271 (auf 10⁻⁶ genau) und S, F > 0. **Conjecture 4.2** (nur eine beschränkte positive Lösung auf ganz ℝ) ist also in A falsch, ebenso in B, C_ε, D (Abschnitt 6).

Zusatz: Nach Theorem 4.2(i) der Arbeit und den Sätzen 2 und 3 von `../forien-voraussetzungen/BEWEIS.md` (F geht nicht gegen 0) hat (S, F) auf den Starts aus Satz 2 überhaupt keinen Grenzwert.

**Was davon bekannt ist.** Dass A instabil ist, folgt nach Auskunft des Nachbarauftrags schon aus Diekmann und Montijn 1982 (J. Math. Biol. 14, 117–127), und Wellen in Modellen wie D sind seit Hethcote, Stech und van den Driessche 1981 bekannt. Neuheit wird hier nicht behauptet.

**Warum Satz 2 nicht aus Satz 1 folgt.** Instabil heißt nur, dass *manche* kleine Störungen wachsen. 4.1(iii) erlaubt aber nur Starts, bei denen jeder ganz empfänglich oder gerade infiziert ist. Es könnte sein, dass gerade diese alle einlaufen. Das muss man ausschließen.

## 2. Charakteristische Gleichung

G(a) = E exp(−F\*∫_0^a γ) ist der Anteil, der a Zeiteinheiten nach einer Infektion noch nicht wieder infiziert ist. n = S·F sind die Neuinfektionen. Aus (3.6) der Arbeit folgt n\*∫G = 1, aus der zweiten Gleichung S\* = 1/R0, also F\*∫G = R0 und n\* = F\*/R0. Störungen e^(zt) in 1 = ∫ n(s) E exp(−∫_s^t γ(r−s)F(r)dr) ds und F = λ̄ ∗ n geben

```
χ(z) := Ĝ(z) − (F*/R0) λ̄^(z) M(z) = 0,    M(z) = E ∫_0^∞ G_γ(a) ∫_0^a γ(u) e^(−z(a−u)) du da .        (1)
```

`^` ist die Laplace-Transformation, G_γ(a) = exp(−F\*∫_0^a γ) für die einzelne Kurve. Ist γ = 1_{t≥ζ}, wird daraus

```
(z + F*) χ(z) = 1 + F* (1 − E e^(−zζ))/z − λ̄^(z)/R0 ,      F* = (R0 − 1)/E ζ .                       (2)
```

## 3. Beweis von Satz 1 (`certify_roots.py`, Ballarithmetik)

Alle Funktionen sind reell auf der reellen Achse, Nullstellen kommen also in konjugierten Paaren.

**Außerhalb eines Rechtecks keine Nullstelle.** Für eine nicht steigende Funktion g ≥ 0 und Re z ≥ 0 ist |z ĝ(z)| ≤ 2g(0).
- A, C_ε: Aus (2) folgt |(z+F\*)χ − 1| ≤ (2F\* + 2)/|z| = 7/(3|z|), denn λ̄(0)/R0 ≤ 1. Also keine Nullstelle für |z| ≥ 3.
- D: (1+z)(z+F\*)χ = z + F\* + F\*(1 − e^(−10z))/z mit F\* = 1/11, also keine für |z| ≥ 1.
- B: Mit f̂(z) = E e^(−zη) = e^(−10z)/(1+z), G_0(x) = exp(−F\*∫_0^x Γ) ist Ĝ = (1−f̂)/z + f̂Ĝ_0, und M hängt nicht von η ab, M = ∫e^(−zv)k(v)dv mit k nicht steigend, k(0) = ∫ΓG_0 = 1/F\*. Also |zχ − 1| ≤ 3/|z| + 4c/(R0|z|) < 1 für |z| ≥ 8.

**Im Rechteck genau zwei.** Der Rand von [0,R] × [−R,R] wird in Stücke zerlegt, bis eine Kugel um das Bild jedes Stücks die Null nicht enthält. Die Summe der Winkeländerungen gibt die Anzahl: 2 in A, D und B. Auf dem Rand liegt keine Nullstelle, also auch keine auf der imaginären Achse. Ein kleines Rechteck abseits der reellen Achse enthält genau eine davon, daher sind beide einfach und nicht reell.
Die Integrale in B sind Potenzreihen in z mit abgeschätztem Rest, F\* ist durch Vorzeichenwechsel auf 60 Stellen eingeschlossen.

**C_ε.** Es ist F\* = 1/6 wie in A, und |λ̄_ε^(z) − λ̄_A^(z)|/R0 ≤ ½∫|λ̄_ε − λ̄_A| ≤ 3ε für Re z ≥ 0. Auf dem Rand des Rechtecks von A ist |(z+F\*)χ_A| > 0,09. Nach Rouché bleiben es für ε ≤ 0,03 genau zwei Nullstellen, keine auf dem Rand. Auf der positiven reellen Achse liegt keine: Dort ist λ̄^(z)/R0 < 1, also (2) positiv. Sie sind also ein konjugiertes Paar, beide einfach. ∎

## 4. Das Prinzip: Laufen alle Starts ein, dann gibt es ein Verbot, das nirgends verletzt sein darf

**Rahmen (R).** X ist ein Banachraum, φ_t (t ≥ 0) ein Fluss auf einer konvexen abgeschlossenen Menge M ⊂ X, der auf einer Umgebung jedes Punktes von M in X zweimal stetig differenzierbar fortgesetzt ist. E ∈ M ist ein Ruhepunkt, L_t = Dφ_t(E) eine stark stetige Halbgruppe. X = X_u ⊕ X_s ist invariant zerlegt, X_u ≅ ℂ, L_t wirkt dort als Multiplikation mit e^(z0t), Re z0 > 0, und ‖L_t|X_s‖ → 0 exponentiell. π_u ist die Projektion auf X_u. 𝒜 ist eine konvexe abgeschlossene Teilmenge eines Banachraums, K: 𝒜 → M stetig und affin (Startdaten ↦ Zustand).

**Lemma 1.** *Ist die Menge der μ ∈ 𝒜, für die φ_t(Kμ) → E, nicht mager in 𝒜, dann gibt es μ ∈ 𝒜 mit φ_t(Kμ) → E exponentiell schnell und lineare Funktionale v(t): X → ℂ, t ≥ 0, mit x(t) = φ_t(Kμ) und*
1. *v(s) = v(t) ∘ Dφ_{t−s}(x(s)) für s ≤ t,*
2. *e^(z0t) v(t) → π_u in der Norm für t → ∞, also v(t) ≠ 0 für alle großen t,*
3. *v(0)(Kμ' − Kμ) = 0 für alle μ' ∈ 𝒜.*

*Beweis.* Nimm als Zeitschritt ein festes t_1, so groß, dass T = φ_{t_1} in einer gleichwertigen Norm ‖w‖ = max(‖w_u‖, ‖w_s‖) die Schranken ‖Lw‖ = Λ‖w‖ auf X_u, Λ > 1, und ‖Lw‖ ≤ θ‖w‖ auf X_s, θ < 1, erfüllt. Wähle κ > 0 mit θ + κ < 1 < Λ − κ und eine abgeschlossene Kugel V um E mit ‖DT − L‖ ≤ κ auf V.

*(a) Kegel.* x, y ∈ M mögen mit allen Iterierten in V bleiben, d_j = T^j x − T^j y. Es ist d_{j+1} = Ld_j + R mit ‖R‖ ≤ κ‖d_j‖. Wäre d_j ≠ 0 und ‖d_{j,u}‖ ≥ ‖d_{j,s}‖ für ein j, dann ‖d_{j+1,u}‖ ≥ (Λ−κ)‖d_{j,u}‖ und ‖d_{j+1,s}‖ ≤ (θ+κ)‖d_{j,u}‖ ≤ ‖d_{j+1,u}‖, das wiederholt sich und d wächst unbeschränkt, Widerspruch. Also ist immer ‖d_j‖ = ‖d_{j,s}‖ und ‖d_{j+1}‖ ≤ q‖d_j‖ mit q = θ+κ < 1. Mit y = E: Wer in V bleibt, läuft exponentiell nach E.

*(b) Baire.* A_n = {μ ∈ 𝒜: T^jKμ ∈ V für alle j ≥ n} ist abgeschlossen, und jeder einlaufende Start liegt in einem A_n. Also hat ein A_n innere Punkte. Sei O ⊂ A_n offen in 𝒜 und nicht leer, μ ∈ O, μ' ∈ 𝒜. Für kleines s > 0 ist μ_s = μ + s(μ' − μ) ∈ O, nach (a) also ‖T^jKμ_s − T^jKμ‖ ≤ q^(j−n)‖T^nKμ_s − T^nKμ‖ ≤ C s q^(j−n). Teile durch s und lasse s → 0: w_j = DT^j(Kμ)(Kμ' − Kμ) erfüllt ‖w_j‖ ≤ C q^(j−n) → 0.

*(c) Funktional.* x(t) → E exponentiell nach (a), und DT ist nahe E Lipschitz-stetig. Also ist DT(x(jt_1)) = L + E_j mit Σ‖E_j‖ < ∞. Für w ∈ X und w_j = DT^j(x(0))w folgt ‖w_j‖ ≤ CΛ^j‖w‖, denn ‖L‖ = Λ. Damit ist ‖L_u^(−j−1)π_u w_{j+1} − L_u^(−j)π_u w_j‖ ≤ C‖E_j‖‖w‖ summierbar. Der Grenzwert v(0)w = lim L_u^(−j)π_u w_j existiert. Dasselbe ab x(t) gestartet gibt ℓ_t, und v(t) = e^(−z0t)ℓ_t. (1) folgt aus der Kettenregel und π_uDφ_t(x(jt_1)) = e^(z0t)π_u + o(1). ‖ℓ_t − π_u‖ ist durch die Restsumme der ‖E_j‖ beschränkt, das gibt (2). (3) folgt aus (b), weil dort w_j → 0. ∎

**So wird das benutzt.** v(t) misst, wie stark ein einzelner Mensch in einem bestimmten Zustand die wachsende Welle auf Dauer anstößt. (3) sagt: Kein erlaubter Tausch am Anfang stößt sie an. Unten folgt daraus v(t) = 0 für alle großen t, im Widerspruch zu (2). Also ist die Menge der einlaufenden Starts mager. 𝒜 ist ein vollständiger metrischer Raum, nach Baire gibt es dann Starts, die nicht einlaufen.

## 5. Beweis von Satz 2 und 3

### 5.1 Beispiele B und D: Zustand und Rahmen

Ort eines Menschen: x = Zeit seit der Genesung, vor der Genesung negativ (−x ist die restliche Infektionsdauer). b = 8, κ = 1 in B. b = 10, κ = 0, c = 2, Γ = 0 auf [0, b) in D. f ist die Dichte von η. ρ(t,x), x < b, ist die Dichte der Menschen am Ort x, ψ(t,x), x < 0, die Dichte ihrer Ansteckungskraft, P = 1 − ∫ρ der Anteil der ganz Empfänglichen (nie infiziert oder x ≥ b).

```
ρ_t + ρ_x = −Γ F ρ + n f(−x),     ψ_t + ψ_x = −κψ + c n f(−x)  (x < 0),
F = ∫ψ dx,    S = P + ∫_0^b Γρ dx,    n = S F .                                                        (3)
```

Γ = 0 und f = 0 sind für x < 0 beziehungsweise x > 0 mitgemeint.

X = {(ρ, ψ)} mit der L¹-Norm und Gewicht e^(|x|/2) für x < 0, 1 für x ≥ 0. M: ρ, ψ ≥ 0, ∫ρ ≤ 1, ψ ≤ cρ. Links in (3) steht eine Verschiebungshalbgruppe, rechts ein Polynom in (ρ, ψ), das X stetig in X abbildet (∫e^(w/2)f(w)dw < ∞). Also gibt es einen Fluss, er ist beliebig oft differenzierbar, und auf M bleibt alles beschränkt. Integriert man längs x − t, kommen (3.5) und (3.6) der Arbeit heraus, deren Lösung eindeutig ist (Theorem 3.1).

*Zerlegung.* Die Linearisierung in E ist die Verschiebung mit Verlust ΓF\*, deren Halbgruppe durch Ce^(−t/2) beschränkt ist, plus ein Operator vom Rang 2 (Störungen von F und n). Also besteht das Spektrum in Re z > −1/2 aus Eigenwerten endlicher Vielfachheit, in jeder Halbebene Re z ≥ −1/2 + δ endlich viele, und die wesentliche Wachstumsrate ist ≤ −1/2. Die Eigenwerte sind mit Vielfachheit die Nullstellen von

```
Δ(z) = 1 − F*σ_2 − λ̄^(z)(S* + F*σ_1) = (z + F*) χ(z) .
```

σ_2 und σ_1 sind dabei die Wirkung einer Neuinfektion und einer Erhöhung von F auf S. *Nachrechnen:* σ_2 = −E∫(1−γ)G_γe^(−za)da, also mit G_γ' = −γF\*G_γ: 1 − F\*σ_2 = 1 + F\*Ĝ + ∫G'e^(−za) = (z+F\*)Ĝ. Ferner σ_1 = n\*E∫(1−γ(a))G_γ(a)∫_0^aγ(u)e^(−z(a−u))du da = n\*(M − E∫∫γ(a)γ(u)G_γ(a)e^(−z(a−u))), und F\*∫_u^∞γ(a)G_γ(a)e^(−z(a−u))da = G_γ(u) − z∫_u^∞G_γ(a)e^(−z(a−u))da, also F\*σ_1 = n\*(z+F\*)M − n\*E∫γG_γ = n\*(z+F\*)M − S\*.

Nach Satz 1 ist also (R) erfüllt, mit z0 aus Satz 1.

### 5.2 Erlaubte Starts

𝒜 besteht aus allen Dichten n_0(η, ξ) = I_0·p(η, ξ), 0 < ξ < η, mit

- I_0 ∈ [1/4, 3/4] (Anteil der anfangs Infizierten), alle übrigen sind ganz empfänglich,
- p = ½p_ref + ½p', p' ≥ 0, und p' hat f als Randverteilung in η. p_ref: η nach f, ξ gleichverteilt auf (0, min(1,η)).

Das ist genau 4.1(iii): (λ, γ, η) hat das Gesetz der Arbeit, ξ ≤ η darf beliebig davon abhängen. 𝒜 ist konvex und abgeschlossen in L¹.

**Alle Voraussetzungen von K1 sind erfüllt.** 2.1: λ ≤ c, und sup{λ>0} = η ≤ inf{γ>0}. 4.1: klar. 4.2, 4.3′: t_δ = η + b, E t_δ < ∞. 4.4 für λ̄: In D ist λ̄(t) = 2e^(−t), in B λ̄(t) = c e^(−t)P(η>t), jeweils λ̄(s+t) ≥ e^(−2s)λ̄(t). 4.4 für λ̄₀: Stetig, weil ξ eine Dichte hat. Ferner λ̄₀(t) ≤ λ̄(t), denn t + ξ < η erzwingt η > t und e^(−κξ) ≤ 1. Umgekehrt λ̄₀(t) ≥ ½e^(−2)λ̄(t) wegen des Anteils p_ref. Also λ̄₀(s+t) ≥ h_0(s)λ̄₀(t) mit h_0(0) = 1, h_0(s) = ½e^(−2−2s) für s > 0. F(0) > 0, S(0) ≥ 1/4, R0 = 2 > 1.

K ordnet n_0 den Zustand zu: Ein Mensch mit Dauer η und Alter ξ sitzt bei x = −w, w = η − ξ, mit Ansteckungskraft ce^(−κξ). K ist linear. Stetig ist es, weil das Gewicht e^(w/2) ≤ e^(η/2) ist und die Randverteilung in η feststeht.

Läuft (S, F) → (S\*, F\*), dann auch der Zustand nach E in X: ρ(t, −w) ist ein verschobener Rest, dessen Norm wie e^(−t/2) abklingt, plus ∫_0^t n(t−s)f(w+s)ds, entsprechend für ψ und für x > 0.

### 5.3 Der Widerspruch

Angenommen, die einlaufenden Starts sind nicht mager. Nimm μ und v aus Lemma 1. Schreibe

```
v(t)(r, q) = ∫ p(t,x) r(x) dx + ∫_{x<0} g(t,x) q(x) dx .
```

p und g sind Bewertungen eines Menschen am Ort x, verglichen mit einem ganz Empfänglichen (P = 1 − ∫ρ ist eliminiert, der hat also die Bewertung 0). Setze

```
u(t) = ∫ f(w) [ p(t,−w) + c g(t,−w) ] dw          (ein frisch Infizierter),
D(t) = S(t) u(t) − ∫_0^b Γ(x) ρ(t,x) p(t,x) dx     (Wirkung von etwas mehr Ansteckungsgefahr F).
```

u und D sind stetig in t nach (1) in Lemma 1. Aus (1) und der linearisierten Gleichung (3), längs des Weges eines Menschen:

```
g(t,−w) = ∫_0^w e^(−κs) D(t+s) ds,                                                                     (4)
π(s) = p(s, x+s):   π' = F u  solange x+s < 0,   π' = F [Γπ + (1−Γ)u]  auf [0,b),   π = 0 bei x+s = b.  (5)
```

*Begründung von (5):* Ein Mensch bei x ≥ 0 wird mit Rate ΓF neu infiziert und fehlt gegenüber einem ganz Empfänglichen mit Rate (1−Γ)F als Neuinfizierter. Also ist −π' = −ΓFπ − (1−Γ)Fu. Die Lösungen von (4) und (5) sind stetig in w und t. *Randwert bei b:* Dort wird man ganz empfänglich.

**Schritt 1.** Nach (3) in Lemma 1 ist ∫n_0(η,ξ)H(η,ξ) auf 𝒜 konstant, H = p(0,−w) + ce^(−κξ)g(0,−w), w = η − ξ. Ändert man nur I_0, folgt ∫pH = 0 für jedes zugelassene p. Verschiebt man in p' die Masse bei festem η, folgt: H hängt für fast jedes η nicht von ξ ab, H = h(η), und E h = 0. Für w → 0 geht g(0,−w) → 0 nach (4), also h(η) = p(0,0) für fast alle η. Das ist dieselbe Zahl für alle, also 0. Damit ist für fast alle η und alle 0 ≤ w < η

```
p(0,−w) + c e^(−κ(η−w)) g(0,−w) = 0 .                                                                  (V)
```

η ist unbeschränkt, also gilt (V) für jedes w ≥ 0 mit passenden η.

**Schritt 1D: Beispiel D ist damit fertig.** Hier ist κ = 0, c = 2, Γ = 0 auf [0,b), also D = Su, und (V) heißt p(0,−w) + 2g(0,−w) = 0 für alle w ≥ 0. Ein Mensch, der am Anfang die Restdauer t + w hat, hat zur Zeit t die Restdauer w. Nach (4) und (5) ist

```
p(0,−(t+w)) = p(t,−w) − ∫_0^t F u ds,      g(0,−(t+w)) = g(t,−w) + ∫_0^t S u ds .
```

Einsetzen in (V) gibt p(t,−w) + 2g(t,−w) = ∫_0^t (F − 2S)u ds für alle t, w ≥ 0. Rechts steht kein w. Mittelt man links mit f(w), entsteht genau u(t). Also u(t) = ∫_0^t(F − 2S)u ds, nach Gronwall u ≡ 0. Dann ist D ≡ 0, nach (4) g ≡ 0, nach (5) p ≡ 0, also v ≡ 0. Das widerspricht (2) in Lemma 1. ∎ (D)

In Worten: Ein frisch Infizierter ist in derselben Lage wie jemand, der schon am Anfang infiziert war und noch gleich lange ansteckend ist. Der Tausch gegen einen solchen Menschen darf nach (V) nichts bewirken.

*Herkunft.* Dieser Schluss ist ein Vorschlag des Prüfers (`../../pruefungen/pr-333.md`, Abschnitt 4), vom Verfasser aus (4), (5) und (V) selbst nachgerechnet.
*Gegengelesene ältere Fassung (D′).* In `abf4225` war λ = 2U für t < η, U = 1/2 oder 3/2 mit gleicher Wahrscheinlichkeit, unabhängig von η. Dort gilt (V) mit 2U statt 2 für beide Werte von U, also p(0,−w) = g(0,−w) = 0 und sofort D ≡ 0, u ≡ 0. D′ bleibt damit unabhängig von Schritt 1D ein Gegenbeispiel unter K1.

**Ab hier Beispiel B.** Zu jedem w gibt es zwei verschiedene η > w, also zwei verschiedene Faktoren e^(−κη) in (V). Damit sind beide Summanden 0: p(0,−w) = 0 und g(0,−w) = 0 für alle w ≥ 0.

**Schritt 2: D ≡ 0 auf [0,∞).** Das ist (4) mit g(0,−w) = 0 für alle w.

**Schritt 3: u ≡ 0 auf [0,∞).** Sei Y(t) = ∫_0^t F u. Aus (5) und p(0,−w) = 0 folgt p(w, 0) = Y(w): So viel ist wert, wer zur Zeit w genest. Setze für ihn zur Zeit t ≥ w p(t, t−w) = Y(t) + σ. Nach (5) ist σ = 0 bei t = w und σ' = FΓ·(σ + Y − u). Also ist |σ(t)| ≤ C_T ∫_0^t|u| auf [0,T]. Am Anfang ist niemand genesen, also ρ(t,x) = 0 für x > t. In D(t) = 0 kommen deshalb nur solche Menschen vor:

```
S(t) u(t) = ∫_0^{min(t,b)} Γ(x) ρ(t,x) [Y(t) + σ] dx ,     also  S(t)|u(t)| ≤ C_T ∫_0^t |u| .
```

S(t) ≥ P(t) ≥ P(0)exp(−∫_0^tF) > 0. Nach Gronwall ist u ≡ 0.

**Schritt 4.** Also Y ≡ 0 und σ ≡ 0. Für t ≥ b ist p(t,x) = 0 auf [0,b), denn wer dort ist, genas zur Zeit t − x ≥ 0. Nach (5) ist p(t,−w) = p(t+w,0) − ∫Fu = 0, und g = 0 nach (4). Also v(t) = 0 für alle t ≥ b. Das widerspricht (2) in Lemma 1. ∎ (B)

### 5.4 Beispiele C_ε und A

Zustand: m(t,a), Dichte der Menschen, die vor der Zeit a ∈ [0,6) infiziert wurden. X = L¹(0,6), m_t + m_a = 0, m(t,0) = n = SF, S = 1 − ∫m, F = ∫λm. n löst eine Volterra-Gleichung mit quadratischer rechter Seite, der Fluss ist also glatt. M: m ≥ 0, ∫m ≤ 1. *Zerlegung:* Für t ≥ 6 ist die linearisierte Lösung m(t,a) = n_1(t−a), n_1(t) = ∫_0^6(S\*λ(a) − F\*)n_1(t−a)da. Der Kern ist von beschränkter Variation, also ist n_1 dort gleichgradig stetig und L_t für t ≥ 12 kompakt. Die Eigenwerte sind mit Vielfachheit die Nullstellen von (2). Nach Satz 1 gilt (R).

**Starts.** 𝒜 = {m ∈ L¹(0,6): m ≥ 0, 1/4 ≤ ∫m ≤ 3/4}, der Rest ist ganz empfänglich, K = Identität. In C_ε ist η = 6. Das ist also 4.1(iii) mit ξ ~ m/∫m. λ̄₀ ist stetig, weil ξ eine Dichte hat, S(0) ≥ 1/4, F(0) > 0. **K2 ist erfüllt**, und t_δ = 6 ist sogar deterministisch. 4.4 mit h > 0 gilt nicht, das kann bei beschränkter Dauer nie gelten. In A ist η = 1, 𝒜 enthält dort auch Genesene.

**Widerspruch.** v(t)(r) = ∫p(t,a)r(a)da, u(t) = p(t,0). Wie oben

```
p(t,a) = ∫_0^{6−a} [ λ(a+s) S(t+s) − F(t+s) ] u(t+s) ds .                                              (6)
```

Auf 𝒜 ist ∫m'p(0,·) konstant, auch wenn man m' streckt, also 0. Damit ist p(0,a) = 0 für alle a. Mit Λ(y) = λ(6−y), w = 6 − a heißt das

```
∫_0^w F u ds = ∫_0^w Λ(w−s) S u ds      für 0 ≤ w ≤ 6 .                                                 (7)
```

Λ(0) = 0, und Λ ist auf [0,5) linear (in A null). F > 0 auf [0,∞): Verschwindet F einmal, dann ist in A n = 0 fast überall in der Zeiteinheit davor (in C_ε sogar m = 0) und F bleibt für immer 0, der Start liefe nicht nach E. Ist u = 0 auf [0,w_0], dann gibt Ableiten von (7) auf [w_0, w_0+4]: F(w)u(w) = ∫_{w_0}^w Λ'(w−s)S u ds, nach Gronwall u = 0 auch dort. Also u = 0 auf [0,6]. Wer zur Zeit 6 das Alter a hat, wurde zur Zeit 6 − a mit Bewertung u = 0 infiziert, und nach (6) ändert sie sich danach nicht. Also v(6) = 0. Damit gilt (7) ab der Zeit 6 wieder, und v(6k) = 0 für alle k. Widerspruch zu (2) in Lemma 1. ∎

**Warum das für A mit Alter höchstens 1 nicht geht.** Dann weiß man p(0,a) = 0 nur für a ≤ 1, und (7) gilt nur für w ≥ 5 in veränderter Form. Der Schluss auf u = 0 bricht. Siehe `../../versuche/forien-gegenbeispiel.md`.

## 6. Beweis von Satz 4 und Conjecture 4.2

**A: Dauerwelle** (`periodic_wave.py`, Ballarithmetik). Gesucht ist n mit Periode 2π/ω, n = S·F, S = 1 − ∫_{t−6}^t n, F = 2∫_{t−1}^t n. In Fourierkoeffizienten c ∈ ℓ¹(ℤ) ist das c = N_ω(c), N_ω(c) = (e_0 − P_6c) ∗ 2P_1c, (P_Lc)_k = c_k∫_0^Le^(−ikωs)ds.
- *Hilfsgröße.* G_ω(ζ, c) = (c_1 − c_{−1}, c − N_ω(c) − ζv) mit festem endlichem v. Die erste Gleichung legt die Verschiebung in der Zeit fest. ω ist hier Parameter, nicht Unbekannte.
- *Kontraktion.* Mit einer Näherungsinversen A (Matrix für |k| ≤ 32, sonst Identität) prüft das Programm Y + Z_1r + Z_2r²/2 < r und Z_1 + Z_2r < 1 mit Y ≥ ‖AG‖, Z_1 ≥ ‖I − A DG‖, Z_2 = 24‖A‖. 24 ist eine Schranke für D²N, denn ‖P_6‖ ≤ 6 und ‖2P_1‖ ≤ 2. Spalten mit |k| ≤ 64 sind einzeln gerechnet, für die übrigen ist die Norm höchstens 2(‖F‖ + 2‖S‖)/(65ω). Das gelingt gleichmäßig für alle ω in einem Intervall der halben Breite 10⁻⁹. Es gibt dort zu jedem ω genau eine Nullstelle (ζ(ω), c(ω)) in der Kugel, stetig in ω, und wegen der Eindeutigkeit symmetrisch (c_{−k} = konj c_k, ζ reell).
- *Vorzeichenwechsel.* An den Enden des Intervalls ist ζ = +9,78·10⁻¹⁰ und −9,78·10⁻¹⁰ mit Fehler unter 2·10⁻¹⁴. Also ist ζ(ω) = 0 für ein ω dazwischen.
- *Positiv und nicht konstant.* |c_1| ≥ 0,0596. S liegt zwischen 0,217 und 0,959, F zwischen 0,001 und 0,599.

Aus S' = n(t−6) − SF, S beschränkt und ∫F = ∞ folgt S(t) = ∫_{−∞}^{t−6} n(s)exp(−∫_{s+6}^tF)ds. Das ist mit S = 1 − ∫_{t−6}^tn die zweite Gleichung in (4.10), die erste ist F = 2∫_{t−1}^tn. (S, F) ist also eine Lösung von (4.10) auf ganz ℝ, neben der konstanten. ∎

**B, C_ε, D.** Nach Satz 1 und dem Standardsatz über instabile Mannigfaltigkeiten (φ_{t_1} ist glatt, das Spektrum trifft den Einheitskreis nicht) gibt es einen nicht konstanten Verlauf auf (−∞, 0], der für t → −∞ aus E kommt. Nahe E sind S, F und n positiv, also auch ρ, ψ und m, die nur von der Vergangenheit von n abhängen. Der Verlauf setzt sich für t > 0 in M fort. S und F bleiben positiv. Die zweite Gleichung in (4.10) gilt, weil von t → −∞ kein Rest bleibt: P ist beschränkt, P' = Zufluss bei b − FP, und F liegt für t → −∞ nahe F\* > 0, also ist P das Integral über alle früheren Infektionen (in C_ε ebenso mit S). Das ist eine zweite beschränkte positive Lösung von (4.10). ∎

## 7. Was streng ist und was nicht

- Satz 1 und die Dauerwelle in Satz 4 sind von zwei unabhängig geschriebenen Programmen mit strenger Fehlerkontrolle bestätigt (hier und `../../pruefungen/code/pr-333/`). Beide stammen vom selben KI-Modell.
- Satz 2 und 3 sind Handbeweise, gegengelesen, aber nicht in Lean.
- **Der übliche Start in D ist nicht erfasst.** Schritt 1 verschiebt ξ bei festem η, braucht also Starts, bei denen ξ von η abhängen darf. Ist ξ = 0 für alle und nur I(0) wählbar, folgt aus (3) in Lemma 1 nur u(0) = 0 statt (V). Für diese Starts gibt es nur Simulationen.
- Der Beweis nennt keinen einzelnen Start, der nicht einläuft. Er zeigt, dass es ihn gibt und dass die einlaufenden Starts eine magere Menge bilden.
- Dass die Verläufe in B und D auf eine Dauerwelle zulaufen, ist nur simuliert (`simulate.py`).
