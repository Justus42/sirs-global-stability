# Für welche Schutzverläufe pendelt sich jeder Verlauf ein? Herleitungen

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweise, kein Lean. Von einer anderen Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-332.md`), deren Befunde sind hier eingearbeitet. Am 27.12.2026 sind nach der Gegenlese durch ein fremdes Modell (`../../pruefungen/gegenlesen-antigravity-sirs-satz.md`) Beweisschritte in Abschnitt 4, im letzten Schritt von Abschnitt 5 und bei „Sichere Schutzphase“ in Abschnitt 6 ausgeschrieben (gelesen in `../../pruefungen/pr-378.md`). Die Aussagen sind nicht erweitert, die Startbedingungen stehen jetzt ausdrücklich da (Abschnitt 4, „Start“). Von keinem Mathematiker gelesen. Kurzfassung und Empfehlung: `BERICHT.md`.
[F] = Forien, Pang, Pardoux, Zotsa-Ngoufack, [arXiv 2210.04667v2](https://arxiv.org/abs/2210.04667v2), Quelltext gelesen. [V] = `../forien-voraussetzungen/` (Pull Request 329, Prüfberichte 330 und 331). [K] = `../schutzkurven-logkonvex/SATZ.md`, [P] = `../schutzkurven-spaet/SATZ.md`, [S] = `../schutzkurven-vermutung/SATZ.md`, [G] = `../forien-gegenbeispiel/` (Pull Request 333).

## 1. Modell

Nach jeder Ansteckung zieht ein Mensch neu ein Paar (λ, γ): λ(a) ist seine Ansteckungskraft, γ(a) ∈ [0,1] seine Empfänglichkeit, a die Zeit seit der Ansteckung. γ fällt nie, und die Ansteckung endet, bevor die Empfänglichkeit beginnt. λ̄ = E λ, R0 = ∫λ̄. Voraussetzungen im Übrigen in der Fassung K2 aus [V] (sie enthält K1, wenn S(0) > 0), γ* = 1.

F(t) ist die Ansteckungskraft in der Bevölkerung, S(t) die mittlere Empfänglichkeit, **J = S·F die Neuansteckungen je Zeit**. Nach langer Zeit gilt (Gleichung (eq:y) in [F])

```
F(t) = ∫_0^∞ λ̄(u) J(t−u) du ,      1 = ∫_0^∞ E[exp(−∫_0^a γ(b) F(t−a+b) db)] J(t−a) da .          (1)
```

**Ganz-oder-gar-nicht** heißt: γ(a) = 1 für a ≥ ζ, sonst 0. ζ ist die Zeit von der Ansteckung bis zur Rückkehr der Empfänglichkeit, **die ansteckende Zeit zählt mit**. Mit P(t) = P(ζ > t), T = E ζ < ∞ und P̂(z) = ∫P(t)e^{−zt}dt wird aus der zweiten Gleichung

```
S = 1 − P∗J .                                                                                      (2)
```

Zulässig ist λ̄ genau dann, wenn λ̄ ≤ c·P für ein c (setze λ(t) = 1_{ζ>t} λ̄(t)/P(t)). Gleichgewicht: S* = 1/R0, F* = (R0−1)/T.

**Netz.** F_i = Σ_j λ̄_ij ∗ J_j, J_i = S_iF_i, S_i = 1 − P_i∗J_i, mit beliebigen λ̄_ij ≥ 0 (beschränkt, integrierbar, von beschränkter Variation), R_ij = ∫λ̄_ij irreduzibel, R0 = Spektralradius von (R_ij).

**Lokal stabil** heißt wie in [P], Folgerung 2a: Liegt die ganze Vorgeschichte nahe am Gleichgewicht, bleibt der Verlauf nahe und läuft hinein. **Instabil** heißt hier nur: Die charakteristische Gleichung hat eine Nullstelle mit positivem Realteil. Dass dann auch ein nach 4.1(iii) in [F] erlaubter Start nicht einläuft, ist eine eigene Aussage. Bewiesen (von Hand) ist sie nur in [G] für die dortigen Beispiele B, C und D, nicht für A.

## 2. Aussagen

| | Aussage | Status |
|---|---|---|
| **Satz 1** | Ganz-oder-gar-nicht, und das Risiko, den Schutz zu verlieren, steigt nie mit der Zeit seit der Ansteckung (P log-konvex; allgemeiner: 1/P̂ ist eine Bernstein-Funktion). Dann läuft für **jeden** zulässigen Verlauf der Ansteckungskraft, jedes R0 > 1 und jedes Netz jeder Start mit Infektion (genau: Abschnitt 4, „Start“) ins Gleichgewicht | behauptet |
| **Satz 2** | ζ = I + D, I exponentiell mit Rate c, D unabhängig davon mit nie steigendem Risiko oder aus zwei Schutzzuständen ([P]), und e^{ct}λ̄(t) fällt nie. Dann dasselbe | behauptet, folgt aus [K] und [P] |
| **Satz 3** | **Notwendig:** Ist Re P̂(iω) < 0 für ein ω, gibt es ein zulässiges λ̄ und ein R0 > 1, bei denen das Gleichgewicht instabil ist. Zulässig im Sinn von K2, λ̄ hat dort beschränkten Träger | behauptet |
| **Satz 4** | Ist Re P̂(iω) ≥ 0 für alle ω, ist das Gleichgewicht für **jedes** zulässige λ̄ und jedes R0 > 1 lokal stabil, auch im Netz | behauptet |
| **Satz 5** | Eine Bevölkerung, λ̄(t) = βe^{−ct}: Ist Re P̂(iω) ≥ 0 für alle ω, läuft jeder Start mit Infektion ins Gleichgewicht. Verletzt P die Bedingung und ist e^{−ct} ≤ C·P für alle großen c, gibt es β, c mit instabilem Gleichgewicht. Für kleine Störungen ist die Grenze hier also genau | behauptet, im Kern Stech und Williams 1981 |
| Satz 6 | Ist Re P̂ ≥ 0, liegt bei einer Bevölkerung für jedes λ̄ der Mittelwert von F auf Dauer **nie über** F*. Wellen erhöhen die mittlere Zahl der Ansteckungen dann nicht | behauptet |
| Beispiel 7 | Exakt gerechnet, jenseits der Grenze: ζ gammaverteilt mit Form 3 (Mittel 3), λ̄(t) = 330 e^{−300t}, R0 = 11/10. Zwei Nullstellen rechts der Achse, etwa 0,00827 ± 3,196i | behauptet, ein Programm |

**Vermutung A** (ganz-oder-gar-nicht). *Für eine Verteilung von ζ mit E ζ < ∞ sind gleichwertig: (a) für jedes zulässige λ̄ und jedes R0 > 1 läuft jeder Start mit Infektion ins Gleichgewicht, (b) Re P̂(iω) = ∫P(t)cos(ωt)dt ≥ 0 für alle ω.*
**Nachtrag Runde 16:** (b) ⇒ (a) gilt nicht mehr, wenn man beliebige Anfangszustände zulässt, also auch schon Genesene und noch Geschützte (behauptet, `../schutzverlauf-ungleichung/SATZ.md`). Für die hier gemeinten Starts (Fassung K2, 4.1(iii)) ist sie offen. Für das gewöhnliche SIRS und Gammaverteilungen mit Form 1 bis 2 ist (b) ⇒ (a) von Hand gezeigt, für beide Arten von Starts (Status behauptet, `../schutzverlauf-sirs/SATZ.md`). Das Folgende ist der Stand davor.
**(b) ⇒ (a)** ist von Hand bewiesen, wenn das Risiko nie steigt (Satz 1). **Offen** sind die Verläufe dazwischen, etwa Gammaverteilungen mit Form k mit 1 < k ≤ 2 (Form ≤ 1: Satz 1, Form > 2: Satz 3) und das gewöhnliche SIRS (ζ Summe zweier Exponentialzeiten), wenn λ̄ nicht unter Satz 2 fällt. Dafür genügt eine einzige Ungleichung über P, siehe 6.
**(a) ⇒ (b)** ist nur für kleine Störungen gezeigt: Verletzt P (b), ist das Gleichgewicht für ein λ̄ instabil (Satz 3). Dass dann auch ein erlaubter Start nicht einläuft, ist allgemein **offen**. Der naheliegende Weg ist das Verfahren aus [G], Abschnitt 4 und 5.

**Vermutung B** (allmählich). *Erst eine Schutzphase, deren Risiko zu enden nie steigt, danach steigt die Empfänglichkeit bei jedem Menschen konkav, also am Anfang am schnellsten: dann gilt (a) ebenso.* Nur gerechnet, siehe 7.

## 3. Bezeichnungen für die Beweise

⟨·⟩ ist der Erwartungswert unter einem invarianten Wahrscheinlichkeitsmaß auf der Menge Ω der Grenzverläufe (Verläufe auf ganz ℝ, die (1) erfüllen). ⟨H'⟩ = 0 für beschränktes, stetig differenzierbares H, und ⟨f(t−u)⟩ = ⟨f(t)⟩.

**Grundsatz.** Für jedes F = λ̄∗J ist

```
⟨F⟩ = R0⟨J⟩ ,     ⟨ln F⟩ ≥ ln R0 + ⟨ln J⟩ ,     also   ⟨ln S⟩ = ⟨ln J⟩ − ⟨ln F⟩ ≤ −ln R0 .              (3)
```

Das ist Jensen mit dem Wahrscheinlichkeitsmaß λ̄(u)du/R0. **Der Verlauf der Ansteckungskraft kommt nur hier vor.** Alles Weitere ist eine Aussage über den Schutzverlauf allein.

## 4. Dauerhafte Infektion, Kompaktheit

Für eine Stadt, danach das Netz. P sei nicht wachsend und integrierbar, λ̄ von beschränkter Variation mit ∫λ̄ > 0. Dann ist λ̄ an einer Stetigkeitsstelle positiv, also λ̄ > 0 auf einem Intervall (b, b+c).

**Start.** Mit Anfangstermen heißt das Modell für t ≥ 0

```
F(t) = F₀(t) + ∫_0^t λ̄(u)J(t−u)du ,      S(t) = 1 − S₀(t) − ∫_0^t P(u)J(t−u)du .
```

S₀(t) ist der Anteil derer, die am Anfang nicht empfänglich waren und es zur Zeit t immer noch nicht sind, F₀ ihre Ansteckungskraft. Vorausgesetzt ist: S₀ → 0, F₀ ist beschränkt und F₀ → 0, S(0) > 0, F(0) > 0 und F₀ ist bei 0 rechtsstetig. In K2 ist das erfüllt: Jeder wird nach endlicher Zeit wieder empfänglich, also S₀ → 0. Bis dahin ist seine Ansteckungskraft höchstens λ_*, also F₀ ≤ λ_*S₀. Und F₀ ist dort stetig. Sind am Anfang auch schon Genesene und noch Geschützte da, gelten die ersten beiden Punkte aus demselben Grund, die Rechtsstetigkeit bei 0 ist dann eine Voraussetzung. Ohne sie genügt F(0) > 0 nicht: Eine Ansteckungskraft nur im Augenblick 0 steckt niemanden an. Der Beweis benutzt von F(0) > 0 nur, dass F nicht fast überall null ist.

**Kompakt.** J ≤ F ≤ λ_* bei einer Stadt (im Netz siehe unten). S = 1 − P∗J ist Lipschitz-stetig bis auf Anfangsterme, F = λ̄∗J gleichgradig stetig, weil Verschieben in L¹ stetig ist. Also ist Ω nicht leer, kompakt, invariant.

**(i) S > 0 auf ganz Ω.** Es ist S' = ρ − FS mit ρ(t) = ∫J(t−u)P(ζ ∈ du) ≥ 0. Ist F ≤ C, dann ist S' ≥ −CS, also S(t) ≥ S(s)e^{−C(t−s)} für s < t. Wäre S(t) = 0, dann also S = 0 auf (−∞, t]. Dort ist dann J = SF = 0, und (2) gibt S(t) = 1. Widerspruch.

**(ii) Ist F(t) = 0 für einen Grenzverlauf und ein t, dann ist F = 0 überall.** Aus F(t) = 0 folgt J = 0 auf (t−b−c, t−b), nach (i) also F = 0 dort. Wiederholt: J = 0 auf (t−n(b+c), t−nb) für jedes n. Diese Intervalle überlappen sich für große n und decken eine ganze Halbachse (−∞, −m). Von dort aus ist F = λ̄∗(SF) eine lineare Volterra-Gleichung ohne Anfangsterm, also F = 0.

**(iii) Wachstum bei kleinem F.** Wähle ε, A, s > 0 mit (1−ε)∫_0^A λ̄(a)e^{−sa}da = 1 (möglich wegen R0 > 1). Sei w(u) = (1−ε)∫_u^A λ̄(a)e^{−s(a−u)}da und E(t) = ∫_0^A F(t−u)w(u)du. Mit w(0) = 1, w(A) = 0 und w' = sw − (1−ε)λ̄ folgt

```
E' = F − (1−ε)∫_0^A λ̄(u)F(t−u)du + sE ≥ sE ,   sobald S ≥ 1−ε auf [t−A, t],
```

denn dann ist F ≥ λ̄∗J ≥ (1−ε)∫_0^Aλ̄F(t−u)du. Wann ist S ≥ 1−ε? Sei J ≤ C, L₀ so groß, dass C∫_{L₀}^∞P ≤ ε/3 ist, und δ0 = ε/(3T). Ist F ≤ δ0 auf [t−L₀−A, t] und S₀ ≤ ε/3 auf [t−A, t], dann ist dort wegen J ≤ F

```
1 − S ≤ S₀ + δ0·∫_0^{L₀}P + C∫_{L₀}^∞P ≤ ε .
```

Auf Ω ist S₀ = 0. Die Netzfassung von (ii) und (iii) steht unten.

**(iv) lim inf F_i > 0 in jeder Stadt.** Sei M(t) = max_i F_i(t), bei einer Stadt also M = F.

*F wird und bleibt positiv.* Wer anfangs empfänglich ist, bleibt es bis zur Zeit t mindestens mit Wahrscheinlichkeit e^{−∫F}, also S_i(t) ≥ S_i(0)e^{−Ct} > 0. Ein F_j ist auf einer Menge B mit positivem Maß positiv, dort ist J_j > 0. Ist t₁ ein Dichtepunkt von B und λ̄_ij > 0 auf (b, b+c), dann ist F_i > 0 auf (t₁+b, t₁+b+c). Von da an geht es wie in (ii), nur vorwärts: Längs der Wege im Netz und wiederholter Kreise (bei einer Stadt: durch Wiederholen) überdecken die Intervalle in jeder Stadt eine Halbachse. Also sind alle F_i zu allen großen Zeiten positiv, und damit auch E.

*lim sup M ≥ δ0.* Sonst wäre M ≤ δ0 ab einer Zeit, nach (iii) also E' ≥ sE ab einer Zeit, und E > 0 wüchse exponentiell. F ist aber beschränkt.

*Annahme: F_i(t_k) → 0 für eine Stadt i und t_k → ∞.* Jede Teilfolge der verschobenen Verläufe F(t_k + ·) hat eine weitere, die lokal gleichmäßig gegen einen Grenzverlauf geht. Er hat F_i(0) = 0, ist also nach (ii) in **allen** Städten null. Also geht M(t_k + ·) lokal gleichmäßig gegen 0. Aus einer Stadt mit kleinem F folgt so, dass alle klein sind, und zwar auf immer längeren Stücken vor t_k.
Sei δ1 = δ0/2 und s_k = sup{r ≤ t_k : M(r) ≥ δ1}. Wegen lim sup M > δ1 gibt es beliebig späte r mit M(r) ≥ δ1, also ist s_k für große k definiert und s_k → ∞. Weil M vor t_k auf immer längeren Stücken klein ist, gilt t_k − s_k → ∞. Auf (s_k, t_k] ist M < δ1, und beliebig nahe links von s_k (oder bei s_k) gibt es Stellen mit M ≥ δ1. Ein Grenzverlauf um s_k (F ist bis auf Anfangsterme, die gegen 0 gehen, gleichgradig stetig) hat deshalb M(0) = δ1 und M ≤ δ1 für alle t ≥ 0.
Für ihn gilt nach (iii) S_i ≥ 1−ε auf [t−A, t] für alle t ≥ L₀+A und alle i, also E' ≥ sE ab L₀+A. Er ist nicht null, nach (ii) sind also alle F_i überall positiv, und E(L₀+A) > 0. E wächst demnach exponentiell. Widerspruch zu F ≤ C.

Auf Ω sind also F, S und J = SF durch positive Konstanten nach unten beschränkt (S nach (i), weil Ω kompakt ist).

**Netz.** *Beschränkt:* Aus P_j∗J_j ≤ 1 folgt ∫J_j ≤ 1/P_j(δ) über jedes Zeitstück der Länge δ, mit δ so klein, dass P_j(δ) > 0. Weil λ̄_ij integrierbar und von beschränkter Variation ist, ist Σ_k sup{λ̄_ij auf [kδ, (k+1)δ]} endlich. Also sind F und J ≤ F beschränkt. Dafür werden (i) bis (iv) nicht gebraucht.
*(ii):* Ist λ̄_ij > 0 auf (b_ij, b_ij+c_ij), dann folgt aus F_i(t) = 0, dass J_j = 0 und nach (i) auch F_j = 0 auf (t−b_ij−c_ij, t−b_ij) ist, und so weiter längs aller Wege. Weil (R_ij) irreduzibel ist, führt von i ein Weg zu jeder Stadt k, und durch k geht ein Kreis. Durchläuft man den Kreis n-mal, ist J_k = 0 auf (t−b'−c'−n(b''+c''), t−b'−nb''), mit den Summen b', c' über den Weg und b'', c'' über den Kreis. Für große n überlappen sich diese Intervalle und decken eine Halbachse (−∞, −m) ab, mit demselben m für alle k. Von da an ist F_i = Σ_jλ̄_ij∗(S_jF_j) eine lineare Volterra-Gleichung ohne Anfangsterm, also ist F = 0 in allen Städten.
*(iii):* Wähle ε, A, s > 0 so, dass die Matrix ((1−ε)∫_0^Aλ̄_ij e^{−sa}da) irreduzibel ist und Spektralradius 1 hat. Sei c > 0 ihr linker Eigenvektor zum Eigenwert 1 und E = Σ_i c_iΣ_j∫_0^A F_j(t−u)w_ij(u)du, w_ij wie oben mit λ̄_ij. Wegen Σ_i c_iw_ij(0) = c_j ist

```
E' = Σ_i c_i ( F_i − (1−ε)Σ_j∫_0^A λ̄_ij(u)F_j(t−u)du ) + sE ≥ sE ,   sobald alle S_j ≥ 1−ε auf [t−A, t] ,
```

und das gilt wie oben, wenn M ≤ δ0 auf [t−L₀−A, t] ist, mit L₀ und δ0 passend für alle Städte zugleich. Sind alle F_j > 0 auf [t−A, t], ist E(t) > 0.
*Startbedingung:* S_i(0) > 0 überall, F(0) ≠ 0, im Übrigen wie unter „Start“, dort λ̄ und P je Stadt. Dass F₀ beschränkt ist und gegen 0 geht, ist im Netz Teil der Voraussetzung.

## 5. Beweise von Satz 1 und 2

**Satz 1, eine Stadt.** Sei Z = P∗J = 1 − S. Nach dem Lemma von Mao und Tian ([K] 2) ist 1/P̂(z) = a + bz + ∫(1−e^{−zu})μ(du) mit a = 1/T, b ≥ 0, μ ≥ 0, und [K] (3) gibt, mit J an der Stelle von γy,

```
J = bZ' + aZ + ∫_0^∞ (Z(t) − Z(t−u)) μ(du) .                                                       (4)
```

Sei q(Z) = 1/(1−Z) = 1/S, wachsend, Q' = q, Q konvex. Es ist ⟨J⟩ = a⟨Z⟩, ⟨Z'q(Z)⟩ = 0, ⟨Z q(Z)⟩ ≥ ⟨Z⟩⟨q(Z)⟩, und q(Z(t))(Z(t) − Z(t−u)) ≥ Q(Z(t)) − Q(Z(t−u)) hat rechts den Mittelwert 0. Also

```
⟨F⟩ = ⟨J/S⟩ ≥ ⟨J⟩⟨1/S⟩ .                                                                           (5)
```

Mit (3): R0 ≥ ⟨1/S⟩ ≥ exp(−⟨ln S⟩) ≥ R0. Überall steht Gleichheit, also ist S konstant = 1/R0. Dann ist Z konstant, nach (4) auch J, und F = J/S. **Jedes invariante Maß sitzt auf dem Gleichgewicht**, insbesondere liegt das Gleichgewicht in Ω. ∎ (bis auf den letzten Schritt)

**Satz 1, Netz.** Aus (5) und Jensen: ln⟨J_i⟩ − ⟨ln J_i⟩ ≤ ln⟨F_i⟩ − ⟨ln F_i⟩, kurz Q(J_i) ≤ Q(F_i), mit Gleichheit nur bei konstantem S_i. Sei m_j = ⟨J_j⟩, g_j = exp⟨ln J_j⟩, k = max m_j/g_j, angenommen in Stadt i. Dann ⟨F_i⟩ = ΣR_ijm_j ≤ kΣR_ijg_j, und exp⟨ln F_i⟩ ≥ ΣR_ijg_j (Jensen im Faltungsintegral und Superadditivität des geometrischen Mittels). Also Q(F_i) ≤ ln k = Q(J_i). Gleichheit: S_i, J_i konstant, k = 1, alle J_j konstant. Konstante Lösungen erfüllen J_i = (1−T_iJ_i)(RJ)_i, davon gibt es genau eine positive ([S] 5).

**Letzter Schritt** (wie [K] 7). Dass jedes invariante Maß auf dem Gleichgewicht sitzt, genügt allein noch nicht: Ein Verlauf könnte sich immer wieder entfernen und zurückkehren. Es fehlt, dass er in der Nähe des Gleichgewichts bleibt.

*Störung.* Auf Ω gibt es ein invariantes Maß (Krylov, Bogoliubov), also liegt das Gleichgewicht in Ω. Es gibt daher t_n → ∞ und ε_n → 0 mit |J−J*| ≤ ε_n auf [t_n−1/ε_n, t_n]. Setze für t ≥ 0 y = J(t_n+t) − J*, σ = S(t_n+t) − S*, φ = F(t_n+t) − F*. Mit Faltungen über [0, t] ist

```
σ_i = −P_i∗y_i + g_i ,   φ_i = Σ_j λ̄_ij∗y_j + h_i ,   y_i = S_i*φ_i + F_i*σ_i + σ_iφ_i .
```

g und h enthalten die Vorgeschichte vor t_n und die Anfangsterme. Weil die Kerne in L¹ liegen und J beschränkt ist, ist |g|, |h| ≤ η_n für alle t ≥ 0 mit η_n → 0, und für festes n gehen g und h gegen 0 für t → ∞. Also

```
y = K∗y + f ,   K_ij = S_i*λ̄_ij − (F_i*P_i falls i = j) ,   f_i = S_i*h_i + F_i*g_i + σ_iφ_i .
```

*Paley-Wiener.* Der Kern K liegt in L¹. Hat er eine Resolvente ϱ ∈ L¹, dann ist y = f + ϱ∗f. Dafür genügt nach Paley und Wiener (Matrixfassung, [K] 7), dass

```
(1 + F_i*P̂_i(z)) ĵ_i = S_i* Σ_j λ̄̂_ij(z) ĵ_j                                                         (6)
```

für Re z ≥ 0 nur ĵ = 0 zulässt. Das ist Satz 4.

*Klein bleibt klein.* Sei C0 = 1 + ‖ϱ‖₁, und C1, C2 so, dass |σ|, |φ| ≤ C1(sup|y| + η_n) und |f| ≤ C2η_n + |σ||φ| ist. Wähle δ > 0 mit 16C0C1²δ ≤ 1 und danach n mit η_n ≤ δ und 4C0C2η_n ≤ δ. *Behauptung:* |y| ≤ δ für alle t ≥ 0. Angenommen, das gilt auf [0, τ), aber auf keinem größeren solchen Stück (τ = 0 erlaubt). Auf [0, τ+θ] ist dann |σ|, |φ| ≤ 2C1δ + ω(θ) mit ω(θ) → 0 für θ → 0, denn das neue Stück der Länge θ trägt zu den Faltungen nur ∫_0^θ der Kerne mal eine Schranke für y bei. Also

```
|y| ≤ C0( C2η_n + (2C1δ + ω(θ))² ) ≤ δ/4 + 8C0C1²δ² + 2C0ω(θ)² ≤ δ     für kleines θ ,
```

im Widerspruch zur Wahl von τ. Stetigkeit von y wird nicht gebraucht. J kann durch die Schutzkurve der anfangs Infizierten springen, das stört nicht: K und ϱ sind Funktionen in L¹ ohne Punktmasse, und die Sprünge stecken in g und h.

*Konvergenz.* Sei ℓ = lim sup |y| ≤ δ. Weil g und h gegen 0 gehen und die Kerne in L¹ liegen, ist lim sup |σ|, |φ| ≤ C1ℓ, also ℓ ≤ C0C1²ℓ² ≤ ℓ/16. Also ℓ = 0, und J, S, F gehen ins Gleichgewicht. ∎

**Satz 2.** Sei y = e^{−c·}∗J, also y' = J − cy (die Zahl derer im ersten Abschnitt I). „e^{ct}λ̄(t) fällt nie“ heißt λ̄ = κ∗e^{−c·} mit einem Maß κ ≥ 0. Also F = κ∗y und R0 = κ(ℝ)/c. Es ist S = 1 − y − cP_D∗y. Damit ist y' = SF − cy genau die Stadt aus [K] und [P] mit einem anderen Zustrom F. Die Ungleichung Q(y) ≤ Q(F) gilt dort für **jeden** Zustrom ([K] Satz 5.1, [P] (5)). Aus F_i = Σκ_ij∗y_j folgt der Rest wie eben. Lokal: z + c + F*(1+cP̂_D(z)) hat für Re z ≥ 0 Realteil > c, und |S*κ̂(z)| ≤ c. ∎
Enthalten ist das SIRS-Netz mit einer oder zwei Immunstufen (κ ein Punktmaß bei 0), aber auch jeder Verlauf der Ansteckungskraft, der langsamer als e^{−ct} fällt oder erst steigt.

## 6. Satz 3 bis 6 und die Lücke

**Sichere Schutzphase.** *Ist P konstant auf (0, τ) mit τ > 0, dann ist Re P̂(iω) < 0 für ein ω.* Sonst hätte Φ(t) = P(|t|) ∈ L¹ eine Fouriertransformierte 2Re P̂(iω) ≥ 0. Sei χ ≥ 0 stetig, nicht null, mit Träger in (−τ/4, τ/4), χ̃(t) = χ(−t) und Ψ = χ∗χ̃∗Φ. Ψ ist stetig, und seine Transformierte 2|χ̂(iω)|²Re P̂(iω) ist ≥ 0 und integrierbar. Also ist Ψ(t) = ∫cos(ωt)m(ω)dω mit einer integrierbaren Dichte m ≥ 0. (Der Umweg über Ψ erspart die Frage, ob Bochner bei unstetigem P gilt.) Weil χ∗χ̃ Träger in (−τ/2, τ/2) hat und Φ auf (−τ, τ) bis auf den Punkt 0 konstant P(0+) ist, ist Ψ auf (−τ/2, τ/2) konstant P(0+)(∫χ)². Also ∫(1−cos ωt)m(ω)dω = 0 für alle kleinen t, also m = 0 fast überall und Ψ = 0. Dann ist P(0+) = 0, also P = 0, im Widerspruch zu T > 0. Jede garantierte Schutzphase, auch eine kurze, liegt also jenseits der Grenze (b). ∎

**Keine Nullstelle.** *Ist Re P̂(iω) ≥ 0 für alle ω, dann ist P̂(z) ≠ 0 für alle z mit Re z ≥ 0.* Für reelles z ist P̂(z) > 0. Für z = e+iω, ω > 0, ist −Im P̂(z) = ∫P(t)e^{−et}sin(ωt)dt eine Summe über die Perioden [2πk/ω, 2π(k+1)/ω]. Jeder Summand ist ≥ 0, weil P(t)e^{−et} nicht steigt, und 0 nur, wenn P(t)e^{−et} im Innern der Periode konstant ist. Ist e > 0, scheidet das in der ersten Periode aus. Ist e = 0, wäre P auf (0, 2π/ω) konstant, im Widerspruch zur sicheren Schutzphase. ∎

**Satz 4.** Re P̂ ist in Re z ≥ 0 das Poisson-Integral der Randwerte, also ≥ 0. Sei Re z ≥ 0. Weil P̂(z) ≠ 0 ist, ist |1 + F*P̂(z)| > 1. In (6) ist in der Stadt mit größtem |ĵ_i|/J_i* die rechte Seite höchstens |ĵ_i|. Also ĵ = 0. ∎

**Satz 3.** Sei Re P̂(iω) < 0, ω > 0. Für kleines e > 0 und z0 = e+iω ist Re P̂(z0) < 0 und Im P̂(z0) < 0. Also hat −P̂(z0) ein Argument θ ∈ (0, π/2). Ein Punktmaß bei d (alle stecken genau d nach der eigenen Ansteckung an) hat für e → 0 die Zahl 1 − e^{−iωd} mit Argument π/2 − ωd/2. Für passendes d ∈ (0, π/ω) sind die Richtungen gleich, und F* > 0 lässt sich so wählen, dass 1 + F*P̂(z0) − e^{−z0d} = 0. Setze R0 = 1 + F*T.
*Zulässig:* P(t) > 0 für ein t > π/ω, denn sonst wäre ∫P cos(ωt) = ∫_0^{π/ω} ≥ 0. Also ist P(d) > 0, und auch auf einer Umgebung rechts oder links von d (P ist monoton, rechtsstetig). Ersetze das Punktmaß durch eine stetige schmale Dichte dort. Nach Hurwitz bleibt eine Nullstelle nahe z0, also rechts der Achse. ∎

**Satz 5.** *Hinrichtung.* F' = βJ − cF = (βS − c)F. Weil ln F auf Ω beschränkt ist, ist ⟨S⟩ = c/β = 1/R0. Die Autokovarianz von J ist positiv definit, nach Bochner also ⟨J·P∗J⟩ − ⟨J⟩⟨P∗J⟩ = ∫Re P̂(iω)ν(dω) ≥ 0, das heißt

```
⟨J S⟩ ≤ ⟨J⟩⟨S⟩ .                                                                                   (7)
```

Mit Cauchy-Schwarz ⟨J⟩² ≤ ⟨J/S⟩⟨JS⟩ ≤ ⟨F⟩⟨J⟩⟨S⟩ = ⟨J⟩², also überall Gleichheit, S ist konstant. Weiter wie oben: F' = 0, F und J konstant. Letzter Schritt mit Satz 4.
*Rückrichtung.* Für λ̄ ∝ e^{−ct} steht statt 1 − e^{−z0d} die Zahl z0/(c+z0). Für z0 → iω hat sie dieselbe Richtung wie −P̂(iω), wenn c = ω|Im P̂(iω)|/|Re P̂(iω)| ist. Zu zeigen ist nur, dass man dieses c beliebig groß bekommt. Sei ω₂ das Infimum aller ω > 0 mit Re P̂(iω) < 0. Wegen Re P̂(0) = T > 0 ist ω₂ > 0 und Re P̂(iω₂) = 0.
Auch ist Im P̂(iω₂) ≠ 0: Sonst wäre P im Innern jeder Periode der Länge 2π/ω₂ konstant (Summe wie oben), ζ also fast sicher ein Vielfaches von 2π/ω₂. Es ist Re P̂(iω) = E sin(ωζ)/ω, und das hätte bei ω₂ den Wert 0 und die Ableitung Eζ/ω₂ > 0, wäre also kurz vor ω₂ negativ, im Widerspruch zur Wahl von ω₂.
Nähert sich ω durch Stellen mit Re P̂(iω) < 0 an ω₂, geht also c → ∞, und e^{−ct} ≤ C·P gilt nach Voraussetzung. Dabei geht R0 → 1. ∎

**Satz 6.** (7) und Cauchy-Schwarz geben ⟨J⟩ ≤ ⟨F⟩⟨S⟩, also ⟨S⟩ ≥ 1/R0 für jedes λ̄. Mit ⟨S⟩ = 1 − T⟨J⟩ = 1 − T⟨F⟩/R0 folgt ⟨F⟩ ≤ (R0−1)/T = F*. ∎

**Die Lücke in Vermutung A.** Der Beweis von Satz 1, auch im Netz, braucht (5) nur, um daraus zu schließen:

```
(∗)   ⟨J/S⟩ · exp⟨ln S⟩ ≥ ⟨J⟩   für alle J ≥ 0 mit S = 1 − P∗J > 0, Gleichheit nur für konstantes S .
```

**Nachtrag Runde 16:** (∗) gilt nicht für alle P mit Re P̂ ≥ 0 (behauptet, `../schutzverlauf-ungleichung/SATZ.md`). Für das gewöhnliche SIRS und Gammaverteilungen mit Form 1 bis 2 gilt (∗) (behauptet, `../schutzverlauf-sirs/SATZ.md`). Für konvexe P und alle Verteilungen mit einem Gipfel bleibt die Frage offen.

**Gilt (∗) für alle P mit Re P̂ ≥ 0, ist die Richtung (b) ⇒ (a) bewiesen**, samt Netz. Die übrigen Schritte brauchen nur Re P̂ ≥ 0. Dabei folgt „J konstant“ aus „S konstant“ so: P∗(J − J_0) = 0 für eine Konstante J_0, und weil P̂ auf der imaginären Achse keine Nullstelle hat, ist J = J_0 (Wiener). Die Richtung (a) ⇒ (b) gibt (∗) nicht. Bekannt ist aus (7) nur ⟨J/S⟩⟨S⟩ ≥ ⟨J⟩. Das ist schwächer, weil exp⟨ln S⟩ ≤ ⟨S⟩.

- Umgekehrt folgt aus (∗) wieder Re P̂ ≥ 0 (kleine Mengen J, ein Stoß je Periode τ: Trapezsumme Σ'τP(kτ) ≥ ∫P für alle τ, dazu mehrere Stöße). (∗) wäre also genau die richtige Bedingung.
- (5) selbst ist für konvexe, nicht log-konvexe P im Allgemeinen falsch (gerechnet: P(t) = max(1−t, 0)). Für konvexe P, also wenn die Dichte von ζ nie steigt, hielt in den Rechnungen eine Ungleichung dazwischen, **⟨J ln S⟩ ≤ ⟨J⟩⟨ln S⟩**: „Zu den Zeiten, zu denen Menschen sich anstecken, ist ln S im Mittel nicht größer als sonst.“ Aus ihr folgt (∗) mit Jensen. Bei gleichen Stößen in gleichem Abstand gilt Gleichheit. **Berichtigt in Runde 16:** Diese Zwischenungleichung ist falsch, sobald p(0+)·Eζ < 1 ist (p die Dichte von ζ), auch für max(1−t, 0) (`../schutzkurven-ungleichung/SATZ.md`). S muss dafür eine Zeit lang fast null bleiben, deshalb fand die Suche hier sie nicht. (∗) selbst war in diesen Fällen nicht verletzt. Summen zweier Exponentialzeiten (gewöhnliches SIRS) haben keine nie steigende Dichte. Für sie gibt es inzwischen einen eigenen Beweis von (∗) (behauptet, `../schutzverlauf-sirs/SATZ.md`).

## 7. Allmählich steigende Empfänglichkeit

Hier gibt es statt (2) nur (1). (3) gilt weiter, und aus (∗) mit S = mittlere Empfänglichkeit folgte wieder alles für jedes λ̄. Kleine Störungen: Mit G(a) = E exp(−F∫_0^aγ) und K(u) = E∫γ(a)exp(−F∫_0^{a+u}γ)da ist die Gleichung Ĝ(z) = F(λ̄̂(z)/R0)K̂(z), wie in [G]. Weil λ̄̂/R0 jede Zahl im offenen Einheitskreis annehmen kann, ist „stabil für jedes λ̄“ im Wesentlichen die Bedingung

```
|Ĝ(iω)| ≥ F·|K̂(iω)|   für alle ω und alle F > 0 .                                                   (8)
```

Für ganz-oder-gar-nicht ist (8) genau Re P̂ ≥ 0. Für F → 0 wird daraus (in erster Ordnung überschlagen) Re ŵ(iω) ≥ 0 mit der **mittleren Schutzkurve** w(a) = 1 − E γ(a). Für größere F entscheidet w aber nicht allein. Rechnungen (Gleitkomma), alle Menschen mit derselben Kurve γ, ohne Schutzphase davor. In K2 muss die Ansteckung aber enden, bevor γ > 0 ist. Gemeint ist deshalb der Grenzfall einer zufälligen, im Mittel sehr kurzen Schutzphase Exp(h) mit h → ∞, in der wenige lange geschützt bleiben und stark anstecken. Nach Rechnung des Prüfers bleibt die vierte Zeile für h ≥ 1000 verletzt, am selben Punkt mit h = 100 nicht:

| γ(a) | Re ŵ ≥ 0? | (8) | (∗), ein Stoß je Periode |
|---|---|---|---|
| 1 − e^{−a}; min(a,1); beide konkav | ja | hält | hält |
| 1 − e^{−a^1,5} | ja | hält | hält |
| 1 − (1+a)e^{−a} | ja | hält auf dem Raster | **verletzt** (−0,070) |
| 1 − e^{−a²} | ja | **verletzt** (−0,0092 bei F = 54,6, ω = 17,7) | **verletzt** (−0,113) |
| 1 − (1+a+a²/2)e^{−a} | nein | verletzt (−0,14) | nicht gerechnet |

Die vierte Zeile zeigt: Mit derselben mittleren Schutzkurve e^{−a²} ist ganz-oder-gar-nicht nach Satz 4 immer stabil, der gleichmäßige allmähliche Verlust bei allen nicht. Allmählich ist also nicht immer besser, hier ist es schlechter, weil sich die Menschen gleicher verhalten. Die Raten dieser Fälle sind extrem (R0 weit über 10).

Unabhängig davon rechnete [G] mit λ̄ ∝ e^{−t} und einer Genesung nach Exp(1), danach allmählicher Verlust (Gleitkomma, dort `results/shapes.txt`): 1 − e^{−x/T} und die lineare Kurve in allen Fällen stabil (die lineare knapp), eine anfangs konvexe Kurve in 3 von 12 Fällen instabil. Das passt zu Vermutung B.

Über (8) hinaus, also für jeden Start, weiß ich hier nichts Bewiesenes. (5) ist auch für 1 − e^{−a} bei sehr großem F leicht verletzt, der Beweis von Satz 1 lässt sich also nicht wörtlich übertragen.

## 8. Beispiel 7, exakt

ζ ~ Gamma(3,1), P(t) = e^{−t}(1+t+t²/2), λ̄(t) = R0·ρe^{−ρt}, ρ = 300, R0 = 11/10, F* = 1/30. K1 ist erfüllt (h(s) = e^{−ρs}, γ = 1 ab ζ). Aus 1 + F*P̂(z) = ρ/(ρ+z) wird

```
z⁴ + (91/30) z³ + (131/10) z² + (311/10) z + 30 = 0 .
```

Hurwitz-Determinanten 91/30, 2591/300, **−7433/1000**, −22299/100. Routh: zwei Vorzeichenwechsel, also genau zwei Nullstellen mit positivem Realteil. Das System ist eine gewöhnliche Differentialgleichung (drei Schutzstufen und F), also läuft fast kein Anfangszustand dieser Differentialgleichung ins Gleichgewicht. **Nicht gezeigt** ist das für die nach 4.1(iii) in [F] erlaubten Anfänge, die nur eine Kurve bilden. Das behandelt [G] für die dortigen Beispiele B, C und D. Bei Form 2 sind alle Hurwitz-Determinanten Polynome in F*, ρ mit positiven Koeffizienten, also immer stabil, passend zu Satz 4. Ein verwandtes Beispiel (exponentielle Ansteckung, dann drei Stufen) steht in Lean (`lean/SIRS/ImmuneStages/ThreeStages.lean`).

## 9. Rechnungen

`run_all.sh` erzeugt `results/` neu. Alles außer dem exakten Teil von `exact_example.py` ist Gleitkomma, also Hinweis und kein Beleg. Alle Programme stammen vom Verfasser.

| Programm | Frage | Ergebnis | Kontrolle |
|---|---|---|---|
| `joint_attack.py` | Gibt es P mit Re P̂ ≥ 0 **und** einen Verlauf, der (∗) verletzt? Beide werden zugleich optimiert | 44 Läufe, keiner. Kleinster Abstand, geteilt durch ln⟨S⟩ − ⟨ln S⟩: 0,49 | Bedingung um 0,15 gelockert: 14 von 16 verletzt |
| `convex_attack.py` | Hält ⟨J ln S⟩ ≤ ⟨J⟩⟨ln S⟩ für konvexe P? | vier Rastergrößen, je 8 Läufe: kleinster Wert 0. **Nein**, siehe Berichtigung in Abschnitt 6 | dieselbe Suche mit 1/S statt ln S fand Verletzungen (nicht abgelegt) |
| `single_pulse.py`, `gradual_local.py` | Tabelle in 7 | dort | die unteren Zeilen |
| `random_runs.py` | Pendelt sich eine Bevölkerung mit zufälligem λ̄ und R0 ein? | je 500 Läufe mit konkav steigender Empfänglichkeit (Vermutung B) und ganz-oder-gar-nicht (Satz 1): keiner schwingt weiter, 21 und 9 klingen am Ende noch ab | nach der Schutzphase noch eine feste Zeit ganz geschützt: 101 von 500 schwingen weiter |

**Grenzen:** `joint_attack.py` benutzt nur 8 und 14 Stützstellen je Periode. Netze mit allgemeinem λ̄ hat erst der Prüfer gerechnet: 500 Netze unter Satz 1, alle eingependelt, Kontrolle mit steigendem Risiko 36 von 500 mit Wellen (`../../pruefungen/pr-332.md`, Abschnitt 4).

## 10. Schwache Stellen und Literatur

1. **(4):** übernommen aus [K] (3), dort mit Zustrom γy, hier mit J. Gebraucht wird nur, dass J beschränkt und stetig ist.
2. **Letzter Schritt in 5:** Paley-Wiener nur als Zitat, wie in [K]. Die Produktstörung ist hier s·f mit s = −P∗j und f = λ̄∗j.
3. **Satz 3 und Beispiel 7:** nur Instabilität der Linearisierung, siehe Abschnitt 1.
4. **Neuheit:** nicht belegt.
   - **Gripenberg 1981**: im Volltext gelesen, siehe Abschnitt 11. Deckt keinen der Sätze 1 bis 6 ganz ab, überschneidet sich aber mit Satz 1, 2 und 5 für eine Stadt.
   - Nakata und Röst 2017, [arXiv 1704.04225](https://arxiv.org/abs/1704.04225) (vom Prüfer gelesen): Für λ̄ = β·P pendelt sich eine Bevölkerung bei jeder Verteilung von ζ mit begrenzter Dauer ein. Kein Widerspruch zu Satz 3, dort wird λ̄ passend gewählt.
   - Scarabel, Coldwell, Cassidy 2025, [arXiv 2511.09196](https://arxiv.org/abs/2511.09196): dasselbe Modell für eine Bevölkerung, numerisch, auch stabiles Gleichgewicht und stabile Welle nebeneinander.
   - Diekmann und Montijn 1982 (laut [V]): Für feste ζ und beliebiges λ̄ ist geklärt, wann die Linearisierung stabil ist. Stech und Williams 1981: Kern von Satz 5, im Original nicht gelesen.
   - Earn und McCluskey, [arXiv 2512.11003](https://arxiv.org/abs/2512.11003): globale Stabilität bei beliebigem Ansteckungsverlauf, aber ohne Rückkehr zur Empfänglichkeit nach einer Infektion.
   - Eigene Suche in alphaXiv und die des Prüfers (sechs Websuchen, eine in alphaXiv) fanden keinen Satz wie Satz 1 im Netz und nicht die Grenze aus Satz 3 und 4.

## 11. Gripenberg 1981 im Vergleich

G. Gripenberg, *On some epidemic models*, Quart. Appl. Math. 39 (1981), 317–327, [doi](https://doi.org/10.1090/qam/636238). Volltext am 26.12.2026 gelesen (PDF von Justus). Seinen Beweis habe ich im Ganzen nachvollzogen, nicht Zeile für Zeile geprüft. Der Vergleich ist von einer anderen Sitzung am Aufsatz gegengelesen (`../../pruefungen/pr-339.md`), deren Befunde sind eingearbeitet.

**Modell** (Gleichung (1.1), S. 317). Eine Bevölkerung, Schutz endet auf einen Schlag, Ansteckungskraft beliebig vom Alter der Infektion abhängig:

```
x(t) = k (p(t) − ∫_0^t A(t−s)x(s)ds) (f(t) + ∫_0^t a(t−s)x(s)ds) .
```

Das ist unser Modell (2) für eine Stadt: x = J, A = P, a = λ̄/R0, k·p(∞) = R0 (seine Bevölkerungsgröße auf 1 gesetzt). p und f sind die Anfangsterme. Kein Netz, keine allmählich steigende Empfänglichkeit.

**Theorem** (S. 318). p positiv, stetig, nicht fallend und beschränkt. A nicht steigend, rechtsstetig, A(0) = 1, A → 0. f ≥ 0 stetig, nicht null, f → 0. a ≥ 0 mit ∫a = 1. Dann gibt es genau eine nichtnegative, stetige, beschränkte Lösung. Für R0 > 1 und ∫A < ∞ läuft sie ins endemische Gleichgewicht ((2.8), (2.9)), **wenn**

```
var(h) < 1 ,     h = A − ∫_t^∞ a + a∗h                                       (2.5), (2.6) bei Gripenberg.      (9)
```

(var = Gesamtschwankung auf [0, ∞). Für ∫A = ∞ kommen eine Zusatzbedingung an A und f ∈ L¹ dazu, R0 ≤ 1 gibt Aussterben.) An zwei Stellen verlangt er mehr als Satz 1: A(0) = 1 mit Rechtsstetigkeit schließt P(0+) < 1 aus, und p ist stetig mit p(0) > 0. Er schreibt selbst, die Bedingung könne im Allgemeinen sehr schwer zu prüfen sein und scheine keine offensichtliche biologische Bedeutung zu haben (S. 319). Seine **Proposition** (S. 319) nennt Fälle, in denen (9) gilt. I ist die ansteckende Zeit, D die Schutzzeit danach, **D beliebig verteilt**:

- (2.10) mit t_0 = 0: I ~ Exp(c), konstant ansteckend, **E D < 1/c = E I**.
- (2.10) mit Latenzzeit t_0 und (2.12) mit zufälliger Latenzzeit: dasselbe mit einer strengeren Schranke an E D.
- (2.11): I gammaverteilt mit Form 2 und Mittel 2/c, E D < 1/c.

**Zwei einfache Folgerungen** (meine Rechnung). Die Laplace-Transformierte des Maßes dh ist zÂ(z)/(1−â(z)) − 1.

- *(9) hängt nicht von R0 ab und schließt Instabilität für jedes R0 aus.* Aus (9) folgt |zÂ/(1−â) − 1| < 1, also Re(zÂ/(1−â)) > 0 für Re z ≥ 0, z ≠ 0. Eine Nullstelle von 1 + F*Â = â verlangte zÂ/(1−â) = −z/F*, mit Realteil ≤ 0. In Beispiel 7 und in A, C und D aus [G] ist also var(h) ≥ 1. Sie widersprechen dem Theorem nicht. B fällt nicht in sein Modell.
- *Für keine Schutzkurve mit endlichem T gilt (9) bei jeder zulässigen Ansteckungskraft.* Sei m = ∫t·a(t)dt die mittlere Generationszeit. Ist var(h) unendlich, ist nichts zu zeigen. Sonst existiert h(∞), und für z → 0 folgt h(∞) = T/m − 1 (für m = ∞ also −1). Wegen h(0) = 0 ist var(h) ≥ |T/m − 1|, und (9) verlangt **m < ∞ und T < 2m**. Ist a gleichverteilt auf [0, ε] mit kleinem ε, scheitert das (Gedanke des Prüfers, `../../pruefungen/pr-339.md`, bestätigt von einer dritten Sitzung, `../../pruefungen/pr-339-folgerungen.md`).

**Vergleich.**

| Hier | Steht es bei Gripenberg? |
|---|---|
| Satz 1, eine Stadt | **Nur zum Teil.** Er bekommt Konvergenz für einzelne Paare (A, a), die (9) erfüllen, nie für jede Ansteckungskraft bei gegebener Schutzkurve. Die Bedingung „Risiko steigt nie“ kommt nicht vor |
| Satz 1, Netz | nein |
| Satz 2, eine Stadt | **Überschneidung.** Mit I ~ Exp(c) und λ̄ ∝ e^{−ct} ist dh = c·P(D > t)dt, (9) heißt also genau c·E D < 1. Dafür darf D bei ihm beliebig verteilt sein. Satz 2 erlaubt beliebig langen Schutz, verlangt aber nie steigendes Risiko oder zwei Schutzzustände |
| Satz 3, 4 und 6 | nein. Eine Notwendigkeit, eine Grenze oder Instabilität behandelt er nicht |
| Satz 5 | **Überschneidung** wie bei Satz 2. Er erreicht dort auch Kurven, die (b) verletzen, zum Beispiel festen Schutz kürzer als E I. Kein Widerspruch, denn (b) meint jedes λ̄. In [P] Abschnitt 6 ist der Fall ohne Latenz mit exponentieller Dauer enthalten (γT < Θ, und immer ist Θ ≥ 1), die übrigen Fälle der Proposition nicht |
| Vermutung A | nein. Einzelne Paare in der offenen Lücke sind durch (9) erledigt |
| Gegenbeispiele | nein. Für periodische Lösungen von (1.1) verweist er auf seine Arbeit *Periodic solutions of an epidemic model*, J. Math. Biol. 10 (1980), 271–280 (S. 318). **Die hat hier niemand gelesen** |

**Hilft es bei (∗)?** Nach meiner Einschätzung nicht direkt. Sein Beweis vergleicht A mit ∫_t^∞ a, schreibt A als Faltung davon mit dem Maß δ + dh und schließt mit Maximum und Minimum statt mit Mittelwerten. Er braucht also gerade das Zusammenspiel von A und a. In (∗) kommt a nicht vor. Nützlich ist (9) eher als Ergänzung: Es erledigt einzelne Paare, auch jenseits von (b).
