# (∗) gilt für das gewöhnliche SIRS und für Gammaverteilungen mit Form 1 bis 2

26.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, kein Lean, von einer anderen Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-355.md`, ihre Befunde sind eingearbeitet), von keinem Mathematiker. Folgerung 3 (Abschnitt 6) kam am 27.12.2026 dazu, gelesen in `../../pruefungen/pr-362.md`, die Befunde sind eingearbeitet. Ein fremdes Modell hat Abschnitt 1 bis 5 gelesen (`../../pruefungen/gegenlesen-antigravity-sirs-satz.md`: „stimmt mit Lücken“). Die Lücken sind am 27.12.2026 hier und in [Q] geschlossen (gelesen in `../../pruefungen/pr-378.md`). Die Aussagen sind nicht erweitert, Folgerung 2 nennt jetzt ausdrücklich, dass F bei 0 rechtsstetig ist. [Q] = `../schutzverlauf-klasse/SATZ.md`, dort Modell, (∗) und Vermutung A. Kurzfassung: `BERICHT.md`.

Ganz-oder-gar-nicht, ζ > 0 die Zeit von der Ansteckung bis zur Rückkehr der Empfänglichkeit (die ansteckende Zeit zählt mit), P(t) = P(ζ > t), T = Eζ < ∞, S = 1 − P∗J, J = SF. ⟨·⟩ ist der Mittelwert unter einem invarianten Maß auf den Grenzverläufen, zum Beispiel über eine Periode. Dort sind J, S ≥ c0 > 0, beschränkt und gleichgradig stetig ([Q] 4).

## 1. Aussagen

**Bedingung (C).** Mit f̂(z) = E e^{−zζ} gibt es b ≥ 0 und ein Maß μ ≥ 0 auf (0,∞) mit ∫min(u,1)μ(du) < ∞ und

```
(1 − f̂(z)) / (z·f̂(z)) = T + bz + ∫_0^∞ (1 − e^{−zu}) μ(du)      für z > 0 .                              (1)
```

Anders gesagt: (1/f̂ − 1)/z ist eine Bernstein-Funktion mit dem Wert T bei 0.

| | Aussage | Status |
|---|---|---|
| **Satz 1** | Unter (C) gilt (∗): ⟨J/S⟩·exp⟨ln S⟩ ≥ ⟨J⟩, mit Gleichheit nur, wenn S und J konstant sind | behauptet |
| **Folgerung 2** | Erfüllt in einem Netz jede Stadt (C) oder die Voraussetzung von [Q] Satz 1, dann läuft für **jeden** zulässigen Verlauf der Ansteckungskraft, jedes R0 > 1 und jeden Start mit Infektion (S(0) > 0 in jeder Stadt, F(0) nicht überall 0, F bei 0 rechtsstetig) alles ins Gleichgewicht. Am Anfang dürfen auch schon Genesene und noch Geschützte da sein, ihre Beiträge zu 1 − S und F sind beschränkt und klingen ab (genau: [Q] Abschnitt 4, „Start“). Genau an solchen Starts scheitert (b) ⇒ (a) für andere ζ (`../schutzverlauf-ungleichung/`). Für ζ aus (C) ist (b) ⇒ (a) in Vermutung A also von Hand gezeigt | behauptet |
| **Folgerung 3** | Dasselbe gilt mit **Geburten und Todesfällen**, wenn in jeder Stadt alle mit derselben Rate μ_i > 0 sterben und Neugeborene empfänglich sind. Genaue Voraussetzungen und Grenzen: Abschnitt 6 | behauptet |
| **Beispiele** | (C) gilt für 1. **ζ = I + D mit I ~ Exp(c), D ~ Exp(d) unabhängig, alle c, d > 0 (gewöhnliches SIRS)**, 2. Gammaverteilungen mit Form 1 ≤ k ≤ 2, 3. ζ = I + D mit I ~ Exp(c) und D aus zwei Exponentialzeiten gemischt, falls E I lang genug ist (Abschnitt 5) | behauptet |

(C) enthält Re P̂ ≥ 0: P̂ = 1/(z + 1/ψ) mit der rechten Seite ψ aus (1), und Re ψ(iω) ≥ T > 0. Aus (C) folgt Var ζ ≤ T² (ψ'(0) ≥ 0, falls das zweite Moment endlich ist). [Q] Satz 1 verlangt umgekehrt ein nie steigendes Risiko, dort ist Var ζ ≥ T². Die Klassen berühren sich nur bei der Exponentialverteilung.

## 2. Der Gedanke

Sei r(t) = E J(t−ζ) der Strom derer, die gerade wieder empfänglich werden, und Z = P∗J = 1 − S. Setze

```
X := 1 − T·r .
```

X ist die Empfänglichkeit, die im Gleichgewicht zu diesem Rückstrom gehörte. S und X haben denselben Mittelwert. Der Beweis braucht zwei Dinge: eine Ungleichung für Zahlen (Lemma 1), die S mit X vergleicht und bei der ein Fehlerglied Q(X)(S−X) mit **fallendem** Q übrig bleibt, und die Aussage, dass dieses Glied im Mittel das richtige Vorzeichen hat (Lemma 2). Nur Lemma 2 benutzt (C). Beim gewöhnlichen SIRS ist S − X ein Vielfaches von r', und das Glied hat Mittelwert 0.

## 3. Lemma 1 (Zahlen)

> **Lemma 1.** *Zu jedem ρ ∈ (0,1) gibt es eine nicht wachsende Funktion Q: (−∞,1) → ℝ mit*
> ```
> (1−x)(1 − ρ/S) ≤ (1−ρ)·ln(S/ρ) + Q(x)(S − x)      für alle x < 1, 0 < S ≤ 1 ,                         (2)
> ```
> *und Gleichheit gilt nur für x = S = ρ.*

*Beweis.* Sei φ_x(S) = (1−x)(1−ρ/S) − (1−ρ)ln(S/ρ) und G(S;x) = φ_x(S)/(S−x) für S ≠ x. (2) heißt φ_x(S) ≤ Q(x)(S−x), also G(S;x) ≤ Q(x) für S > x, G(S;x) ≥ Q(x) für S < x, und φ_x(x) ≤ 0. Sei

```
Q₋(x) = sup_{x<S≤1} G(S;x) ,    Q₊(x) = inf_{0<S<x} G(S;x)   (= +∞ für x ≤ 0) .
```

**(i) Diagonale.** Sei h(S) = (1−ρ)ln(S/ρ) − (1−S)(1−ρ/S). Es ist S²h'(S) = (S−ρ)(S+1), also h ≥ 0 mit Gleichheit nur bei S = ρ. Und φ_x(x) = −h(x).

**(ii) Monotonie.** (S−x)²·∂G/∂x = φ_x(S) − (1−ρ/S)(S−x) = −h(S) ≤ 0. Also fällt G in x (schwach) für jedes S. Mit wachsendem x wird die Menge {S > x} kleiner und {S < x} größer. Also sind **Q₋ und Q₊ nicht wachsend.**

**(iii) Q₋(x) < Q₊(x) für 0 < x < 1, x ≠ ρ.** φ_x(S) → −∞ für S → 0, und φ_x(x) < 0. Also geht G gegen −∞ für S ↓ x, gegen +∞ für S ↑ x, und gegen +∞ für S → 0. Supremum und Infimum werden daher angenommen, und es genügt für alle 0 < p < x < s ≤ 1

```
C(p,s) := (s−x)φ_x(p) + (x−p)φ_x(s) < 0 .                                                              (3)
```

Es ist φ_x'' = −2ρ(1−x)/S³ + (1−ρ)/S². φ_x ist also konkav auf (0, σ] und konvex auf [σ, ∞), σ = 2ρ(1−x)/(1−ρ).
- *s ≤ σ:* Wegen der Konkavität ist C(p,s) ≤ (s−p)φ_x(x) < 0.
- *s > σ:* C(p,·) ist konvex auf [max(x,σ), 1], also höchstens so groß wie an den Enden. Bei x ist es (x−p)φ_x(x) < 0, bei σ > x gilt der erste Fall. Es bleibt s = 1.

*s = 1.* Sei f = 1−x, g = 1−p, also 0 < f < g < 1, und M(u) = 1 − u − ln u. Ausmultipliziert:

```
C(p,1)/(1−ρ) = −(ρ/(1−ρ))·(g/p)·f² + M(p)·f + g·ln ρ .                                                  (4)
```

Als Funktion von ρ ∈ (0,1) geht das an beiden Enden gegen −∞ und hat die Ableitung −g f²/(p(1−ρ)²) + g/ρ. Sie verschwindet genau bei dem einen ρ̂ mit (1−ρ̂)²/ρ̂ = f²/p. Dort ist (4) gleich M(p)f − g(1−ρ̂) + g ln ρ̂ = M(p)f − g·M(ρ̂). Mit f = (1−ρ̂)√p/√ρ̂ ist das genau dann negativ, wenn

```
A(p) < A(ρ̂) ,     A(u) := √u·M(u)/(1−u) .                                                              (5)
```

A wächst streng auf (0,1): 2u(ln A)' = 1 − 2(1+u)/M(u) + 2u/(1−u) = (1+u)·(1/(1−u) − 2/M(u)) > 0, weil −ln u > 1−u, also M(u) > 2(1−u) ist. Und p < ρ̂: Aus f < g folgt (1−ρ̂)²/ρ̂ < (1−p)²/p, und (1−u)²/u fällt auf (0,1). Also gelten (5) und (3).

**(iv) x = ρ.** φ_ρ(S) = (1−ρ)(1 − ρ/S − ln(S/ρ)) ≤ 0, Gleichheit nur bei S = ρ, und φ_ρ ist dort von zweiter Ordnung. Also Q₋(ρ) = Q₊(ρ) = 0.

**(v) Wahl.** Für jedes x < 1 ist Q₋(x) endlich (für x ≤ 0 wegen φ_x → −∞ bei 0). Setze Q(x) = min( Q₋(x) + 1, (Q₋(x)+Q₊(x))/2 ). Q wächst nicht, Q₋ ≤ Q ≤ Q₊, beides streng für x ≠ ρ. Das gibt (2), für S = x aus (i). Gleichheit ist nur bei x = ρ möglich, und dort nach (iv) nur für S = ρ. ∎

## 4. Lemma 2 (Mittelwerte) und Beweis von Satz 1

> **Lemma 2.** *Unter (C) ist ⟨m(r)(Z − T·r)⟩ ≥ 0 für jede nicht fallende Funktion m auf einem kompakten Intervall, das alle Werte von r enthält.*

*Beweis.* Sei zuerst J durch eine Glättung J∗χ_η ersetzt (χ_η glatt, Träger in [0,η]), also J beschränkt mit beschränkter stetiger Ableitung. Dann ist

```
Z(t) − T·r(t) = b·r'(t) + ∫_0^∞ ( r(t) − r(t−u) ) μ(du) .                                              (6)
```

Verschwindet J vor einem Zeitpunkt, haben beide Seiten nach (1) dieselbe Laplace-Transformierte (Ẑ = Ĵ(1−f̂)/z, r̂ = Ĵf̂) und sind stetig, also gleich. Allgemein schneidet man J weit in der Vergangenheit glatt ab und lässt den Schnitt gegen −∞ gehen. Das konvergiert wegen |r(t)−r(t−u)| ≤ const·min(u,1).
Sei m stetig, M' = m, M also konvex. Dann ist ⟨m(r)r'⟩ = ⟨(M(r))'⟩ = 0 und m(r(t))(r(t)−r(t−u)) ≥ M(r(t)) − M(r(t−u)), dessen Mittelwert 0 ist. Also ⟨m(r)(Z−Tr)⟩ ≥ 0. Für η → 0 konvergieren r und Z gleichmäßig. Ein unstetiges monotones m ist punktweiser Grenzwert gleichmäßig beschränkter stetiger monotoner Funktionen. ∎

**Beweis von Satz 1.** Setze ρ := ⟨J⟩/⟨F⟩. Wegen J = SF und 0 < S < 1 ist ρ ∈ (0,1). Es ist S' = −J + r, stetig, und (S − ρ ln S)' hat Mittelwert 0:

```
0 = ⟨(1 − ρ/S)(r − J)⟩ = ⟨r(1 − ρ/S)⟩ − ⟨J − ρF⟩ = ⟨r(1 − ρ/S)⟩ .
```

Mit T·r = 1 − X, Lemma 1 (x = X < 1) und S − X = T·r − Z:

```
0 = ⟨(1−X)(1 − ρ/S)⟩ ≤ (1−ρ)⟨ln(S/ρ)⟩ − ⟨Q(1−T·r)·(Z − T·r)⟩ ≤ (1−ρ)⟨ln(S/ρ)⟩ .
```

Der letzte Schritt ist Lemma 2, denn m(r) = Q(1−Tr) fällt nicht. Also ⟨ln S⟩ ≥ ln ρ = ln(⟨J⟩/⟨F⟩), das ist (∗).
*Gleichheit:* Dann gilt in (2) fast überall Gleichheit, also X = S = ρ. S und r sind konstant, und aus S' = 0 folgt J = r. ∎

(Für beliebiges beschränktes periodisches J ≥ 0 mit S ≥ c0 > 0 folgt (∗) ohne den Zusatz zur Gleichheit, indem man J durch J + η ersetzt, η → 0. Ist J unstetig, nimmt man in Lemma 2 χ_η(t) = χ(t/η)/η mit beschränktem χ. Dann geht J∗χ_η an jedem Lebesgue-Punkt von J gegen J, also fast überall und ohne Übergang zu einer Teilfolge. Der Rückstrom zu J∗χ_η ist r∗χ_η (Fubini) und geht ebenso an jedem Lebesgue-Punkt von r gegen r, und Z konvergiert gleichmäßig. Die Reihenfolge ist wichtig: erst η → 0 bei festem **stetigem** m, mit beschränkter Konvergenz, danach stetige monotone m_n → m punktweise bei festem r. S ist dann nur Lipschitz-stetig, und S' = −J + r gilt fast überall. Folgerung 2 braucht diesen Zusatz nicht.)

**Folgerung 2.** (∗) heißt ln⟨J_i⟩ − ⟨ln J_i⟩ ≤ ln⟨F_i⟩ − ⟨ln F_i⟩, mit Gleichheit nur bei konstantem S_i, und dann ist auch J_i konstant. Das ist die einzige Stelle, an der [Q] Abschnitt 5 die Schutzkurve benutzt, für eine Stadt und für das Netz. Der letzte Schritt dort braucht nur Re P̂_i ≥ 0 ([Q] Satz 4). In einem Netz darf jede Stadt ihr eigenes P_i haben. ∎

## 5. Beispiele

1. **Gewöhnliches SIRS.** f̂ = cd/((c+z)(d+z)), also (1−f̂)/(zf̂) = (c+d+z)/(cd) = T + z/(cd). (C) mit b = 1/(cd), μ = 0. Lemma 2 ist hier eine Gleichung.
2. **Gamma, Form k, Skala θ.** f̂ = (1+θz)^{−k}, also (1−f̂)/(zf̂) = ((1+θz)^k − 1)/z = ∫_0^1 kθ(1+θzs)^{k−1}ds. Für 0 ≤ k−1 ≤ 1 ist (1+θzs)^{k−1} eine Bernstein-Funktion von z, das Mittel über s auch. Wert bei 0: kθ = T.
3. **Exponentielle Ansteckung, zwei Schutzklassen.** ζ = I + D, I ~ Exp(c), D mit Dichte w₁γ₁e^{−γ₁t} + w₂γ₂e^{−γ₂t}. Mit κ = w₁γ₁+w₂γ₂, p = γ₁γ₂/κ, q = w₁γ₂+w₂γ₁ (q ≥ p) ist
   (1−f̂)/(zf̂) = 1/c + (1/(cκ))·( z + c + q − p + (c−p)(q−p)/(z+p) ). Das ist Bernstein, wenn c ≤ p, also **E I ≥ w₁/γ₂ + w₂/γ₁**. Für kürzere Ansteckung greift der Beweis nicht.

**Nicht erfasst:** Mischungen wie in 3. mit langem Schutz, Gammaverteilungen mit Form über 2 (dort ist Re P̂ ≥ 0 verletzt, [Q] Satz 3), konvexe P wie max(1−t, 0): Dort ist (1/f̂−1)/z = ½ + Σ_{n≥1} 2z/(z²+4π²n²), und das ist keine Bernstein-Funktion.

**Trägt der Weg für alle Verteilungen mit einem Gipfel?** So nicht. Lemma 1 gilt immer. Ohne (C) hat ⟨Q(X)(S−X)⟩ aber kein festes Vorzeichen: Bei nie steigendem Risiko (Var ζ > T²) ist es für monotones Q genau umgekehrt, obwohl (∗) dort nach [Q] Satz 1 auch gilt. Ein gemeinsamer Beweis müsste beide Fälle verbinden.

## 6. Folgerung 3: Geburten und Todesfälle

**Woher die Idee kommt.** Vom Prüfer des Neuheitsberichts (`../../pruefungen/pr-358.md`, Abschnitt 4). Eine dritte Sitzung hat sie gelesen, die Voraussetzungen genau gefasst und erweitert (`../../pruefungen/pr-360.md`: eigene Rate je Stadt, schwächere Bedingung an λ̄, Startbedingung, SEIRS). Hier ist alles neu nachgerechnet.

**Voraussetzungen.** Für jede Stadt i:

1. Jeder stirbt mit derselben konstanten Rate μ_i > 0, unabhängig von Alter, Infektion und Schutz. Von Stadt zu Stadt darf die Rate verschieden sein. Neugeborene sind empfänglich und bleiben in ihrer Stadt. Ihr Zustrom ist konstant, die Bevölkerung geht also gegen einen festen Wert, der auf 1 gesetzt ist (verschiedene Größen stecken in λ̄_ij).
2. ζ_i, die Zeit bis zum Ende des Schutzes **ohne** Sterblichkeit, erfüllt (C), oder 1/P̂_i ist eine Bernstein-Funktion ([Q] Satz 1). Es genügt, dass min(ζ_i, Exp(μ_i)) das erfüllt.
3. Die Ansteckungskraft eines Menschen ist beschränkt und endet spätestens mit seinem Schutz oder Tod. λ̄_ij rechnet die Sterblichkeit der Stadt j ein. Jedes λ̄_ij, das nicht null ist, ist auf einem Intervall positiv (zum Beispiel, wenn es stetig oder von beschränkter Variation ist). (∫λ̄_ij) ist irreduzibel mit Spektralradius R0 > 1.
4. J_i = S_iF_i.
5. Start: F ist nicht fast überall null. (Ein einzelner Zeitpunkt mit F > 0 genügt nicht: Dann steckt sich niemand an, und die Infektion erlischt.) S(0) = 0 und F(0) = 0 sind erlaubt, sonst wie in [Q] Abschnitt 4, „Start“, ohne die Rechtsstetigkeit bei 0.

> **Folgerung 3.** *Dann läuft jeder solche Verlauf ins endemische Gleichgewicht, und dieses ist lokal stabil.*

*Beweis.* **(i) Zurück auf das alte Modell.** Stirbt ein Mensch und kommt ein empfänglicher dazu, ist das für S und F dasselbe, als würde dieser Mensch in dem Augenblick wieder empfänglich. Stirbt ein Empfänglicher, ändert sich nichts. Bei Bevölkerung 1 ist das Modell also genau das aus [Q] mit

```
ζ_μ = min(ζ, Exp(μ)) (unabhängig) ,   P_μ(a) = e^{−μa}P(a) ,   S = 1 − P_μ∗J ,   λ̄_μ(a) = e^{−μa}λ̄(a) .     (7)
```

Dabei ist λ̄ der Verlauf ohne Sterblichkeit. Aus λ̄ ≤ c·P folgt λ̄_μ ≤ c·P_μ, also Zulässigkeit. War die Bevölkerung am Anfang N(0) ≠ 1, kommt in S der Term (N(0)−1)e^{−μt} dazu. Er klingt ab und fehlt auf den Grenzverläufen, und nur dort wird gerechnet.

**(ii) (C) bleibt erhalten.** Sei ψ = (1−f̂)/(zf̂) die linke Seite von (1). Aus zP̂ = 1 − f̂ folgt ψ = P̂/(1−zP̂), also 1/ψ(z) = 1/P̂(z) − z. Mit P̂_μ(z) = P̂(z+μ):

```
1/ψ_μ(z) = 1/P̂(z+μ) − z = μ + 1/ψ(z+μ) ,    ψ_μ(z) = ψ(z+μ) / (1 + μψ(z+μ)) .                           (8)
```

Mit ψ ist auch z ↦ ψ(z+μ) eine Bernstein-Funktion, y ↦ y/(1+μy) ist eine, und Verkettungen sind wieder welche. ψ_μ(0) = ∫P_μ < ∞ ist der Mittelwert von ζ_μ. Also gilt (C) für ζ_μ. Ist 1/P̂ eine Bernstein-Funktion, dann auch 1/P̂_μ(z) = 1/P̂(z+μ).

**(iii) Beschränkte Variation wird nicht gebraucht.** [Q] Abschnitt 4 benutzt sie an zwei Stellen. *Ein Intervall mit λ̄ > 0* steht hier in Voraussetzung 3. *Σ_k sup_{[kδ,(k+1)δ]} λ̄_ij < ∞ im Netz* gilt von selbst, weil λ̄_ij(a) ≤ const·e^{−μ_j a} ist. Bei N(0) > 1 kann S anfangs über 1 liegen, dann gilt J ≤ max(N(0), 1)·F statt J ≤ F und im Netz P_j∗J_j ≤ max(N_j(0), 1) statt ≤ 1. Das genügt: Die Grenzverläufe haben S ≤ 1, und für den Verlauf selbst ist J ≤ 2F ab einer Zeit, in [Q] Abschnitt 4 (iii) halbiert man dafür δ0. Die gleichgradige Stetigkeit von F und der letzte Schritt brauchen nur λ̄_ij ∈ L¹.

**(iv) Start.** S' ≥ μ − (μ+F)S mit beschränktem F gibt S(t) > 0 für alle t > 0. Nach Voraussetzung 5 ist F in einer Stadt auf einer Zeitmenge mit positivem Maß positiv. Dort ist auch S > 0, also J > 0. Weil λ̄ auf einem Intervall positiv ist, ist F = λ̄∗J + Startterm danach auf einem ganzen Intervall positiv (im Netz in jeder Stadt, die von dort angesteckt wird). Damit läuft [Q] Abschnitt 4 (iv) wie gehabt weiter: Die Positivität setzt sich vorwärts fort, bis F zu allen großen Zeiten positiv ist. Mehr wird vom Start nicht gebraucht, schon Genesene sind erlaubt, und die Anfangsterme klingen wie e^{−μt} ab.

Folgerung 2, angewandt auf ζ_μ, gibt das Einpendeln, [Q] Satz 4 die lokale Stabilität, denn aus (C) wie aus der Bernstein-Eigenschaft von 1/P̂_μ folgt Re P̂_μ ≥ 0. ∎

Bei einer Stadt ist das Gleichgewicht S* = 1/R0, F* = (R0−1)/∫P_μ.

**Drei Bemerkungen.**

- *Lebenslanger Schutz* (ζ = ∞) ist enthalten: ζ_μ ist exponentiell, ψ_μ = 1/μ. Das ist das SIR-Modell mit Geburten und Todesfällen, für das solche Sätze bekannt sind.
- *SEIRS* (ζ Summe dreier Exponentialzeiten mit Raten c₁, c₂, c₃) erfüllt (C) ohne Sterblichkeit nicht. Mit e₁, e₂, e₃ für Summe, Summe der Paarprodukte und Produkt ist ψ = (z²+e₁z+e₂)/e₃ und nach (8) mit y = z+μ
  ```
  ψ_μ = 1/μ − (e₃/μ²) / (y² + e₁y + e₂ + e₃/μ) .
  ```
  Das ist genau dann eine Bernstein-Funktion, wenn der Nenner reelle Nullstellen hat, also **e₁² − 4e₂ ≥ 4e₃/μ** (sonst ist die Umkehrtransformierte des Bruchs eine gedämpfte Schwingung mit Vorzeichenwechseln). Bei den Raten 3, 1 und 1/10 heißt das μ ≥ 0,374. Bei festen c₁, c₂, c₃ gilt es für genügend kleines μ nie. SEIRS ist damit im Allgemeinen **nicht** erfasst.
- *Die 2014 offene Frage zu (5.1) bei Nakata u. a.* (behauptet). Ob sie seither jemand beantwortet hat, ist nicht geklärt: Eine gesicherte Antwort wurde nicht gefunden, aber Peng, Yang 2020 ist ungelesen (laut Abstract global stabil für jedes R0 > 1, unter Annahmen an das Ansteckungsgesetz, für ein SEIRS-Modell mit verteilter Verzögerung; ob es (5.1) enthält, ist unbekannt; `../../literatur/2026-12-27_schutzverlauf-sirs-neuheit.md`, Abschnitt 7). Nach Angabe des Prüfers, der die Arbeit gelesen hat (S. 236/237), beginnt die Genesung dort mit der Ansteckung, und fest verzögert ist nur die Ansteckungsfähigkeit:
  ```
  (5.1b)  dÊ/dt = βS(t)Î(t) − βS(t−τ̂)Î(t−τ̂)F(τ̂) − (1+η+γ)Ê(t)
  (5.1d)  dR/dt = γ(Î(t)+Ê(t)) − (1+δ)R(t)
  ```
  Ohne Krankheitstote (η = 0) ist das der Fall μ = 1, ζ = Exp(γ) + Exp(δ), auf Bevölkerung 1 normiert (dort geht sie gegen den Zustrom B) λ̄_μ(a) = βB·e^{−(1+γ)a} für a ≥ τ̂ und 0 davor. (C) gilt für alle γ, δ > 0, und Folgerung 3 gibt das Einpendeln für jedes R0 > 1. Diese Sitzung konnte die Arbeit nicht abrufen, der Prüfer hat die Bemerkung am Original verglichen (`../../pruefungen/pr-362.md`). Mit Krankheitstoten sagt der Satz nichts. Er gilt auch **nicht** für Modelle, in denen die Genesung erst **nach** einer festen Latenz beginnt: Dort ist ζ ≥ τ̂, ohne Sterblichkeit ist (C) dann verletzt, und mit Sterblichkeit ist (C) nicht gezeigt.

**Grenzen.** Nicht erfasst sind

- Krankheitstote und jede andere Sterblichkeit, die vom Zustand abhängt,
- verschiedene Sterberaten im selben Ort, auch nach Alter: Die Lebensdauer ist hier exponentiell verteilt,
- nichtlineare Ansteckungsgesetze (J ≠ S·F),
- Umzüge zwischen den Städten,
- Neugeborene, die geschützt, geimpft oder infiziert sind.

Über R0 ≤ 1 wird nichts gesagt.

## 7. Kontrollen (`check.py`, Gleitkomma, `results/check.txt`)

- Lemma 1: Q₋ < Q₊ auf einem Raster in ρ und x, beide nicht wachsend. (4) an 20000 zufälligen Punkten, immer negativ.
- Lemma 2 und (∗) an je 3000 zufälligen periodischen Verläufen für SIRS (Raten 1 und 1, 1 und 1/30) und Gamma (Form 1,2, 1,5, 2): keine Verletzung über den Rundungsfehler hinaus. Beim SIRS ist Lemma 2 auf 10⁻⁸ eine Gleichung.
- Gegenprobe Gamma mit Form 6: (∗) und Lemma 2 werden verletzt gefunden.
- Zu Abschnitt 6: Formel (8) gegen die Definition, dazu (∗) und Lemma 2 für min(ζ, Exp(μ)) mit SIRS, Gamma 1,5, lebenslangem Schutz und SEIRS (μ = 0,5), ohne Verletzung. Gegenprobe SEIRS mit μ = 0,02: Lemma 2 wird verletzt gefunden.

## 8. Schwache Stellen

1. (6): Gleichheit über Laplace-Transformierte und das Abschneiden in der Vergangenheit.
2. Lemma 1 (iii): die Zurückführung auf s = 1 über konkav/konvex.
3. Folgerung 2 stützt sich ganz auf [Q] Abschnitt 4 bis 6 (gelesen in `../../pruefungen/pr-332.md`, kein Lean).
4. Folgerung 3 übernimmt [Q] Abschnitt 4 mit schwächeren Voraussetzungen an λ̄. Das ist hier nur an den zwei genannten Stellen begründet.
5. Neuheit: `../../literatur/2026-12-27_schutzverlauf-sirs-neuheit.md`. Nicht behauptet.
