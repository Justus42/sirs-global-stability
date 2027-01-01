# Verstärkungen des SIRS-Satzes: Herleitungen

27.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweise aus einer Erkundung, kein Lean, von keinem Mathematiker gelesen. Abschnitte 1 bis 3 hat am Stand `40e3ba3` eine andere Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-383.md`). Ihre Befunde sind danach eingearbeitet. Den Übertragungsschritt in Satz 7 hat sie beigetragen, eine dritte Sitzung hat ihn gelesen (`../../pruefungen/pr-386.md`). Die Abschnitte 4 bis 6 hat niemand gelesen. Neuheit nicht behauptet. Rechnungen in Gleitkomma sind Hinweise, keine Belege. Rangliste und Einordnung: `BERICHT.md`.
[Q] = `../schutzverlauf-klasse/SATZ.md`, [C] = `../schutzverlauf-sirs/SATZ.md`, [U] = `../schutzverlauf-ungleichung/SATZ.md`.

Modell wie in [Q] 1: ζ ist die Zeit von der Ansteckung bis zur Rückkehr der vollen Empfänglichkeit (die ansteckende Zeit zählt mit), P(t) = P(ζ > t), T = E ζ, S = 1 − P∗J, J = S·F, F = λ̄∗J, R0 = ∫λ̄, zulässig ist λ̄ ≤ c·P. Bedingung **(b)**: Re P̂(iω) = E sin(ωζ)/ω ≥ 0 für alle ω > 0.

## 1. Wie stark muss die Schutzdauer mindestens schwanken?

**Satz 1.** Gilt (b) und ist 0 < T < ∞, dann ist E ζ² ≥ π²T²/8. Der Variationskoeffizient (Standardabweichung geteilt durch Mittelwert) ist also mindestens √(π²/8 − 1) ≈ 0,4834. Die Schranke wird angenommen.

*Beweis.* E ζ² < ∞ darf man annehmen. Sei L > 0 und β = 2L²/π². Für 0 < z < L ist (Fourierreihen von z(L−z) und der Konstanten β)

```
z² − Lz + β = Σ_{k≥1} d_k sin((2k+1)πz/L) ,     d_k = 8L²/(π³(2k+1)) · (1 − 1/(2k+1)²) ≥ 0 .
```

Der Summand k = 0 fällt durch die Wahl von β weg. Die rechte Seite ist ungerade und 2L-periodisch, an Vielfachen von L ist sie 0, sonst liegt sie zwischen −β und β, denn auf (0, L) gilt β − L²/4 ≤ z² − Lz + β ≤ β. Für z ≥ L ist die linke Seite ≥ β, für z = 0 ist sie β. Also gilt „links ≥ rechts“ für alle z ≥ 0. Die Teilsummen sind gleichmäßig beschränkt und konvergieren überall. Mit z = ζ und Erwartungswert (dominierte Konvergenz) ist

```
E ζ² − L·T + 2L²/π² ≥ Σ d_k E sin(ω_k ζ) ≥ 0 ,     ω_k = (2k+1)π/L .
```

L = π²T/4 gibt E ζ² ≥ π²T²/8. *Schärfe:* Dichte π(1−z)sin(πz) auf [0,1], also P(z) = (1−z)cos πz + sin(πz)/π, hat T = 4/π², E ζ² = 2/π². (b) gilt, weil P(z) auf [−1,1] gerade fortgesetzt ein Vielfaches der Faltung von cos(πx) auf [−1/2,1/2] mit sich selbst ist, die Fouriertransformierte ist also ein Quadrat. ∎

**Keine Umkehrung:** Große Schwankung allein genügt nicht. Bei der Gammaverteilung mit Form 3 schwankt ζ um 58 Prozent und (b) ist verletzt.

## 2. Verletzt der Schutzverlauf (b), gibt es echte Dauerwellen

**Satz 2.** Sei T < ∞ und Re P̂(iω) < 0 für ein ω > 0. Dann gibt es für **jedes** R0 mit 1 < R0 < 1 + 2T·|Re P̂(iω)|/|P̂(iω)|² und jede genügend kleine Amplitude a > 0 ein zulässiges λ̄ mit ∫λ̄ = R0 (stetig, beschränkter Träger, **es hängt von a ab**) und eine nichtkonstante, positive Lösung auf ganz ℝ mit Periode 2π/ω, deren Grundschwingung die relative Amplitude a hat. Nimmt man die eigene Vergangenheit einer solchen Lösung als Start, läuft der Verlauf nie ins Gleichgewicht.

*Beweis.* Sei F* = (R0−1)/T, S* = 1/R0, J* = S*F*, λ̄ = R0·ℓ mit einer Wahrscheinlichkeitsdichte ℓ. Mit J = J*(1+u) wird aus dem Modell J = (1 − P∗J)·λ̄∗J die Gleichung

```
(1+u) = (1 − F*·P∗u)(1 + ℓ∗u)     (weil 1 − P∗J = S*(1 − F*·P∗u)) ,                                  (1)
```

und die Linearisierung hat auf der n-ten Schwingung e^{inωt} den Faktor Λ_n = 1 + F*P̂(inω) − ℓ̂(inω).

*(i) Λ_1 = 0 ist erreichbar.* Schreibe −P̂(iω) = A + iB mit A = |Re P̂| > 0 und B = (1 − E cos ωζ)/ω ≥ 0. B = 0 hieße cos ωζ = 1 fast sicher, dann wäre auch E sin ωζ = 0. Also B > 0. Sei θ ∈ (0, π) mit tan(θ/2) = A/B und d = θ/ω < π/ω. Dann zeigt 1 − e^{−iθ} = 2 sin(θ/2)·(sin(θ/2) + i cos(θ/2)) in dieselbe Richtung wie A + iB. Mit ε = F*|P̂(iω)|/(2 sin(θ/2)) = F*|P̂(iω)|²/(2A), also 0 < ε < 1, erfüllt das Maß ℓ₀ = (1−ε)δ_0 + εδ_d die Gleichung ℓ̂₀(iω) = 1 + F*P̂(iω).
*Dichte statt Punktmassen:* Die Ableitungen von (1−ε) + εe^{−iωd} nach ε und d sind −(1 − e^{−iθ}) und −iεωe^{−iθ}. Sie sind über ℝ linear unabhängig, denn Im[(1 − e^{iθ})·ie^{−iθ}] = cos θ − 1 ≠ 0. Ersetzt man beide Punktmassen durch genügend schmale glatte Buckel auf [0, ∞), lässt sich Λ_1 = 0 deshalb durch kleine Änderung von ε und d wieder herstellen.
*Zulässig:* E sin ωζ < 0 erzwingt P(ζ > π/ω) > 0. P wächst nie, ist also auf [0, π/ω] nach unten positiv beschränkt, und dort liegt der Träger.

*(ii) Λ_n ≠ 0 für n ≠ ±1.* Λ_0 = F*T > 0, Λ_{−n} ist zu Λ_n konjugiert. Nach Riemann-Lebesgue geht Λ_n → 1, also könnten nur endlich viele n ≥ 2 stören. Auf einem Intervall, auf dem ℓ positiv ist, gibt es eine glatte kleine Funktion p mit p̂(0) = p̂(iω) = 0 und p̂(inω) ≠ 0 für diese n, weil die Funktionen 1, cos ωt, sin ωt, cos nωt, sin nωt auf einem Intervall linear unabhängig sind. ℓ + τp mit kleinem τ > 0 hat dann Λ_n ≠ 0 für alle n ≠ ±1 und weiterhin Λ_1 = 0.

*(iii) Verzweigung.* Suche u = a(cos ωt + w) mit w ohne die Schwingungen n = ±1, im Raum der stetigen Funktionen auf dem Kreis der Länge 2π/ω. (1) geteilt durch a lautet: Linearteil + a·(glatter Rest) = 0. Unbekannt sind w und die zwei Zahlen (ε, d) in ℓ. Bei a = 0 ist w = 0 mit dem ℓ aus (i), (ii) eine Lösung. Die Ableitung nach w ist auf den übrigen Schwingungen umkehrbar (Identität plus kompakter Operator, kein Kern nach (ii)), die nach (ε, d) auf den Schwingungen ±1 nach (i). Sie hängt stetig differenzierbar von (ε, d) ab, weil das Verschieben eines glatten Buckels in L¹ stetig differenzierbar ist. Der Satz über implizite Funktionen gibt für jedes kleine a eine Lösung mit unverändertem R0, mit Werten (ε, d), also einem λ̄, die von a abhängen. Für kleines a sind J, F > 0 und S nahe 1/R0, also zwischen 0 und 1. Die Schwingung ±1 hat Anteil a/2 ≠ 0, also ist J nicht konstant. ∎

**Folgerung 3 (genaue Grenze für Gammaverteilungen).** ζ sei gammaverteilt mit Form k. Dann sind gleichwertig: **(1)** Für jedes zulässige λ̄ und jedes R0 > 1 läuft jeder Verlauf mit Infektion ins Gleichgewicht. **(2)** k ≤ 2, das heißt ζ schwankt um mindestens 1/√2 ≈ 71 Prozent seines Mittelwerts.
*Beweis.* k ≤ 1: [Q] Satz 1. 1 < k ≤ 2: [C]. k > 2: E sin ωζ = r^k sin(k·arctan(ωT/k)) mit r > 0 wird negativ, sobald k·arctan(ωT/k) in (π, 2π) liegt, dann Satz 2. ∎
**Folgerung 4.** Ansteckung über eine exponentiell verteilte Zeit I, danach unabhängig ein gammaverteilter Schutz D mit Form m: Für m = 1 pendelt sich jeder Verlauf ein ([C]). Für m > 1 gibt es eine Ansteckungskurve mit Wellen (sie lässt sich so wählen, dass nur während I angesteckt wird, die Kraft ist dabei im Allgemeinen nicht konstant), denn der Winkel von E e^{iωζ} läuft gegen (1+m)π/2 > π, erreicht also Werte in (π, 2π). m < 1 siehe Abschnitt 4.
**Folgerung 5.** Schwankt ζ um weniger als 48,3 Prozent, gibt es nach Satz 1 und 2 für beliebige Form der Verteilung einen zulässigen Verlauf der Ansteckungskraft mit Dauerwellen.

**Grenzen der Aussage.** „Es gibt eine Ansteckungskurve“ heißt nicht „bei dieser Krankheit“. Im Beweis ist die Kurve künstlich (viel Ansteckung sofort, der Rest später), und nahe an der Grenze reichen die R0-Werte nur knapp über 1 (Form 3: bis 1,31, Form 4: bis 1,72, `results/r0_range.txt`). Ob es darüber Wellen gibt, sagt Satz 2 nicht. „Jeder Verlauf“ und „es gibt Wellen“ beziehen sich auf Starts, bei denen am Anfang auch Geschützte und Genesene da sind.

## 3. Vorsicht oder Sättigung: J = S·g(F)

**Voraussetzungen**, für jede Stadt i:

1. **Schutz:** P_i fällt oder bleibt gleich, 0 < T_i < ∞, und P_i erfüllt Bedingung (C) aus [C] oder die Voraussetzung von [Q] Satz 1. Jede Stadt darf ihr eigenes P_i haben.
2. **Ansteckungskraft:** λ̄_ij ≥ 0 zulässig, integrierbar und von beschränkter Variation, die Matrix (∫λ̄_ij) ist irreduzibel (bei einer Stadt: ∫λ̄ > 0).
3. **g_i:** stetig, g_i(0) = 0, g_i fällt nie, g_i(x)/x steigt nie, und **0 < g_i'(0) < ∞**.
4. **R0 > 1**, R0 ist der Spektralradius von (g_i'(0)∫λ̄_ij), bei einer Stadt also g'(0)·∫λ̄.
5. **g_i ist an der Stelle F_i\* des Gleichgewichts differenzierbar.** F* hängt von λ̄ ab. „Bei jedem λ̄“ gilt der Satz also nur, wenn g_i auf ganz (0, ∞) differenzierbar ist. Bei g(x) = min(x, c) ist der Fall F* = c ausgenommen.
6. **Start** wie in [Q] 4: S_i(0) > 0 überall, F(0) ≠ 0 und F bei 0 rechtsstetig (oder schwächer: F nicht fast überall null), die Anfangsterme sind beschränkt und klingen ab.

Nicht erfasst ist zum Beispiel g(x) = x^p mit p < 1, denn dort ist g'(0) = ∞. Ob der Satz ohne 5 oder mit g'(0) = ∞ auch gilt, ist offen.

**Lemma 6.** Für Q(X) = ln⟨X⟩ − ⟨ln X⟩ gilt Q(g(F)) ≤ Q(F). (Gebraucht wird nur: g > 0 auf (0, ∞), g fällt nie, g(x)/x steigt nie.)
*Beweis.* h(x) = ln g(e^x) fällt nie und x − h(x) fällt nie. Sei x = ln F, Y = h(x) − ⟨h(x)⟩, V = (x − ⟨x⟩) − Y. Y und V sind beide nicht fallende Funktionen von x, ⟨V⟩ = 0. Also ⟨e^{Y+V}⟩ ≥ ⟨e^Y⟩ + ⟨e^Y V⟩ ≥ ⟨e^Y⟩ (Tschebyscheff). Links steht e^{Q(F)}, rechts e^{Q(g(F))}. ∎

**Satz 7.** Unter 1 bis 6 gibt es genau ein Gleichgewicht mit Infektion, und jeder solche Verlauf läuft dorthin.

*Herkunft des Beweises.* Die Schritte „Mittelwerte“ und „Eindeutigkeit“ sind von mir. Die Übertragung der Vorarbeiten („Dauerhafte Infektion“ und „Letzter Schritt“) stammt vom Prüfer dieses Textes (`../../pruefungen/pr-383.md`, Abschnitt 3) und ist hier übernommen. Eine dritte Sitzung hat sie gelesen (`../../pruefungen/pr-386.md`). Ihre drei Hinweise (Wahl von L₀, ρ und κ) sind eingearbeitet.

**Zwei Eigenschaften von g.** Sei G = max(1, max_i g_i'(0)). Weil g(x)/x nie steigt, ist g(x) ≤ g'(0)x, und für 0 < x < y ist 0 ≤ g(y) − g(x) ≤ (g(x)/x)(y − x) ≤ g'(0)(y − x). Also hat g die Lipschitz-Konstante g'(0) ≤ G. Wegen g'(0) > 0 und weil g nie fällt, ist g > 0 auf (0, ∞).

**Dauerhafte Infektion** (wie [Q] 4, mit g).
- *Beschränkt, kompakt.* Aus P_j∗J_j ≤ 1 folgt eine Schranke für ∫J_j über kurze Zeitstücke, also F ≤ C, und wegen S ≤ 1 auch J ≤ GC. S ist bis auf Anfangsterme Lipschitz-stetig, F gleichgradig stetig, also auch J = S·g(F). Grenzverläufe erfüllen wieder die Gleichungen.
- *(i) S > 0 auf Ω.* S' = ρ_0 − S·g(F) ≥ −GC·S mit dem Zufluss ρ_0 ≥ 0 in die Empfänglichen. Wäre S(t) = 0, dann S = 0 und J = 0 auf (−∞, t], also S(t) = 1. Widerspruch.
- *(ii) Aus F_i(t) = 0 für ein t folgt F = 0 überall.* J_j = 0 auf dem Zeitstück davor gibt mit S_j > 0 dort g_j(F_j) = 0, also F_j = 0. Das geht wie in [Q] längs der Wege und Kreise bis zu einer Halbachse (−∞, −m). Danach ist 0 ≤ F_i ≤ G·Σ_j λ̄_ij∗F_j ohne Anfangsterm, also F = 0 (Gronwall).
- *(iii) Wachstum.* Die Matrizen (g_i'(0)∫λ̄_ij) und (∫λ̄_ij·g_j'(0)) haben denselben Spektralradius R0 > 1. Wähle also ε, A, s > 0 so, dass ((1−ε)²g_j'(0)∫_0^A λ̄_ij e^{−sa}da) irreduzibel ist und Spektralradius 1 hat, mit linkem Eigenvektor c > 0. Wähle δ_g > 0 mit g_j(x) ≥ (1−ε)g_j'(0)x für alle j und x ≤ δ_g. Mit w_ij(u) = (1−ε)²g_j'(0)∫_u^A λ̄_ij(a)e^{−s(a−u)}da und E = Σ_i c_iΣ_j∫_0^A F_j(t−u)w_ij(u)du ist wegen Σ_i c_iw_ij(0) = c_j

```
E' = Σ_i c_i ( F_i − (1−ε)²Σ_j g_j'(0)∫_0^A λ̄_ij(u)F_j(t−u)du ) + sE ≥ sE ,   sobald alle S_j ≥ 1−ε und alle F_j ≤ δ_g auf [t−A, t] ,
```

  denn dort ist J_j ≥ (1−ε)·(1−ε)g_j'(0)F_j. *Wahl von L₀ und δ0:* C ist hier die Schranke für F, für J ist sie GC. Sei deshalb L₀ so groß, dass **GC·∫_{L₀}^∞P_j ≤ ε/3** für alle j ist, und δ0 = min(δ_g, ε/(3G·max_j T_j)). Ist M = max_i F_i ≤ δ0 auf [t−L₀−A, t] und sind die Anfangsterme S_{0,j} ≤ ε/3 auf [t−A, t], dann ist dort 1 − S_j ≤ ε/3 + G·δ0·T_j + ε/3 ≤ ε.
- *(iv) lim inf F_i > 0 in jeder Stadt.* Es ist S_i(t) ≥ S_i(0)e^{−GCt} > 0, und J > 0, wo F > 0 ist. Alles Weitere in [Q] 4 (iv) benutzt nur (i) bis (iii) und die gleichgradige Stetigkeit von F.

Auf Ω sind also F, S und J = S·g(F) nach unten durch positive Konstanten beschränkt.

**Mittelwerte.** Die Beweise von (∗) in [Q] 5 und [C] 4 benutzen nur S = 1 − P∗J und dass J und S beschränkt und nach unten positiv sind. In [C] 4 ist dabei **ρ = ⟨J⟩/⟨J/S⟩** zu lesen, hier also ⟨J⟩/⟨g(F)⟩ und nicht ⟨J⟩/⟨F⟩. (∗) sagt ⟨J/S⟩e^{⟨ln S⟩} ≥ ⟨J⟩, mit J/S = g(F) also Q(J_i) ≤ Q(g_i(F_i)). Zusammen mit Lemma 6 und dem Schritt für F = λ̄∗J in [Q] 5:

```
Q(J_i) ≤ Q(g_i(F_i)) ≤ Q(F_i) ≤ max_j Q(J_j) .
```

In der Stadt mit dem Maximum steht überall Gleichheit, dort sind S_i und J_i konstant, das Maximum ist 0, also sind alle J_j konstant. Jedes invariante Maß sitzt auf konstanten Lösungen.

**Eindeutigkeit.** Konstante Lösungen erfüllen J_i = g_i(x_i)/(1 + T_i g_i(x_i)) mit x_i = Σ_j J_j∫λ̄_ij. Die rechte Seite ist monoton und streng subhomogen, das Netz irreduzibel, also gibt es höchstens eine positive. Das invariante Maß liefert eine.

**Letzter Schritt** (in der Nähe bleiben, wie [Q] 5). Sei y = J − J*, σ = S − S*, φ = F − F* ab einer Zeit t_n, zu der der Verlauf nahe am Gleichgewicht ist, mit η_n → 0 wie dort. Dann ist

```
y_i = S_i*g_i'(F_i*)φ_i + g_i(F_i*)σ_i + Rest_i ,     Rest_i = S_i*( g_i(F_i) − g_i(F_i*) − g_i'(F_i*)φ_i ) + σ_i( g_i(F_i) − g_i(F_i*) ) .
```

*Paley-Wiener.* Der Faltungskern liegt in L¹. Zu zeigen ist, dass für Re z ≥ 0 aus (1 + g_i(F_i*)P̂_i(z))ĵ_i = S_i*g_i'(F_i*)Σ_j λ̄̂_ij(z)ĵ_j nur ĵ = 0 folgt. In der Stadt mit größtem |ĵ_i|/J_i* ist die rechte Seite höchstens e_i|ĵ_i| mit e_i = F_i*g_i'(F_i*)/g_i(F_i*) ∈ [0,1]. Links ist |1 + g_i(F_i*)P̂_i(z)| > 1, weil g_i(F_i*) > 0, Re P̂_i ≥ 0 und P̂_i ≠ 0 ist ([Q] 6, beides folgt aus Voraussetzung 1). Also ĵ = 0.
*Klein bleibt klein.* Weil g_i in F_i* differenzierbar ist, gilt |Rest_i| ≤ κ(r)·r mit r = max(|φ|, |σ|) und κ(r) → 0 für r → 0. **κ sei nicht fallend gewählt** (sonst nimm sup_{r' ≤ r} κ(r')). Mit C0, C1, C2 wie in [Q] wähle δ > 0 mit 8C0C1κ(3C1δ) ≤ 1, danach n mit η_n ≤ δ und 4C0C2η_n ≤ δ. Gilt |y| ≤ δ auf [0, τ), dann ist auf [0, τ+θ] für kleines θ r ≤ 3C1δ, also |y| ≤ C0(C2η_n + κ(3C1δ)·3C1δ) ≤ δ/4 + 3δ/8 < δ. Also |y| ≤ δ und r ≤ 3C1δ für alle Zeiten.
*Konvergenz.* Sei ℓ = lim sup |y|. Es ist lim sup r ≤ C1ℓ und immer κ(r) ≤ κ(3C1δ), also ℓ ≤ C0C1κ(3C1δ)ℓ ≤ ℓ/8. Also ℓ = 0. ∎

*Grenzen.* Für konstante Raten steht das Entsprechende in `../saettigung/SATZ.md`. Fällt g ab einer Stelle, trägt der Beweis nicht. Steigt g(x)/x, kann es mehrere Gleichgewichte geben.

## 4. Offen: verschieden lange geschützte Menschen und Krankheitstote

*Nachtrag 1.1.2027:* Für Vermutung 8 liegt ein Handbeweis vor, `../schutzverlauf-mischungen-alle/SATZ.md` (behauptet, von zwei anderen Sitzungen gelesen).

**Vermutung 8.** ζ = I + D mit T = E ζ < ∞, I exponentiell mit Rate c, D ≥ 0 unabhängig davon und eine **Mischung aus Exponentialzeiten** (endlich oder unendlich viele Raten, D = 0 mit positiver Wahrscheinlichkeit erlaubt). Dann gilt (∗), also Einpendeln für jedes zulässige λ̄, jedes R0 > 1 und jedes Netz. Mit Sterblichkeit (konstanter Zustrom, siehe unten) ist auch D = ∞ erlaubt, also ein lebenslang geschützter Anteil.

**Bedingung (b) gilt hier immer**, das Gleichgewicht ist also stets lokal stabil ([Q] Satz 4). Es ist nämlich

```
Re P̂(iω) = c·( E cos(ωD) + c·Re P̂_D(iω) ) / (c² + ω²) ,                                               (2)
```

und für eine Mischung sind E cos(ωD) = E γ²/(γ²+ω²) und Re P̂_D(iω) = E γ/(γ²+ω²) beide ≥ 0 (Mittel über die Rate γ).

**Nie steigendes Risiko genügt nicht.** So stand die Vermutung hier zuerst, und das war falsch. Gegenbeispiel des Prüfers (`../../pruefungen/pr-383-rest.md`), von mir nachgerechnet (`hazard_counterexample.py`, Intervallrechnung und ein zweiter Rechenweg): c = 1/4, D mit Risiko 1/2 bis zur Zeit 1 und danach 1/20. Dann ist E sin(ωζ) = −0,0020798… bei ω = 9/2, nach Satz 2 gibt es also Dauerwellen. Die Ansteckungskurve muss dafür extrem schmal sein (`../../pruefungen/pr-388.md`). Grund: In (2) ist Re P̂_D ≥ 0, aber E cos(ωD) kann negativ sein.

In Vermutung 8 stecken: Gruppen mit kurzem und langem, in jeder Gruppe exponentiell verteiltem Schutz, ein lebenslang geschützter Anteil bei Geburten und Todesfällen, und **Krankheitstote** bei konstantem Zustrom und Ansteckung nach Anzahl (S = S° − K∗J, K nicht wachsend; wer stirbt, kehrt nie in S zurück). Gammaverteilungen mit Form ≤ 1 sind Mischungen aus Exponentialzeiten. Mit gammaverteiltem D wäre die Grenze dann genau Form 1 (Folgerung 4).
*Bekannt:* mit der Zusatzbedingung „e^{ct}λ̄ fällt nie“ ([Q] Satz 2), und für konstante Raten mit drei Sterberaten (`../todesfaelle/SATZ.md`). Dazu käme der beliebige Verlauf der Ansteckungskraft.
*Teilergebnis (Skizze):* Der Beweis in [C] trägt, wenn 1/P̂ = cz + B(z) + Σ a_k/(1+B_k(z)) mit c ∈ ℝ, a_k ≥ 0 und Bernstein-Funktionen B, B_k, die bei 0 verschwinden. Das umfasst [Q] Satz 1 und [C] zugleich, aber nicht alle Mischungen ([C] Beispiel 3 enthält einen Teil).
*Teilergebnis für R0 ≤ 3* (behauptet, von einer anderen Sitzung gelesen: `../../pruefungen/pr-400.md`): `../schutzverlauf-mischungen/SATZ.md`, wenn keine Gruppe im Mittel länger als das 8-Fache des Durchschnitts braucht, eine Bevölkerung, samt Krankheitstoten. Für konstante Raten ist mehr bekannt, siehe dort.
*Schwierigste Stelle:* Eine Speicherfunktion oder schärfere Fassung von [C] Lemma 1. Ein Zertifikat, das nur vom Anteil der Genesenen abhängt, gibt es für Mischungen nach der Rechnung nicht (`results/lp1.txt`: für ein exponentielles D gefunden, für alle sechs Mischungen nicht). Ansätze mit zwei Veränderlichen blieben ohne klares Ergebnis.

## 5. Allmählich nachlassender Schutz

Kein neuer Satz. Für S' entsteht eine Kette von Momenten ohne Abschluss (S' = ∫γ'n − F∫γ²n, dann ∫γ³n und so weiter), und die Ungleichung (5) in [Q] überträgt sich bei großem F nicht. Vermutung B in [Q] bleibt nur gerechnet.

## 6. Rechnungen

`sh run_all.sh`, gut eine Minute.

| Datei | Was | Ergebnis |
|---|---|---|
| `cvlp.py` | kleinstes E ζ²/T² unter (b), lineares Programm auf Gitter | 1,2303 bis 1,2328, Satz 1 sagt 1,2337 (das Gitter prüft (b) nur an endlich vielen ω, liegt also etwas darunter) |
| `checks.py` | Ungleichung und Schärfe in Satz 1, Lemma 6 mit 100 000 Zufallsproben | keine Verletzung über den Abbruchfehler der Reihe (4·10⁻⁴) hinaus. Kontrolle g = x^1,5 schlägt wie erwartet an |
| `wave.py` | ausgerechnete Wellen für Form 2,2 / 2,5 / 3 / 4 | gefunden, Restfehler unter 10⁻¹⁵. Form 4, R0 = 1,70: Neuansteckungen schwanken zwischen 81 und 121 Prozent des Mittels. Form 2 und 1,5: keine, wie erwartet |
| `star6.py` | gezielte Suche nach Verletzungen von (∗), 24 Starts je Fall, F ≤ 100/T | Kontrollen Form 2,5 / 3 / 4: Verletzung gefunden. Kontrolle I = 0,05 mit D Form 1,5: **nicht** gefunden, die deutliche Verletzung liegt bei kürzeren Perioden, als die Suche abdeckt. Vermutung 8 in 13 Fällen (6 Mischungen, 3 Gammaformen unter 1, 4 mit Krankheitstoten): keine Verletzung. Für kurze Perioden ist das also schwächer |
| `threshold_table.py`, `threshold_check.py` | ab welcher Schwankung wird das Gleichgewicht instabil, wenn die Ansteckungskraft während einer kurzen ansteckenden Zeit konstant ist | siehe `BERICHT.md`. Zwischen Instabilität und Stabilität kann es Fenster geben, die Tabelle nennt die größte Schwankung mit Instabilität. Nur lokal |
| `hazard_counterexample.py` | nie steigendes Risiko genügt nicht | E sin(ωζ) < 0 mit Intervallrechnung |

Verworfen: Suche mit rückwärtigem Euler-Gitter (`star2.py`, hier nur noch als Fallsammlung, fand die Kontrolle Form 3 nicht) und die erste Suche `star.py` auf grobem Gitter (Scheinverletzungen, die auf dem feinen Gitter verschwinden).
