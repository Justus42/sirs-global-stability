# Zwei Varianten: Beide bleiben. Beweis für einen Prüfer

Stand 24.12.2026, Claude Opus 5.6 (KI). **Status: behauptet.** Dieser Text ist ein Handbeweis. Nachtrag: Satz 2 steht inzwischen in Lean und ist geprüft (`persistenceTheorem`, `../zwei-varianten-beide-bleiben-lean/BEWEIS.md`, `pruefungen/pr-230.md`), die Sätze 3 und 4 nicht. Von einer anderen Sitzung desselben KI-Modells gegengelesen, Umfang und Befunde in `pruefungen/pr-218.md` (Pull Request 221). Führt F3 aus `../zwei-varianten/HERLEITUNGEN.md` aus. Klartext: [ERGEBNIS.md](ERGEBNIS.md).

## 0. Modell und Aussagen

Städte i = 1..n, n ≥ 1, x_i = 1 − u_i − v_i − p_i − q_i.

    u_i' = x_i Σ_j W_ij u_j − γ1_i u_i     p_i' = γ1_i u_i − δ1_i p_i
    v_i' = x_i Σ_j M_ij v_j − γ2_i v_i     q_i' = γ2_i v_i − δ2_i q_i

**Voraussetzung (V):** W, M ≥ 0 und irreduzibel (für n = 1: W_11, M_11 > 0), alle γ1_i, γ2_i, δ1_i, δ2_i > 0. Sonst nichts, auch nicht δ1 = δ2.

**Bezeichnungen.** Δ: alle Zustände mit x, u, v, p, q ≥ 0, kompakt in R^(4n). φ_t: Fluss auf Δ. |v| = Σ v_i. Γ1 = diag(γ1), Γ2 = diag(γ2). R1 = ρ(Γ1⁻¹W), R2 = ρ(Γ2⁻¹M). E0 = (0,0,0,0). Ist R1 > 1, dann ist E1 = (u¹, 0, p¹, 0) das Gleichgewicht nur mit Variante 1, x¹ die Empfänglichen dort. E2 = (0, v², 0, q²) und x² entsprechend. **Eindringzahlen:** I2 = ρ(Γ2⁻¹ diag(x¹) M), I1 = ρ(Γ1⁻¹ diag(x²) W).

**Satz 1 (eine Variante bleibt).** Es gelte (V), R2 > 1, und entweder R1 ≤ 1 oder I2 > 1. Dann gibt es η > 0, nur von den Raten abhängig: Zu jedem Start in Δ mit v(0) ≠ 0 gibt es t0 mit v_i(t) ≥ η für alle Städte i und alle t ≥ t0.

**Satz 2 (beide bleiben).** Es gelte (V), R1 > 1, R2 > 1, I1 > 1, I2 > 1. Dann gibt es η > 0, nur von den Raten abhängig: Zu jedem Start in Δ mit u(0) ≠ 0 und v(0) ≠ 0 gibt es t0 mit x_i, u_i, v_i, p_i, q_i ≥ η in allen Städten für alle t ≥ t0.

**Satz 3 (gemeinsames Gleichgewicht).** Unter den Voraussetzungen von Satz 2 gibt es mindestens ein Gleichgewicht mit beiden Varianten.

**Satz 4 (fast nichts pendelt sich ein).** Zusätzlich zu Satz 2 gebe es genau ein Gleichgewicht c mit beiden Varianten, und die Jacobi-Matrix in c habe einen Eigenwert mit positivem Realteil. Dann gibt es r > 0, nur von den Raten abhängig, sodass für alle Starts in Δ außer einer Menge vom Lebesgue-Maß null gilt: Mindestens ein u_i oder v_i hat limsup − liminf ≥ r. Insbesondere läuft der Verlauf gegen kein Gleichgewicht.

- **„Fast“ in Satz 4:** Die Ausnahmen haben im 4n-dimensionalen Raum aller Zustände Volumen null. Zieht man alle Anteile zufällig, auch die der Immunen, ist die Wahrscheinlichkeit für eine Ausnahme null. Für einen bestimmten Start folgt daraus nichts, auch nicht für die Menge der Starts ohne Immune (p = q = 0), denn die hat selbst Volumen null. Satz 1 und 2 gelten dagegen für jeden Start mit der betreffenden Variante.
- **Eigenwert in Satz 4:** „Instabil“ im üblichen Sinn (nicht Lyapunov-stabil) ist weniger und reicht für den Beweis nicht. Liegen alle Eigenwerte links oder auf der imaginären Achse, sagt Satz 4 nichts.
- η und r sind nicht als Zahl angegeben, bewiesen ist nur, dass es sie gibt. r kann winzig sein und gilt für mindestens eine Infiziertenzahl in mindestens einer Stadt, nicht für alle. t0 hängt vom Start ab und wird beliebig groß, wenn v(0) klein ist.
- R1, R2 > 1 steht in Satz 2 nur, damit E1 und E2 existieren. I2 > 1 erzwingt R2 > 1, denn x¹ ≤ 1 und ρ ist monoton.
- Satz 1 braucht nichts über I1. Jede Variante wird für sich behandelt, eine „azyklische Überdeckung des Randes“ kommt nicht vor.

## 1. Benutzte Sätze

| Satz | Voraussetzungen | hier erfüllt, weil | Fundstelle |
|---|---|---|---|
| **H**, Hauptsatz für eine Variante (y, z): R0 ≤ 1: E0 stabil und zieht alles an. R0 > 1: genau ein endemisches Gleichgewicht, stabil, zieht jeden zulässigen Start mit y(0) ≠ 0 an | W ≥ 0 irreduzibel, γ > 0, δ > 0, endlich viele Städte | (V). Benutzt nur für v = 0 **und** q = 0 (bzw. u = p = 0), siehe Lemma 4 | Lean `SIRS.thresholdBehaviour`, `lean/SIRS/Threshold/Main.lean`, `pr-034` |
| Perron-Frobenius: Eine nichtnegative irreduzible Matrix hat zu ρ > 0 einen positiven linken und rechten Eigenvektor | irreduzibel, ≥ 0 | x > 0 in E0, E1, E2 | Lehrbuch |
| Grundsätze zu Differentialgleichungen: eindeutig, stetig und C¹ vom Start abhängig | Feld C¹ | Feld ist ein Polynom | Lehrbuch |
| Heine-Borel, Fubini | – | – | Lehrbuch |

**Kein Satz der Persistenztheorie wird benutzt.** Lemma 5 ist die Methode der gemittelten Lyapunov-Funktion (Hofbauer 1981, Hutson 1984) für einen Vektor statt einer Zahl, hier vollständig bewiesen. Abschnitt 10 vergleicht mit der Literatur.

## 2. Vorbereitung

**Lemma 1.** Zu jedem Start in Δ gibt es genau eine Lösung für alle t ≥ 0, sie bleibt in Δ, und (t, s) ↦ φ_t(s) ist stetig.
*Beweis.* Mit x als eigener Größe gilt x_i' = δ1_i p_i + δ2_i q_i − x_i(Σ W_ij u_j + Σ M_ij v_j), und die Summe je Stadt bleibt 1. Ist eine der fünf Größen null und sind die übrigen ≥ 0, dann ist ihre Ableitung ≥ 0. Für ein lokal Lipschitz-stetiges Feld bleibt damit der nichtnegative Bereich invariant. Δ ist kompakt, also gibt es keine Explosion. ∎

**Lemma 2.** Sei s ∈ Δ. (a) x_i(t) > 0 für alle i und t > 0. (b) Ist v(0) ≠ 0, dann ist v_i(t) > 0 und q_i(t) > 0 für alle i und t > 0. Ebenso für u, p. (c) Ist v(0) = 0, dann v ≡ 0 und q_i(t) = q_i(0)e^(−δ2_i t).
*Beweis.* (a) x_i' ≥ −C x_i mit einer Konstanten C. Einmal positiv, bleibt x_i also positiv. Wäre x_i = 0 auf [0, τ], τ > 0, dann auch x_i' = 0, also p_i = q_i = 0 dort, damit p_i' = q_i' = 0, also u_i = v_i = 0 und x_i = 1, Widerspruch. (b) v_i' ≥ −γ2_i v_i, einmal positiv bleibt also positiv. Ist v_j > 0 für t > 0 und M_ij > 0, dann ist v_i(t) ≥ ∫_0^t e^(−γ2_i(t−s)) x_i M_ij v_j ds > 0. Wegen der Irreduzibilität erreicht man so jede Stadt. q_i folgt aus q_i' = γ2_i v_i − δ2_i q_i. (c) Eindeutigkeit. ∎

**Lemma 3.** Sei x̂ > 0 und ρ(Γ2⁻¹ diag(x̂) M) > 1. Dann gibt es w > 0 (alle Einträge), κ > 0 und eine Zahl a < 1, sodass für jeden Zustand mit x_i ≥ a x̂_i für alle i gilt: wᵀ(diag(x)M − Γ2) ≥ κ wᵀ (eintragsweise).
*Beweis.* K = diag(x̂)MΓ2⁻¹ ist irreduzibel und hat dasselbe ρ wie Γ2⁻¹diag(x̂)M (ähnlich). Sei wᵀK = ρwᵀ, w > 0. Dann ist wᵀdiag(x)M ≥ a wᵀdiag(x̂)M = aρ wᵀΓ2. Wähle a < 1 mit aρ > 1 und κ = (aρ − 1) min γ2. ∎

Das ist keine Linearisierung: Die Gleichung v' = (diag(x)M − Γ2)v gilt exakt, mit dem tatsächlichen x.

## 3. Lemma 5, das Kernstück

**Lemma 5.** Sei K ⊂ Δ kompakt und φ_t(K) ⊂ K für t ≥ 0. Jeder Verlauf in K mit v = 0 laufe gegen ein Gleichgewicht e mit ρ(Γ2⁻¹ diag(x^e) M) > 1, x^e > 0. Dann gibt es η > 0: Zu jedem s ∈ K mit v(0) ≠ 0 gibt es t0 mit |v(t)| ≥ η für alle t ≥ t0.

*Beweis.* Für s ∈ K sei Φ(t, s) die Lösungsmatrix von z' = (diag(x(φ_t s))M − Γ2)z, Φ(0, s) = 1. Sie ist nichtnegativ und stetig in (t, s), und es gilt v(t) = Φ(t, s)v(0). Sei Σ = {θ ≥ 0, |θ| = 1} und g = max γ2_i. Aus z_i' ≥ −g z_i folgt |Φ(t, s)θ| ≥ e^(−gt) für θ ∈ Σ.

1. *Auf dem Rand verdoppelt sich alles.* Sei s ∈ K mit v = 0 und θ ∈ Σ. Der Verlauf läuft gegen ein e wie oben. Ab einer Zeit T0 ist also x_i ≥ a x^e_i, und mit w, κ aus Lemma 3 wächst wᵀz(t) mindestens wie e^(κ(t−T0)). Weil z(T0) ≠ 0 und w > 0 ist, gilt |z(t)| → ∞. Es gibt also T > 0 mit |Φ(T, s)θ| > 2.
2. *Gleichmäßig.* Die Mengen O_T = {(s, θ) ∈ K × Σ : |Φ(T, s)θ| > 2} sind offen in K × Σ und überdecken die kompakte Menge {s ∈ K : v = 0} × Σ. Endlich viele, zu T_1, …, T_m, reichen. Ihre Vereinigung enthält dann für ein ε > 0 auch alle (s, θ) mit |v(s)| ≤ ε (sonst gäbe es eine Folge außerhalb mit |v| → 0, und ihr Häufungspunkt läge außerhalb, aber auf dem Rand). Sei T* = max T_k.
3. *Kleine Werte wachsen.* Ist s ∈ K, 0 < |v(s)| ≤ ε, dann gibt es mit θ = v/|v| ein T_k ≤ T* mit |v(T_k)| > 2|v(0)|. Bliebe |v| immer ≤ ε, könnte man das unbegrenzt wiederholen und |v| würde unbeschränkt. Also gibt es t1 mit |v(t1)| > ε.
4. *Danach nie wieder unter η = εe^(−gT\*).* Sei t > t1 mit |v(t)| < ε und t' < t die letzte Zeit davor mit |v(t')| = ε. Nach 3. ist |v(t' + T_k)| > 2ε für ein T_k ≤ T*. Auf (t', t] ist aber |v| < ε, also t < t' + T*. Mit v_i' ≥ −g v_i folgt |v(t)| ≥ e^(−gT*)ε. ∎

Zusatz: t1 ≤ T*·(1 + log2(ε/|v(0)|)) für |v(0)| ≤ ε.

## 4. Lemma 4: der Rand mit Restimmunität

Hier liegt die Stelle, die eine Skizze leicht übersieht. Auf {v = 0} kann noch q ≠ 0 sein. Bei δ1 ≠ δ2 ist (u, p + q) dann **keine** Lösung des Modells mit einer Variante, H gilt also nicht direkt.

**Lemma 4.** Sei s ∈ Δ mit v = 0. Ist u(0) = 0 oder R1 ≤ 1, dann φ_t(s) → E0. Ist R1 > 1 und u(0) ≠ 0, dann φ_t(s) → E1.

*Beweis.* Ist u(0) = 0, dann ist u ≡ v ≡ 0, und p, q klingen ab. Sei u(0) ≠ 0. G = {v = 0, q = 0} ist kompakt und invariant, und der Fluss auf G ist genau das Modell mit einer Variante. Sei A = ω(s). A ist nicht leer, kompakt und φ_t(A) = A. Wegen q(t) → 0 ist A ⊂ G.

(∗) *Ist e ein in G stabiles Gleichgewicht, das jeden Verlauf mit Start in A anzieht, dann ist A = {e}.* Sei ε > 0 und ξ > 0 so, dass Starts in G im Abstand < ξ von e immer im Abstand < ε bleiben. Jedes b ∈ A erreicht den Abstand < ξ zu einer Zeit T_b, wegen der Stetigkeit auch eine Umgebung von b zur selben Zeit. Endlich viele Umgebungen überdecken A. Also liegt φ_T(A) für ein T ganz im Abstand < ε von e. Aber φ_T(A) = A, und ε war beliebig.

*R1 ≤ 1:* H gibt, dass E0 in G stabil ist und alles anzieht. Mit (∗) ist A = {E0}.

*R1 > 1:* Wende Lemma 5 mit vertauschten Varianten auf K = {v = 0} an. Verläufe in K mit u = 0 laufen gegen E0, dort ist x = 1 und die Zahl ist R1 > 1. Also ist |u(t)| ≥ η' für große t, und u ≠ 0 auf ganz A. Nach H ist E1 in G stabil und zieht jeden Verlauf mit Start in A an. Mit (∗) ist A = {E1}. ∎

Reihenfolge ohne Zirkel: Lemma 5 setzt Lemma 4 nicht voraus. Lemma 4 benutzt Lemma 5 nur auf {v = 0}, wo der Rand {u = v = 0} elementar ist.

## 5. Beweis der Sätze 1 und 2

**Satz 1.** Setze K = Δ in Lemma 5. Nach Lemma 4 laufen Verläufe mit v = 0 gegen E0 (Zahl R2 > 1) oder, nur wenn R1 > 1, gegen E1 (Zahl I2 > 1). x¹ > 0 gilt, weil sonst u¹_i = 0 wäre, gegen Lemma 2. Also |v(t)| ≥ η0 für t ≥ t1.
*In jeder Stadt:* K0 = {s ∈ Δ : |v| ≥ η0} ist kompakt, und s ↦ min_i v_i(φ_1(s)) ist darauf stetig und nach Lemma 2 positiv. Sei η > 0 das Minimum. Für t ≥ t1 + 1 ist φ_(t−1)(s) ∈ K0, also v_i(t) ≥ η. ∎

**Satz 2.** Satz 1 für beide Varianten gibt |u|, |v| ≥ η0 ab einer Zeit. Auf der kompakten Menge {|u| ≥ η0, |v| ≥ η0} sind nach Zeit 1 alle x_i, u_i, v_i, p_i, q_i positiv (Lemma 2) und haben ein positives Minimum. ∎

**Wo die Voraussetzungen gebraucht werden.** Irreduzibel: Lemma 2, Lemma 3 und H. δ > 0: H und Lemma 2 (a). Ohne Nachschub an Empfänglichen gäbe es kein E1. I2 > 1: nur in Lemma 5, Schritt 1.

**Umkehrung (wird sonst nirgends benutzt).** *Es gelte (V), R1 > 1 und I2 < 1. Dann gibt es eine Umgebung von E1 in Δ, aus der jeder Verlauf v → 0 hat. Sie enthält Starts, bei denen beide Varianten in allen Städten vorkommen.* Der Gedanke stammt aus der Prüfung (`pruefungen/pr-218.md`, Abschnitt 4), hier ausgeführt. Er ersetzt einen früheren Verweis auf Gatti und Como.

*Beweis.*
1. *Nahe E1 schrumpft v.* Wie in Lemma 3 gibt es w > 0 mit wᵀdiag(x¹)M = I2·wᵀΓ2. Wähle a > 1 mit aI2 < 1 und κ = (1 − aI2) min γ2 > 0. Auf N = {s ∈ Δ : x_i < a x¹_i für alle i} ist dann (wᵀv)' ≤ −κ wᵀv. N ist offen in Δ und enthält E1, denn x¹ > 0.
2. *Ohne Variante 2.* Sei G = {v = 0, q = 0} und B = {s ∈ G : |s − E1| ≤ ρ}. Nach H ist E1 in G stabil. Für kleines ρ > 0 bleiben Verläufe aus B also in N, und in B ist u ≠ 0. Nach H laufen sie alle gegen E1. Mit der Stabilität und der Überdeckung wie in (∗), angewandt auf das kompakte B, gibt es ein gemeinsames T > 0 mit |φ_T(s) − E1| < ρ/2 für alle s ∈ B.
3. *Mit wenig Variante 2.* Sei C = max_i γ2_i/(δ2_i w_i) und C_ε = {s ∈ Δ : |(u, p) − (u¹, p¹)| ≤ ρ, wᵀv ≤ ε, q_i ≤ Cε für alle i}. Für s ∈ C_ε liegt (u, p, 0, 0) in B, und der Abstand zu s geht mit ε gegen null. φ ist auf [0, T] × Δ gleichmäßig stetig, und {φ_t(s) : s ∈ B, t ≤ T} ist eine kompakte Teilmenge von N. Für kleines ε bleibt also jeder Verlauf aus C_ε bis T in N, und zur Zeit T ist |(u, p) − (u¹, p¹)| ≤ ρ. In N fällt wᵀv, also v_i ≤ ε/w_i, und dann ist q_i' < 0, sobald q_i > Cε. Damit ist φ_T(C_ε) ⊂ C_ε.
4. Wiederholen: Der Verlauf bleibt für immer in N, und wᵀv ≤ εe^(−κt) → 0. C_ε ist eine Umgebung von E1 in Δ. ∎

Sind R1, R2 > 1, dann ist das Kriterium für „beide bleiben von jedem Start aus“ also bis auf den Grenzfall I1 = 1 oder I2 = 1 genau. Der Grenzfall ist hier nicht behandelt.

## 6. Beweis von Satz 3

Mit r = γ1/δ1, r' = γ2/δ2, U = (1+r)u, V = (1+r')v und A_ij = (1+r_i)W_ij/(γ1_i(1+r_j)), B_ij = (1+r'_i)M_ij/(γ2_i(1+r'_j)) sind die Gleichgewichte (p = ru, q = r'v) genau die Lösungen von U = xAU, V = xBV, x = 1 − U − V. Für U, V > 0 in [0,1]ⁿ ist das gleichwertig zu (U, V) = F(U, V) mit

    F_U = (1−V)·AU/(1+AU),   F_V = (1−U)·BV/(1+BV)   (stadtweise).

(x > 0 folgt dann aus x = U/(AU).) F_U wächst in U und fällt in V, F_V umgekehrt. Sei U¹ = 1 − x¹ und V² = 1 − x² aus E1, E2, also U¹ = AU¹/(1+AU¹) und V² = BV²/(1+BV²). diag(x¹)B ist ähnlich zu Γ2⁻¹diag(x¹)M, hat also einen Vektor h > 0 mit diag(x¹)Bh = I2·h. Ebenso k > 0 mit diag(x²)Ak = I1·k. Für kleines ε > 0:

- F_U(U¹, εh) = (1−εh)·U¹ ≤ U¹,
- F_V(U¹, εh) = εI2h/(1+εBh) ≥ εh, sobald εBh ≤ I2 − 1,
- spiegelbildlich F_V(εk, V²) ≤ V² und F_U(εk, V²) ≥ εk.

Mit der Monotonie bildet F den kompakten konvexen Quader {εk ≤ U ≤ U¹, εh ≤ V ≤ V²} stetig in sich ab. Nach Brouwer gibt es dort einen Fixpunkt (oder ohne Brouwer: Die Iteration ab (U¹, εh) ist monoton und konvergiert). Dort sind U, V > 0. ∎

## 7. Beweis von Satz 4

**Schritt 1, quadratische Form.** Sei J die Jacobi-Matrix in c, N = 4n. Wähle 0 < κ < größter Realteil, sodass J − κ keinen Eigenwert auf der imaginären Achse hat. Dann gibt es ein symmetrisches S, für das P = JᵀS + SJ − 2κS positiv definit ist, und einen Vektor e mit eᵀSe > 0. (Zerlege R^N in die invarianten Räume von J − κ zu Eigenwerten rechts und links. Mit L± = J − κ auf dem jeweiligen Raum nimm S₊ = ∫_0^∞ exp(−tL₊)ᵀexp(−tL₊)dt und S₋ = −∫_0^∞ exp(tL₋)ᵀexp(tL₋)dt. e liegt im rechten Raum.)

**Schritt 2.** Es gibt r0 > 0, sodass Z = {s ∈ Δ : |φ_t(s) − c| ≤ r0 für alle t ≥ 0} das Maß null hat. Für zwei Verläufe a, b in dieser Kugel und d = a − b ist d' = J̄(t)d mit |J̄(t) − J| ≤ Lr0. Also (dᵀSd)' ≥ 2κ dᵀSd + dᵀPd − 2|S|Lr0|d|² ≥ 2κ dᵀSd für kleines r0. Wäre dᵀSd > 0 zur Zeit 0, wüchse es exponentiell, ist aber beschränkt. Für a, b ∈ Z ist also (a−b)ᵀS(a−b) ≤ 0. Jede Gerade in Richtung e trifft Z deshalb höchstens einmal. Z ist abgeschlossen, nach Fubini also vom Maß null.

**Schritt 3.** Auch Z* = ∪_(k∈ℕ) {s ∈ Δ : φ_k(s) ∈ Z} hat Maß null: φ_k ist auf einer offenen Umgebung von Δ definiert, injektiv und C¹ mit invertierbarer Ableitung, Urbilder von Nullmengen sind also Nullmengen. Z* enthält jeden Start, dessen Verlauf irgendwann für immer im Abstand ≤ r0 von c bleibt.

**Schritt 4, Mindestgröße der Schwankung.** Sei K1 die kompakte Menge der Zustände mit allen Größen ≥ η aus Satz 2. *Es gibt r > 0: Jede nicht leere kompakte Menge A ⊂ K1 mit φ_t(A) = A, auf der jedes u_i und v_i um weniger als r schwankt, liegt im Abstand < r0 von c.* Sonst gäbe es Mengen A_k mit Schwankung < 1/k und Punkte a_k ∈ A_k mit |a_k − c| ≥ r0. Durch a_k geht ein für alle t ∈ R definierter Verlauf in A_k. Eine Teilfolge konvergiert auf beschränkten Zeiten gleichmäßig gegen einen Verlauf auf ganz R in K1 mit konstantem u und v. Dann ist p_i' = γ1_i u_i − δ1_i p_i mit konstantem u_i, und p_i ist für t → −∞ nur beschränkt, wenn es konstant ist. Ebenso q_i. Der Grenzverlauf ist also ein Gleichgewicht in K1, somit c, im Widerspruch zu |a − c| ≥ r0.

**Schluss.** Sei s ein Start mit u(0), v(0) ≠ 0 (die übrigen haben Maß null). Nach Satz 2 ist ω(s) ⊂ K1. Ist limsup − liminf < r für alle u_i und v_i, dann liegt ω(s) nach Schritt 4 im Abstand < r0 von c, der Verlauf bleibt ab einer Zeit im Abstand ≤ r0, und s ∈ Z*. ∎

## 8. Das Drei-Städte-Beispiel (Beispiel D)

W = [[3,1,1],[0,2,4],[3,0,1]], M = [[2,6,0],[0,5,2],[1,0,0]], γ = 1, δ = 1/100.

| Voraussetzung | Stand |
|---|---|
| (V), R1, R2 > 1, I1, I2 > 1 | in Lean (`threeCityTheorem`, `single₁_valid`, `single₂_valid`, `one_lt_R0₁`, `one_lt_R0₂`), `pr-213` |
| genau ein gemeinsames Gleichgewicht c | in Lean, ebenda |
| J in c hat einen Eigenwert mit positivem Realteil | exakt mit zwei Programmen, `pr-206` (genau zwei). Hier zusätzlich ein drittes: S mit Brüchen, κ = 1/500, alle Eigenschaften aus Schritt 1 exakt geprüft (`code/pruefe_beweis.py`) |
| **Folgerung Satz 2: beide bleiben in allen drei Städten** | in Lean (`threeCityPersistence`), `pr-230` |
| **Folgerung Satz 4: fast jeder Start schwankt dauerhaft, mit Mindestgröße** | **Handbeweis, behauptet** |
| Schwankung ist eine regelmäßige Welle, Periode rund 355 | **nur Simulation** |

`pr-206`, Abschnitt 4, hatte schon ohne Satz 2 hergeleitet, dass fast kein Start sich einpendelt. Neu sind hier die untere Schranke, die Mindestgröße der Schwankung und ein Beweis ohne den Satz über Zentrumsmannigfaltigkeiten. Für Beispiel C (zwei Städte) gilt dasselbe mit den exakten Zahlen aus `pr-206`, dort ohne Lean.

**Nicht bewiesen:** dass es eine periodische Lösung gibt, dass fast alle Starts zur selben Welle laufen, dass ein bestimmter Start schwankt, eine Zahl für η oder r (der Prüfer kommt für den Hilfsradius r0 aus Abschnitt 7 mit einer nicht optimierten Form nur auf etwa 10⁻¹⁰, Gleitkomma; simuliert schwanken die Infiziertenzahlen um 0,0035 bis 0,008), und dass die Varianten sich in der Führung abwechseln.

## 9. Angriff (Gleitkomma, nur Hinweise)

`code/angriff.py`, Ausgaben in `code/results/`: Zufallsnetze mit 2, 3 oder 5 Städten, Kopplung zwischen den Städten mal 1, 10⁻¹, 10⁻³ oder 10⁻⁶, Immunität etwa 1,6- bis 10.000-mal so lang wie die Infektion, beide Eindringzahlen > 1. Je Netz fünf ungünstige Starts: beide selten in voll empfänglicher Bevölkerung; je eine Variante mit 10⁻⁹ in einer Stadt und 10⁻¹² mal Gleichgewicht sonst; 99,9 % immun nach Variante 2; große Welle von Variante 1 bei 10⁻³⁰ von Variante 2. Gerechnet in Logarithmen, damit nichts durch Runden auf null verschwindet.

| Lauf | Netze | Läufe | Variante verschwindet |
|---|---|---|---|
| Positivkontrolle, I2 < 0,97 (Startwert 1) | 24 | 120 | 120 von 120, wie erwartet |
| Angriff (Startwerte 2 und 3) | 320 | 1.600 | 0 |
| Angriff knapp, I2 = 1,002 (Startwert 4) | 80 | 400 | 0 |

Beim knappen Angriff war Variante 2 in 33 der 400 Läufe am Ende noch sehr selten (Gesamtzahl unter e⁻²⁵, im Extremfall e⁻³⁶⁷⁷). In allen 33 nahm sie zu. Diese 33 sind also streng genommen unentschieden. Der einzeln nachgerechnete seltenste Fall kommt bei längerer Laufzeit zurück (`code/einzelfaelle.py`, zwei Lösungsverfahren).

**Wie selten eine Variante wird.** In 146 von 800 Läufen (Startwert 3) lag eine Variante in der zweiten Hälfte zeitweise in mindestens einer Stadt unter 10⁻⁹. Seltenster Wert, der in den nachgerechneten Fällen auf Dauer wiederkehrt: drei Städte, Immunität 1.170- bis 2.880-mal so lang wie die Infektion, I1 = 1,039, I2 = 1,603. Zwei Starts enden dort in derselben Dauerwelle, in der Variante 1 in jedem Umlauf auf e⁻⁶⁷ ≈ 10⁻²⁹ fällt (LSODA und BDF gleich, Startwert 3000099). In `results/attack_3.txt` steht mit e⁻⁹⁸ ein noch seltenerer Wert (Startwert 3000023, I2 = 1,007). Er ist nur ein Übergang: Bei längerer Laufzeit bleiben dort beide bei e⁻⁵·³ und e⁻¹⁰·⁶ (Summe über die Städte; vom Prüfer und in `code/einzelfaelle.py` nachgerechnet; dort bricht einer von zwei LSODA-Läufen mit NaN ab, der andere und beide BDF-Läufe stimmen überein). Beispiel D ist milde: seltenster Wert auf Dauer 7·10⁻⁵ (Variante 2, Stadt 3).

**Einzelschritte** (`code/pruefe_beweis.py`): Die Iteration aus Satz 3 endete in 60 von 60 Netzen aus beiden Ecken in demselben gemeinsamen Gleichgewicht, Restfehler < 10⁻¹⁵. Dass es immer nur eines gibt, folgt daraus nicht. Verdopplungszeiten aus Lemma 5 für Beispiel D bei 120 zufälligen Randzuständen je Variante: höchstens 388 (Variante 2) und 309 (Variante 1). Vorher kann die seltene Variante bis auf das 10⁻⁶-Fache fallen.

## 10. Was bekannt ist

Suche am 24.12.2026 über alphaXiv, Websuche und Crossref. Begrenzt, kein Beleg für Neuheit.

| Arbeit | Inhalt | Verhältnis zu den Sätzen 1 bis 4 | gelesen |
|---|---|---|---|
| Hutson 1984, [10.1007/BF01540776](https://doi.org/10.1007/BF01540776); Garay und Hofbauer 2003, [10.1137/S0036141001392815](https://doi.org/10.1137/S0036141001392815) | gemittelte Lyapunov-Funktionen | Methode von Lemma 5 | nur Beschreibung |
| Hofbauer und Schreiber 2010, [10.1016/j.jde.2009.11.010](https://doi.org/10.1016/j.jde.2009.11.010), arXiv 1005.4146 | x_i' = A_i(x)x_i mit irreduziblen Matrizen. Theorem 3: robust permanent, wenn der Rand eine Morse-Zerlegung hat und auf jedem Teil für jedes invariante Maß eine Eindringrate positiv ist | **Allgemeines Prinzip hinter Satz 2.** Passt nicht wörtlich: p und q sind dort nicht vorgesehen, und man muss trotzdem Lemma 4 beweisen, also den Hauptsatz kennen | Abschnitte 2, 3 teilweise, Theorem 3 |
| Avram, 26.11.2026, arXiv 2611.35346 | Theorem 6: zwei Varianten, zwei Bevölkerungsgruppen, beide Eindringzahlen > 1 **und gleiche Freisetzungsraten h1 = h2** ⇒ beide bleiben gleichmäßig. Für ungleiche Raten nur Teilergebnisse, die allgemeine Frage ist dort das offene Problem 1. Theorem 14: zwei Orte mit Immunstufen, aber nur **unter der Annahme**, dass der Rand sich gutartig verhält | **Auch nah.** In Theorem 6 gibt es keine Immunität, der Rand ist monoton. Bei nachlassender Immunität ist er das nicht, dort hilft bei uns der Hauptsatz | Theoreme 5, 6, 14 mit Beweis |
| Qiu, Kong, Li, Martcheva 2013, [10.1016/j.jmaa.2013.03.042](https://doi.org/10.1016/j.jmaa.2013.03.042), Autorenfassung people.clas.ufl.edu/maia/files/VectorHostTwoPatch.pdf | Überträger (Mücken), n Orte, Wanderung der Wirte. **Theorem 4.2:** zwei Varianten, beide Eindringzahlen > 1 ⇒ alle Infizierten in allen Orten auf Dauer ≥ ε, ε unabhängig vom Start, und es gibt ein gemeinsames Gleichgewicht. Gilt für Starts, bei denen alle infizierten Gruppen in allen Orten schon positiv sind, und für das reduzierte System, in dem sich die Bevölkerungszahlen schon eingestellt haben. Für zwei Orte und unter Zusatzbedingungen (Theorem 5.2): fast alle Verläufe laufen gegen ein Gleichgewicht | **Am nächsten, gleiche Bauart wie Satz 2 und 3, ohne Immunität:** Genesene Wirte sind sofort wieder empfänglich. Der Beweis benutzt einen Vergleichssatz für monotone Systeme und Thieme 1993, Theorem 4.6. Der Vergleich gilt bei nachlassender Immunität nicht. Dauerhaftes Schwanken wird dort nicht behandelt | Modell, Abschnitt 4, Aussagen in Abschnitt 5 |
| Chen und Wu 2026, [10.1007/s00285-026-02397-z](https://doi.org/10.1007/s00285-026-02397-z) | zwei Orte, SIR mit **lebenslanger** Immunität, voller Kreuzschutz, Wanderung mit Reiseverlusten. Prop. 2.6 und ihr Beweis: beide Eindringzahlen > 1 ⇒ beide bleiben gleichmäßig, und es gibt ein gemeinsames Gleichgewicht, **unter der Annahme**, dass jede Variante allein in ihr Gleichgewicht läuft. Theoreme 1 bis 3: Verdrängung | Gegenstück zu Satz 2 und 3 für zwei Orte. Keine nachlassende Immunität, nichts wie Satz 4. [Vergleich](../../literatur/2026-12-25_chen-wu-volltext.md) | ganz (25.12.2026) |
| Adenane, Avram, Halanay 2026, [10.3390/math14183271](https://doi.org/10.3390/math14183271) | mehrere Varianten, auch nachlassende Immunität; laut Suchtreffer Persistenz unter Zusatzannahme an den Rand | offen, ob nur eine Bevölkerung | **nein**, nur Beschreibung |
| Ackleh und Salceanu 2013, [10.1007/s00285-012-0636-4](https://doi.org/10.1007/s00285-012-0636-4) | eine Bevölkerung, zeitabhängige Raten | Verdrängung, keine Städte | nur Beschreibung |

**Nicht gefunden:** ein Satz „beide bleiben“ für Städtenetze mit nachlassender Immunität ohne Zusatzannahme an den Rand, und eine Aussage wie Satz 4.

**Einordnung (meine Einschätzung):** Für Orte ohne Immunität ist „beide bleiben“ seit 2013 bewiesen (Qiu u. a., verwandtes Modell). Dass gegenseitiges Eindringen Dauer bedeutet, ist ein bekanntes Prinzip. Es braucht immer die Kenntnis des Randes, also was eine Variante allein tut. Genau die liefert für beliebige Städtenetze der Hauptsatz. Der eigene Beitrag wäre diese Anwendung mitsamt Restimmunität und Satz 4, nicht die Methode.

**Lücke, Sicherheitsfilter:** 24.12.2026, abends: Die Websuche nach dem genauen Titel von Chen und Wu wurde gestoppt ([bio]). Nicht wiederholt, nicht umformuliert. Nachtrag 25.12.2026: Justus hat die Arbeit beschafft, die Tabelle beruht jetzt auf dem Volltext.

## 11. Wo ein Prüfer zuerst hinsehen sollte

1. Lemma 5, Schritte 2 und 4: Offenheit, Kompaktheit, die letzte Zeit t'.
2. Lemma 4: Ist A wirklich in G, und darf H dort benutzt werden?
3. Satz 4, Schritte 2 und 4: die Ungleichung für Differenzen zweier Verläufe und der Grenzübergang.
4. Abschnitt 8: Decken die Lean-Aussagen genau die Voraussetzungen?
5. Abschnitt 5, Umkehrung: das gemeinsame T in Schritt 2 und φ_T(C_ε) ⊂ C_ε in Schritt 3.
