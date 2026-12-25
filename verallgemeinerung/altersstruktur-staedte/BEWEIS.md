# Altersstruktur in Städtenetzen: Beweise

25.12.2026, Claude Opus 5.6 (KI). Status **behauptet**: Handbeweis, kein Lean. Prüfung durch eine andere Sitzung: `pruefungen/pr-277.md`. Kurzfassung: `BERICHT.md`. „Alterssatz“ meint `verallgemeinerung/altersstruktur-eindeutig/BEWEIS.md` (eine Bevölkerung, trennbare Kontakte), dort stehen auch die Sätze A bis D. Die Rechenschritte mit Nummern prüft `code/identities.py` symbolisch.

## 1. Modell

Städte k = 1, …, n, Höchstalter ω < ∞. s_k, i_k, r_k(t,a) sind **Anzahlen** pro Altersjahr. Alle dürfen umziehen: m_kl(a) ist die Rate von k nach l, gleich für Empfängliche, Infizierte und Immune.

```
(∂t+∂a) s_k = −λ_k s_k + w_k r_k + 𝓜_k s        𝓜_k x = Σ_l m_lk(a) x_l − (Σ_l m_kl(a)) x_k − μ_k(a) x_k
(∂t+∂a) i_k =  λ_k s_k − g_k i_k + 𝓜_k i         λ_k(t,a) = Σ_l ∫ β_kl(a,a') i_l(t,a') da'
(∂t+∂a) r_k =  g_k i_k − w_k r_k + 𝓜_k r         bei a = 0:  s_k = n_k > 0,  i_k = r_k = 0
```

g_k, w_k, m_kl ≥ 0 hängen vom Alter ab, sind messbar und beschränkt. Die Sterberate μ_k ist auf jedem [0,a] mit a < ω beschränkt. Die Krankheit tötet nicht. Die Bevölkerung N_k(a) = s_k + i_k + r_k ist im Altersgleichgewicht: N_k' = 𝓜_k N, N_k(0) = n_k. β_kl(a,a') sagt, wie stark ein Infizierter des Alters a' aus Stadt l jemanden des Alters a in Stadt k ansteckt. Ohne Umzug (m = 0) ist das ein reines Kontaktnetz.

**Lösungen.** Unter (K1) gibt es zu messbaren Startwerten s, i, r ≥ 0 mit s + i + r = N genau eine Lösung für alle t ≥ 0: Zu gegebenem Q (Abschnitt 4) ist jede Kohorte eine lineare Differentialgleichung, Q ist wegen 0 ≤ i ≤ N beschränkt, und die Abbildung Q ↦ Q_i ist auf kurzen Zeitstücken fester Länge eine Kontraktion.

**Voraussetzungen an die Kontakte.** X_b = {(k,a): b_k(a) > 0}. L sei der Lösungsoperator der Infizierten: x = Lφ löst x_k' = φ_k − g_k x_k + 𝓜_k x, x(0) = 0. α_l sei das kleinste Alter, ab dem (L(bN))_l > 0 ist (früher kann in Stadt l niemand infiziert sein). Ist α_l = ω, kann dort nie jemand infiziert sein, und es ist b_l = 0. Solche Städte bleiben im Modell, denn von dort können Empfängliche zuziehen. Nur in (K2) und in Z' (Abschnitt 4) kommen sie nicht vor.
- **(K1)** β_kl(a,a') = b_k(a) q_kl(a,a') mit b, q ≥ 0 messbar und beschränkt, und nach Abänderung von q auf einer Nullmenge liegen die Zeilen ρ_(k,a) = (q_kl(a,·))_l, (k,a) ∈ X_b, in einer kompakten Teilmenge von L¹. 𝓡 sei ihr Abschluss. Die Nullmenge wählt man so, dass 𝓡 der wesentliche Wertebereich von (k,a) ↦ ρ_(k,a) ist (L¹ ist separabel). Dann gilt jede Eigenschaft, die fast alle Zeilen haben und die unter L¹-Grenzwerten erhalten bleibt, auf ganz 𝓡. *Erfüllt für* stetige q, für Kontakttabellen nach Altersklassen und für endliche Summen von Produkten b(a)h(a').
- **(K2)** Jede Zeile ρ ∈ 𝓡 sieht jemanden, der infiziert sein kann: Σ_l ∫_{a'>α_l} ρ_l(a') da' > 0. (Wer keine solche Zeile hat, bekommt b = 0.)
- **(K3)** Das Netz hängt zusammen: Der Operator Aφ = K L(Nφ), (Ki)_k(a) = Σ_l∫β_kl(a,a')i_l(a')da', ist auf L²(X_b) irreduzibel.

**R0** ist der Spektralradius von A. A ist kompakt (beschränkter Kern), also ist R0 > 0, und es gibt eine beschränkte Funktion ψ > 0 fast überall auf X_b mit A*ψ = R0ψ (Krein–Rutman, de Pagter).

## 2. Aussagen

**Satz 1.** Es gelte (K1) bis (K3).
1. *R0 ≤ 1:* Kein Gleichgewicht mit Infektion, und jede Lösung stirbt aus. Keine Bedingung an g, w.
2. *R0 > 1:* Es gibt mindestens ein Gleichgewicht mit Infektion. Keine Bedingung an g, w.
3. *R0 > 1 und **g_k(a) ≤ 2w_k(a)** in jeder Stadt und fast jedem Alter:* Es gibt **genau ein** Gleichgewicht mit Infektion. Jede Lösung ist entweder ab t = 2ω frei von Infektion oder läuft gegen dieses Gleichgewicht, gleichmäßig in Stadt und Alter.

Das beantwortet beide Teilfragen zugleich: (a) viele Städte mit eigenen Altersraten, (b) Kontakte, die vom Alter beider Personen abhängen (n = 1). Umzug und eigene Sterberaten sind zusätzlich erlaubt.

**Satz 2 (die 2 bleibt scharf).** Zu jedem c > 2 gibt es Beispiele mit konstanten g = c·w und mindestens drei Gleichgewichten. Das ist Satz B, dort genügt schon eine Bevölkerung mit trennbaren Kontakten bei passend langer Lebensspanne.

**Satz 3 (für Netze ist Lemma 1 die richtige Bedingung, bis auf den Randfall |j| = i).** g, w, ω und eine Sterberate seien fest. Verletzen irgendein beschränktes λ ≥ 0 und σ(a) ∈ [−1,1] in *einer* Stadt die Aussage |j| ≤ i aus Lemma 1, dann gibt es ein Netz aus höchstens zwei Städten mit genau diesen g, w und R0 > 1, das mindestens zwei Gleichgewichte mit Infektion hat. Mindestens eines ist linear instabil. (Für die Eindeutigkeit wird |j| < i gebraucht, hier ist |j| > i vorausgesetzt. Was gilt, wenn an einzelnen Altern |j| = i ist, bleibt offen.)

**Satz 4 (lebenslange Immunität).** Zwei gleiche Städte, w = 0, b und g konstant, Raten also altersunabhängig, nur die Ansteckungskraft h hängt vom Alter ab. Jede Stadt für sich hat höchstens ein Gleichgewicht mit Infektion (Satz C). Zu jedem g > 0 gibt es ω, h und eine Kopplung, sodass das Paar mehrere hat. Dasselbe gilt für hinreichend kleines w > 0.

**Beispiel 5 (Intervallrechnung).** Abschnitt 6: zwei gleiche Städte mit genau angegebenen Zahlen. Es gibt ein symmetrisches, linear instabiles Gleichgewicht mit Infektion und zwei spiegelbildliche, **linear stabile** („A hoch, B niedrig“ und umgekehrt). Weitere mit Infektion gibt es nach der Zählung in `pruefungen/pr-277.md` nicht.

## 3. Schlüssellemma mit Umzug

Eine Kohorte lebt in allen Städten zugleich. λ_k(a) ≥ 0 beschränkt, σ_k(a) ∈ [−1,1], beides beliebig messbar. Ableitung in Richtung σλ: j_k = δi_k, ρ_k = δr_k, p_k = j_k + ρ_k = −δs_k, alles 0 bei a = 0:

```
j_k' = λ_k(σ_k s_k − p_k) − g_k j_k + 𝓜_k j,   ρ_k' = g_k j_k − w_k ρ_k + 𝓜_k ρ,   p_k' = λ_k(σ_k s_k − p_k) − w_k ρ_k + 𝓜_k p.   (1)
```

**Lemma 1.** Ist g_k ≤ 2w_k für alle k, dann gilt |j_k(a)| ≤ i_k(a) für alle k, a. Ist α_k das kleinste Alter, ab dem i_k > 0 ist, dann gilt sogar |j_k(a)| < i_k(a) für a > α_k.

**Der neue Gedanke** gegenüber dem Alterssatz: Umzug mischt die Zustandsvektoren v_k = (s_k,i_k,r_k,p_k,ρ_k) der Städte linear mit nichtnegativen Gewichten. Alle Schranken des alten Beweises lassen sich als G(v) ≤ 0 mit **sublinearem** G schreiben (konvex und G(cv) = cG(v) für c ≥ 0). Für solche G, wo sie differenzierbar sind, gilt ∇G(v)·v' ≤ G(v') und ∇G(v)·v = G(v), also

```
(d/da) G(v_k) ≤ [Beitrag der Krankheit in Stadt k] + Σ_l m_lk G(v_l) − (Σ_l m_kl + μ_k) G(v_k).                    (M)
```

Gelten die Schranken in allen Städten, zerstört Umzug sie nicht.

**Beweis.** s_k ≥ e^{−Λa}N_k > 0 mit Λ = sup λ (linearer Vergleich). D_k = i_k − j_k, P_k = max(−p_k, 0), y = −p_k/s_k (im Folgenden nur für p_k < 0 von Belang). Der Index k entfällt, wo er klar ist.

*Schritt 1, Rahmen.* Zunächst |σ| ≤ q < 1. T sei das größte Alter mit |j_k| ≤ i_k für alle k auf [0,T]. Dort ist |ρ_k| ≤ r_k, denn (r ∓ ρ)' = g(i ∓ j) − w(r ∓ ρ) + 𝓜(r ∓ ρ), und |p_k| ≤ i_k + r_k = N_k − s_k. Der Beitrag der Krankheit zu D' ist

```
D':  λ( s(1−σ) + p ) − g D.                                                                                       (2)
```

*Schritt 2.* **Behauptung:** auf [0,T] ist G₂ := s·e^{−p/s} − (e²/3)·N ≤ 0. G₂ ist sublinear und glatt für s > 0. Ist y ≤ 2, folgt G₂ ≤ 0 direkt: Für y ≤ 0 ist s·e^y ≤ s ≤ N, für 0 < y ≤ 2 ist s(1+y) = s + P ≤ N, also s·e^y ≤ N·e^y/(1+y) ≤ N·e²/3, weil e^y/(1+y) dort wächst. Ist also G₂ > 0, dann y > 2, und der Beitrag der Krankheit zu (s·e^y)' ist

```
e^y ( −λ s(1+σ) + w(2r − ry) − w(r − ρ) ) ≤ e^y w r (2 − y) ≤ 0.                                                   (5)
```

Mit (M) folgt für max_k G₂(v_k)⁺ eine lineare Differentialungleichung mit Startwert 0. Also G₂ ≤ 0.

*Schritt 3.* **Behauptung:** auf [0,T] gilt, wo p < 0, P² ≤ rP + 2is. Für y ≤ 2: P² ≤ P(i+r) ≤ 2si + rP. Für y > 2 ist s ≤ (e²/3)N e^{−y} nach Schritt 2. (2+y²)e^{−y} fällt, also s(2+y²) ≤ (e²/3)·6e^{−2}·N = 2N und

```
rP + 2is − P² = s( r(y−2) + 2N − s(2+y²) ) ≥ 0.                                                                    (6)
```

*Schritt 4.* **Behauptung:** auf [0,T] ist U := D − P²/(2s) ≥ 0. −U ist sublinear (P²/s ist die Perspektive von (max(−x,0))²) und stetig differenzierbar für s > 0. Der Beitrag der Krankheit ist, wo p < 0,

```
U':  −(g + wP/s) U + X/(2s),   X = λ( p² + 2s(1−σ)(s+p) ) + (2w − g) p² + (wP/s)( rP + 2is − P² ).                 (4)
```

X ≥ 0: Die erste Klammer ist linear in σ, bei σ = 1 gleich p², bei σ = −1 gleich (p+2s)². Der zweite Term ist die Voraussetzung g ≤ 2w, der dritte ist Schritt 3. Wo p ≥ 0, ist U = D, und nach (2) ist der Beitrag ≥ −gU. Mit (M): U_k' ≥ −C U_k + Σ_l m_lk U_l, solange U_k beschränkt ist, C(a) ≥ 0 beschränkt auf [0,a₁], a₁ < ω. Das System ist quasimonoton mit Startwert 0, also U ≥ 0.

*Schritt 5, T ist das Ende.* Angenommen T < ω. Ist D_k(T) = 0, dann ist p_k(T) ≥ 0 nach Schritt 4, also s(1−σ) + p ≥ s(1−q) + p > 0 kurz nach T. In den übrigen Städten bleibt D > 0. Für δ = max_k max(−D_k, 0) folgt aus (2) und (M) δ' ≤ Cδ kurz nach T, also δ = 0. Dasselbe für i + j, weil (σ,j,ρ,p) → −(σ,j,ρ,p) alles gleich lässt. Widerspruch. Mit q → 1 folgt |j| ≤ i für |σ| ≤ 1, und die Schritte 2 bis 4 gelten dann auf ganz [0,ω).

*Schritt 6, strikt.* Aus Schritt 4: Ist U_k einmal positiv, bleibt es positiv. Zu zeigen: U_k > 0 für a > α_k. Induktion über die Städte in der Reihenfolge der α_k. Angenommen, für ein k ist U_k = 0 auf [α_k, α_k + ε]. S sei die Menge aller Städte m mit U_m = 0 auf einem solchen Intervall rechts von α_k, ε das kleinste davon. Für m ∈ S verschwinden dort alle nichtnegativen Zuflüsse: m_lm = 0 fast überall für l ∉ S (dort ist U_l > 0), also kommt niemand von außen nach S. Ferner λ_m(1−σ_m) = 0 und λ_m p_m = 0 (bei p_m ≥ 0 aus (2). Bei p_m < 0 ist die erste Klammer in X gleich σ-Mittel von p² und (p+2s)², nahe α_k ist |p_m| < s_m, also beide positiv, somit λ_m = 0). Städte mit α_m < α_k gehören nach Induktion nicht zu S, in S war also bis α_k niemand infiziert oder immun, und dort ist p = ρ = r = 0 bei α_k. Sei θ_m = ∫_{α_k}^a λ_m und θ = max über S. In S gilt p_m' = λ_m s_m − w_mρ_m + 𝓜_m p mit |ρ| ≤ r ≤ C(a−α_k)θ(a), also p_m(a) ≥ cθ_m(a) − C(a−α_k)²θ(a). Für die Stadt mit θ_m(a) = θ(a) ist p_m(a) > 0, falls θ(a) > 0 und a nahe α_k ist, daher λ_m(a) = 0. θ ist absolut stetig, und fast überall ist θ' = λ_m für ein maximales m, also θ' = 0. Somit θ = 0: In S steckt sich niemand an, und niemand kommt von außen. Dann ist i_k = 0 rechts von α_k, Widerspruch. Für i + j ebenso. ∎

**Folgerung 2.** Gilt e^{−d}λ¹ ≤ λ² ≤ e^dλ¹ mit d > 0, dann ist e^{−d}i¹_k(a) < i²_k(a) < e^d i¹_k(a) für a > α_k. *Beweis.* Auf dem Weg λ^θ = (λ¹)^{1−θ}(λ²)^θ ist ∂_θλ^θ = dσλ^θ mit |σ| ≤ 1, also |∂_θ ln i^θ_k| < d. α_k ist für alle θ gleich. ∎

Über die Kontakte wird hier nichts vorausgesetzt. σ darf in jeder Stadt und jedem Alter anders sein. Deshalb macht es keinen Unterschied, ob die Kontakte trennbar sind.

## 4. Beweis von Satz 1

Für eine Verteilung i sei Q_i(ρ) = Σ_l∫ρ_l i_l, ρ ∈ 𝓡. Dann ist λ_k(a) = b_k(a) Q_i(ρ_(k,a)). Q_i ist auf der kompakten Menge 𝓡 stetig, gleichmäßig für alle i ≤ N.

**Teil 1.** Sei v die Lösung von −v_l' = −g_l v_l + Σ_k m_lk(v_k − v_l) − μ_l v_l + (K*ψ)_l, v(ω) = 0 (wie viele Ansteckungen jemand noch auslöst, gewichtet mit ψ). Dann ist A*ψ = Nv, also Nv = R0ψ auf X_b. Für V(t) = Σ∫v_l i_l da ist, für t ≥ 0,

```
V' = Σ∫ v λ s da − Σ∫ (K*ψ) i da = Σ∫ ψ λ ( R0 s/N − 1 ) da.                                                       (7)
```

Bei R0 ≤ 1 ist V' ≤ −Σ∫ψλ(1 − s/N) ≤ 0, also ist das Zeitintegral von Σ∫ψλ(1−s/N) endlich. Die Funktionen t ↦ Q(t,ρ) sind gleichgradig stetig (i ist entlang der Kohorten Lipschitz, Verschieben ist in L¹ stetig, gleichmäßig auf 𝓡). Jede Folge t_n → ∞ hat daher eine Teilfolge, für die Q(t_n + ·) lokal gleichmäßig gegen ein Q̃ konvergiert. Dieses gehört zu einer Lösung für alle Zeiten mit λ̃(1 − s̃/N) = 0 fast überall. In fast jeder Kohorte folgt: Wo λ̃_k > 0 ist, ist ĩ_k = 0. Hat aber ∫λ̃_k einmal einen positiven Wert, ist ĩ_k > 0 für alle späteren Alter, Widerspruch an Dichtepunkten von {λ̃_k > 0}. Also λ̃ = 0, die Infektion stirbt aus. Kein Gleichgewicht: ein Gleichgewicht ist eine Lösung, die nicht ausstirbt.

**Teil 2.** Für u ∈ C(𝓡), u ≥ 0, sei λ = b·u(ρ_(k,a)) und T_ε u = Q_{i[λ]} + ε. T_ε ist stetig, das Bild liegt in einer kompakten konvexen Menge, also gibt es einen Fixpunkt u_ε ≥ ε (Schauder). Es ist i[λ] = L(λs). Wäre u_ε sehr klein, dann s ≥ (1−δ)N mit (1−δ)R0 ≥ 1 und ⟨ψ,λ_ε⟩ ≥ (1−δ)R0⟨ψ,λ_ε⟩ + ε⟨ψ,b⟩ > ⟨ψ,λ_ε⟩, Widerspruch. Also bleibt max u_ε über einer festen positiven Schranke, und ein Grenzwert für ε → 0 ist ein Gleichgewicht λ ≠ 0. *Jedes* Gleichgewicht λ ≠ 0 erfüllt λ = KL(λs) ≥ cAλ, wegen (K3) also λ > 0 fast überall auf X_b, daher i_l > 0 für a > α_l, und nach (K2) ist Q ≥ c' > 0 auf 𝓡.                                                                     (8)

**Teil 3, Eindeutigkeit.** Zwei Gleichgewichte mit Q¹, Q² haben nach (8) endliches d = max_𝓡 |ln(Q²/Q¹)|. Ist d > 0, dann ist nach Folgerung 2 e^d i¹ − i² > 0 und e^d i² − i¹ > 0 für alle a > α_l, nach (K2) also e^dQ¹(ρ) − Q²(ρ) > 0 und e^dQ²(ρ) − Q¹(ρ) > 0 für jedes ρ ∈ 𝓡. 𝓡 ist kompakt, also max|ln(Q²/Q¹)| < d, Widerspruch.

**Teil 3, Aussterben oder überall positiv.** Sei Z' = {(l,a): a > α_l, v_l(a) > 0}. Für festes l ist {v_l > 0} ein Intervall [0,a†_l), und wo v = 0 ist, steckt niemand mehr jemanden in X_b an und zieht auch nicht dorthin, wo er es könnte. Für t ≥ ω sind alle Lebenden nach dem Start geboren, i lebt also auf a > α_l.
- *Ist i(ω,·) = 0 auf Z'*, dann bleibt i dort 0 (lineare Abschätzung nach oben), λ = 0 ab t = ω, und ab 2ω ist niemand mehr infiziert.
- *Sonst* ist s ≥ cN für t ≥ ω, also i(t) ≥ U(t−ω)i(ω) auf Z', wobei U die lineare Halbgruppe zu x_k' = cN_kλ_k[x] − g_kx_k + 𝓜_kx auf L¹(Z') ist. U ist positiv und schließlich kompakt (die reine Alterung ist nach ω zu Ende, K hat einen beschränkten Kern, und Produkte schwach kompakter Operatoren in L¹ sind kompakt). U ist irreduzibel: Eine invariante Menge S ≠ ∅ in Z' enthält mit (l,a) alle späteren Alter. E' = {x ∈ X_b: K1_S(x) > 0} ist nicht leer, weil v > 0 auf S ist, und A bildet Funktionen auf E' in Funktionen auf E' ab. Nach (K3) ist E' = X_b, also S = Z'. Für solche Halbgruppen gilt e^{−αt}U(t)x → c(x)η mit η > 0 fast überall und c(x) > 0 für x ≥ 0, x ≠ 0 (bekannter Satz, siehe Nagel (Hrsg.) 1986 und Engel, Nagel 2000, aus dem Gedächtnis zitiert). Nach (K2) und Kompaktheit ist Q(t,ρ) > 0 für alle ρ ∈ 𝓡 und alle großen t. ((K2) mit Z' statt Z: Fast alle Zeilen aus X_b verschwinden, wo v = 0 ist, nach der Wahl in (K1) also alle Zeilen in 𝓡.)

**Teil 3, Einpendeln.** Q* gehöre zum Gleichgewicht, x(t) = max_𝓡 |ln(Q(t,·)/Q*)|, M(t) = max_[t−ω,t] x. Sobald Q seit mindestens ω positiv ist, liegt für jede Kohorte λ während ihres ganzen Lebens zwischen e^{−M}λ* und e^Mλ*. Wie bei der Eindeutigkeit folgt x(t) < M(t), falls M(t) > 0. Der Rest ist wörtlich der Alterssatz: M steigt nie. Ist d der Grenzwert von M, liefert ein Häufungspunkt eine Lösung für alle Zeiten mit M̃ = d, und an einer Stelle mit x̃ = d widerspräche d > 0 der strengen Ungleichung. Also Q → Q* gleichmäßig, und damit i(t,·) → i*. ∎

## 5. Beweis von Satz 3

j(a₁) ist linear in σ, der Betrag wird also bei einem σ mit Werten ±1 am größten. Nach Vorzeichenwechsel ist j(a₁) > i(a₁) > 0. Setze b₊ = λ·1_{σ=1}, b₋ = λ·1_{σ=−1}. Wegen Stetigkeit gibt es h ≥ 0 mit Träger nahe a₁, ∫hπi = 1 und m := ∫hπj > 1. Zwei gleiche Städte A, B mit x = ∫hπi_A, y = ∫hπi_B und

```
λ_A = b₊ x + b₋ y,     λ_B = b₊ y + b₋ x.
```

Mit F(x,y) = ∫hπ i[b₊x + b₋y] sind Gleichgewichte die Lösungen von x = F(x,y), y = F(y,x), und (1,1) ist eines. Es ist F_x − F_y = m dort. Sei e = F_x + F_y. Die Linearisierung bei 0 hat die Matrix [[p,q],[q,p]], p, q ≥ 0, und R0 = p + q > F(1,1) = 1, weil s < 1 wird.

*(1,1) ist instabil.* Störungen (e^{zt}, −e^{zt}) führen auf 1 = H(z), H reell-analytisch für z ≥ 0, H(0) = m > 1, H(z) → 0 für z → ∞. Also gibt es eine Wurzel z > 0.

*Es gibt ein weiteres Gleichgewicht.* Ist q = 0, zerfällt das Paar, und für eine Stadt allein ist F(x,0)/x an der Stelle 1 wachsend, bei 0+ größer als 1 und bei ∞ gleich 0, das gibt drei. Sei q > 0. Ist e > 1, gibt dasselbe Argument längs x = y drei. e = 1 vermeidet man, indem man λ geringfügig skaliert (e ist nicht konstant 1, denn F(kx,kx)/k ist analytisch in k und geht gegen 0. m > 1 bleibt). Ist e < 1, betrachte T_ε = (F(x,y) + ε, F(y,x) + ε) auf [0,C]². Die Summe der Fixpunktindizes ist 1. Kein Fixpunkt liegt nahe 0, denn dort wäre x + y ≥ (1−δ)(p+q)(x+y) + 2ε. Der Fixpunkt nahe (1,1) hat den Index sign((1−m)(1−e)) = −1. Also gibt es einen weiteren, der für ε → 0 weder gegen 0 noch gegen (1,1) läuft. Beide Komponenten sind positiv, weil q > 0 ist. ∎

Ist das weitere Gleichgewicht nicht symmetrisch, ist sein Spiegelbild ein drittes.

**Was daraus folgt.** Für ein Netz genügt es nicht, dass sich jede Stadt allein gut verhält. In einer Stadt mit trennbaren Kontakten zählt nur σ = 1 und nur j ≤ i. Im Netz zählen alle σ und beide Vorzeichen. Die Grenze für g/w bei fester Lebensspanne liegt im Netz deshalb niedriger (nur gesucht, `code/thresholds.py`, obere Schranken für die Grenze, g und w konstant):

| Lebensspanne geteilt durch Immunitätsdauer 1/w | 0,3 | 1 | 2 | 3 | 5 |
|---|---|---|---|---|---|
| eine Stadt, trennbar: mehrere Gleichgewichte gefunden ab g/w ≈ | 35 | 10 | 5,5 | 4,1 | 3,3 |
| Netz: gefunden ab g/w ≈ | 8,4 | 3,8 | 2,9 | 2,6 | 2,3 |

Für lange Lebensspannen gehen beide Grenzen gegen 2 (Satz B). Dass die Suche dort bei 3,3 und 2,3 stehen bleibt, liegt an der Suche. Eine Bevölkerung mit nicht trennbaren Kontakten liegt dazwischen, wo genau, ist offen.

## 6. Lange Immunität: Satz 4 und Beispiel 5

Für w = 0, b = 1 und konstanten Druck J ist

```
i(a;J) = J( e^{−Ja} − e^{−ga} )/(g − J),     J ∂_J ln i = g/(g−J) − Ja/(1 − e^{−(g−J)a}).                         (10), (11)
```

**Beweis von Satz 4.** Für festes J < g geht (11) mit a → ∞ gegen −∞. Es gibt also ein a₁ mit j(a₁) < −i(a₁) bei σ = 1. Satz 3 gibt mehrere Gleichgewichte. Nach dem Vorzeichenwechsel ist b₊ = 0, die Städte stecken sich hier nur gegenseitig an. Für kleines w > 0 ändert sich j/i stetig. ∎

*In Worten:* Bei hohem Druck stecken sich fast alle früh an, unter den Älteren ist kaum noch jemand infiziert. Reisen vor allem Ältere, bekommt die Nachbarstadt wenig ab, dort stecken sich die Menschen erst spät an, und deren Ältere halten den hohen Druck in der ersten Stadt aufrecht.

**Beispiel 5.** Zeit in Jahren, ω = 75, vorher stirbt niemand, b = 1, w = 0, g = 6 (zwei Monate ansteckend),

```
λ_A = 0,23 · ∫_0^75 i_A da + 4,8 · ∫_40^75 i_B da,     λ_B ebenso mit vertauschten Städten.
```

`code/two_cities_certificate.py` (Kugelarithmetik, Arb) schließt streng ein:

| | Stadt A | Stadt B | |
|---|---|---|---|
| symmetrisch | 0,07525… | 0,07525… | reelle Wurzel z > 0, instabil |
| A hoch | 0,17242… | 0,03670… | keine Wurzel mit Re z ≥ −0,001 |
| B hoch | 0,03670… | 0,17242… | ebenso (Spiegelbild) |

R0 = 30,86… Die Werte sind Ansteckungsraten pro Jahr für Empfängliche. Das Fehlen von Wurzeln zeigt das Argumentprinzip, für |z| ≥ 1500 eine Handabschätzung im Programm. Positivkontrolle: Für das symmetrische Gleichgewicht zählt dasselbe Programm genau eine Wurzel. Lineare Stabilität bedeutet nach dem üblichen Satz (Volterra-Gleichungen, Diekmann, Getto, Gyllenberg 2008, aus dem Gedächtnis zitiert) lokale Stabilität: Kleine Störungen klingen ab. Die Simulation (`code/two_cities_simulation.py`, `zwei-staedte.png`) endet je nach Start in „A hoch“ oder „B hoch“.

Eine Stadt allein, die beide Beiträge selbst erzeugt, hat dagegen genau ein Gleichgewicht (0,07525…, Satz C mit w = 0, denn die Kontakte sind dann trennbar).

Ein zweites Beispiel mit zwei Wochen Krankheit (g = 26, 0,8 und 11 statt 0,23 und 4,8) hat R0 = 17,11…, das Paar 0,10524… und 0,03462…, ebenfalls streng linear stabil. Dort klingen Störungen sehr langsam ab.

**Wie lang muss die Immunität sein?** Sind b, g, w in jeder Stadt altersunabhängig, zieht niemand um und hängt nur h vom Alter ab, zählt nur σ = 1 und j ≥ −i (j ≤ i gilt nach Satz C). Laut Rechnung wird j/i = −1 erst bei **g/w ≈ 54** erreicht, bei J ≈ 0,7g. Darunter ist das Gleichgewicht in jedem solchen Netz eindeutig, darüber nicht immer (54 ist Gleitkomma). Ist die Krankheit sehr kurz, braucht es ungefähr J > 20w (Näherung: max (y−2)e^{−y} = e^{−3}), also etwa 20 Ansteckungsgelegenheiten je Immunitätsdauer.

## 7. Rechnerische Gegenproben

| Datei in `code/` | Was | Ergebnis |
|---|---|---|
| `identities.py` | Formeln (2), (4) bis (6), (10), (11), Konvexität aus Schritt 2 und 4, symbolisch | stimmen |
| `adversary_moving.py` | gezielte Suche nach Verletzungen von Lemma 1 mit Umzug, 2 und 3 Städte | g ≤ 2w: keine. g ≤ 3w und g ≤ 5w: in allen 18 Läufen |
| `simulate_network.py` | 60 Zufallsnetze, 2 bis 4 Städte, nicht trennbare Kontakte, teils Umzug, g ≤ 2w, je 3 Starts | ein Gleichgewicht, alle Verläufe enden dort, M steigt nie |
| `thresholds.py` | Tabelle in Abschnitt 5 und die 54 | nur Suche und Gleitkomma |
| `two_cities_certificate.py` | Beispiel 5 | streng. Zweites, unabhängiges Programm: `pruefungen/code/pr-277/two_cities.py` |

Pakete: numpy, scipy, sympy, numba, matplotlib, python-flint. Alle Programme zusammen brauchen etwa eine Minute.

## 8. Was nicht gilt oder offen ist

- **Kranke ziehen anders um als Gesunde:** Dann ist Lemma 1 falsch. Die Suche findet auch bei g ≤ 2w starke Verletzungen (letzte Zeilen von `adversary_moving.txt`). Der Beweis braucht gleiche Umzugsraten für alle drei Zustände.
- **Tod durch die Krankheit:** Schon für eine Stadt falsch (Alterssatz, Abschnitt 7).
- **Netze ohne Alter mit Umzug** (`verallgemeinerung/umzug`): Dort schwingen Beispiele trotz gleicher Umzugsraten. Dass es bei g ≤ 2w nicht geht, ist nach Lemma 1 zu erwarten, hier aber nicht ausgeführt (kein Höchstalter).
- **Lange Immunität, positiver Satz:** Offen. Eine Bedingung muss nach Satz 3 und Beispiel 5 die Kopplung der Städte oder das Alter der Ansteckenden begrenzen.
- **Grenze für g/w bei kurzer Lebensspanne:** Die Tabelle in Abschnitt 5 gibt nur obere Schranken. Dass es darunter immer genau ein Gleichgewicht gibt, ist nicht bewiesen.
