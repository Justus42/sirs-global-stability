# Gegenbeispiel mit Todesfällen bei Immunen: feste Raten

24.12.2026, Claude Opus 5.6 (KI). **Status: behauptet.** Eine andere KI-Sitzung hat die erste Fassung (Commit 205cd4e) gelesen, ihre Anmerkungen sind eingearbeitet. Kein Mathematiker hat es gelesen. Neuheit nicht gesucht.
Kürzel: **[Z]** `../ohne-ordnung/grenzuebergang/BEWEIS.md`, **[L]** `../todesfaelle-netz-luecken/SATZ.md`. Lean: `lean/SIRS/FatalNetwork/Counterexample/`, Aussage in `Statement.lean`, Satz `counterexample` in `Final.lean` (Abschnitt 11).

**Worum es geht.** Im Netzsatz mit Todesfällen (`FatalTheorem`) muss jede Stadt (A), (B) oder (C) erfüllen. [L], Abschnitt 7c, zeigt von Hand, dass es ohne diese Bedingungen Netze mit einer ewig umlaufenden Welle gibt, nennt aber keine Raten und braucht den Satz von Fenichel. Hier steht ein Beweis für **feste Raten**, ohne diesen Satz und ohne den Satz über implizite Funktionen, so aufgebaut, dass Lean ihn nachvollziehen kann.

> **Satz.** Es gibt ein Netz aus 400 Städten mit zulässigen Raten und R0 > 1 und eine Lösung mit Infizierten, die gegen keinen Zustand konvergiert. In 200 Städten lässt die Immunität nach, Empfängliche werden geimpft, und Immune sterben zusätzlich. In den anderen 200 ist die Immunität lebenslang, niemand wird geimpft oder stirbt zusätzlich. An der Infektion selbst stirbt nirgends jemand.

Die Lean-Aussage ist knapper, siehe Abschnitt 11.

**Einordnung.** Die Raten sind medizinisch sinnlos: K = 10³², in 200 Städten wird mit Rate 10¹²⁸ geimpft, Immune sterben mit Rate 2·10⁶³ und verlieren den Schutz mit Rate 10¹⁶⁰, eine Infektion dauert 10⁻³². R0 ist rund 5·10¹⁴. Der Satz sagt nichts über Netze mit realistischen Raten und nicht, wie viele Verläufe sich so verhalten.

**Was benutzt wird.** Aus Lean, unverändert: das Zertifikat der Welle im Grenzmodell (`exists_certificate`), die Rechnungen im Grenzmodell (`Certificate.linearise`, `Certificate.newton`) und `UnconditionalTheorem` (Lösungen, Eindeutigkeit, kein Gleichgewicht mit Infektion bei R0 ≤ 1).

**Programme** (`run_all.sh`, rund zehn Sekunden): `identities.py` prüft das Gleichgewicht und die Umformungen in 1 und 2 symbolisch, ausgehend von den Raten, `constants.py` die Zahlenungleichungen in 3 bis 5 exakt mit Brüchen bei K = 10³². `simulate.py` ist eine Gegenprobe in Gleitkomma für K = 10⁴ bis 10⁶, kein Beweis: Nach einem Schritt steht jedes Paar dort, wo das vorige stand, bis auf rund 21/K. Ohne Verschiebung ist der Unterschied rund 1.

## 1. Netz

n = 200, Indizes in Z_n, q₋ ist der Wert beim Vorgänger j − 1, R die Drehung (Rq)_j = q_{j−1}. m = 399/2000, c = 2847/10⁶, S = 10¹⁶, **K = S² = 10³²**.
Städte M_j und C_j. M_j wird nur von C_{j−1} angesteckt, C_j nur von M_j. Modell wie in `SIRS/FatalNetwork/Statement.lean`.

- Überall: μ = 1/K, κ = γ = K − 1/K, α = 1, p = d_a = d_y = 0, W^A = W^I (beide Stadien stecken gleich an).
- M: **ν = K⁴, η = mK², δ = (K−1)(K⁴ + K² − 1) − mK² − 1/K.** (η heißt in Lean `dZ`.)
- C: ν = η = δ = 0.
- W(M_j, C_{j−1}) = K³(1 + cK)/c, W(C_j, M_j) = cK(1 + mK)/(K − 1), sonst 0.

Alle Raten sind ≥ 0, δ, ν, η in M positiv, α > 0, μ > 0. Das Netz ist ein Kreis, also irreduzibel. Die Raten sind zulässig (`Valid`).

**Ein Stadium genügt.** Setze b = a + y. Weil κ = γ und beide Stadien gleich anstecken, fällt α heraus: b' = J − (κ+μ)b = J − Kb und z' = κb + νx − (δ+μ+η)z, J = x·W·b. (x, b, z) in M und (x, b) in C bilden ein geschlossenes System, das **Teilsystem**. z in C und die Aufteilung von b in a und y wirken nicht zurück.

**Gleichgewicht.** Mit S* = 1/(1 + mK) ist in M x* = S*(K−1)/K², b* = S*(1 − 1/K), z* = S*/K², Ansteckungsdruck K². In C x* = 1/(1+cK), b* = c·x*/K, Druck c. Dazu a* = K b*/(K+1), y* = b*/(K+1), z*_C = κb*_C/μ. Alles positiv, und alle Gleichungen des vollen Modells gehen mit den obigen Raten auf, auch die für W, a*, y* und die Städte C (`identities.py`; in Lean `field_eq`).

**R0 > 1.** Bei R0 ≤ 1 gibt es nach `UnconditionalTheorem` kein Gleichgewicht mit Infektion, hier gibt es aber eines.

## 2. Koordinaten

Teile durch die Gleichgewichtswerte. In M_j heißen die Werte p (x), v (b), u (z), in C_j P (x), V (b). Der Druck auf M_j ist K²φ_j, **φ_j = V_{j−1}**, der auf C_j ist c·v_j. Sei

**q = p + (u − p)/K** (Empfängliche und Immune von M zusammen, denn x* + z* = S*/K) und

**Y = K(φq − v), G = K(V − Pv), Z = K(u − q)**.

Aus (v, P, Y, G, Z) erhält man alles zurück, solange φ > 0 ist: V = Pv + G/K, φ = V₋, q = (v + Y/K)/φ, u = q + Z/K, p = q − Z/(K(K−1)).
Die **Größe der Stadt M**, geteilt durch S*, ist **ζ = (1 − 1/K)v + q/K = v + E/K, E = q − v.**

Mit W := Y − φZ/(K−1) und H := m(1−u) + (1−ζ)/K − (1 − 1/K)W gilt genau (Ableitung nach der Zeit des Modells):

- (2.1) v˙ = W, P˙ = f := c(1 − Pv) + (1−P)/K
- (2.2) ζ˙ = m(1−u) + (1−ζ)/K
- (2.3) Y˙ = K·bY, bY = KφH − W − G₋q
- (2.4) G˙ = K·bG, bG = −G − vf − PW
- (2.5) Z˙ = K·bZ, bZ = −(K⁴+K²−1)Z + (K²−1)(K−1)(v−p) − KH

*Woher (2.2) kommt:* Die Größe s = x + b + z einer Stadt M erfüllt s˙ = μ(1−s) − ηz, denn außer den Immunen stirbt niemand zusätzlich. ηz* = mS* gibt (2.2). *Und (2.3):* q/K = ζ − (1−1/K)v gibt q˙ = KH.

**Grenzmodell.** ζ˙ = m(1 − ζ/(P₋ζ₋)), P˙ = c(1 − Pζ), wie in [Z]. Im Gleichgewicht der schnellen Größen ist u ≈ q ≈ v/φ ≈ ζ/(P₋ζ₋).

Zeit: s = t/τ, τ ∈ [0,9; 1,1], ′ = d/ds = τ·˙. Benutzt wird Lemma 1 aus [Z] („erster Austritt“, Lean `first_exit`): Endlich viele Größen verlassen ihre Schranken nicht, wenn am Rand die Ableitung streng nach innen zeigt.

## 3. Die schnellen Größen bleiben klein

**Lemma 1.** Auf [0, s₁] ⊂ [0,1] sei v ∈ [0,075; 1,6], P ∈ [0,9; 1,1], am Anfang

(3.1) |Y| ≤ 5, |G| ≤ 6, |Z| ≤ 1.

Dann gilt (3.1) auf [0, s₁]. Dort ist φ ∈ [0,067; 1,77], 0 < q ≤ 24, |E| ≤ 24, |W| ≤ 5 + 10⁻⁶, |f| ≤ 0,003, |H| ≤ 9,8.

*Beweis.* Zusatz: φ ≥ 0,9·0,075 − 6/K, φ ≤ 1,76 + 6/K, q ≤ (1,6 + 5/K)/0,067 < 23,9, q > 0 wegen v ≥ 0,075. |E| ≤ 24 wegen 0 < q, v ≤ 24. |H| ≤ m·23,1 + 5 + Rest < 9,8.
Rand:
- *Y = 5.* W ≥ 5 − 10⁻⁶, 1 − u ≤ 1 + 1/K, also H ≤ m − 5 + 10⁻⁵ < −4. KφH ≤ −0,26K schlägt |W + G₋q| ≤ 150.
- *Y = −5.* 1 − u ≥ −23,1, also H ≥ −4,61 + 5 − 10⁻⁵ > 0,38. KφH ≥ 0,025K > 150.
- *|G| = 6.* |vf + PW| ≤ 0,0048 + 5,51 < 6.
- *|Z| = 1.* K⁴ + K² − 1 gegen 25K³ + 9,8K. ∎

## 4. Unterschied zweier Lösungen

δ· ist die Differenz zweier Lösungen mit Zeitzahlen τ₁, τ₂. Q(s) = S(1−s) + 1, also Q ≥ 1, Q ≤ 2S, Q′ = −S. (In [Z] steht κQ für Q/K.)

**Lemma 2.** Beide Lösungen erfüllen auf [0, s₁] die Voraussetzungen von Lemma 1. Mit Δ > 0 sei |δτ| ≤ Δ, auf [0, s₁] |δv|, |δP| ≤ Δ, und am Anfang

(4.1) |δY| ≤ 2000QΔ, |δG| ≤ 2500QΔ, |δZ| ≤ 2QΔ.

Dann gilt (4.1) auf [0, s₁]. Dort ist |δφ| ≤ 2,8Δ, |δq| ≤ 1050Δ, |δE| ≤ 1051Δ, |δf| ≤ 0,009Δ.

*Beweis.* Vorweg: Für |a| ≤ 10⁸QΔ ist |a|/K ≤ 2·10⁸·SΔ/S² ≤ 10⁻⁶Δ. Zusatz: |δφ| ≤ (1,1 + 1,6 + 10⁻⁶)Δ. Aus qφ = v + Y/K folgt φ₁δq = δv + δY/K − q₂δφ, also |δq| ≤ (1,00001 + 24·2,8)Δ/0,067.
Rand: Zu zeigen ist τ₁K·b₁ − τ₂K·b₂ < −A·S·Δ für die Größe mit Schranke A·QΔ. Schreibe τ₁b₁ − τ₂b₂ = τ₁δb + δτ·b₂. Es genügt, dass das ≤ −Δ ist, denn KΔ = S²Δ > A·SΔ.
- *δY = 2000QΔ.* δH = −mδu − δζ/K − (1−1/K)δW, δW = 2000QΔ bis auf 10⁻⁶Δ, m|δu| ≤ 210Δ. Also δH ≤ −1700QΔ und δ(φH) = φ₁δH + H₂δφ ≤ (−0,067·1700 + 9,8·2,8)QΔ ≤ −80QΔ. Die Glieder ohne Faktor K, |δW| + |δ(G₋q)| ≤ 10⁵QΔ, sind dagegen nichts. |bY₂| ≤ 18K. Zusammen ≤ (−0,9·80 + 18)K·QΔ plus Nichts ≤ −50K·QΔ.
- *δG = 2500QΔ.* |δ(vf)| ≤ (0,003 + 0,0145)Δ, |δ(PW)| ≤ 1,1·2000QΔ + 5,01Δ + 10⁻⁵Δ. Also δbG ≤ −294QΔ, und |bG₂| ≤ 12. Zusammen ≤ (−0,9·294 + 12)QΔ ≤ −252QΔ.
- *δZ = 2QΔ.* Mit A₄ = K⁴ + K² − 1: δbZ ≤ −2A₄QΔ + K³·1052Δ + K·2300QΔ, |bZ₂| ≤ A₄ + 25K³ + 10K. Zusammen ≤ −0,7A₄QΔ.

Die Gegenseite folgt durch Vertauschen der Lösungen. ∎

## 5. Der Rest zum Grenzmodell

Sei D₀ = P₋ζ₋ ≥ 0,067 und N := Y − E + q(P₋E₋ − G₋). Dann ist qD₀ = ζ + N/K, und genau

- (5.1) ζ˙ = m(1 − ζ/D₀) + ρ^ζ/K, ρ^ζ = −m(N/D₀ + Z) + 1 − ζ
- (5.2) P˙ = c(1 − Pζ) + ρ^P/K, ρ^P = cPE + 1 − P.

**Lemma 3.** Unter den Voraussetzungen von Lemma 1: |ρ^ζ| ≤ 5000, |ρ^P| ≤ 1. Unter denen von Lemma 2: |δρ^ζ| ≤ 8·10⁵·QΔ, |δρ^P| ≤ 5QΔ.

*Beweis.* |N| ≤ 5 + 24 + 24(26,4 + 6) ≤ 810, |N/D₀| ≤ 12.100, |ρ^ζ| ≤ 2.500. |δD₀| ≤ 2,8Δ, |δN| ≤ [2000 + 1051 + 1050·32,4 + 24(24 + 1157 + 2500)]QΔ ≤ 130.000QΔ, |δ(N/D₀)| ≤ (130.000 + 12.100·2,8)QΔ/0,067 ≤ 2,5·10⁶QΔ, |δρ^ζ| ≤ 500.000QΔ. ρ^P direkt. ∎

Setze X = (a, b) = (ln ζ, 20 ln P) ∈ R⁴⁰⁰ und X° = (ln v, 20 ln P), Norm |·| = Maximum. Dann ist X′ = τ(h(X) + r), h die rechte Seite des Grenzmodells, r = (ρ^ζ/(Kζ), 20ρ^P/(KP)). Aus Lemma 1 und 3 folgen

- (5.3) |X − X°| ≤ 10⁻²⁰, |r| ≤ 10⁵/K,
- (5.4) |δ(X − X°)| ≤ 10⁻⁸Δ, |δr| ≤ 1,2·10⁷·QΔ/K.

## 6. Das Zertifikat

Lean beweist (`exists_certificate`): Es gibt τ̄, eine Kurve X̄ auf [0,1] (stückweise Polynome), Matrizen V̄(s), eine Zeile ℓ und eine Matrix A mit

- |τ̄ − 1| ≤ 10⁻⁴, e^{ā} ∈ [0,08; 1,55], P̄ ∈ [0,92; 1,08],
- |X̄′ − τ̄h(X̄)| ≤ 10⁻¹³, |X̄(1) − RX̄(0)| ≤ 10⁻¹³, |h(X̄)| ≤ 3/2,
- V̄(0) = 1, ‖V̄‖ ≤ 2,6, ‖V̄′ − τ̄Dh(X̄)V̄‖ ≤ 10⁻⁵, eine Störung wächst unter τ̄Dh(X̄) höchstens mit Rate 8/5,
- ‖A‖ ≤ 3600, ‖1 − AM‖ ≤ 1/5 für M = [[V̄(1) − R, h(X̄(1))], [ℓ, 0]],
- es gibt i, j mit e^{ā_j(0)} ≥ 1,01·e^{ā_i(0)}.

**Lemma 4** (Lean: `Certificate.linearise`, `pred_le`). Zwei Lösungen X₁, X₂ des Grenzmodells mit Störungen ρ₁, ρ₂ mögen höchstens t von X̄ und d voneinander entfernt sein, |τ₁ − τ̄| ≤ 5·10⁻⁸. Sei L(ξ, θ)(s) = V̄(s)ξ + θ·s·h(X̄(s)), dann ist |L(ξ,θ)| ≤ 4,1·max(|ξ|, |θ|). Ist |δX(0) − ξ| ≤ g₀, |ξ|, |δτ| ≤ D, |δρ| ≤ r(s), so gilt

|δX − L(ξ, δτ)| ≤ 5(g₀ + b·s + ∫₀^s r),

falls b > 5·10⁻⁸(5,4d + 12td) + 1,001·12td + D(5,4t + 12t²) + 10⁻⁵D + 5,4·10⁻¹³D.

## 7. Eine Lösung, die nach der Zeit τ ihre eigene Drehung ist

Setze ϱ = 5·10⁻⁸. Unbekannte: ω = (ξ, τ, f) mit ξ ∈ R⁴⁰⁰, f = (Y, G, Z) ∈ R⁶⁰⁰, Ω = {|(ξ, τ) − (X̄(0), τ̄)| ≤ ϱ, f erfüllt (3.1)}. Zu ω gehört der Anfang mit X° = ξ und schnellen Größen f. Wegen e^{ϱ} ≈ 1 liegt er im Bereich von Lemma 1, und p, v, u, P, V sind positiv: p ≥ q − 1/K, q ≥ 0,075/1,77 − 5/K. Er wird zu einem Zustand des ganzen Modells mit y = 0 (also a = b) und z = 0 in C ergänzt, der ist zulässig. `UnconditionalTheorem` gibt dazu genau eine Lösung für alle Zeiten.

**Schritt 1: Sie bleibt an der Welle.** Es sei s₁ maximal, sodass auf [0, s₁] |X − X̄| ≤ 2,5·10⁻⁷ und die Bereiche von Lemma 1 gelten. Lemma 4 mit X₂ = X̄, t = d = 2,5·10⁻⁷, D = ϱ, g₀ = 10⁻²⁰, b = 1,5·10⁻¹², r = 2·10⁻¹³ gibt

(7.1) |X − X̄ − L(ξ − X̄(0), τ − τ̄)| ≤ 5(10⁻²⁰ + 1,5·10⁻¹² + 2·10⁻¹³) ≤ 9·10⁻¹².

Also |X − X̄| ≤ 4,1ϱ + 9·10⁻¹² < 2,5·10⁻⁷ streng, daher auch v und P streng im Innern, und s₁ = 1.

**Schritt 2: Zwei solche Lösungen.** ω, ω′ ∈ Ω mit Abstand D = max(|δξ|, |δτ|, |δY|/(2000S), |δG|/(2500S), |δZ|/(2S)) > 0. Setze Δ = 20D. Weil Q(0)Δ ≥ SD, gilt (4.1) am Anfang. Solange |δX| ≤ 5D und |δv| ≤ 20D ist, gilt |δP| ≤ 20D, also Lemma 2 und 3. Mit a₀ = 1,3·10⁷·20D/K ist τ₁δr + δτ·r₂ höchstens a₀Q(s), und a₀∫₀¹Q ≤ 2a₀S ≤ 2·10⁻⁷D. Lemma 4 mit t = 2,5·10⁻⁷, d = 5D, g₀ = 2·10⁻⁷D, b = 2,8·10⁻⁵D gibt

(7.2) |δX − L(δξ, δτ)| ≤ 1,43·10⁻⁴·D.

Also |δX| ≤ 4,2D < 5D und |δv| ≤ 2·1,6·4,3D < 20D, beides streng, daher gilt alles bis s = 1. Dort ist Q = 1: Die Unterschiede der schnellen Größen sind höchstens 2000·20D, 2500·20D, 2·20D.

**Die Abbildung.** Φ(ω) = ((ξ, τ) − A·(X°(1) − Rξ, ℓ(ξ − X̄(0))), R⁻¹f(1)).

- *Φ(Ω) ⊂ Ω.* Aus (7.1), (5.3) und |X̄(1) − RX̄(0)| ≤ 10⁻¹³ folgt für den langsamen Teil Abstand ≤ ϱ/5 + 3600·9,2·10⁻¹² ≤ 4,4·10⁻⁸ < ϱ. Der schnelle Teil erfüllt (3.1) nach Lemma 1.
- *Φ verkleinert D mindestens auf ¾.* Langsamer Teil: (1/5 + 3600·1,44·10⁻⁴)D = 0,7184·D. Schneller Teil: 20D/S.

Nach Banach hat Φ einen Fixpunkt. Wegen ‖1 − AM‖ < 1 ist A umkehrbar, also X°(1) = Rξ und f(1) = Rf. **Zur Zeit τ ist das Teilsystem (x, b, z in M, x, b in C) die Drehung seines Anfangs.** Außerdem sind nicht alle v_j(0) gleich, denn sie liegen auf 5·10⁻⁸ (in ln) bei e^{ā_j(0)}, und davon unterscheiden sich zwei um mindestens 1 %.

## 8. Sie konvergiert gegen keinen Zustand

Sei w(t) die Lösung des ganzen Modells und πw ihr Teilsystem, πw(τ) = Rπw(0). Das Teilsystem ist geschlossen, hat eine lokal Lipschitz-stetige rechte Seite und vertauscht mit R. Also ist πw(τ + t) = Rπw(t) für alle t ≥ 0, und πw(kτ) = R^kπw(0).
Angenommen, w(t) → e. Dann πw(kτ) → πe. Weil R²⁰⁰ = 1 ist, ist die Folge für k ∈ 200ℕ konstant πw(0) und für k ∈ 200ℕ + 1 konstant Rπw(0). Also πw(0) = πe = Rπw(0), und alle v_j(0) wären gleich. Widerspruch. ∎

Die Aufteilung in a und y und die Zahl der Immunen in C kommen im Schluss nicht vor. Dass auch sie zur Zeit τ gedreht sind, wird nicht behauptet und nicht gebraucht.

## 9. Kein Widerspruch zu den Sätzen in Lean

Die Städte M erfüllen weder (A) noch (C). Von (B) ist nur „ν = 0 oder η = 0“ verletzt: Die erste Ungleichung κ(α + κ + d_a) ≤ κ(γ + d_y) + αγ gilt mit Gleichheit. `UnconditionalTheorem` behauptet für R0 > 1 Konvergenz nur für Verläufe ohne Infizierte.
Damit liegt das Beispiel in Fall 1 aus [L]. Fall 2 und 3 (dort Zusatz in 7c) sind hier nicht behandelt.

## 10. Unterschiede zu [L], 7c, und [Z]

- Gegenüber [L]: feste Raten, etwas andere Größenordnungen (dort ν ~ K/b², δ ~ K/b³ mit zwei Grenzübergängen, hier alles Potenzen von einem K), und beide Stadien stecken an.
- Gegenüber [Z]: drei schnelle Größen je Paar statt vier. In [Z] starben Empfängliche schneller, hier Immune. Das Grenzmodell und das Zertifikat sind dieselben.

## 11. In Lean

`SIRS.FatalNetwork.Counterexample.counterexample : CounterexampleStatement`, ohne Lücke und nur mit den drei Standardaxiomen. `not_thresholdLaw` folgert daraus: `FatalTheorem` ohne die Voraussetzung (A), (B) oder (C) ist falsch.

Die Aussage sagt nur, dass es ein Netz mit diesen zwei Arten von Städten gibt. Die Zahl der Städte, die Aufteilung 200/200 und die Raten stehen nicht darin, sondern in der Konstruktion (`net`, Zertifikat auf `Fin 200`). R0 ≈ 5·10¹⁴ hat nur `identities.py` gerechnet, Lean beweist R0 > 1.

| Datei | Abschnitt hier | Inhalt |
|---|---|---|
| `Statement.lean` | Satz | nur die Aussage |
| `FastSlow.lean` | 2, 3 | Koordinaten, `IsTraj` (2.1) bis (2.5), Lemma 1 (`fast_stays`) |
| `Difference.lean` | 4 | Lemma 2 (`diff_stays`) |
| `Remainder.lean` | 5 | Lemma 3, (5.1) bis (5.4) |
| `Shadow.lean`, `Step.lean` | 6, 7 | Schritte 1 und 2 |
| `Newton.lean` | 7 | Fixpunkt (`exists_rotating`) |
| `Reduced.lean` | 1, 2, 8 | Teilsystem, Koordinaten eines Verlaufs (`isTraj_chart`), Schluss (`start_eq_of_tendsto`) |
| `Network.lean` | 1 | Raten, `net_valid`, Gleichgewicht, `one_lt_R0`, Teilsystem des vollen Modells (`solves_red`) |
| `Main.lean`, `Final.lean` | 7, 8 | Zusammensetzen, mit dem vorhandenen Zertifikat aus `SIRS/Unordered/Counterexample/` |

Die Zahlen der Schranken in Lean weichen stellenweise von denen hier ab, der Weg ist derselbe.
