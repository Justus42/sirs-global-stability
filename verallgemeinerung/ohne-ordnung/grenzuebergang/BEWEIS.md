# Vom Grenzmodell zum echten Modell: Papierbeweis

23.12.2026, Claude Opus 5.6. **Status: behauptet.** Der Text ist eigenständig lesbar. Eine andere Sitzung hat den Stand `8a6c48f` gelesen (`pruefungen/pr-140.md`, Pull Request 141) und keinen Fehler im Beweis gefunden. Ihre Befunde sind hier eingearbeitet, und eine Nachprüfung am Stand `dba96ec` hat sie bestätigt (dort Abschnitt 8). Danach kamen nur Ergänzungen im Text dazu, keine neuen Konstanten.

**Worum es geht.** Gesucht ist ein Netz mit positiven Sterberaten und R0 > 1, in dem eine Infektion nie zur Ruhe kommt. Das Netz ist ein Ring aus 400 Städten, in dem eine Welle umläuft. Die Welle ist nur in einem vereinfachten Modell („Grenzmodell“, 400 Gleichungen, keine sehr großen Raten) ausgerechnet.
Hier steht der Schritt von dort zum echten Modell (1.200 Gleichungen, einige Raten riesig).

**Was bewiesen wird.** Satz 1: *Wenn* das Grenzmodell die Bedingungen (Z1) bis (Z6) aus Abschnitt 6 erfüllt, *dann* hat das echte Modell für jedes κ ≤ 10⁻¹⁶ eine Lösung, die gegen keinen Zustand konvergiert.

**Was nicht bewiesen wird.** Dass (Z1) bis (Z6) gelten. Sie betreffen nur das Grenzmodell. (Z1) bis (Z4) sind aber Aussagen über **alle** s in [0, 1], also keine endliche Liste. Endlich werden sie erst, wenn man X̄ und V̄ stückweise als Polynome mit rationalen Zahlen angibt und jedes Stück streng abschätzt. **Dieser Schritt fehlt hier.** In Lean ist er für die Bedingungen in `Certificate.lean` ausgeführt (`exists_certificate`, siehe `../zertifikat/ZERTIFIKAT.md`). Gleitkommawerte stehen in Abschnitt 6, sie passen mit Abstand, sind aber kein Beweis.

**Einordnung.** Das Netz ist ein mathematisches Beispiel, keine Krankheit hat solche Raten. Bei κ = 10⁻¹⁶, also K = 10³² (so in Lean), ist R0 rund 5·10¹⁴. In den Städten M sterben Gesunde rund 5·10⁶⁴-mal so schnell wie Infizierte und Immune, und im Gleichgewicht hat M rund 5·10³²-mal so viele Einwohner wie ohne Infektion. Satz 1 sagt nichts über Netze mit realistischen Raten.

**Programme** (`run_all.sh`): `identities.py` prüft die Umformungen symbolisch. `constants.py` prüft die Zahlenungleichungen unten exakt mit Brüchen, und zwar bei κ = 10⁻¹⁶. Kleinere κ sind mit abgedeckt: Kürzt man die Potenzen von K, so stehen Glieder mit κ oder ε entweder auf der kleinen Seite und schrumpfen mit κ, oder sie schmälern die große Seite und tun das bei kleinerem κ weniger. `bounds.py` vergleicht die Schranken aus Abschnitt 3 bis 5 mit Simulationen für K = 10⁵ und 10⁶ (Start: `wave_start.npy`, die Welle des Grenzmodells aus Pull Request 139). `limit_values.py` rechnet die Gleitkommawerte in Abschnitt 6 aus. Ausgaben in `results/`.

## 1. Modell

n = 200, Indizes j in Z_n. Für eine Größe q_j heißt q₋ der Wert beim Vorgänger j − 1. (Rq)_j = q_{j−1} ist die Drehung.
m = 399/2000, c = 2847/10⁶. κ ∈ (0, 10⁻¹⁶], ε = κ², K = 1/ε, F = K²/(2m).

Es gibt 400 Städte, M_j und C_j. M_j wird nur von C_{j−1} angesteckt, C_j nur von M_j. Das Netz ist ein Kreis, also irreduzibel. Keine Impfung (ν = 0), keine Sättigung (g(y) = y). Die Raten:

| | μS | γ | μI | δ | μR | x* | Infektionsdruck im Gleichgewicht |
|---|---|---|---|---|---|---|---|
| M | K | K − m/K | m/K | K(K² − 2m)/(K² − m) | Km/(K² − m) | K/(K+1) | F |
| C | 1/K | K/2 | K/2 | 2K/(cK+1) | K(cK−1)/(cK+1) | 1/(1+cK) | c + 1/K |

Alle sind positiv, weil K² > 2m und cK > 1. In beiden Sorten ist γ + μI = δ + μR = K. Setze y* = x*·(Druck)/K, z* = γy*/K, und wähle die Infektionsraten so, dass W(M_j, C_{j−1})·y*_C = F und W(C_j, M_j)·y*_M = c + 1/K.

Teilt man x, y, z durch x*, y*, z*, so werden daraus (p, v, u) für M_j und (P, V, U) für C_j. Mit φ_j = V_{j−1} lautet das Modell in der Zeit t des Modells

- p˙ = K(1−p) − F(pφ−1) + (F−1)(u−1), v˙ = K(pφ−v), u˙ = K(v−u),
- P˙ = (1−P)/K − (c+1/K)(Pv−1) + (U−1)/K, V˙ = K(Pv−V), U˙ = K(V−U).

(Allgemein: p˙ = A(1−p) − Fp·(…) + F + B(u−1) mit A = μS, B = δγF/K². Für M ist B = F − 1, für C ist B = 1/K. `identities.py` prüft das.)

**Zeit.** Mit einer Zahl τ ∈ [0,9; 1,1] sei s = t/τ. Ab jetzt heißt ′ die Ableitung nach s ∈ [0,1], also ′ = τ·˙ .

## 2. Schnelle und langsame Größen

Schnell: y = pφ − u, w = v − u, g = V − Pv, k = U − V (je n Zahlen, y ist ab hier diese Größe). Langsam: u und P.

**Karte.** Aus (u, P; y, w, g, k) erhält man den Zustand zurück: v = u + w, V = Pv + g, U = V + k, φ = V₋, p = (y+u)/φ, solange φ > 0. Karte und Umkehrung vertauschen mit R.

Durch Nachrechnen folgt:

- (2.1) y′/τ = −Fφy + K(φ − y − u) + φ(1−u) − Kp·g₋ − Kw
- (2.2) w′/τ = −2Kw + Ky
- (2.3) g′/τ = −Kg − v·f_P − PK(y − w)
- (2.4) k′/τ = −Kk + Kg
- (2.5) P′/τ = f_P := c(1 − Pv) + ε(1 − P − Pv + U)

Hilfsgröße ζ := mεp + v/2 + (1/2 − mε²)u. Für sie heben sich alle großen Glieder weg:

- (2.6) ζ′/τ = m(1−p) + mε(1−v)
- (2.7) ζ − u = mεp + w/2 − mε²u, ζ − v = mεp − w/2 − mε²u.

**Grenzmodell.** ζ_j′ = τm(1 − ζ_j/(P₋ζ₋)), P_j′ = τc(1 − P_jζ_j). Für das echte Modell gilt also genau

- (2.8) ζ′ = τ[m(1 − ζ/(P₋ζ₋)) + ρ^ζ], ρ^ζ = m(ζ/(P₋ζ₋) − p) + mε(1−v)
- (2.9) P′ = τ[c(1 − Pζ) + ρ^P], ρ^P = cP(ζ − v) + ε(1 − P − Pv + U).

**Lemma 1 (erster Austritt).** Es seien f_1, …, f_N und b_1, …, b_N stetig auf [0, s₁] mit rechtsseitigen Ableitungen auf [0, s₁), alle b_i > 0, und |f_i(0)| ≤ b_i(0). Für jedes s ∈ [0, s₁) und jedes i gelte: Sind alle |f_k(s)| ≤ b_k(s) und ist |f_i(s)| = b_i(s), so ist sgn(f_i(s))·f_i′(s) < b_i′(s). Dann ist |f_i| ≤ b_i auf [0, s₁] für alle i.

*Beweis.* Es sei S die Menge der s, für die alle Schranken auf [0, s] gelten. S ist ein abgeschlossenes Intervall und enthält 0. Sei s* sein Ende, s* < s₁. Ist |f_i(s*)| < b_i(s*), so gilt das auch kurz danach. Ist |f_i(s*)| = b_i(s*) > 0, so hat b_i − sgn(f_i(s*))·f_i in s* den Wert 0 und eine positive rechtsseitige Ableitung, ist also kurz danach positiv. Die andere Seite, −sgn(f_i(s*))·f_i < b_i, gilt in s* streng und bleibt kurz erhalten.
Also reicht S über s* hinaus, Widerspruch. ∎

## 3. Größe der schnellen Anteile

**Lemma 2.** Auf [0, s₁] ⊂ [0,1] gelte u_j ∈ [0,075; 1,6] und P_j ∈ [0,9; 1,1]. Am Anfang gelte

(3.1) |y_j| ≤ 20ε, |w_j| ≤ 15ε, |g_j| ≤ 50ε, |k_j| ≤ 60ε.

Dann gilt (3.1) auf ganz [0, s₁]. Außerdem ist dort φ ∈ [0,067; 1,77], v, V, φ > 0 und 0 < p ≤ 24.

*Beweis.* Zuerst der Zusatz, solange (3.1) gilt: v = u + w, V = Pv + g ergibt die Schranken für V, also für φ. Aus p = (y+u)/φ folgt 0 < p ≤ (1,6 + 20ε)/0,067 < 24.
Nun Lemma 1 mit konstanten Schranken. Zu zeigen ist, dass am Rand die Ableitung streng nach innen zeigt.

- *y = 20ε.* In (2.1) ist K(φ−y−u) = Kφ(1−p) ≤ Kφ. Das Glied −Fφy ist −Kφ·20/(2m) = −50,1…·Kφ. Die drei übrigen Glieder bleiben beschränkt (zusammen unter 1.300), Kφ ≥ 0,067K ist riesig. Summe negativ.
- *y = −20ε.* −Fφy = +50,1…·Kφ, und Kφ(1−p) ≥ −23Kφ. Summe positiv.
- *|w| = 15ε.* 2K·15ε = 30 > 20 ≥ K|y|.
- *|g| = 50ε.* K·50ε = 50. Dagegen stehen v|f_P| und PK(|y|+|w|) ≤ 1,1·35. Wegen 0 ≤ Pv ≤ 2 ist |f_P| ≤ c + kleiner Rest ≤ 0,003. Zusammen unter 38,6.
- *|k| = 60ε.* 60 > 50. ∎

## 4. Unterschied zweier Lösungen

δ bezeichnet die Differenz Lösung 1 minus Lösung 2 (Zeitzahlen τ₁, τ₂). Setze q(s) = κ(1−s) + ε. Es ist q ≥ ε, also Kq ≥ 1, und q′ = −κ, q ≤ κ + ε.

**Lemma 3.** Beide Lösungen erfüllen auf [0, s₁] die Voraussetzungen von Lemma 2. Mit einer Zahl Δ > 0 gelte |δτ| ≤ Δ, auf [0, s₁] außerdem |δu_j|, |δP_j| ≤ Δ, und am Anfang

(4.1) |δy_j| ≤ 2000qΔ, |δw_j| ≤ 1100qΔ, |δg_j| ≤ 3700qΔ, |δk_j| ≤ 4000qΔ.

Dann gilt (4.1) auf ganz [0, s₁]. Außerdem ist dort |δv| ≤ 1,001Δ, |δV|, |δφ| ≤ 2,8Δ, |δp| ≤ 1100Δ.

*Beweis.* Zusatz, solange (4.1) gilt: δv = δu + δw. δV = P₁δv + v₂δP + δg. Aus pφ = y + u folgt δp = (δy + δu − p₂δφ)/φ₁, also |δp| ≤ (1,0001 + 24·2,8)Δ/0,067.
Ist H die rechte Seite einer der Gleichungen (2.1) bis (2.4), so ist δf′ = τ₁δH + δτ·H₂. Mit der Schranke b = B·q·Δ ist b′ = −BκΔ. Am Rand ist also zu zeigen: Dämpfung in δH > übrige Glieder von |δH| + (|δτ|·|H₂| + BκΔ)/0,9. Alle Angaben in Einheiten von Δ.

- *y, B = 2000.* δ(Fφy) = Fφ₁δy + Fy₂δφ. Dämpfung Fφ₁·2000q ≥ 335K·(Kq). Dagegen: K|δφ − δy − δu| ≤ 3,9K. F|y₂||δφ| ≤ 56K/(2m) ≤ 140,4K. |H₂| ≤ Fφ·20ε + K|φ−y−u| + klein ≤ 91K, das gibt 101K. Die Glieder φ(1−u), Kp g₋, Kw und BκΔ sind zusammen höchstens 2·10⁵·(Kq) und damit gegen K·(Kq) nichts. Summe unter 246K·(Kq).
- *w, B = 1100.* Dämpfung 2200Kq. Dagegen K|δy| = 2000Kq und |H₂|/0,9 ≤ 50/0,9 < 56.
- *g, B = 3700.* Dämpfung 3700Kq. Dagegen P₁K(|δy|+|δw|) ≤ 1,1·3100Kq = 3410Kq, K(|y₂|+|w₂|)|δP| ≤ 35, |H₂|/0,9 ≤ 99, |δ(v f_P)| < 0,1 wegen |δf_P| ≤ 0,009.
- *k, B = 4000.* Dämpfung 4000Kq. Dagegen 3700Kq und 110/0,9 < 123.

Überall ist Kq ≥ 1 benutzt. ∎

## 5. Der Rest

**Lemma 4.** (a) Unter den Voraussetzungen von Lemma 2 ist auf [0, s₁]: |ζ−u| ≤ 13ε, |ζ−v| ≤ 13ε, |ρ^ζ| ≤ 5000ε, |ρ^P| ≤ ε.
(b) Unter denen von Lemma 3 ist |δ(ζ−u)|, |δ(ζ−v)| ≤ 800qΔ, |δρ^ζ| ≤ 8·10⁵·qΔ, |δρ^P| ≤ 4qΔ.

*Beweis.* Die Aussagen zu ζ−u und ζ−v folgen aus (2.7): m·24 + 7,5 < 13 und m·1100 + 550 < 800, wobei ε ≤ q.
Zu ρ^ζ: Aus φ = P₋v₋ + g₋ und pφ = y + u folgt mit D₀ = P₋ζ₋ ≥ 0,067

p·D₀ − ζ = N := y − (ζ−u) + p·(P₋(ζ₋−v₋) − g₋), also ρ^ζ = −mN/D₀ + mε(1−v).

|N| ≤ (20 + 13 + 24(1,1·13 + 50))ε ≤ 1580ε, das gibt (a). Für (b): |δD₀| ≤ 2,8Δ und
|δN| ≤ [2000 + 800 + 1100(1,1·13+50) + 24(13 + 1,1·800 + 3700)]·qΔ, dann δ(N/D₀) = δN/D₀₁ − N₂δD₀/(D₀₁D₀₂).
Zu ρ^P: U − Pv = g + k, der Rest ist direkt abzulesen. ∎

## 6. Zahlenbedingungen an das Grenzmodell

Logarithmische Größen X = (a, b) ∈ R^400 mit a_j = ln ζ_j, b_j = ln P_j. Das Grenzmodell heißt dann X′ = τh(X),

h^a_j = m(e^{−a_j} − e^{−a_{j−1}−b_{j−1}}), h^b_j = c(e^{−b_j} − e^{a_j}).

Norm: ‖X‖ = max(|a_j|, 20|b_j|). Matrizen tragen die zugehörige Operatornorm. Auf R^401 ist ‖(X,τ)‖ = max(‖X‖, |τ|). Für eine Matrix J sei λ(J) = max_i (J_ii + Σ_{l≠i} |J_il|·ω_l/ω_i), mit ω = 1 für a und ω = 1/20 für b.

**Gegeben** seien eine Zahl τ̄, eine Kurve X̄: [0,1] → R^400 und Matrizen V̄(s) ∈ R^{400×400}, beide stetig und stückweise stetig differenzierbar, eine Zeile ℓ ∈ R^400 und eine Matrix A ∈ R^{401×401}. Es gelte, für alle s (an den Nahtstellen für die rechtsseitigen Ableitungen):

- (Z1) |τ̄ − 1| ≤ 10⁻⁴. e^{ā_j} ∈ [0,08; 1,55], e^{b̄_j} ∈ [0,92; 1,08].
- (Z2) ‖X̄′ − τ̄h(X̄)‖ ≤ 10⁻¹² und ‖X̄(1) − RX̄(0)‖ ≤ 10⁻¹².
- (Z3) V̄(0) = 1, ‖V̄′ − τ̄Dh(X̄)V̄‖ ≤ 10⁻⁶, ‖V̄‖ ≤ 2,6.
- (Z4) λ(τ̄Dh(X̄)) ≤ 1,6, ‖Dh(X̄)‖ ≤ 5,1, ‖h(X̄)‖ ≤ 1,5.
- (Z5) ‖A‖ ≤ 3600 und ‖1 − AM‖ ≤ 0,2 für M = [[V̄(1) − R, h(X̄(1))], [ℓ, 0]].
- (Z6) Es gibt i, j mit |ā_i(0) − ā_j(0)| > 10⁻³.

**Wahl von Startpunkt und ℓ.** Der Satz verlangt nur, dass es eine passende Wahl gibt. Ob (Z5) gilt, hängt aber davon ab, bei welchem Zeitpunkt der Welle man beginnt und welche Zeile ℓ man nimmt. Festgelegt sind hier: Start bei `wave_start.npy` (mit dem Newton-Verfahren nachgebessert), ℓ = Einheitsvektor an der Stelle a_199. Das ist das Paar mit dem größten |h^a_j(X̄(0))|.
Auch ‖V̄‖ ≤ 2,6 aus (Z3) hängt vom Startpunkt ab: Bei einem Start 0,25 später auf der Welle fand der Prüfer 2,604, das wäre zu groß. Hier sind es 2,498.
Bei anderen Wahlen kann auch ‖A‖ größer sein. Der Prüfer fand mit ℓ = h(X̄(0)) am selben Start 2978,7 und bei einem Start 0,75 später auf der Welle 3163,7.

Gleitkommawerte aus `limit_values.py` (nicht bewiesen, gemessen an 65 Zeitpunkten): τ̄ = 1,0000468. e^ā zwischen 0,0817 und 1,508. e^b̄ zwischen 0,951 und 1,066. ‖X̄(1) − RX̄(0)‖ = 2·10⁻¹⁵. ‖V̄‖ ≤ 2,498, λ ≤ 1,537, ‖Dh‖ ≤ 5,031, ‖h‖ ≤ 1,429. ‖A‖ = 2749,2 und ‖1 − AM‖ = 0,013, wenn man A auf vier Nachkommastellen rundet. Die Werte ā_j(0) liegen bis zu 2,9 auseinander.

**Verhältnis zu Lean.** Die Struktur `Certificate` in `lean/SIRS/Unordered/Counterexample/Certificate.lean` verlangt dasselbe mit etwas anderen Schranken (zum Beispiel 10⁻¹³ statt 10⁻¹² in (Z2), 10⁻⁵ statt 10⁻⁶ in (Z3)). Für den Lean-Beweis gelten die Zahlen dort, nicht die hier.
Für den in Lean gespeicherten Zahlensatz hat ChatGPT (Dot) in (Z3) die obere Schranke 1,343·10⁻⁶ berechnet (`pruefungen/gegenlesen-dot-3.md`, K6). Sie belegt 10⁻⁶ nicht und widerlegt es nicht. Abschnitt 7 verträgt auch 1,4·10⁻⁶: Mit diesem Wert in `constants.py` gelten alle Ungleichungen dort mit denselben rechten Seiten (nachgerechnet am 23.12.2026).

## 7. Satz und Beweis

**Satz 1.** Es gelte (Z1) bis (Z6), und es sei 0 < κ ≤ 10⁻¹⁶. Dann hat das echte Modell aus Abschnitt 1 eine Lösung mit positiven Anfangswerten und eine Zeit T > 0, sodass der Zustand zur Zeit T die Drehung des Anfangszustands ist und der Anfangszustand kein Gleichgewicht ist.
Folglich konvergiert diese Lösung gegen keinen Zustand. Außerdem ist R0 > 1.

*Die Folgerung.* Mit u(T) = Ru(0) ist wegen der Drehsymmetrie u(200T) = u(0), die Lösung ist periodisch und nicht konstant, konvergiert also nicht. Zu R0 direkt: Ohne Impfung ist x = 1 im krankheitsfreien Zustand, und beide Sorten haben γ + μI = K. Die Matrix (W_ij/K) ist ein einziger Kreis der Länge 400, also ist R0^400 das Produkt ihrer Einträge ungleich 0. Je zwei aufeinanderfolgende geben 1/(x*_M·x*_C), somit R0² = (K+1)(1+cK)/K > 1.
In Lean läuft der Schluss anders: Bei R0 ≤ 1 würde jede Lösung gegen den krankheitsfreien Zustand konvergieren (`extinction_of_R0_le_one` im Repo, benutzt in `lean/SIRS/Unordered/Counterexample/Rotation.lean`).

*Kein Widerspruch zum Hauptsatz.* Die Städte M verletzen beide Bedingungen aus `lean/SIRS/Unordered/Statement.lean`. (Z) ist verletzt, weil γδ = K² − 2m größer als K²/4 ist. (B) ist verletzt, weil der Infektionsdruck F = K²/(2m) viel größer ist als μS·(1 + 1/x*) ≈ 2K.

**Die Abbildung.** Setze ϱ = 5·10⁻⁸ und

Ω = {(ξ, τ, f) : ‖(ξ,τ) − (X̄(0), τ̄)‖ ≤ ϱ, f = (y,w,g,k) erfüllt (3.1)} ⊂ R^400 × R × R^800.

Zu (ξ, τ, f) ∈ Ω mit ξ = (a, b) gehört der Anfangszustand mit u_j = e^{a_j}, P_j = e^{b_j} und schnellen Anteilen f (Karte aus Abschnitt 2). Nach (7.1) unten liegen u und P im Bereich von Lemma 2, also ist der Zustand positiv. Das echte Modell hat dazu genau eine Lösung für alle Zeiten, und sie bleibt nichtnegativ (Repo, `exists_unique_solution`).
Am Ende s = 1 seien Y = (ln u_j(1), ln P_j(1)) und f(1) abgelesen. Setze

Φ(ξ, τ, f) = ( (ξ,τ) − A·(Y − Rξ, ℓ(ξ − X̄(0))), R⁻¹f(1) ).

*Ein Fixpunkt genügt.* Aus ‖1 − AM‖ < 1 folgt, dass AM und damit die quadratische Matrix A umkehrbar ist. Ein Fixpunkt erfüllt also Y = Rξ und f(1) = Rf. Weil die Karte mit R vertauscht, ist der ganze Zustand bei s = 1 die Drehung des Zustands bei 0. Wäre er ein Gleichgewicht, so wäre er konstant, also gleich seiner Drehung, und alle u_j(0) wären gleich. Das widerspricht (Z6), denn |ln u_j(0) − ā_j(0)| ≤ ϱ und 2ϱ < 10⁻³. T = τ.

**Abstand auf Ω.** D = max( ‖δ(ξ,τ)‖, κ⁻¹·max(|δy_j|/2000, |δw_j|/1100, |δg_j|/3700, |δk_j|/4000) ). Damit ist Ω vollständig. Zu zeigen ist: Φ bildet Ω in sich ab und verkleinert D mindestens auf 0,5·D. Dann liefert der Fixpunktsatz von Banach den Fixpunkt.

**Vorbereitung.** Schreibe X(s) = (ln ζ_j(s), ln P_j(s)). Nach (2.8), (2.9) gilt X′ = τ(h(X) + r) mit r = (e^{−a}ρ^ζ, e^{−b}ρ^P). „Schlauch“ heißt ‖X − X̄‖ ≤ 5ϱ. Im Schlauch gilt

(7.1) u ∈ (0,075; 1,6), P ∈ (0,9; 1,1), falls |ζ − u| ≤ 13ε. Bei s = 0 gilt das für u = e^a und P = e^b mit ‖(a,b) − X̄(0)‖ ≤ ϱ ohne Voraussetzung an ζ.

(7.2) Dh hat im Schlauch die Lipschitz-Konstante 6 (zweite Ableitung: Zeile a höchstens m(e^{−a} + e^{−a−b}·1,05²) ≤ 5,5, Zeile b höchstens 20c(e^{−b}/400 + e^a) ≤ 0,1), und ‖Dh‖ ≤ 5,1 + 6·5ϱ ≤ 5,2.

Aus Lemma 4 folgt, solange Lemma 2 anwendbar ist, ‖r‖ ≤ 7·10⁴ε (Zeile a: 12,51·5000ε, Zeile b: 20·1,1·ε) und |ln ζ − ln u| ≤ 180ε.

**Lemma 5 (Fehlerwachstum).** Es sei e stetig, stückweise differenzierbar mit e′ = τ̄Dh(X̄)e + β, ‖β(s)‖ ≤ B(s) mit B stetig. Dann ist ‖e(s)‖ ≤ 5(‖e(0)‖ + ∫₀^s B).

*Beweis.* Lemma 1 mit f_i = e_i und b_i = ω_i·G(s), G = e^{1,6s}(‖e(0)‖ + η + ∫₀^s (B+η)), η > 0. Am Rand, mit J = τ̄Dh(X̄): sgn(e_i)e_i′ ≤ J_ii|e_i| + Σ_{l≠i}|J_il||e_l| + ω_iB ≤ ω_i(λ(J)G + B) < ω_iG′. Dann η → 0 und e^{1,6} < 5. ∎

**Schritt 1: Eine Lösung bleibt im Schlauch, und Φ(Ω) ⊂ Ω.** Es sei Δξ = ξ − X̄(0), Δτ = τ − τ̄, w̄(s) = s·h(X̄(s)) und

ê = X − X̄ − V̄Δξ − w̄Δτ.

Es sei s₁ das größte s, sodass auf [0, s] der Schlauch und u ∈ [0,075; 1,6], P ∈ [0,9; 1,1] gelten (bei s = 0 gilt beides: ‖X(0) − X̄(0)‖ ≤ ϱ + 180ε < 5ϱ). Auf [0, s₁] gelten dann Lemma 2 und Lemma 4(a). Mit w̄′ = h(X̄) + τ̄Dh(X̄)w̄ + s·Dh(X̄)(X̄′ − τ̄h(X̄)) wird

ê′ = τ̄Dh(X̄)ê + β, β = τ̄[h(X) − h(X̄) − Dh(X̄)(X−X̄)] + Δτ[h(X) − h(X̄)] + τr − (Fehler aus Z2) − (Fehler aus Z3)Δξ − s·Dh(X̄)(Fehler aus Z2)Δτ,

‖β‖ ≤ 1,001·½·6·(5ϱ)² + ϱ·5,2·5ϱ + 1,001·7·10⁴ε + 10⁻¹² + (10⁻⁶ + 5,2·10⁻¹²)ϱ ≤ 1,4·10⁻¹².

Am Anfang ist ê(0) = X(0) − ξ, also ‖ê(0)‖ ≤ 180ε. Lemma 5 gibt ‖ê‖ ≤ 5(180ε + 1,4·10⁻¹²) < 7,1·10⁻¹². Damit ist ‖X − X̄‖ ≤ (2,6 + 1,5)ϱ + 7,1·10⁻¹² < 5ϱ streng, und nach (7.1) liegen u, P streng im Innern der Bereiche. Wäre s₁ < 1, ginge es also noch weiter. Somit s₁ = 1.

Bei s = 1: Y = X(1) + O(180ε), und weil w̄(1) = h(X̄(1)),

(Φ-langsam) − (X̄(0), τ̄) = (1 − AM)(Δξ, Δτ) − A·(ê(1) + (Y − X(1)) + X̄(1) − RX̄(0), 0),

Norm höchstens 0,2ϱ + 3600(7,1·10⁻¹² + 180ε + 10⁻¹²) ≤ 4·10⁻⁸ < ϱ. Der schnelle Teil von Φ erfüllt (3.1) nach Lemma 2 bei s = 1, die Drehung ändert daran nichts. Also Φ(Ω) ⊂ Ω.

**Schritt 2: Φ zieht zusammen.** Zwei Punkte aus Ω mit Abstand D > 0, Lösungen X₁, X₂. Setze Δ = 10D. Dann ist (4.1) am Anfang erfüllt, weil κ ≤ q(0). Es sei

e = δX − V̄δξ − w̄δτ.

Es sei s₁ das größte s, sodass auf [0, s] gilt: ‖δX‖ ≤ 5D und |δu_j| ≤ 10D. (Bei s = 0: |δu| ≤ 1,6·D, und ‖δX(0) − δξ‖ ≤ 1,4·10⁵·q(0)D nach (7.3).) Auf [0, s₁] ist |δP| ≤ 1,1·(5D/20) < Δ, also gelten Lemma 3 und Lemma 4(b), und damit

- ‖δr‖ ≤ 1,1·10⁸·qD (Zeile a: 12,51·8·10⁵·q·10D + 12,51·5D·5000ε, Zeile b viel kleiner),
- (7.3) |δ(ln ζ − ln u)| ≤ 1,4·10⁵·qD, denn ln ζ − ln u = ln(1 + (ζ−u)/u).

Mit H = ∫₀¹ Dh(X₂ + θδX)dθ (die Zwischenpunkte liegen im Schlauch) ist h(X₁) − h(X₂) = HδX und ‖H − Dh(X̄)‖ ≤ 6·5ϱ. Also e′ = τ̄Dh(X̄)e + β mit

β = (τ₁−τ̄)Dh(X̄)δX + τ₁(H − Dh(X̄))δX + δτ[h(X₂) − h(X̄)] + τ₁δr + δτ·r₂ − (Fehler aus Z3)δξ − s·Dh(X̄)(Fehler aus Z2)δτ.

Wegen ∫₀¹ q = κ/2 + ε ≤ κ ist

∫‖β‖ ≤ [ϱ·5,2·5 + 1,001·6·5ϱ·5 + 5,2·5ϱ + 1,001·1,1·10⁸κ + 7·10⁴ε + 10⁻⁶ + 5,2·10⁻¹²]·D ≤ 1,2·10⁻⁵·D.

Lemma 5: ‖e‖ ≤ 5(1,4·10⁵·q(0) + 1,2·10⁻⁵)D < 6,1·10⁻⁵·D. Also ‖δX‖ ≤ (2,6 + 1,5 + 10⁻⁴)D < 5D streng, und |δu| ≤ |δζ| + 800qΔ ≤ 7,8D + kleiner Rest < 10D streng. Somit s₁ = 1.

Bei s = 1 ist q = ε. Langsamer Teil:

δΦ = (1 − AM)(δξ, δτ) − A·(e(1) + δ(Y − X(1)), 0), Norm ≤ [0,2 + 3600(6,1·10⁻⁵ + 1,4·10⁵ε)]D < 0,5D.

Schneller Teil: nach (4.1) bei s = 1 ist κ⁻¹·max(|δy|/2000, …) ≤ κ⁻¹·ε·10D = 10κD < 0,5D. ∎

## 8. Bemerkungen für die Prüfung

- Benutzt werden nur: Lemma 1, der Satz von Banach, Existenz, Eindeutigkeit und Nichtnegativität der Lösungen. Kein Satz über singuläre Störungen, kein Fixpunktsatz von Schauder, keine Differenzierbarkeit nach den Anfangswerten.
- Die Welle darf instabil sein. Die Abbildung Φ ist keine Zeitentwicklung, sondern ein Newton-Schritt mit fester Matrix A.
- Die Schrankenform q(s) = κ(1−s) + ε ist der Kern von Abschnitt 4: Anfangsunterschiede der schnellen Größen dürfen κ-groß sein, am Ende sind sie ε-groß. Daraus kommt der Faktor κ in der Zusammenziehung.
- In Lean ist κ = 10⁻¹⁶, dann sind alle Raten rationale Zahlen.
