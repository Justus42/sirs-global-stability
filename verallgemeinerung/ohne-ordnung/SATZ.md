# Schwellensatz ohne Ordnung der Sterberaten

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand. Die Sätze 1 bis 3 stehen auch in Lean, Satz 1 dort nur für sättigende g_ij (`LEAN.md`). Kein Mathematiker hat das gelesen. Neuheit: **unbekannt**, nicht gesucht.
Eine andere Sitzung (gleiches Modell) hat den Stand `015cd53` geprüft: Bericht `pruefungen/pr-102.md` (Pull Request 103), hier **[P]**. Deren sechs Befunde sind danach eingearbeitet.
Baut auf `verallgemeinerung/hauptsatz/SATZ.md` auf, hier **[H]**, Stand `ff419f6` (Pull Request 93, dort bis `6432012` unverändert). Modell, Bezeichnungen und „zulässig“, „stabil“, „mit Infektion“ wie dort.

## 1. Antwort

[H] verlangt μS ≤ μI, μS ≤ μR und bei ν > γ auch μR ≤ μI. Hier sind die drei Sterberaten jeder offenen Stadt **beliebige positive Zahlen**.

| Fall | Ergebnis |
|---|---|
| **R0 ≤ 1** | **Ja, ganz ohne Ordnung.** Die Infektion stirbt in jedem Netz aus (Satz 1) |
| **R0 > 1, Stabilität** | **Ja, ganz ohne Ordnung.** Das einzige Gleichgewicht mit Infektion ist stabil, auch wenn die g_ij Knicke haben (Satz 2) |
| **R0 > 1, alle Verläufe** | **Teilweise.** Ja, wenn jede Stadt (K) aus [H] **oder** die neue Bedingung (B) erfüllt (Satz 3). (B) gilt immer, wenn R0 nahe genug über 1 liegt (Folgerung) |
| R0 > 1, eine Stadt verletzt (K) und (B) | **Nicht jeder Verlauf** läuft ins Gleichgewicht (Nachtrag 23.12.2026): `gegenbeispiel/SATZ.md`, Satz G, geprüft, Netz aus 400 Städten mit extremen Raten. **Offen** bleibt, ob fast jeder Verlauf es tut und bei welchen Raten jeder. Die Methode aus [H] kann dort nicht überall gehen (Abschnitt 6). Ein Teil davon ist in `DOPPELT.md` behandelt (Status dort) |

**Ohne Impfung** und mit μS ≤ γ + μI + δ + μR lautet (B) einfach: **δ z\* < 2 μS x\***. Das heißt: Im Gleichgewicht kommen weniger als doppelt so viele Menschen aus der Immunität zurück, wie Empfängliche sterben.
Muroya, Enatsu und Kuniya (2013) verlangen nach unserer Literaturnotiz (`todesfaelle/SATZ.md`, Abschnitt 8) δz\* ≤ μS x\* **und** μS ≤ min(μI, μR).

**Was (B) nicht leistet:** Bei großem R0 hilft (B) nie, bei schnellem Verlust der Immunität schon früher nicht mehr. Denn wächst W = R0·W₁ bei festen Raten über alle Grenzen, geht x\* → 0, z\* aber nicht.
Mit x\* malgenommen hieße F\* < ε(1 + P) dann im Grenzfall μS + δz\* ≤ εμS/a, und das ist falsch, weil ε ≤ a ist.

**Der Trick.** Die Zahl der Ansteckungen je Zeit, J = xF, ist nie negativ. Und die lineare Antwort von −x auf J ist bei allen Raten „passiv“: Im Zeitmittel ist −(Abweichung von J)·(Abweichung von x) ≥ 0. Das braucht keine Ordnung der Raten.

## 2. Die Rechnung, auf der alles steht

Eine Stadt, a = μS + ν, r = γ + μI, e = δ + μR, F = Σ_j W_ij g_ij(y_j), **J = xF ≥ 0**. Sei (x°, y°, z°) ein Zustand und J° eine Zahl mit μS − ax° + δz° = J° = ry°, γy° + νx° = ez°. Für die Abweichungen x̃ = x − x° usw. und J̃ = J − J° gilt dann

```
x̃' = − a x̃ + δ z̃ − J̃ ,     ỹ' = J̃ − r ỹ ,     z̃' = γ ỹ + ν x̃ − e z̃ .                                   (1)
```

**Offene Stadt.** Setze

```
L = re − γδ = γμR + δμI + μIμR > 0 ,     M = ae − δν = μS e + ν μR > 0 ,     k = r + e ,
B = eM + a r² + γδ(r + a + e) > 0 ,      D(s) = (s + r)( (s + a)(s + e) − δν ) = s³ + d₂s² + d₁s + d₀ .
```

Alle Nullstellen von D haben negativen Realteil. Sei ξ₀ die Lösung von D(d/dt) ξ₀ = J̃ mit ξ₀ = ξ₀' = ξ₀'' = 0 am Start, ξ₁ = ξ₀', ξ₂ = ξ₀''. Dann löst

```
x̃ = −(ξ₂ + kξ₁ + Lξ₀) ,    ỹ = ξ₂ + (a + e)ξ₁ + Mξ₀ ,    z̃ = (γ − ν)ξ₁ + (γa − νr)ξ₀                       (2)
```

das System (1) mit Start 0. Die wahren Abweichungen sind (2) plus eine Lösung ω von (1) mit J̃ = 0. Deren Matrix hat das charakteristische Polynom D, also ist |ω(t)| ≤ C e^{−κt}|ω(0)|, und ω(0) ist die Abweichung am Start.

**Identität.** Sei X = −(ξ₂ + kξ₁ + Lξ₀) und

```
S = ½ξ₂² + kξ₂ξ₁ + Lξ₂ξ₀ + ½(d₂k + d₁ − L)ξ₁² + (d₂L + d₀)ξ₁ξ₀ + ½(d₁L + d₀k)ξ₀² ,
S_ε = S − ε( kξ₁² + 2Lξ₁ξ₀ + kLξ₀² ) .       Dann ist

− J̃ X          = S'   + aξ₂² + Bξ₁² + rLM ξ₀² ,                                                           (3)
− J̃ X − ε X²   = S_ε' + (a − ε)ξ₂² + (B − ε(r² + e² + 2γδ))ξ₁² + (rLM − εL²)ξ₀² .                          (4)
```

*Nachweis:* J̃ = ξ₂' + d₂ξ₂ + d₁ξ₁ + d₀ξ₀ einsetzen und ausmultiplizieren. Dabei sind d₂ = r + a + e, d₁ = M + r(a + e), d₀ = rM, also d₂ − k = a, d₁k − d₂L − d₀ = B, k² − 2L = r² + e² + 2γδ. Exakt geprüft in `symbolic.py`. Setze

```
ε = min( a ,  rM/L ,  B/(r² + e² + 2γδ) ) > 0 .                                                             (5)
```

Mit diesem ε sind alle Vorfaktoren in (4) ≥ 0. **S ≥ 0 und S_ε ≥ 0:** Man startet in einem beliebigen ξ und lässt J̃ = 0. Dann geht ξ → 0, und S(ξ) ist nach (3) das Integral der Quadrate rechts. Bei S_ε kommt nach (4) das Integral von εX² dazu.

**Geschlossene Stadt** (alle Sterberaten 0, x + y + z = 1). Hier ist z̃ = −x̃ − ỹ, also x̃' = −(δ + ν)x̃ − δỹ − J̃. Es genügt die zweite Ordnung: J̃ = η₁' + (γ + δ + ν)η₁ + γ(δ + ν)η₀, η₁ = η₀',

```
x̃ = −(η₁ + (γ + δ)η₀) ,   ỹ = η₁ + (δ + ν)η₀ ,     S = ½η₁² + (γ + δ)η₁η₀ + ½[ γ(δ + ν) + (γ + δ)(γ + δ + ν) ]η₀² ≥ 0 ,
− J̃ X = S' + νη₁² + (γ + δ)γ(δ + ν)η₀² ,                                                                   (6)
```

wieder plus eine Lösung ω, die exponentiell abklingt (Eigenwerte −γ und −(δ + ν)).

**Später gebraucht: (L)** Ist ỹ klein für alle t und die Abweichung am Start klein, dann auch x̃ und z̃. *Grund:* ñ = x̃ + ỹ erfüllt ñ' = −añ + δz̃ + (a − r)ỹ, z̃' = νñ − ez̃ + (γ − ν)ỹ, und diese Matrix ist stabil (Spur < 0, Determinante M > 0).
In geschlossenen Städten ist z̃' = −(δ + ν)z̃ + (γ − ν)ỹ. Ebenso: ỹ → 0 gibt x̃, z̃ → 0.

Lösungen existieren für t ≥ 0, bleiben zulässig und beschränkt, und für t > 0 ist x > 0, mit Infektion auch y, z > 0: [H], Vorbereitungen (a) und (b). Dort wird keine Ordnung der Sterberaten benutzt.

## 3. Satz 1: R0 ≤ 1

**Voraussetzungen.** W ≥ 0 irreduzibel, γ, δ > 0, ν ≥ 0. Jede Stadt ist offen mit μS, μI, μR > 0 **beliebig** oder geschlossen. Von g_ij wird nur gebraucht: lokal Lipschitz und 0 ≤ g_ij(y) ≤ y.

**Satz 1.** Ist R0 ≤ 1, dann ist (x0, 0, z0) stabil, und jede zulässige Lösung läuft dorthin. Es gibt kein Gleichgewicht mit Infektion.

*Beweis.* Die Matrix x0_i W_ij/r_j ist irreduzibel mit Spektralradius R0. Es gibt also c > 0 mit Σ_i c_i x0_i W_ij = R0 c_j r_j. Wir nehmen Abschnitt 2 mit (x°, y°, z°) = (x0, 0, z0), J° = 0, also J̃ = J, ỹ = y, x̃ = x − x0. Es ist

```
y' = x0F + (x − x0)F − ry  ≤  x0F − ry + x̃J/x0 ,        denn  x̃J/x0 − x̃F = x̃²F/x0 ≥ 0 .
```

Wegen g ≤ y ist Σ_i c_i x0_i F_i ≤ R0 Σ_j c_j r_j y_j ≤ Σ_j c_j r_j y_j. In der Summe bleibt also (Σ c_i y_i)' ≤ Σ (c_i/x0_i) x̃_i J_i. Mit x̃ = X + ω_x und (3) beziehungsweise (6), S = 0 am Start:

```
Σ c_i y_i(t) + Σ (c_i/x0_i)[ S_i(t) + ∫₀ᵗ (Quadrate)_i ]  ≤  Σ c_i y_i(0) + Σ (c_i/x0_i) ∫₀ᵗ |ω_x,i| J_i .            (7)
```

J ist beschränkt und ω klingt exponentiell ab, also ist die rechte Seite beschränkt.

*Konvergenz.* Die Integrale der Quadrate sind endlich. ξ und ξ' sind beschränkt (stabile lineare Gleichung, J beschränkt), also ξ₀, ξ₁, ξ₂ → 0. In geschlossenen Städten folgt so η₀ → 0, und weil η₁' beschränkt ist, auch η₁ = η₀' → 0. Nach (2) gehen x̃, y, z̃ → 0.

*Stabilität.* Sei σ der Abstand am Start, σ ≤ 1. Die rechte Seite von (7) ist ≤ Cσ, mit C unabhängig vom Verlauf. Also bleibt y ≤ C'σ für alle t, und nach (L) bleiben auch x̃ und z̃ klein.

Ein Gleichgewicht mit Infektion wäre eine konstante Lösung, die nicht nach (x0, 0, z0) läuft. ∎

## 4. Sätze 2 und 3: R0 > 1

Ab hier gelten für g_ij die Voraussetzungen aus [H]. Es gibt genau ein Gleichgewicht (x\*, y\*, z\*) mit Infektion ([H], Schritt 5 und Abschnitt 5, beide ohne Ordnung der Raten). Abschnitt 2 wird jetzt dort benutzt: J\* = ry\*, F\* = J\*/x\*. Weiter p = x/x\*, v = y/y\*, h(q) = q − 1 − ln q, G(y) = y\*h(v), c wie in [H], Vorbereitung (d).

**Schritt 1, Netz.** Wie in [H], Schritt 1: Mit φ_ij = g_ij(y_j)/g_ij(y_j\*), h(φ_ij) ≤ h(v_j) und pφ/v ≥ 1 + ln p + ln φ − ln v ist

```
Σ_i c_i G(y_i)'  ≤  − Σ_i c_i [ J_i* ln p_i + J_i (1/p_i − 1) ] .                                                     (8)
```

**Schritt 2, eine Stadt.** Es ist J̃(p − 1) = J̃x̃/x\*. Einsetzen von x̃ = X + ω_x und (4) gibt für G(y) + S_ε/x\* den Verlust

```
E = J* ln p + J(1/p − 1) + J̃(p − 1) + εx*(p − 1)² + (Quadrate aus (4))/x* − θ(t)
  = J (p − 1)²/p − J* h(p) + εx*(p − 1)² + (Quadrate)/x* − θ(t) .                                                    (9)
```

θ sammelt die Glieder mit ω: |θ(t)| ≤ C e^{−κt}·(Abstand am Start), solange der Verlauf beschränkt ist. Geschlossene Städte: ebenso mit (6) und ε = 0.

**Satz 2.** Bei R0 > 1 ist das Gleichgewicht mit Infektion stabil. Jede Stadt ist offen mit beliebigen positiven Sterberaten oder geschlossen. Die g_ij müssen in y_j\* nicht differenzierbar sein.

*Beweis.* Für p → 1 ist h(p)/(p − 1)² → ½. Es gibt also einen Abstand ϱ > 0, sodass alle x, y, z positiv sind und J(p − 1)²/p ≥ J\*h(p) gilt, solange alle Städte im Abstand ≤ ϱ vom Gleichgewicht sind (J ist stetig). Dort ist E ≥ −θ. Startet man im Abstand σ < ϱ mit ξ = 0, dann ist
Σ c_i G(y_i) ≤ Cσ, solange der Verlauf im Abstand ≤ ϱ bleibt. Also |ỹ_i| ≤ C'√σ, und nach (L) sind alle Abweichungen ≤ C''√σ. Für kleines σ ist das < ϱ/2, der Verlauf verlässt den Bereich also nie. ∎

**Bedingung (B)** für eine offene Stadt, mit ε aus (5) und P = μS/(a x\*):

```
(B)    P ≥ 1:   F* < ε(1 + P)   und   F* < 2(ε − a + aP) ;            P < 1:   F* < 2εP .
```

**Satz 3.** Sei R0 > 1. In jeder Stadt gelte eines von dreien: Sie ist geschlossen, oder sie ist offen mit (K), oder sie ist offen mit (B). Dann läuft jede Lösung, die mit Infektion startet, ins Gleichgewicht mit Infektion.

*Beweis.* Für geschlossene Städte und Städte mit (K) nimmt man die Glieder aus [H]. Dort ist gezeigt, dass ihr Verlust E_i ≥ 0 ist, mit 0 nur im Gleichgewicht, und zwar gegen dieselbe Netzbilanz wie (8). Städte dürfen also gemischt werden. In den übrigen Städten sei

```
V_i = G(y) + S_ε/x* + U(x) ,      U(x) = x* ∫_p^P (s − 1)²/s ds  für p < P ,     U = 0  für p ≥ P .
```

*Der Verlust.* Sei K = μS + δz, also x' = K − ax − J und K ≥ μS. Für p < P liefert U den Beitrag −U' = ((p − 1)²/p)(K − ax − J). Er hebt das Glied J(p − 1)²/p in (9) genau auf. Für p ≥ P ist dieses Glied ≥ 0. (U hat bei p = P einen Knick. U(x(t)) ist trotzdem lokal Lipschitz,
und die Rechnung gilt für fast alle t, das genügt zum Integrieren.) Also

```
E ≥ x* (p − 1)² b(p) − θ(t) ,       b(p) = ε + max(0, μS/(x*p) − a) − F* h(p)/(p − 1)² ,       b(1) = ε + max(0, aP − a) − F*/2 .
```

*Aus (B) folgt b(p) > 0 für alle p > 0.* Benutzt wird

```
h(p) ≤ (p − 1)²/(1 + p)  für p ≥ 1 ,          h(p) ≤ (p − 1)²/(2p)  für p ≤ 1 .
```

(Beide Seiten sind gleich bei p = 1. Die Ableitung von rechts minus links ist (p − 1)²/(p(1 + p)²) ≥ 0 für p ≥ 1 und −(1 − p)²/(2p²) ≤ 0 für p ≤ 1.)

- *P ≥ 1, p ≥ P:* F\*/(1 + p) ≤ F\*/(1 + P) < ε.
- *P ≥ 1, 1 ≤ p ≤ P:* Zu zeigen ist q(p) = (ε − a)p(1 + p) + aP(1 + p) − F\*p > 0. Wegen ε ≤ a ist q konkav, es genügen die Enden: q(1) = 2(ε − a + aP) − F\* > 0 und q(P) = P[ε(1 + P) − F\*] > 0.
- *P ≥ 1, p ≤ 1:* Zu zeigen ist (ε − a)p + aP > F\*/2. Die linke Seite fällt in p, und bei p = 1 stimmt es.
- *P < 1:* Für p ≥ 1 ist F\*/(1 + p) ≤ F\*/2 < εP < ε. Für P ≤ p ≤ 1 ist F\*/(2p) ≤ F\*/(2P) < ε. Für p ≤ P ist (ε − a)p + aP ≥ εP > F\*/2.

*Schluss.* Halte t₀ > 0 fest, dort ist alles positiv, und starte dort mit ξ = 0. Mit V = Σ c_i V_i ist V(t) + ∫ Σ c_i(E_i + θ_i) ≤ V(t₀) + C. Alle V_i sind ≥ 0, also ist V beschränkt. Damit bleiben alle y_i über einer positiven Schranke.
In Städten mit (B) gilt das auch für x (x' ≥ μS − (a + F)x, F beschränkt), in den anderen für x und z wegen der Logarithmen in V. Die Verluste sind ≥ 0, ihr Integral ist endlich, und die Verläufe haben beschränkte Ableitungen. Also:

- Städte mit (K) und geschlossene Städte: E_i → 0, also laufen sie ins Gleichgewicht.
- Städte mit (B): x → x\*. In der Menge Ω der Häufungspunkte liegen ganze Lösungen (t von −∞ bis ∞), dort ist x = x\* fest, also J̃ = δz̃ und ỹ' = −rỹ + δz̃, z̃' = γỹ − ez̃. Diese Matrix ist stabil (Determinante L > 0). Eine für alle t ∈ ℝ beschränkte Lösung ist dann 0. ∎

**Folgerung (nahe der Schwelle).** Halte alle Raten, die g_ij und eine Matrix W₁ fest, für die die Matrix x0_i (W₁)_ij/r_j den Spektralradius 1 hat, und setze W = R0·W₁. (W₁ gehört also zur Schwellenzahl 1, W zu R0.) Dann gibt es R_c > 1, sodass für 1 < R0 < R_c jede Lösung mit Infektion ins Gleichgewicht läuft, ohne jede Ordnung der Sterberaten.

*Beweis.* Es ist x\* ≤ x0, also P ≥ μS/(a x0) = M/(ae). (B) gilt daher, sobald F\* < 2ε·min(1, M/(ae)) in jeder offenen Stadt ist, und das ist eine feste Zahl. (Für P ≥ 1 ist ε(1 + P) ≥ 2ε und 2(ε − a + aP) ≥ 2ε.) Zu zeigen ist F\* → 0.
Im Gleichgewicht ist x\* = x0 − Ty\* mit T > 0. Mit c aus Satz 1 ist Σ c r y\* = Σ c x\*F\* ≤ R0 Σ c r y\* − Σ c T y\*F\*, und F\* = ry\*/x\* ≥ ry\*/x0. Mit ϑ = min T_i/x0_i > 0 folgt ϑ Σ c r y\*² ≤ (R0 − 1) Σ c r y\*,
nach Cauchy-Schwarz also Σ c r y\*² ≤ ((R0 − 1)/ϑ)² Σ c r. Mit R0 → 1 gehen y\* und F\* gegen 0. ∎

**Folgerung (ohne Impfung).** Ist ν = 0 und μS ≤ r + e, dann ist ε = a = μS, denn rM/L = a·re/(re − γδ) ≥ a und B − a(r² + e² + 2γδ) = γδ(r + e − a) ≥ 0. Weiter ist x0 = 1 und P = 1/x\* ≥ 1. (B) heißt dann F\* < μS(1 + 1/x\*), die zweite
Ungleichung F\* < 2μS/x\* folgt daraus. Mit x\*F\* = J\* = μS(1 − x\*) + δz\* ist das genau **δz\* < 2μS x\***. ∎

## 5. Nachgerechnet

`sh run_all.sh`, etwa zwei Minuten, Ausgaben in `results/`. Programme vom selben Verfasser wie der Beweis. Gleitkomma außer `symbolic.py`, also Hinweise, keine Belege.

| Lauf | Ergebnis | Kontrolle |
|---|---|---|
| `symbolic.py` (exakt) | (1) bis (4), (6), L, M und B bei ν = 0 stimmen | falsches B fällt auf |
| `check.py zero`: V' aus Satz 1 direkt aus dem Modell, 1 bis 4 offene Städte, R0 ≤ 1, Sterberaten ohne Ordnung | nie > 0 | S mal 0,1: oft > 0 |
| `check.py one`: V' aus Satz 3, alle Städte offen mit (B) | nie > 0 | S mal 0,1: meist > 0 |
| `check.py sim`: Simulation mit beliebigen Raten, auch ohne (K) und (B) | alle laufen ins vorhergesagte Gleichgewicht | keine |

Bei `check.py` ist ω = 0, weil V dort als Funktion des Zustands gerechnet wird. Das geht, wenn (2) umkehrbar ist, fast entartete Fälle lässt das Programm weg. `sim` lässt außerdem Netze mit |R0 − 1| < 0,03 weg und startet nicht gezielt nahe y = 0.
Geschlossene und gemischte Netze und Knicke in g kommen in diesen Läufen nicht vor. [P], Abschnitt 4, prüft mit eigenen Programmen auch ω ≠ 0, R0 = 1, winzige y am Start, geschlossene und gemischte Netze und Knicke, dazu mit Kontrollen: kein Verstoß.

## 6. Warum die Methode bei R0 > 1 nicht für alle Raten reichen kann

[H] braucht je Stadt eine Funktion V_i(x, y, z), lokal Lipschitz, mit V_i' ≤ J\*(h(φ) − h(v)) **für jeden** Ansteckungsdruck φ(t) von außen. Bei periodischem φ und periodischem Verlauf heißt das, über eine Periode gemittelt: Mittel von h(φ) ≥ Mittel von h(v).
Satz 3 benutzt etwas mehr: V_i hängt auch an der Hilfsgröße ξ, und rechts steht zusätzlich θ(t). Das hilft hier nicht. ξ bleibt beschränkt, also auch V_i, und θ ist integrierbar. Im Mittel über lange Zeit folgt dieselbe Ungleichung.

**Beispiel** (`limit.py`, zwei Rechenwege, Gleitkomma; in [P] mit Intervallrechnung streng nachgewiesen): μS = 0,01, μI = μR = 0,00001, γ = δ = 1, ν = 0, x\* = 0,2. Empfängliche sterben hier tausendmal so schnell wie die anderen. Der Druck ist 50 Zeiteinheiten lang φ = 1, dann 10 lang φ = 0,001, und so weiter.
Dann ist das Mittel von h(φ) etwa 0,98 und das von h(v) etwa 2,36. **Eine solche Funktion V_i gibt es für diese Stadt also nicht**, egal wie kompliziert, auch nicht mit ξ und θ. Das ist kein Gegenbeispiel zum Satz: Ein Netz, das diesen Druck selbst erzeugt, ist damit nicht gefunden.

Was zwischen (K), (B) und solchen Beispielen gilt, ist offen.

## 7. Schwache Stellen

1. Zuerst angreifen: Abschnitt 2 (Rolle von ω, S_ε ≥ 0), die Ungleichung y' ≤ … in Satz 1, das Vorzeichen von J in (9) und das Aufheben durch U, die Fallunterscheidung zu b(p).
2. Dass Satz 1 so kurz ist, ist ein Grund, besonders misstrauisch zu prüfen. Er könnte bekannt sein. Danach wurde nicht gesucht.
3. Benutzt, nicht bewiesen: Perron und Frobenius, Stetigkeit im Startwert, Eigenschaften der Menge Ω, und dass eine Größe ≥ 0 mit endlichem Integral und beschränkter Ableitung gegen 0 geht.
4. Satz 3 übernimmt für Städte mit (K) und geschlossene Städte E ≥ 0 aus [H]. Fällt dort etwas, fällt es hier mit.
5. Sterberaten, von denen nur einige 0 sind, sind nicht behandelt.
