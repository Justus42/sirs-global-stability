# Teilweiser Kreuzschutz: Modelle und Beweise

26.12.2026, Claude Opus 5.6. **Status: behauptet.** Gegengelesen in `pruefungen/pr-305.md`. Von dort stammen die Beweise für s = 0 (Abschnitt A) und E_2 = 1 (Abschnitt B), beide habe ich nachgeprüft. Die Identitäten in Satz 1 und 2 hat SymPy bestätigt
(`code/theorem_check.py`, `code/exclusion_check.py`).

## A. Status-Modell

Für i = 1, 2 und j die andere Variante:

    S_i' = m(1 − S_i) + w_i(1 − S_i − I_i) − b_i I_i S_i − s_ji b_j I_j S_i
    I_i' = I_i (b_i S_i − g_i − m)

s_ji ∈ [0, 1]: Schutz gegen i durch eine Infektion mit j. m ≥ 0: Geburten gleich Todesfälle. b_i, g_i > 0, w_i ≥ 0, m + w_i > 0. R_i = b_i/(g_i + m), ω_i = m + w_i.
Zustände: S_i, I_i ≥ 0, S_i + I_i ≤ 1. Das bleibt erhalten, denn bei S_i + I_i = 1 ist die Ableitung der Summe −g_i I_i − s_ji b_j I_j S_i ≤ 0.

**Bedingung (W):** 4ρ/(1 + ρ)² ≥ s_12 s_21 mit ρ = ω_1/ω_2. Sie gilt immer bei gleichen Schutzdauern und bei lebenslanger Immunität (w = 0).

**Satz 1.** Es gelte (W), und der Fall w_1 = w_2 = 0, s_12 = s_21 = 1 sei ausgeschlossen (dort ist die Aussage bei R_1 = R_2 > 1 falsch). Dann gibt es genau ein Gleichgewicht E = (S*, I*), in das keine fehlende Variante eindringen kann, also mit b_i S_i* = g_i + m, falls I_i* > 0,
und b_i S_i* ≤ g_i + m, falls I_i* = 0. Jeder Verlauf, bei dem alle in E vorhandenen Varianten am Anfang da sind, läuft nach E. Insbesondere:
- Beide R_i ≤ 1: beide verschwinden.
- Können beide beim Gleichgewicht der anderen eindringen (und R_i > 1): beide bleiben und pendeln sich ein.
- Sonst bleibt genau eine.

*Existenz.* Beide R_i ≤ 1: E = (1, 0, 1, 0). R_1 > 1 und Variante 2 kann nicht in E1 eindringen (stets so bei R_2 ≤ 1): E = E1, ebenso vertauscht. Bleibt: beide R_i > 1 und beide dringen ein. Dann löst
I* das lineare System (g_i + ω_i) I_i + s_ji b_j I_j/R_i = ω_i(1 − 1/R_i). Seine Determinante ist (g_1+ω_1)(g_2+ω_2) − s_12 s_21 (g_1+m)(g_2+m) > 0, und die Lösung ist genau dann in beiden Einträgen positiv,
wenn beide eindringen (so auch Gutierrez u. a.). Die Eindeutigkeit folgt aus der Konvergenz: Wären zwei solche Gleichgewichte E, E' da, liefe ein Verlauf mit beiden Varianten in beide.

*Konvergenz.* Sei x_i = S_i − S_i*, y_i = I_i − I_i*,

    B = [ w_1 + b_1 S_1*    s_21 b_2 S_1* ]        D = diag(ω_1 + b_1 I_1 + s_21 b_2 I_2,
        [ s_12 b_1 S_2*     w_2 + b_2 S_2* ]                ω_2 + b_2 I_2 + s_12 b_1 I_1).

Dann x' = −D x − B y. Mit w_i > 0 oder s_12 s_21 < 1 ist det B > 0. Seien zuerst s_12, s_21 > 0. Setze

    k_1 = s_12 S_2*,  k_2 = s_21 S_1*,  P = diag(k_1 b_1, k_2 b_2) B⁻¹,
    V = ½ xᵀP x + Σ k_i G_i,   G_i = I_i − I_i* − I_i* ln(I_i/I_i*)  (G_i = I_i, falls I_i* = 0).

Durch die Wahl der k_i ist P symmetrisch. P ist positiv definit. Weil PB = diag(k_i b_i), heben sich alle gemischten Glieder x_i y_i auf:

    V' = − xᵀ P D x + Σ k_i I_i (b_i S_i* − g_i − m),

und die Summe ist ≤ 0 (nur Glieder mit I_i* = 0). Die Form xᵀPDx ist positiv definit genau dann, wenn

    q (D_1 + D_2)² < 4 D_1 D_2,   q = P_12²/(P_11 P_22) = s_12 s_21 · b_1S_1*/(w_1 + b_1S_1*) · b_2S_2*/(w_2 + b_2S_2*) ≤ s_12 s_21.

Sei f(r) = 4r/(1+r)² und r = D_1/D_2. Als Mittel der Verhältnisse ρ, 1/s_12 und s_21 liegt r zwischen dem kleinsten und dem größten davon. f steigt bis 1 und fällt danach, also ist f(r) mindestens das kleinste von
f(ρ), f(s_12), f(s_21). Für s ∈ (0, 1] ist f(s) ≥ s ≥ s_12 s_21, und f(ρ) ≥ s_12 s_21 ist (W). Bei q < s_12 s_21 ist die Form also gleichmäßig positiv definit.
q = s_12 s_21 tritt nur bei w_1 = w_2 = 0 auf. Dann ist ρ = 1 und s_12 s_21 < 1, und Gleichheit f(r) = s_12 s_21 verlangt s_12 = s_21 = 1, Widerspruch.

Also V' ≤ 0, und V' = 0 nur bei x = 0. V hält die in E vorhandenen Varianten von 0 fern. Auf der größten invarianten Menge in {x = 0} ist B y = 0, also y = 0. LaSalle liefert Konvergenz. ∎

*Nie können beide nicht eindringen, auch ohne (W).* Seien R_1, R_2 > 1. „2 dringt nicht in E1 ein“ heißt R_2 − 1 ≤ c_1 (R_1 − 1) mit c_1 = s_12 (ω_1/ω_2)(g_1+m)/(g_1+ω_1), umgekehrt R_1 − 1 ≤ c_2 (R_2 − 1) mit
c_2 = s_21 (ω_2/ω_1)(g_2+m)/(g_2+ω_2). Beides zusammen verlangt c_1 c_2 ≥ 1, aber c_1 c_2 = s_12 s_21 (g_1+m)(g_2+m)/((g_1+ω_1)(g_2+ω_2)) < 1 (außer im ausgenommenen Fall). Widerspruch.

*Rand s_21 = 0 oder s_12 = 0:* Sei s_21 = 0, der andere Fall geht ebenso. (W) gilt von selbst. Variante 1 ist ein SIRS-Modell für sich und läuft mit V_1 = ½ (b_1/b̂_1) x_1² + G_1, b̂_i = w_i + b_i S_i*, nach (S_1*, I_1*).

1. *e = y_1 ist quadratisch integrierbar.* Bei R_1 ≠ 1 ist das Gleichgewicht hyperbolisch, e fällt exponentiell. Bei R_1 = 1 ist I_1* = 0, S_1* = 1 und x_1 ≤ 0. Aus I_1' = b_1 I_1 x_1 folgt ∫(−x_1 I_1) dt < ∞.
   Integriert man (x_1 I_1)' = −D_1 x_1 I_1 − b̂_1 I_1² + b_1 I_1 x_1², so sind alle Glieder außer ∫ b̂_1 I_1² schon als endlich bekannt (|x_1| ≤ 1), also auch dieses.
2. *Variante 2.* Für V_2 = ½ (b_2/b̂_2) x_2² + G_2 ist V_2' = −(b_2/b̂_2)(D_2 x_2² + s_12 b_1 S_2* x_2 e) + I_2(b_2 S_2* − g_2 − m) ≤ −c x_2² + C e² mit c > 0, weil D_2 ≥ ω_2 > 0 ist.
   Also konvergiert V_2, und x_2² ist integrierbar. Damit bleibt I_2 von 0 fern, falls I_2* > 0, und x_2 → 0. Auf der Grenzmenge ist x_2 = 0 und e = 0, also b̂_2 y_2 = 0. ∎

*Numerik:* 200.000 Ziehungen, immer genau ein solches Gleichgewicht. 28.632 davon mit beiden Varianten, alle lokal stabil, auch die 9.861 außerhalb von (W). Je 150 Läufe innerhalb und außerhalb von (W) kamen an.
Vorsicht: Eine Variante kann zwischendurch auf e⁻⁵⁰⁰ fallen, ein Lauf brauchte deshalb mehr Zeit.

## B. Verlaufs-Modell

S; I1, I2: Erstinfektion; J1: mit 1 infiziert nach 2; J2: mit 2 infiziert nach 1; R1, R2: nur gegen 1 bzw. 2 geschützt; P: gegen beide. Y_i = I_i + J_i. a12, a21 ∈ [0, 1]: relative Empfänglichkeit
für 2 bei Schutz gegen 1 und umgekehrt.

    S'  = m(1 − S) − (b1Y1 + b2Y2)S + w1R1 + w2R2 [+ w3P]
    I1' = b1Y1S − (g1+m)I1            J1' = b1 a21 Y1R2 − (g1+m)J1
    I2' = b2Y2S − (g2+m)I2            J2' = b2 a12 Y2R1 − (g2+m)J2
    R1' = g1I1 − b2 a12 Y2R1 − (w1+m)R1 [+ w2P]
    R2' = g2I2 − b1 a21 Y1R2 − (w2+m)R2 [+ w1P]
    P'  = g1J1 + g2J2 − (Verlust + m)P

Verlust „einzeln“: P → R2 mit w1, P → R1 mit w2. Verlust „auf einmal“: P → S mit w3. R0_i = b_i/(g_i+m). Eindringzahl von 2 bei 1, mit r1 = (1 − 1/R0_1) g1/(g1+m+w1), dem Anteil R1 im Gleichgewicht E1:

    E_2 = R0_2 (1/R0_1 + a12 r1),   E_1 entsprechend.

**Satz 2.** Ist R0_1 > 1 und E_2 < 1, dann geht Y2 → 0 exponentiell, für jeden Start mit Y1(0) > 0. Das gilt für beide Arten des Schutzverlusts und jedes m ≥ 0 mit m + w1 > 0.

*Beweis.* Falls Y2(0) = 0, ist nichts zu zeigen. Sei k = a12/(g1+m+w1), α = 1 − k g1. Wegen a12 ≤ 1 ist α ≥ 0. Sei T = R1 + J2 + P ∈ [0, 1] und

    W = ln(Y2)/b2 − α ln(Y1)/b1 + k T.

Aus den Gleichungen und S = 1 − Y1 − Y2 − R1 − R2 − P folgt durch Ausrechnen

    W' = (E_2 − 1)/R0_2 − α a21 R2 − k [ g1(I2 + R2) + (g1+m) J2 + (g1+m+v) P ],

mit v = w1 bei Verlust „einzeln“ und v = w3 bei Verlust „auf einmal“. Alles nach dem ersten Glied ist ≤ 0, also W(t) ≤ W(0) − εt mit ε = (1 − E_2)/R0_2 > 0. Wegen ln Y1 ≤ 0, α ≥ 0 und T ≥ 0 ist
ln(Y2)/b2 ≤ W(t) ≤ W(0) − εt. ∎

Gebraucht wird nur a12 ≤ 1 + (m+w1)/g1. **a21 darf beliebig sein.**

**Zusatz für E_2 = 1.** Ist nicht a12 = a21 = 0, dann gilt auch hier Y2 → 0, aber ohne exponentielle Rate. W fällt. Geht W → −∞, dann geht Y2 → 0 wie oben. Sonst sind die Glieder α a21 R2 und k[…] integrierbar, haben beschränkte
Ableitungen und gehen gegen 0. Ist a12 > 0, dann ist k > 0, also I2, J2 → 0. Ist a12 = 0 < a21, dann ist α = 1, also R2 → 0. J2 klingt ab, denn J2' = −(g2+m)J2. Auch R2' → 0 (R2'' ist beschränkt), und in der Gleichung für R2' bleiben
nur g2 I2 und bei „einzeln“ w1 P übrig, beide ≥ 0. Also I2 → 0. ∎

**Folgerungen**
1. *Kein gemeinsames Gleichgewicht bei E_2 ≤ 1.* Dort wäre W' = 0, aber die Klammer ist bei Y2 > 0 echt positiv, falls a12 > 0. Bei a12 = 0 ist α = 1, und a21 R2 > 0 liefert dasselbe, falls a21 > 0. Mit w = 0 und m > 0 ist das die Vermutung
   aus Gavish 2024 (arXiv 2412.07536, S. 7), dass das Modell für jede Sterberate nicht bistabil in diesem Sinn ist.
2. *Nie können beide nicht eindringen.* Mit R0_1, R0_2 > 1 gäbe E_2 ≤ 1 die Ungleichung a12 r1 ≤ 1/R0_2 − 1/R0_1, E_1 ≤ 1 die umgekehrte. Addiert: a12 r1 + a21 r2 ≤ 0, also a12 = a21 = 0 und R0_1 = R0_2 (dann sind beide Eindringzahlen genau 1).
3. *Wann Variante 1 allein bleibt.* Es gelte R0_1 > 1, E_2 ≤ 1 (nicht a12 = a21 = 0 bei E_2 = 1), Y1(0) > 0, **m + w2 > 0** und bei „auf einmal“ zusätzlich **m + w3 > 0**. Dann läuft der Verlauf nach E1.
   Auf der Grenzmenge ist Y2 = 0. Für Q = R2 + J1 + P ist dort Q' = −mQ − w2 R2 − l P mit l = w2 („einzeln“) oder l = w3 („auf einmal“). Aus Q' = 0 auf einer ganzen Bahn folgt R2 = P = 0 und dann J1 = 0 (oder Q = 0 wegen m > 0).
   Also ist Q = 0 auf der Grenzmenge, und dort gilt das SIRS-Modell von Variante 1. Die Grenzmenge ist kettentransitiv. Trifft sie {Y1 > 0}, enthält sie das stabile E1 und ist {E1}. Sonst liegt sie in {Y1 = 0} und ist {E0}.
   Das geht nicht, weil nahe E0 Y1'/Y1 ≈ b1 − g1 − m > 0 ist.
   *Ohne die Voraussetzung falsch:* Bei m = w2 = 0 und a21 = 0 fällt R2 nie. Ist anfangs 1 − R2 < 1/R0_1, dann bleibt S < 1/R0_1, und auch Variante 1 stirbt aus (Gegenbeispiel aus der Gegenlese).
4. *Beide bleiben bei E_1, E_2 > 1 (Skizze).* Vorausgesetzt sind m + w1, m + w2 > 0 und bei „auf einmal“ m + w3 > 0. Auf Y2 = 0 läuft Variante 1 nach E1, auf Y1 = 0 Variante 2 nach E2. Die Randgleichgewichte E0, E1, E2 stoßen nach innen ab und bilden keinen Kreis (E0 → E1, E0 → E2). Dann greifen die üblichen
   Persistenzsätze, wie in `../zwei-varianten-beide-bleiben/`. Nicht ausgeschrieben.

Nicht abgedeckt: Zweitinfektionen mit anderer Dauer, mehrere Städte.

*Numerik* (`history_model.py`, `arrival_order.py`):
- Jede Wahl der beiden Ansteckungsdrücke ist Gleichgewicht für genau ein Paar (R0_1, R0_2). So lassen sich Gleichgewichte direkt ziehen. Unter rund 4 Millionen wechselte die Determinante nie das Vorzeichen (kein Hinweis auf mehrere
  gemeinsame Gleichgewichte), und keines lag außerhalb des gegenseitigen Eindringens (passt zu Folgerung 1).
- Instabile gemeinsame Gleichgewichte (von je rund 0,5 Millionen, mäßige Raten von je 1 Million):

| Verlust | weit gestreute Raten | gleiche Raten | mäßige Raten |
|---|---|---|---|
| einzeln | 78 | 8 | 0 |
| auf einmal | 8.789 | 47 | 5 |

- Bei „auf einmal“ ist w3 unabhängig von w1 und w2 gezogen. Dort verlieren manche den doppelten Schutz schneller als den einfachen, was wenig sinnvoll ist. Der hohe Wert sollte nicht überbewertet werden.
- Ruhe neben Dauerwelle: 2 von 24 Startwerten der Suche bei „einzeln“, 5 von 16 bei „auf einmal“. „Unklar“ (1 und 2 Fälle) heißt: Der nahe Start kam in der Rechenzeit nicht zur Ruhe, oder die Wellenhöhen passten nicht zusammen.

## C. Beispiel aus dem Bericht

Verlust „einzeln“, m = 0, a12 = 0,99, a21 = 0,11, g1 = 1, g2 = 7,7, w1 = 1/60, w2 = 1/2500, R0_1 = 2,2, R0_2 = 2,05. Eindringzahlen 1,197 und 2,021.
Gleichgewicht stabil, führendes Eigenwertpaar −0,000371 ± 0,0531 i. Welle: Variante 1 zwischen 0,110 % und 0,239 %, Variante 2 zwischen 0,00011 % und 0,0133 %, Abstand der Gipfel etwa 137.
Bei R0_2 = 2,0 ist das Gleichgewicht instabil, bei 2,1 endet auch der ferne Start in Ruhe.
Verfahren 1: eigenes Dormand-Prince-Programm mit Logarithmen und Anteilen. Verfahren 2 (Abbildung): DOP853 mit den acht Gruppen selbst bis Zeit 40.000.
Start rechts: Gleichgewicht, aber I2 und J2 auf ein Zehntel, der Rest in P. Y2 fällt auf dem Weg nie unter etwa eins zu einer Million, die Welle hat dieselben Werte.
Verfahren 1 und die Vergleiche mit anderen R0_2 starten weiter weg. Dort fällt Variante 2 zwischendurch auf e⁻⁸³² (laut Gegenlese), was in keiner echten Stadt vorkommt. Die Tests zu Satz 2 und die Suche nach „Ruhe neben Welle“ haben ebenfalls solche fernen Starts.

## D. Programme

Python mit NumPy, SciPy, SymPy, Numba, Matplotlib. Aufrufe im Ordner `code/`:

    python theorem_check.py                    # Satz 1
    python exclusion_check.py                  # Satz 2
    python history_model.py                    # Gleichgewichte des Verlaufs-Modells
    python arrival_order.py A single 500       # Test von Satz 2, ebenso "A reset 500"
    python arrival_order.py B single 24        # Ruhe neben Welle, ebenso "B reset 16"
    python two_rhythms.py                      # Beispiel und Abbildung
