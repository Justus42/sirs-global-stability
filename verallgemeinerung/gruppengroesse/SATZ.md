# Kontakte nach Gruppengröße: die offene Frage von Li, Wang, Jin, Yan und Zhao

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Neuheit: **unbekannt** (Abschnitt 8). Beweise von Hand, nicht in Lean. Kein Mathematiker hat das gelesen.
Ein Prüfer (Claude Opus 5.6 in anderer Sitzung) hat den Stand `b777a0c` gelesen und Satz 2 mit eigenem Programm nachgerechnet: alle vier Sätze bestanden (`pruefungen/pr-099.md`). Seine sechs Hinweise zum Text sind danach eingearbeitet.
Später geändert: ältere Quellen in Abschnitt 8 und Verweise auf `verallgemeinerung/gruppengroesse-todesraten/SATZ.md`, keine Aussage und kein Beweis.
Die Gegenbeispiele sind exakt gerechnet, von zwei Programmen des Verfassers mit getrennten Formeln und einem dritten des Prüfers. Gleitkomma-Rechnungen sind Hinweise, keine Belege.

Arbeit: S. Li, Y. Wang, Z. Jin, X. Yan, X. Zhao, J. Appl. Math. Comput. 72 (2026), Art. 212, doi 10.1007/s12190-026-02864-2, im Volltext gelesen. Seitenzahlen von dort.

## 1. Antwort

**Was dort offen heißt (S. 37).** (a) Ohne Todesfälle durch die Krankheit: ob das endemische Gleichgewicht auch ohne die Zusatzbedingungen aus Theorem 4 bis 6 global stabil ist („unsolved problem“).
(b) Mit Todesfällen: ob es eindeutig ist oder eine Rückwärtsverzweigung vorkommt. Global gezeigt ist dort für R0 > 1 nichts.

| Frage | Antwort | Wo |
|---|---|---|
| (a) ohne Todesfälle | **Ja, ohne jede Zusatzbedingung**, auch für das volle Modell, in dem die Gruppengrößen erst gegen ihren Grenzwert laufen | Satz 1 |
| (b) mit Todesfällen, allgemein | **Nein.** Schon bei zwei Gruppen gibt es R0 > 1 mit genau einem endemischen Gleichgewicht, das instabil ist. Fast kein Verlauf läuft in ein Gleichgewicht | Satz 2 |
| (b) eindeutig bei R0 > 1? | **Nein.** Drei Gruppen mit drei endemischen Gleichgewichten, zwei davon stabil. Bei zwei Gruppen ohne bevorzugte Kontakte ist es eindeutig | Satz 2 |
| R0 < 1 mit Todesfällen | Die Infektion kann bleiben. **Theorem 2 der Arbeit ist in dieser Allgemeinheit falsch.** Die Arbeit berichtet solche Gleichgewichte an anderer Stelle selbst, ihre Zahlenbeispiele dafür tragen aber nicht (Abschnitt 4) | Satz 2 |
| (b) mit genügend kleinen Todesraten | **Ja**, eindeutig und global stabil. Wie klein, ist hier nicht beziffert, ausdrückliche Bedingungen für Δ = 0 stehen in `gruppengroesse-todesraten` (behauptet, `pruefungen/pr-108.md`) | Satz 3 |
| (b) ohne bevorzugte Kontakte, wenn jede Gruppe für sich die Infektion fast halten kann | Eindeutig und stabil gegen kleine Störungen. Global offen | Satz 4 |

**Warum die Todesfälle alles ändern:** Stirbt eine wenig ansteckende Gruppe durch die Krankheit weg, treffen sich die übrigen Menschen häufiger untereinander. Die Krankheit verstärkt sich so selbst. Bei festen Kontakten (`todesfaelle-anteil`) fehlt dieser Weg, dort gilt der Satz ohne Bedingung.

## 2. Modell

```
S_i' = A_i − S_i f_i − d_i S_i + ξ_i R_i          f_i = b_i τ_i Σ_j e_ij(N) I_j/N_j ,     N_i = S_i + I_i + R_i
I_i' = S_i f_i − r_i I_i                          r_i = γ_i + d_i + α_i
R_i' = γ_i I_i − (d_i + ξ_i) R_i                  e_ij(N) = Δ_i δ_ij + (1 − Δ_i)(1 − Δ_j) b_j N_j / Σ_k (1 − Δ_k) b_k N_k
```

A Geburten, d natürlicher Tod, γ Genesung, ξ Verlust der Immunität, α Tod durch die Krankheit, b Kontakte, τ Übertragung, Δ Anteil der Kontakte, der in der eigenen Gruppe bleibt.
**Voraussetzungen:** A, d, γ, b, τ > 0, α ≥ 0, ξ ≥ 0, 0 ≤ Δ_i < 1. Start mit S, I, R ≥ 0 und N_i > 0.

*Zu Δ_i = 1:* Eine solche Gruppe hat keinen Kontakt nach außen und ist eine einzelne Stadt für sich. Sie wird für sich behandelt, die übrigen Gruppen bilden ein eigenes System der obigen Form.

Sei N_i⁰ = A_i/d_i und Ŵ_ij(N) = b_i τ_i e_ij(N). Alle Ŵ_ij(N) sind positiv und stetig differenzierbar in N. **R0** ist der Spektralradius von Ŵ_ij(N⁰)/r_j, das ist die Zahl aus der Arbeit.
In Anteilen s = S/N, i = I/N, ρ = R/N mit ν_i = A_i/N_i ist

```
s' = ν(1 − s) + ξρ − s f + α s i ,    i' = s f − (γ + α + ν) i + α i² ,    N' = A − dN − α i N ,    f_i = Σ_j Ŵ_ij(N) i_j .        (1)
```

Das ist das Modell aus `todesfaelle-anteil/SATZ.md`, nur hängt Ŵ hier von N ab. Bezeichnungen: `*` ist das endemische Gleichgewicht, σ = s/s*, w = i/i*, κ = ρ/ρ*, F = f/f*, J = s*f*, h(t) = t − 1 − ln t ≥ 0, G(a, b) = a − b − b ln(a/b).

## 3. Satz 1: ohne Todesfälle durch die Krankheit

**Satz 1.** Sei α_i = 0 in allen Gruppen.
- **R0 > 1:** Es gibt genau ein endemisches Gleichgewicht, es ist stabil, und jeder Verlauf mit mindestens einem Infizierten läuft dorthin.
- **R0 ≤ 1:** Jeder Verlauf läuft in den krankheitsfreien Zustand, und dieser ist stabil.

Dasselbe gilt für jede andere Kontaktregel, solange die Ŵ_ij(N) ≥ 0 lokal Lipschitz-stetig und auf beschränkten Mengen beschränkt sind, jedes Ŵ_ij nahe N⁰ entweder überall 0 oder überall positiv ist und Ŵ(N⁰) irreduzibel ist.

**Das vereinfachte Modell (4) der Arbeit** (N_i = N_i⁰ fest) ist nach Teilen durch N_i⁰ genau das Modell mit Geburten aus `erweiterung/LEAN.md`, Teil A (μ = d, δ = ξ, W_ij = Ŵ_ij(N⁰)). Für ξ_i > 0 ist die Antwort dort also schon durch einen Satz gegeben, der in Lean bewiesen und geprüft ist.
Der Hauptsatz wird nicht gebraucht. Neu ist hier der Schritt zum vollen Modell und der Fall ξ_i = 0.

**Beweis für R0 > 1.** *Existenz:* Es ist N_i* = N_i⁰. Aus I' = R' = 0 folgt i = f/(r + (1 + γ/(d + ξ)) f), und diese monotone, streng subhomogene, beschränkte Abbildung i ↦ i hat bei R0 > 1 genau einen positiven Fixpunkt (wie `todesfaelle-anteil`, Schritt 1).

Sei ε_i = N_i − N_i⁰. Dann ist ε_i' = −d_i ε_i. Setze

```
U = G(s, s*) + G(i, i*) + (ξρ*/γ) G(ρ, ρ*)        (letztes Glied entfällt bei ξ = 0) ,        V = Σ_i c_i U_i ,                  (2)
```

mit c > 0 so, dass β_ij = c_i s_i* Ŵ_ij(N⁰) i_j* gleiche Zeilen- und Spaltensummen hat. Mit M = ν − d gilt für jedes f > 0 (`check.py identity`, exakt)

```
U' = J[(F − ln F) − (w − ln w)] − J h(σF/w) − D ,        D = D⁰ + M [ 1/σ − 1 − (1 − ξρ*/γ)(ρ − ρ*) ] ,
D⁰ = d h(1/σ) + ξρ*[ h(1/σ) + (1 − s)(κ − 1)(1/σ − 1/κ) ] + d s* h(σ) ≥ 0 .                                                      (3)
```

D⁰ ≥ 0: Es ist κ/σ + 1/κ ≥ 2/√σ, also (κ − 1)(1/σ − 1/κ) ≥ −(1 − 1/√σ)², und h(1/σ) = (1 − 1/√σ)² + 2h(1/√σ).

In (3) kommt f linear vor, mit dem Faktor s*(1 − σ/w), die ln F heben sich gegen das ln in h auf. Schreibt man Ŵ_ij(N) = Ŵ_ij(N⁰)(1 + η_ij) und q_ij = σ_i w_j/w_i, dann folgt

```
V' = − Σ_ij β_ij h(q_ij) − Σ_i c_i D_i + Σ_ij β_ij η_ij [ (w_j − 1) − (q_ij − 1) ] .                                               (4)
```

Es ist |η_ij| ≤ C Σ_k|ε_k|, und das geht gegen 0. Für |η| ≤ 1/8 gilt |η||q − 1| ≤ ½h(q) + 2η² (für q ≤ 2 wegen h(q) ≥ (q − 1)²/4, für q ≥ 2 wegen h(q) ≥ 0,3(q − 1)). w_j ist beschränkt.
Ebenso ist |M_i| ≤ C|ε_i| und 1/σ ≤ 2h(1/σ) + 2, also ist das Glied mit M für kleine |ε_i| höchstens ½d h(1/σ) + C|ε_i|. Ab einem t_1 gilt deshalb, und das bleibt so,

```
V' ≤ − ½ Σ_ij β_ij h(q_ij) − ½ Σ_i c_i D_i⁰ + C Σ_i |ε_i| .
```

Weil |ε_i|' = −d_i|ε_i| ist, fällt L = V + C_1 Σ_i|ε_i| ab t_1, wenn C_1 groß ist. *(Ab irgendeinem t > 0 sind alle s, i positiv, und wo ξ > 0 ist, auch ρ. V ist dort endlich.)*
L beschränkt heißt: s, i (und ρ, wo ξ > 0) bleiben von 0 weg. Der Verlauf bleibt also in einer kompakten Menge, auf der L stetig ist. Eine gesonderte Aussage, dass die Infektion nicht verschwindet, wird nicht gebraucht.

*Schluss nach LaSalle.* In der Grenzmenge ist L konstant, also ε = 0, D_i⁰ = 0 und alle q_ij = 1. Aus D⁰ = 0 folgt σ = 1, und wo ξ > 0 ist, auch κ = 1 (für σ = 1 ist die zweite Klammer (1 − s*)(κ − 1)²/κ). Aus q_ij = 1 folgt w_j = w für alle j.
Die Grenzmenge ist invariant, also s' = 0. Mit s = s*, N = N⁰ und ξρ = ξρ* heißt das f = f*, also w = 1. Damit besteht sie nur aus dem Gleichgewicht. Das zeigt auch die Eindeutigkeit. L ist nahe dem Gleichgewicht positiv definit und fällt, also ist es stabil. ∎

**Beweis für R0 ≤ 1.** Sei u > 0 mit Σ_j Ŵ_ij(N⁰)u_j = R0 r_i u_i und θ = max_i i_i/u_i. Es ist f_i ≤ (R0 r_i u_i + C|ε|)θ, auch wenn einzelne Ŵ_ij(N⁰) null sind. In einer Gruppe mit dem Maximum ist deshalb, weil alle u_i > 0 sind, f_i ≤ (1 + C|ε|) r_i i_i, dazu s_i ≤ 1 − i_i, also nach (1) i_i' ≤ −r_i i_i² + C|ε| i_i. Weil |ε| exponentiell fällt, ist θ' ≤ −aθ² + C e^{−ct}θ mit a, c > 0,
und θ → 0. Außerdem ist θ(t) ≤ θ(0)·e^{C'|ε(0)|}, das gibt die Stabilität. R und S folgen. ∎

## 4. Satz 2: mit Todesfällen ist die Aussage falsch

Alle Beispiele haben Δ_i = 0, also Kontakte nur nach Gruppengröße („proportional mixing“). In jeder Gruppe ist τ ≤ 1. Genaue Werte auch in `examples.py`.
In B und T ist α in einzelnen Gruppen 0. Darauf kommt es nicht an: B mit α = (1/100, 50) und Δ = (1/10, 1/10) hat R0 ≈ 0,943 und wieder zwei endemische Gleichgewichte (Gleitkomma, `paper_cases.py`).

| Beispiel | A | d | γ | ξ | α | b | τ | R0 |
|---|---|---|---|---|---|---|---|---|
| **W** (Wellen) | 1, 80 | 1, 10 | 5, 5 | 4, 4 | 20, 500 | 400, 400 | 13/40, 1 | 385/309 ≈ 1,25 |
| **W'** (gleiches d) | 19511, 117039 | 1, 1 | 1, 50 | 2, 1 | 200, 2000 | 1500, 1500 | 2/5, 1 | ≈ 1,05 |
| **B** (unter 1) | 1, 7 | 1, 1 | 1, 1 | 3, 3 | 0, 50 | 40, 40 | 1/10, 1 | 12/13 |
| **T** (drei) | 1023, 2332, 195 | 1, 1, 1 | 2, 5, 100 | 1, 4, 1 | 0, 50, 0 | 202, 202, 202 | 3/101, 14/101, 1 | 1801/1775 ≈ 1,015 |

**Satz 2.**
1. **W und W':** R0 > 1, es gibt genau ein endemisches Gleichgewicht, und dort haben genau zwei Eigenwerte positiven Realteil, keiner Realteil 0. **Die Startwerte, deren Verlauf in irgendein Gleichgewicht läuft, bilden eine Menge vom Maß null.**
2. **B:** R0 < 1, und es gibt genau zwei endemische Gleichgewichte. Das größere ist stabil. Theorem 2 der Arbeit (R0 < 1, also stirbt die Infektion immer aus) gilt hier nicht.
3. **T:** R0 > 1, und es gibt genau drei endemische Gleichgewichte. Zwei sind stabil, eines ist instabil. Der Ausgang hängt vom Start ab.
4. Es gibt Parameter mit **periodischen Verläufen** (Hopf-Verzweigung in einer Familie, die W enthält).

Die Aussagen über Instabilität in 1, über Stabilität und das Vorhandensein der Gleichgewichte in 2 und 3 gelten auch noch für kleine Änderungen aller Raten und für kleine Δ_i > 0, denn kein Eigenwert hat Realteil 0.

**Die Gleichgewichte von W und B, zum Nachrechnen von Hand**

```
W:  S = (4/15, 721/180)    I = (1/30, 7/90)    R = (1/30, 1/36)
B:  S = (2/3, 26/33)       I = (4/15, 4/33)    R = (1/15, 1/33)       (das stabile)
    S = (15/16, 273/80)    I = (1/20, 7/100)   R = (1/80, 7/400)
```

**Beweis.** *Alle Gleichgewichte bei Δ = 0.* Sei Φ = Σ b_j I_j/Σ b_j N_j, also f_i = b_i τ_i Φ. Setze

```
R_j = b_j τ_j/r_j  (Reproduktionszahl der Gruppe für sich) ,   a_j = α_j/d_j ,   c_j = 1 + a_j + γ_j/(d_j + ξ_j) ,   m_j = b_j A_j/d_j .
```

Zu festem Φ > 0 ist I_j = N_j⁰ R_jΦ/(1 + c_jR_jΦ) und N_j = N_j⁰ − a_jI_j. Endemische Gleichgewichte entsprechen also genau den Φ > 0 mit

```
H(Φ) = Σ_j m_j [ R_j (1 + a_jΦ)/(1 + c_jR_jΦ) − 1 ] = 0 .        H(0) = (Σ m_j)(R0 − 1) ,   H(∞) = Σ m_j (a_j/c_j − 1) < 0 .       (5)
```

Mal Hauptnenner ist das ein Polynom vom Grad n. **Bei n = 2 und R0 > 1** hat es Grad 2, vorn und hinten verschiedene Vorzeichen, also **genau eine positive Nullstelle**. In B und T sind zwei beziehungsweise drei positive Nullstellen angegeben, mehr kann es nicht geben:
Φ = 1/40 in W und W', Φ = 2/75 und 1/5 in B, Φ = 1/150, 1/80 und 13/289 in T.

*Eigenwerte.* Zahl der Vorzeichenwechsel im Routh-Schema des charakteristischen Polynoms, exakt in Brüchen, ohne Null in der ersten Spalte. `exact_sympy.py` und `exact_fractions.py` stimmen überein.

*Maß null in 1.* Gleichgewichte sind nur der krankheitsfreie Zustand E0 und das endemische E. Bei R0 > 1 läuft kein Verlauf mit Infizierten nach E0: Mit einem positiven linken Eigenvektor ℓ der Matrix (N_i⁰Ŵ_ij(N⁰)/N_j⁰ − r_iδ_ij), der zum größten Eigenwert (> 0) gehört, wächst Σ ℓ_iI_i nahe E0 exponentiell.
Die Verläufe, die nach E laufen, liegen in der stabilen Mannigfaltigkeit von E. Sie hat Dimension 4 von 6, also Maß null. ∎

*Periodische Verläufe.* Halte alles aus W fest außer y = b_1τ_1 (in W ist y = 130) und A_2 = 80(19y − 520)/(11y + 520). Dann bleibt Φ = 1/40 ein Gleichgewicht. Zwischen y = 204,6 und 204,8 wechselt die fünfte Hurwitz-Determinante genau einmal und einfach das Vorzeichen,
die ersten vier und das konstante Glied sind dort positiv (`exact_sympy.py hopf`, exakt). Dort kreuzt also genau ein Paar einfacher Eigenwerte die imaginäre Achse mit Geschwindigkeit ungleich null (Kriterium von Liu 1994), und der Satz von Hopf gibt periodische Verläufe für Parameter beliebig nahe dabei. ∎

**Was die Numerik für W zeigt (Hinweis, kein Beleg):** Von zwei verschiedenen Starts aus entsteht dieselbe dauerhafte Welle. I_1 schwankt zwischen 0,0051 und 0,124, das Gleichgewicht liegt bei 0,033, der Abstand der Wellen ist 1,29. Zeiteinheit ist 1/d_1.
Dass jeder oder fast jeder Verlauf auf diese Welle läuft, ist nicht bewiesen.

**Theorem 2 der Arbeit und ihre eigenen Beispiele.** Theorem 2 (S. 11) sagt für das Modell mit Todesfällen: Bei R0 < 1 ist der krankheitsfreie Zustand global stabil. Dem widerspricht die Arbeit selbst. Auf S. 25 und 26, wiederholt auf S. 36, berichtet sie bei R0 < 1
„zero, one, or two endemic equilibria“, und auf S. 3 nennt sie nach Dushoff u. a. den Grund, dass Todesfälle die Krankheit bei R0 < 1 bestehen lassen können. Dass es solche Gleichgewichte gibt, behaupten also schon die Autoren.

**Ihre Zahlenbeispiele belegen es aber nicht.** Löst man ihre Gleichungen (15) mit den Werten von S. 26, kommen genau ihre Zahlen für I₁* heraus. Zu allen drei positiven gehört ein **negatives S₁*** (`paper_cases.py`):

| Fall der Arbeit | I₁* dort | größtes I₁ mit S₁ ≥ 0 | S₁* dazu |
|---|---|---|---|
| 3 | 1096,7389 | 411,1 | −1668 |
| 4 | 0,9999 | 0,8186 | −1,95 |
| 4 | 15,9632 | 0,8186 | −163 |

In diesen Fällen gibt es kein zulässiges endemisches Gleichgewicht. Beispiel B ist zulässig, exakt und von Hand prüfbar. Damit ist Theorem 2 widerlegt.

**Wo der Beweis von Theorem 2 bricht (S. 12):** Dort steht I' = (F − V)I als Gleichung und daraus V' = (R0 − 1)ωᵀI. Das ist nur die Linearisierung in E0. Im Gleichgewicht B ist V' = 0, nach der Formel müsste es dort negativ sein.
Für Δ = 0 würde die Ungleichung S_i/Σb_kN_k ≤ N_i⁰/Σb_kN_k⁰ genügen (allgemein mit den Gewichten (1 − Δ_k)b_k). Sterben andere Gruppen, wird der Nenner links kleiner und sie kann falsch werden.
Ohne Todesfälle ist die Aussage von Theorem 2 richtig (Satz 1). Theorem 4 bis 6 betreffen α = 0 und sind von den Gegenbeispielen nicht berührt.

**Einordnung.** Die Todesraten durch die Krankheit sind hier groß: das 20- bis 2000-Fache der natürlichen Sterberate. Bei natürlicher Lebensdauer von 50 Jahren heißt α = 20d, dass Erkrankte im Mittel nach 2,5 Jahren daran sterben würden. Über eine bestimmte Krankheit sagt das nichts.

## 5. Satz 4: eine Bedingung für Eindeutigkeit und lokale Stabilität

**Satz 4.** Sei Δ = 0, α ≥ 0 beliebig, und in jeder Gruppe

```
R_j ≥ a_j/c_j = α_j / ( d_j + α_j + γ_j d_j/(d_j + ξ_j) )          (rechts steht eine Zahl < 1, R_j ≥ 1 genügt also) .               (6)
```

Dann gibt es bei R0 ≤ 1 kein und bei R0 > 1 genau ein endemisches Gleichgewicht, und dieses ist stabil gegen kleine Störungen. In W, W', B und T verletzt jeweils Gruppe 2 die Bedingung (6).

**Beweis.** *Anzahl.* Das Glied j in (5) hat eine Ableitung vom Vorzeichen von a_j − c_jR_j ≤ 0. H fällt also streng, oder es ist überall R_j = a_j/c_j < 1, dann ist R0 < 1 und H konstant negativ.

*Eigenwerte.* Sei Re Λ ≥ 0 ein Eigenwert, K = r Φ, λ = bτΦ = K R_j, B = γ/(Λ + d + ξ), A = α/(Λ + d) (hier nicht die Geburten). Für die Störungen (n, ι) von (N, I) ist n = −Aι, die von S ist −(1 + A + B)ι.
Ist die Störung δΦ = 0, folgt ι = 0 und dann n = 0, δR = 0, also kein Eigenwert mit Re Λ ≥ 0. Sonst kürzt sich δΦ, und es bleibt

```
Σ_j (b_jI_j/Φ) · ( G_j(Λ) − 1 ) = 0 ,        G = r(1 + ΦA)/(Z + r) ,    Z = Λ + K R (1 + A + B) .                                   (7)
```

Es genügt Re G_j ≤ 1 auf der imaginären Achse, mit < für Λ ≠ 0: G_j ist rechts davon analytisch (Re Z > 0) und geht gegen 0, also gilt nach dem Maximumprinzip rechts davon überall <. Für Λ = 0 ist G_j − 1 = K(a − cR)/(…) ≤ 0, und nach dem ersten Teil nicht überall 0.

*Lemma.* Unter (6) ist Re G(iω) < 1 für ω > 0. Setze (nur hier) x = ω/d, e = d + ξ, κ = d/e ≤ 1, q = γ/e, k₁ = 1/(1 + x²), k₂ = 1/(1 + κ²x²) ≥ k₁. Z = X + iY mit

```
X = KR(1 + ak₁ + qk₂) ,   Y = ω − y_a − y_q ,   y_a = KR a k₁ x ,   y_q = KR q k₂ κ x ,
−|Z + r|² Re(G − 1) = (X + r)(X − K a k₁) + Y (Y + K a k₁ x) .                                                                       (8)
```

Sei D = (1 − R)a/R. (6) heißt genau D ≤ 1 + q. Es ist X − Kak₁ = KR(1 + qk₂ − Dk₁) ≥ KR(1 − k₁) > 0. Für Y ≥ 0 ist (8) also positiv.
Sei Y < 0, h = Kak₁x − y_a = KR D k₁ x, z = y_q − ω. Dann ist Y(Y + Kak₁x) = −(y_a + z)(h − z) mit y_a + z = −Y > 0. Für h ≤ z ist das ≥ 0, fertig. Für h > z ist

```
(y_a + z)(h − z) = (y_a + y_q)(h − y_q) + ω(y_a + y_q + z − h) < (y_a + y_q)(h − y_q) + ω(y_a + y_q) .
```

1. ω(y_a + y_q) = KR[ad(1 − k₁) + qe(1 − k₂)] ≤ KR(ad + qe)(1 − k₁) ≤ r(X − Kak₁), denn r = d + ad + qe.
2. (y_a + y_q)(h − y_q) ≤ X(X − Kak₁): Geteilt durch (KR)² steht links (ak₁ + qκk₂)·x²(Dk₁ − qκk₂), rechts (1 + ak₁ + qk₂)(1 + qk₂ − Dk₁). Der erste Faktor links ist kleiner. Für die zweiten ist
   x²(Dk₁ − qκk₂) ≤ 1 + qk₂ − Dk₁ gleichbedeutend mit D ≤ 1 + q k₂(1 + κx²). Das gilt, weil κ ≥ κ² und damit k₂(1 + κx²) ≥ 1 ist.

Zusammen ist (8) positiv. ∎

**Offen:** ob unter (6) auch jeder Verlauf ins Gleichgewicht läuft, und was für Δ > 0 an die Stelle von (6) tritt. Eine andere Bedingung für die Eindeutigkeit, nur an die Todesraten und nicht an R_j, steht in `gruppengroesse-todesraten/SATZ.md`, Satz 5.

## 6. Satz 3: kleine Todesraten

**Satz 3.** Seien alle Raten außer α fest, ξ_i > 0, und R0 > 1 für α = 0. Dann gibt es ein α₀ > 0, sodass für alle α mit 0 ≤ α_i ≤ α₀ genau ein endemisches Gleichgewicht existiert, es stabil ist und jeder Verlauf mit mindestens einem Infizierten dorthin läuft.

Der Beweis benutzt die Formeln (5) bis (7) aus `todesfaelle-anteil/SATZ.md`, die selbst den Status „behauptet“ haben. C, c₀ und K bezeichnen positive Zahlen, die für kleine α nicht von α abhängen.

**Beweis.** *Existenz.* Für N im Quader Q = Π[A_i/(d_i + α_i), A_i/d_i] sei i(N) der positive Fixpunkt aus Abschnitt 3 mit Ŵ(N) statt Ŵ(N⁰). Für kleine α ist Q klein, und der Spektralradius von Ŵ_ij(N)/r_j ist auf ganz Q größer als 1.
i(N) ist eindeutig, nach unten gleichmäßig positiv und deshalb stetig. N ↦ (A_i/(d_i + α_i i_i(N))) bildet Q in sich ab und hat nach Brouwer einen Fixpunkt. Für α → 0 gehen alle Größen dieses Gleichgewichts gegen die bei α = 0.

*Funktion.* Zu festem Ŵ* = Ŵ(N*) sei V = Σ c_iU_i die Funktion (4) aus `todesfaelle-anteil`, für Gruppen mit α_i = 0 die aus Schritt 6 dort (das ist (2) hier). Weil f in U' linear mit dem Faktor s*(1 − σ/w) vorkommt, gilt wie in (4)

```
V' = − Σ β_ij h(q_ij) − Σ c_iD_i + Σ β_ij η_ij [ (w_j − 1) − (q_ij − 1) ] ,        Ŵ_ij(N) = Ŵ_ij*(1 + η_ij) .
```

*Was D hergibt.* Sei α_i > 0. D enthält dort das Glied (d ν*(1 − s*)/(α i*))·(q' − 1)²/q' mit q' = N*/N, und weil 1 − s* ≥ i* ist, ist es mindestens (K/α₀)(N − N*)², solange N in einem festen Bereich liegt. Die beiden Klammern in D sind

```
ν*[ h(1/σ) + (1 − s)(q' − 1)(1/σ − 1/q') ] ≥ 2ν* h(1/√σ) ,
ξρ*[ h(1/σ) + (1 − s)(κ − 1)(1/σ − 1/κ) ] ≥ ξρ* (1 − s)(1/κ)(κ/√σ − 1)² .
```

σ ≤ 1/s* und κ ≤ 1/ρ* sind beschränkt. Geht s gegen 1, dann ist σ von 1 entfernt und die erste Klammer nach unten positiv. Geht σ gegen 0, dann geht h(1/√σ) gegen unendlich, während κ beschränkt bleibt. Also D ≥ c₀[(σ − 1)² + (κ − 1)²], und wegen i*(w − 1) = −s*(σ − 1) − ρ*(κ − 1) auch D ≥ c₀(w − 1)² (mit kleinerem c₀). Dieselbe untere Schranke gilt für α_i = 0,
dort bis auf ein Glied C|N_i − N_i⁰|, wie in Abschnitt 3.

*Vergleich.* Aus N' = A − dN − αiN folgt, dass schließlich |N_i − N_i*| ≤ Cα₀ ist. Dann ist |η_ij| ≤ CΣ_k|N_k − N_k*| ≤ 1/8, also

```
|η||q − 1| ≤ ½h(q) + 2η² ,     |η||w − 1| ≤ c₁(w − 1)² + Cη²  (c₁ klein gegen c₀) ,     η² ≤ C Σ_k (N_k − N_k*)² .
```

Für Gruppen mit α_k > 0 ist C(N_k − N_k*)² kleiner als die Hälfte von (K/α₀)(N_k − N_k*)², sobald α₀ klein ist. Für Gruppen mit α_k = 0 fängt C_1|N_k − N_k⁰| den Rest auf, wie in Abschnitt 3. Also fällt V + C_1 Σ_{α_k = 0}|N_k − N_k⁰| ab einem Zeitpunkt streng außerhalb des Gleichgewichts.
Schluss wie in `todesfaelle-anteil`, Schritt 5 und 6. Daraus folgt auch die Eindeutigkeit. ∎

## 7. Nachgerechnet

`sh run_all.sh`, etwa eine halbe Minute. Alle Programme sind vom selben Verfasser wie die Beweise.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `exact_sympy.py` | Beispiele: Gleichgewichte, alle Nullstellen von H, Eigenwerte (Hurwitz), Hopf-Punkt, exakt | wie in Satz 2 | |
| `exact_fractions.py` | dasselbe ohne Hopf, nur Bruchrechnung, Gleichung (2) der Arbeit direkt mit e_ij, Ableitung und Polynom auf anderem Weg | stimmt überein | stabile und instabile Gleichgewichte werden unterschieden |
| `paper_cases.py` | die vier Fälle auf S. 25 und 26 der Arbeit, dazu B mit α > 0 und Δ > 0, Gleitkomma | I₁* wie dort, S₁* negativ | |
| `check.py identity` | (3), exakt symbolisch | stimmt | falsches Gewicht wird erkannt |
| `check.py derivative` | (4) gegen das Modell, 300 Netze, auch mit Δ > 0, 60.000 Zustände | relative Abweichung höchstens 2·10⁻⁸, bei N = N⁰ nie V' > 0 | keine eigene |
| `check.py frequency` | Lemma in Abschnitt 5, 2 Mio. Zufallsfälle, die Hälfte auf dem Rand von (6) | Re G ≤ 1 | außerhalb von (6) in 37 % verletzt |
| `check.py runs` | je 40 Verläufe mit α = 0 und α ≤ 0,05 d, Start mit falscher Gruppengröße | alle im Gleichgewicht | `check.py waves` erkennt die Wellen |

Nur von Hand: die Schlüsse in Abschnitt 3, 5 und 6. Für Satz 3 ist V' nicht eigens nachgerechnet.

## 8. Was bekannt ist

Ergänzt am 22.12.2026 aus `literatur/2026-12-22_gruppengroesse.md`, dort stehen Suchweg und Lücken. Kein MathSciNet, kein Google Scholar. „Nicht gefunden“ heißt nicht „neu“.
Lesestand: [V] Volltext, [A] nur Abstract, Referat oder Suchauszug, [Z] aus zweiter Hand. **Die zwei wichtigsten Arbeiten (Huang u. a. 1992, Dushoff u. a. 1998) sind nicht im Volltext gelesen.**

**B und T sind kein neuer Effekt.** Sie sind zulässige, exakt nachrechenbare Beispiele in diesem Modell für etwas, das im Grundsatz bekannt ist, mehrere Gleichgewichte seit 1989, die bleibende Infektion bei R0 < 1 seit 1998:

- **Mehrere endemische Gleichgewichte durch Todesfälle bei mehreren Gruppen:** Castillo-Chavez, Cooke, Huang, Levin 1989 (Lect. Notes Biomath. 83, 200–217, doi 10.1007/978-3-642-93454-4_9) [A], HIV-Modelle, ein Beispiel mit zwei Gruppen und bevorzugten Kontakten und eines mit N Gruppen und Kontakten nur nach Gruppengröße.
  Huang, Cooke, Castillo-Chavez 1992 (SIAM J. Appl. Math. 52, 835–854, doi 10.1137/0152047, zuvor Cornell-Bericht BU-1071-M) [A], globale Verzweigungsanalyse, mehrere Gleichgewichte auch bei Kontakten nur nach Gruppengröße. Li u. a. zitieren diese Arbeit (S. 3).
  Bei welchem R0 und wie viele, steht im Referat nicht. Ob drei Gleichgewichte bei R0 > 1 (T) dort vorkommen, ist also unklar. Doyle, Greenhalgh 1999 (doi 10.1016/S0895-7177(99)00029-1): nur der Titel, mehrere Gleichgewichte in einem HIV-Modell.
- **Bleibende Infektion bei R0 < 1, samt dem Mechanismus aus Abschnitt 1:** Dushoff, Huang, Castillo-Chavez 1998 (J. Math. Biol. 36, 227–248, doi 10.1007/s002850050099) [A], [Z]. Auch Li u. a. behaupten den Effekt für ihr Modell schon [V]. Neu gegenüber ihrer Arbeit ist nur, dass das Beispiel zulässig ist.
- **Bedingungen für Eindeutigkeit (zu Satz 3 und 4):** Lin 1991 (J. Math. Biol., doi 10.1007/BF00160192) [A], n Gruppen, Kontakte nur nach Gruppengröße, zwei Sätze mit Bedingungen für ein eindeutiges Gleichgewicht und ein Gegenbeispiel zu einer früheren Vermutung.
  Wie sich das zu Satz 3 und 4 verhält, ist offen, bis der Volltext vorliegt.
- **Einziges, instabiles Gleichgewicht und Wellen (W):** für dieses Modell nicht gefunden. Das ist keine Aussage über Neuheit, denn Huang u. a. 1992 könnte es enthalten: Razvan 2001 (arXiv math/0101051) [V] zitiert die Arbeit für mehrere Gleichgewichte **oder** Grenzzyklen, unter anderem in Modellen mit mehreren Gruppen.
  Wellen durch Todesfälle ohne Zeitverzögerung sind in anderen Modellen bekannt: Wang, Huang, Lu, Wang 2026 (Math. Biosci. 401, 109797, doi 10.1016/j.mbs.2026.109797) [A], Sterblichkeit nach der Infektion. Ebenso laut Titel doi 10.3934/dcdsb.2025115, und für Malaria doi 10.1007/s00285-014-0804-9 [A].
  Busenberg, van den Driessche 1991, „Nonexistence of periodic solutions for a class of epidemiological models“ [A], geben Bedingungen gegen Wellen bei veränderlicher Bevölkerung. Ein Widerspruch zu W ist nicht erkennbar, verglichen ist es nicht.
- **Satz 1:** für diese Aussage nicht gefunden. Li u. a. nennen die Frage für das vereinfachte Modell im Juli 2026 ungelöst (S. 37) [V]. Der Übergang vom Grenzsystem zum vollen Modell ist Standard (Thieme 1992 [Z]), hier ist er direkt bewiesen.
  Verwandt: Muroya, Enatsu, Kuniya 2013 (doi 10.1016/j.nonrwa.2012.11.005), SIRS mit veränderlichen Gruppengrößen, bei Immunitätsverlust nur hinreichende Bedingungen [A]. Kuniya, Muroya 2015 (doi 10.1016/j.amc.2015.05.124), SIS mit voller Schwelle [A]. Guo, Li, Shuai 2006, SIR ohne Immunitätsverlust [A].

## 9. Schwache Stellen

1. Zuerst angreifen: (4) mit dem Glied in η, das Lemma in Abschnitt 5, in Satz 3 die Behauptung, dass c₀, K und C nicht von α abhängen.
2. Verfasser und Prüfer sind dasselbe Modell und können dieselben blinden Flecken haben. W und B lassen sich von Hand einsetzen.
3. Benutzt, nicht bewiesen: Perron-Frobenius, Brouwer, LaSalle, stabile Mannigfaltigkeit, Satz von Hopf mit dem Kriterium von Liu.
4. Satz 3 hängt an `todesfaelle-anteil/SATZ.md`.
