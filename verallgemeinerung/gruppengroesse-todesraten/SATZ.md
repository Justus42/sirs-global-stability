# Kontakte nach Gruppengröße: Wie klein müssen die Todesraten sein?

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Neuheit: **unbekannt** (Abschnitt 8). Beweise von Hand, nicht in Lean. Kein Mathematiker hat das gelesen.
Ein Prüfer (Claude Opus 5.6 in anderer Sitzung) hat den Stand `f879657` gelesen: Satz 5 bis 8 bestanden. Danach geändert sind nur die Numerik in Abschnitt 6 (sie war für Wellen falsch), kleine Textstellen und die Programme dazu, kein Satz und kein Beweis.
Fortsetzung von `verallgemeinerung/gruppengroesse/SATZ.md`. Satz 3 dort sagt, dass die Schwelle bei genügend kleinen Todesraten gilt, aber nicht, wie klein. Rechnungen in Gleitkomma sind Hinweise, keine Belege.

## 1. Antwort

Alles hier gilt für Kontakte nur nach Gruppengröße (Δ = 0, „proportional mixing“). Entscheidend ist in jeder Gruppe eine Zahl, die man aus den Raten ausrechnen kann:

```
X = (α/γ) · (1 + ξ/d)          α/γ: Tote je Genesenem ,   1 + ξ/d: grob die Zahl der Ansteckungen, die in ein Leben passen
```

| Frage | Antwort | Wo |
|---|---|---|
| Wann ist das endemische Gleichgewicht bei R0 > 1 eindeutig? | Wenn α_k/d_k ≤ 1 + γ_j/(d_j + ξ_j) für alle Gruppen k und j. Bei gleichen Raten d, γ, ξ in allen Gruppen genügt X ≤ 1 in jeder Gruppe | Satz 5 |
| Dieselbe Krankheit in allen Gruppen (gleiche d, γ, ξ, α, nur Kontakte, Übertragung und Größe verschieden)? | **Bei jeder Todesrate** eindeutig und stabil gegen kleine Störungen, keine Rückwärtsverzweigung | Satz 6 |
| Wann verschwindet die Infektion bei R0 < 1 sicher? | Wenn **R0 · (1 + X) < 1** ist, mit dem größten X aller Gruppen | Satz 7 |
| Wann läuft bei R0 > 1 jeder Verlauf in ein Gleichgewicht? | Wenn α_j ≤ d_j/(10 B̂) ist, mit einer ausrechenbaren Zahl B̂. **Für menschliche Lebensdauern ist das viel zu streng, um nützlich zu sein** | Satz 8 |
| Ab welchem Anteil tödlicher Verläufe gibt es bei zwei Gruppen mehrere Gleichgewichte (nur bei R0 < 1 möglich) oder Wellen (bei R0 > 1)? | Nur Numerik, Abschnitt 6 | Hinweis |

**Was das heißt:** Die Regel „R0 > 1, dann genau ein Dauerzustand“ gilt sicher, solange der Anteil tödlicher Verläufe **mal der Zahl der Ansteckungen, die in ein Leben passen**, klein genug ist.
Das ist nur eine hinreichende Bedingung. Ob oberhalb davon bei R0 > 1 wirklich mehrere Dauerzustände auftreten, sagt sie nicht. Die Numerik in Abschnitt 6 betrifft bei mehreren Gleichgewichten nur R0 < 1.
Beispiel mit gewählten Zahlen, keine bestimmte Krankheit: Lebensdauer 70 Jahre, Genesung im Mittel nach 30 Tagen (1/γ), in allen Gruppen gleich. Mehrere Gleichgewichte sind dann sicher ausgeschlossen, solange der Anteil tödlicher Verläufe in jeder Gruppe höchstens so groß ist:

| Immunität hält im Mittel | 6 Monate | 2 Jahre | 10 Jahre | 50 Jahre |
|---|---|---|---|---|
| sicher eindeutig bis (Satz 5) | 0,8 % | 2,8 % | 11 % | 29 % |
| Infektion verschwindet sicher, bei 1 % Todesfällen (Satz 7) | R0 < 0,41 | R0 < 0,73 | R0 < 0,92 | R0 < 0,97 |

## 2. Bezeichnungen

Modell und Voraussetzungen wie in `gruppengroesse/SATZ.md`, Abschnitt 2, mit Δ = 0, also f_i = b_iτ_iΦ mit Φ = Σ b_jI_j/Σ b_kN_k. Dazu

```
r = γ + d + α ,  e = d + ξ ,  a = α/d ,  q = γ/e ,  c = 1 + a + q ,  g = 1 + q ,  R_j = b_jτ_j/r_j ,  N_j⁰ = A_j/d_j ,  m_j = b_jN_j⁰ ,
R0 = Σ m_jR_j / Σ m_j ,        M = Σ b_jN_j .
```

Endemische Gleichgewichte entsprechen genau den Nullstellen Φ > 0 von (Formel (5) dort)

```
H(Φ) = Σ_j m_j [ R_j(1 + a_jΦ)/(1 + c_jR_jΦ) − 1 ] ,     H(0) = (Σm)(R0 − 1) ,    H(∞) < 0 ,                                     (1)
b_jI_j = m_jR_jΦ/(1 + c_jR_jΦ) ,    N_j = N_j⁰ − a_jI_j ,    und H = 0 heißt Σ b_jI_j = ΦM .
```

## 3. Satz 5 und 6: Eindeutigkeit

**Satz 5.** Sei Δ = 0, ξ ≥ 0 und

```
max_k α_k/d_k  ≤  min_j ( 1 + γ_j/(d_j + ξ_j) ) ,      oder schwächer:      max_k a_k · Σ_j m_j/c_j  ≤  Σ_j m_jg_j/c_j .           (2)
```

Dann gibt es bei R0 > 1 genau ein endemisches Gleichgewicht und bei R0 ≤ 1 keines.

*Beweis.* Sei Φ > 0 eine Nullstelle von H. Behauptung: H'(Φ) < 0. Ableiten von (1) gibt

```
ΦH'(Φ) = Σ_j b_jI_j (a_j − c_jR_j)/(1 + c_jR_jΦ) .
```

Es ist c_jR_j/(1 + c_jR_jΦ) = c_jI_j/(N_j⁰Φ). Also ist der negative Teil (1/Φ)Σ (b_jI_j)² c_j/m_j, nach Cauchy-Schwarz mindestens (1/Φ)(Σ b_jI_j)²/Σ(m_j/c_j) = ΦM²/Σ(m_j/c_j).
Der positive Teil ist höchstens max a · Σ b_jI_j = max a · ΦM, und echt kleiner, wenn max a > 0 ist. Es genügt also max a · Σ m_j/c_j ≤ M. Wegen I_j/N_j⁰ < 1/c_j ist M ≥ Σ m_j(1 − a_j/c_j) = Σ m_jg_j/c_j, das ist (2).

Da H an jeder Nullstelle fällt, gibt es höchstens eine, und bei R0 < 1 (H(0) < 0) keine. Bei R0 > 1 gibt es wegen H(0) > 0 > H(∞) eine. Bei R0 = 1 ist Σ m_jR_j = Σ m_j und H'(0) = Σ m_jR_j(a_j − c_jR_j) ≤ max a · Σm − (Σm)²/Σ(m/c) < 0,
denn Σm ≥ Σ m_jg_j/c_j, mit > falls max a > 0. Also ist H erst negativ und kann nicht mehr null werden. ∎

*Gleiche Raten d, γ, ξ:* Ist X_j = α_je/(γd) ≤ 1 in jeder Gruppe, dann ist a_j ≤ γ/e < 1 + γ/e, also gilt (2).

**Satz 6.** Sei Δ = 0.
1. Haben a_j und c_j in allen Gruppen denselben Wert, dann gibt es **bei beliebig großen Todesraten** genau ein endemisches Gleichgewicht, wenn R0 > 1 ist, und keines, wenn R0 ≤ 1 ist.
2. Sind sogar d, γ, ξ und α in allen Gruppen gleich, dann ist dieses Gleichgewicht stabil gegen kleine Störungen.

Verschieden sein dürfen Kontakte b, Übertragung τ, Zuwachs A und damit die Gruppengrößen.

*Beweis von 1.* Sei E der Mittelwert mit den Gewichten m_j/Σm und X_j = 1/(1 + cR_jΦ), also R_j = (1 − X_j)/(cΦX_j). H = 0 heißt dann

```
E X = μ₀ := (1 − gΦ)/(1 + aΦ) ,        1 − μ₀ = cΦ/(1 + aΦ) ,                                                                     (3)
cΦ² H'(Φ)/Σm = E[(1 − X)((1 + aΦ)X − 1)] ≤ (1 − μ₀)((1 + aΦ)μ₀ − 1) = −gcΦ²/(1 + aΦ) < 0 ,
```

weil der Ausdruck in der eckigen Klammer konkav in X ist (Jensen). Wieder fällt H an jeder Nullstelle. Bei R0 = 1 ist H'(0)/Σm = E[R(a − cR)] ≤ a − c < 0. Schluss wie bei Satz 5. ∎

*Beweis von 2.* Aus Formel (7) in `gruppengroesse/SATZ.md` (dort hergeleitet, mit A = α/(Λ + d), B = γ/(Λ + e)) wird mit C = 1 + A + B, β = C/c und R_jX_j = (1 − X_j)/(cΦ): Λ mit Re Λ ≥ 0 ist nur dann Eigenwert, wenn

```
(1 + ΦA) · E[ X(1 − X) / ( β(1 − X) + (1 + Λ/r)X ) ] = E[1 − X] = 1 − μ₀ .                                                        (4)
```

*Kein Eigenwert auf der imaginären Achse.* Sei Λ = iω, β' = Re[β/(1 + ΦA)], t' = Re[(1 + iω/r)/(1 + ΦA)]. Beide sind positiv, das steht unten. Für Re z > 0 ist Re(1/z) ≤ 1/Re z. Und X ↦ X(1 − X)/(β'(1 − X) + t'X) = 1/(β'/X + t'/(1 − X)) ist konkav auf (0, 1). Also ist

```
Re[linke Seite von (4)] ≤ μ₀(1 − μ₀)/( β'(1 − μ₀) + t'μ₀ ) ,     und das ist < 1 − μ₀, sobald  β'(1 − μ₀) + t'μ₀ > μ₀ ist.       (5)
```

Sei x = ω/d, κ = d/e, k₁ = 1/(1 + x²), k₂ = 1/(1 + κ²x²). Mal (1 + aΦ)|1 + ΦA|² genommen ist die Differenz der beiden Seiten der letzten Ungleichung genau (`check.py symbolic`, exakt)

```
Φ(1 + qk₂) + Φ²[ ak₁ + aqk₁k₂(1 + κx²) + gak₁ ] + gΦ³a²k₁ − (1 − gΦ)·Φ·ak₁x²·d/r .                                               (6)
```

Das letzte Glied ist dem Betrag nach < Φ, denn 0 < 1 − gΦ < 1, k₁x² < 1 und ad/r = α/r < 1. Also ist (6) > 0.
Zu den Vorzeichen: |1 + ΦA|²Re[C/(1 + ΦA)] = 1 + ak₁ + qk₂ + Φ[ak₁ + a²k₁ + aqk₁k₂(1 + κx²)] > 0, und |1 + ΦA|²t' = 1 + Φak₁ − Φak₁x²d/r > 1 − Φ > 0.

*Schluss.* Halte R_j, m_j, d, γ, ξ fest und verkleinere α stetig bis 0 (b_jτ_j = R_jr läuft mit). R0 bleibt gleich, das Gleichgewicht ist nach Teil 1 immer eindeutig, wegen H' < 0 hängt es stetig von α ab, und kein Eigenwert erreicht die imaginäre Achse.
Bei α = 0 ist das Gleichgewicht stabil (Satz 1), also haben dort alle Eigenwerte negativen Realteil. Das bleibt so bis zum gegebenen α. ∎

**Was Satz 5 nicht gibt:** Stabilität. Unter (2) kann das eine Gleichgewicht instabil sein. Beispiel (Gleitkomma, `check.py example`): d = (1, 10⁴), α = (1,001, 0,98·10⁸), γ = (13230, 1,001·10⁸), ξ = (0,323, 14,951), m = (58,36, 98), R = (3,711, 0,272).
Dort ist max a = 9800 ≤ 9996 = min g und R0 = 1,556, und zwei Eigenwerte haben Realteil +93. Die Lebensdauern unterscheiden sich dabei um den Faktor 10.000.

## 4. Satz 7: Verschwinden der Infektion

Sei in jeder Gruppe (für α_j = 0 ist x_j = 0)

```
x_j = min{ α_j/d_j , (α_j/γ_j)(1 + ξ_j/d_j) } ,        ℓ_j = 1/(1 + x_j) .                                                        (7)
```

**Satz 7.** Sei Δ = 0 und ξ ≥ 0. Die Infektion verschwindet in jedem Verlauf, wenn

```
Σ_j m_j (R_j − 1)^+  <  Σ_j m_j ℓ_j (1 − R_j)^+          ( u^+ = max(u, 0) ).                                                      (E)
```

**Einfache Folgerung:** Es genügt **R0 · (1 + max_j x_j) < 1**.

*Lemma.* Die Gruppengröße fällt auf Dauer nicht unter ℓ_jN_j⁰, genauer liminf N_j ≥ ℓ_jN_j⁰, was auch immer die Infektion tut.
Erstens ist N' = A − dN − αI ≥ A − (d + α)N, also liminf N ≥ N⁰/(1 + α/d). Zweitens sei P = N + (α/γ)R. Dann heben sich die Glieder mit I auf:
P' = A − dP − (αξ/γ)R. Aus R ≤ N folgt R ≤ Pγ/(γ + α), also P' ≥ A − (d + αξ/(γ + α))P, und N ≥ Pγ/(γ + α). Zusammen ist liminf N ≥ Aγ/(d(γ + α) + αξ) = N⁰/(1 + (α/γ)(1 + ξ/d)). ∎

*Beweis.* Für L = Σ (b_j/r_j)I_j ist

```
L' = Φ Σ_j b_j(R_jS_j − N_j) ≤ Φ Σ_j b_jN_j(R_j − 1) .
```

Es ist limsup N_j ≤ N_j⁰, dazu das Lemma. Also ist die Summe rechts schließlich höchstens Σ m_j(R_j − 1)^+ − Σ m_jℓ_j(1 − R_j)^+ + ε, und das ist nach (E) negativ, wenn ε klein ist. M ist nach oben beschränkt, also ist L' ≤ −const · L, und I → 0.

*Folgerung.* Es ist Σ m(R − 1)^+ = (Σm)(R0 − 1) + Σ m(1 − R)^+. (E) heißt also (Σm)(R0 − 1) + Σ m_j(1 − ℓ_j)(1 − R_j)^+ < 0. Die zweite Summe ist höchstens (1 − min ℓ)Σm. ∎

**Offen** ist der Bereich zwischen min ℓ und 1. Gilt dort (2), gibt es zwar kein endemisches Gleichgewicht, das allein schließt eine bleibende Infektion aber nicht aus. Ohne Bedingung kann sie bleiben (Beispiel B).

## 5. Satz 8: eine ausdrückliche Bedingung für jeden Verlauf

**Satz 8.** Sei Δ = 0, ξ_j > 0, R0 > 1 und

```
α_j ≤ d_j/(10 B̂)  in jeder Gruppe,     B̂ = max(1, max_j B_j) ,
B_j = (r_j/4) · ( 3/(2d_j) + 1/ξ_j ) · ( 1 + R_j · (1 + q_j)/min_k(1 + q_k) ) .                                                     (8)
```

Dann gibt es genau ein endemisches Gleichgewicht, es ist stabil, und jeder Verlauf mit mindestens einem Infizierten läuft dorthin.

Der Beweis benutzt Formel (4) bis (6) aus `todesfaelle-anteil/SATZ.md` (Status behauptet, dort von einem Prüfer gelesen). `*` ist das Gleichgewicht, das nach Satz 5 existiert und eindeutig ist, denn a_j ≤ 1/10. h(t) = t − 1 − ln t.

**Schritt 1, Aufbau.** Setze i = I/N, w = i/i*, s = S/N, σ = s/s*, ρ = R/N, κ = ρ/ρ*, n_j = N_j/N_j*, dazu p_j = b_jN_j*/Σ b_kN_k*, n̄ = Σ p_kn_k, 1 + η_j = n_j/n̄, π_j = p_ji_j*/Φ*, J_j = r_ji_j* = s_j*f_j*. Es ist Σp = Σπ = 1.
Sei U_j die Funktion (4) aus `todesfaelle-anteil` (für α_j = 0 die aus Schritt 6 dort) und

```
V = Σ_j π_j [ U_j/J_j + K_j h(n_j) ] ,        K_j = d_j/(4,44 · B̂ α_j² i_j*) .
```

**Schritt 2, die Kopplung.** F = Φ/Φ* = Σ_k π_k(1 + η_k)w_k ist in allen Gruppen gleich. In Σ (π_j/J_j)U_j' heben sich nach (6) dort ln F und ln w auf. Mit u_ij = σ_iw_j/w_i bleibt

```
Σ_j π_jη_jw_j + Σ_ij π_iπ_j [ 1 + ln u_ij − (1 + η_j)u_ij ] − Σ_j π_jD_j/J_j  ≤  Σ_j π_j [ h(1 + η_j) + η_j(w_j − 1) − D_j/J_j ] ,        (9)
```

denn 1 + ln u − (1 + η)u ist höchstens −ln(1 + η).

**Schritt 3, was D hergibt.** Behauptung: D/J ≥ (i*/(4B))(w − 1)². Aus (5) dort, ν* + ξρ* = J + ds* und den Umformungen in Schritt 4 dort folgt mit t = 1 − √σ, k = κ/√σ, u = ds*/J

```
D/J ≥ (1 + u)[ 2h(1/√σ) + s*t² ] + u h(σ) + (ξρ*/J)(1 − s)(k − 1)²/κ .
```

Andererseits ist i*(w − 1) = (s* − s) + (ρ* − ρ) = t·[s*(1 + √σ) + ρ*] + √σ ρ*(1 − k). Nach Cauchy-Schwarz ist das Quadrat davon höchstens (A₁ + A₂)·D/J, wenn A₁ und A₂ die beiden Teile einzeln beherrschen.
- *Zweiter Teil:* A₂ = r i*/(ξs*) genügt, denn σρ*²κJ/(ξρ*(1 − s)) = σρJ/(ξ(1 − s)), ρ ≤ 1 − s und σ ≤ 1/s*.
- *Erster Teil:* A₁ = (3/2)/u = 3r i*/(2ds*) genügt. Es ist 2h(1/√σ) ≥ t²/max(1, σ) und h(σ) ≥ t². Zu zeigen ist u[s*(1 + √σ) + ρ*]² ≤ (3/2){(1 + u)[1/max(1, σ) + s*] + u}.
  Für σ ≤ 1 ist die eckige Klammer links höchstens 1 + s*, und (1 + s*)² ≤ (3/2)(2 + s*). Für σ ≥ 1 ist sie höchstens 1 + √s*, rechts ist 1/σ ≥ s*, und (1 + √s*)² ≤ 3/2 + 3s* ist gleichbedeutend mit 2(√s* − 1/2)² ≥ 0.

Also (w − 1)² ≤ (r/(i*s*))(3/(2d) + 1/ξ)·D/J. Schließlich ist 1/s* = 1 + (1 + q)RΦ*, und Φ* = Σ p_ki_k* < max_k 1/(1 + q_k), weil i_k* = R_kΦ*/(1 + (1 + q_k)R_kΦ*) ist. Das gibt (8).

**Schritt 4, die Gruppengrößen.** Aus N'/N = ν*(1/n − 1) − αi*(w − 1) und ν* ≥ d folgt

```
h(n)' = (n − 1)N'/N ≤ − d(n − 1)²/n − αi*(n − 1)(w − 1) .
```

Mit (9), Schritt 3 und (|η| + Kαi*|n − 1|)|w − 1| ≤ (i*/(4B))(w − 1)² + (2B/i*)(η² + K²α²i*²(n − 1)²) ist, mit L_j = K_ji_j*,

```
Φ* V' ≤ Σ_j p_j [ i_j*h(1 + η_j) + 2B_jη_j² + 2B_jα_j²L_j²(n_j − 1)² − L_jd_j(n_j − 1)²/n_j ] .                                     (10)
```

N_j und N_j* liegen schließlich in [A/(d + α), A/d] (bis auf ε), also n_j und n̄ in [0,9; 1,11], weil a_j ≤ 0,1 ist. Es ist h(1 + η) ≤ η²/(1 + η), also h(1 + η_j) ≤ (n_j − n̄)²/0,81, ebenso η_j² ≤ (n_j − n̄)²/0,81, und Σ p_j(n_j − n̄)² ≤ Σ p_j(n_j − 1)².
Die ersten zwei Glieder sind also zusammen höchstens (3B̂/0,81)Σ p_j(n_j − 1)² ≤ 3,71 B̂ Σ p_j(n_j − 1)². Mit L_j = d_j/(4,44 B̂α_j²) sind die letzten zwei höchstens −0,1·(d_j²/(B̂α_j²))(n_j − 1)², und d_j²/α_j² ≥ 100B̂². Zusammen:
**Φ*V' ≤ −(10 − 3,71)·B̂·Σ p_j(n_j − 1)²**.

**Schritt 5, Schluss.** Es ist also V' < 0, solange ein n_j ≠ 1 ist. Sind alle n_j = 1, dann ist η = 0 und nach (9) V' ≤ −Σ π_jD_j/J_j < 0 außerhalb des Gleichgewichts. Rest wie in `todesfaelle-anteil`, Schritt 5.

*Gruppen mit α_j = 0.* Dort ist L_j frei wählbar, etwa L_j = 10B̂/d_j. In D steht zusätzlich ein Glied, das höchstens C|n_j − 1|(1 + h(1/σ_j)) ist. Weil |n_j − 1| exponentiell fällt, verbraucht es schließlich nur einen beliebig kleinen Teil von D, und den Rest C|n_j − 1| fängt
C₁|N_j − N_j⁰| auf, wie in `todesfaelle-anteil`, Schritt 6. Schritt 3 gilt dort mit ν* = d genauso. ∎

**Wie grob das ist.** Lebensdauer 70 Jahre, 1/γ = 30 Tage, Immunität 2 Jahre, R = 2 in allen Gruppen: B̂ ≈ 980, erlaubt sind α ≈ 1,5·10⁻⁶ je Jahr, das ist etwa ein Todesfall auf 8 Millionen Ansteckungen. **Praktisch sagt Satz 8 also nichts.**
Der Grund: Die Gruppengröße kehrt nur mit der natürlichen Sterberate d zurück, die Infektion läuft mit r, und r/d ist hier etwa 850. In der Stichprobe (Abschnitt 7) stieg V erst, wenn α mehr als das 100-Fache der Schranke war. Bewiesen ist das nicht.

## 6. Numerik: Wie groß muss der Anteil tödlicher Verläufe sein?

**Hinweis, kein Beleg.** `fatality_threshold.py`, zwei Gruppen, Suche mit je vier Zufallsstarts. Die Zahlen sind **das Kleinste, was die Suche gefunden hat**, die wahre Grenze kann niedriger liegen. Angegeben ist der Anteil tödlicher Verläufe α/r in der schwerer betroffenen Gruppe.
Gewählt sind die Raten, nicht einer Krankheit entnommen. R_1 liegt in [1, 20], R_2 in [0,05, 1], die Gruppengrößen sind frei. „30 Tage“ heißt hier und in Abschnitt 1 und 5 immer **1/γ = 30 Tage**, also die mittlere Zeit bis zur Genesung ohne Todesfälle.
Bei hoher Sterblichkeit ist die mittlere ansteckende Zeit 1/r kürzer. Hielte man stattdessen 1/r fest, kämen andere Zahlen heraus.

**Mehrere Gleichgewichte heißt hier: bleibende Infektion bei R0 < 1.** Bei zwei Gruppen und R0 > 1 ist das endemische Gleichgewicht immer eindeutig (`gruppengroesse/SATZ.md`, Satz 2). Mehrere bei R0 > 1 brauchen mindestens drei Gruppen (Beispiel T dort), das ist hier nicht gerechnet.

*Annahme A:* beide Gruppen mit Lebensdauer 70 Jahre und gleichen γ und ξ, nur Sterblichkeit, Kontakte und Größe verschieden. *Annahme B:* Lebensdauern 20 bis 80 Jahre, 1/γ und Immunität je Gruppe bis Faktor 3 um den angegebenen Wert.

*1/γ = 30 Tage:*

| Immunität im Mittel | 6 Monate | 2 Jahre | 10 Jahre | 50 Jahre |
|---|---|---|---|---|
| **Mehrere Gleichgewichte (R0 < 1),** Annahme A | 6,2 % | 19 % | 50 % | 77 % |
| – ausgeschlossen nach Satz 5 unterhalb von | 0,8 % | 2,8 % | 11 % | 29 % |
| **Mehrere Gleichgewichte (R0 < 1),** Annahme B | 0,7 % | 1,8 % | 6,6 % | 20 % |
| **Wellen** (instabiles Gleichgewicht bei R0 > 1), Annahme A | 98 % | 97 % | 96 % | 94 % |
| **Wellen,** Annahme B | 3,4 % | 8,4 % | 26 % | 58 % |
| – nur mit R0 > 1,05 | 5,6 % | 13 % | 38 % | 58 % |

*Annahme B bei anderer Genesungszeit:*

| Immunität im Mittel | 6 Monate | 2 Jahre | 10 Jahre | 50 Jahre |
|---|---|---|---|---|
| Mehrere Gleichgewichte (R0 < 1), 1/γ = 7 Tage | 0,5 % | 1,5 % | 6,3 % | 19 % |
| Wellen, 1/γ = 7 Tage | 2,0 % | 6,5 % | 24 % | 55 % |
| Mehrere Gleichgewichte (R0 < 1), 1/γ = 365 Tage | 3,8 % | 4,9 % | 9,8 % | 22 % |
| Wellen, 1/γ = 365 Tage | 21 % | 28 % | 45 % | 69 % |

- **Gleiche Raten in beiden Gruppen, auch gleiche Sterblichkeit:** weder das eine noch das andere, bei jeder Todesrate (Satz 6, behauptet). Unter Annahme B ändert gleiche Sterblichkeit in beiden Gruppen dagegen wenig (Ausgaben in `results/`).
- **Beispiel mit Wellen bei 6 %** (gefunden vom Prüfer und nach seiner Angabe exakt bestätigt, hier in Gleitkomma nachgerechnet, `check.py waves`): Lebensdauer 80 und 27 Jahre, 1/γ 90 und 10 Tage, Immunität zwei Monate, tödliche Verläufe 3,5 % und 6 %,
  R = (2,5, 0,46), Φ = 0,012. R0 ≈ 1,047, ein endemisches Gleichgewicht, zwei Eigenwerte mit positivem Realteil. Der Abstand der Wellen ist laut Prüfer rund 280 Jahre, viel länger als ein Menschenleben. Als wiederkehrende Ausbrüche wäre das kaum zu erkennen.
- **Berichtigt:** Die erste Fassung (`f879657`) nannte für Wellen unter Annahme B 25 bis 96 %, und erst ab etwa 80 % bei 365 Tagen. Das war falsch, das Suchverfahren blieb hängen. Die Zahlen oben stimmen mit der getrennt programmierten Suche des Prüfers auf etwa einen Prozentpunkt überein.
  Das zeigt auch, wie wenig ein „nicht gefunden“ hier bedeutet.

**In Worten:** Unterscheiden sich die Gruppen deutlich in Lebensdauer, Krankheitsverlauf und Immunität und ist die Immunität kurz, dann reichen in dieser Suche bei 1/γ von 7 und 30 Tagen
**rund 1 % tödliche Verläufe, damit die Infektion auch bei R0 < 1 bleiben kann, und einige Prozent für Wellen bei R0 > 1**. Bei 1/γ = 365 Tagen sind es rund 4 % und 21 %. Je länger die Immunität hält, desto höher liegen beide Werte.
Unterscheiden sich nur Sterblichkeit und Kontakte, braucht es viel mehr.
Ob das für eine bestimmte Krankheit zutrifft, ist hier nicht untersucht. Altersaufbau, bevorzugte Kontakte (Δ > 0), Latenzzeit und Todesfälle nach der ansteckenden Zeit fehlen im Modell.

## 7. Nachgerechnet

`sh run_all.sh`, etwa zehn Minuten auf 4 Kernen, davon neun für `fatality_threshold.py`, Ausgaben in `results/`. Programme vom selben Verfasser wie die Beweise.

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `check.py symbolic` | (3), Ableitung in Satz 6, (6), P' in Satz 7, exakt | stimmt | in einer früheren Fassung von (6) fand es einen Vorzeichenfehler |
| `check.py count` | Zahl der Gleichgewichte, je 4000 Netze mit 2 bis 6 Gruppen auf dem Rand von (2) und für Satz 6 | nie mehr als eines, bei R0 < 1 keines | (2) um das 30-Fache verletzt: 4 Netze mit mehreren. Die Kontrolle ist schwach |
| `check.py stability` | Eigenwerte für Satz 6, 6000 Netze | alle stabil | verschiedene Raten: 27 instabil |
| `check.py extinction` | 40 Verläufe mit R0 < min ℓ, Start mit 80 % Infizierten; Lemma an 40 Verläufen mit R0 = 50 | Infektion verschwindet; N/(ℓN⁰) am Ende nie unter 1,000 | keine eigene, Beispiel B zeigt bleibende Infektion bei R0 = 12/13 |
| `check.py lyapunov` | V' direkt aus dem Modell, 15.000 Zustände in 150 Netzen je Stufe | unter der Schranke und beim 100-Fachen nie V' > 0; (9) mit Schritt 3 nie verletzt | beim 10⁴-Fachen 3, beim 10⁶-Fachen 19 Zustände mit V' > 0; mit 30-facher Dämpfung in Schritt 3 verletzt |

Nur von Hand: Satz 5, (4), (5), die Schlüsse in Satz 7, Schritt 3 bis 5 in Satz 8. Gruppen mit α = 0 in Satz 8 sind nicht eigens nachgerechnet.

## 8. Was bekannt ist

Nicht eigens gesucht, Grundlage ist `literatur/2026-12-22_gruppengroesse.md`. „Nicht gefunden“ heißt nicht „neu“.

- **Bedingungen für Eindeutigkeit gibt es seit 1991:** Lin, „On the uniqueness of endemic equilibria of an HIV/AIDS transmission model for a heterogeneous population“, J. Math. Biol., doi 10.1007/BF00160192. Nur das Referat ist gelesen: n Gruppen, Mischung nur nach Gruppengröße, zwei Sätze mit
  Bedingungen für ein eindeutiges Gleichgewicht und ein Gegenbeispiel zu einer früheren Vermutung. **Satz 5 und Satz 6 können dort im Kern schon stehen.** Bis der Volltext vorliegt, ist das offen.
- Dass Todesfälle mehrere Gleichgewichte erzeugen können, ist im Grundsatz seit 1989 bekannt (Castillo-Chavez u. a.), die bleibende Infektion bei R0 < 1 seit Dushoff u. a. 1998 (Quellen und Lesestand in `gruppengroesse/SATZ.md`, Abschnitt 8).
- Für Satz 7 und 8 ist nichts Vergleichbares in unseren Notizen. Der Weg in Satz 7 (gewichtete Summe der Infizierten, untere Schranke für N) ist Standard.

## 9. Schwache Stellen und was offen bleibt

1. Zuerst angreifen: in Satz 6 die Herleitung von (4) aus Formel (7) und die Aussage β', t' > 0; in Satz 8 Schritt 3 und die Zahlen in Schritt 4; in Satz 7 das Lemma.
2. **Offen:** ob unter (2) oder im Fall von Satz 6 jeder Verlauf ins Gleichgewicht läuft; eine brauchbare statt der sehr groben Schranke in Satz 8; der Bereich min ℓ ≤ R0 < 1; alles für Δ > 0.
3. Warum Satz 8 so nicht wesentlich besser wird: siehe `versuche/gruppengroesse.md`, Punkt 5.
4. Verfasser und Prüfer sind dasselbe Modell und können dieselben blinden Flecken haben.
