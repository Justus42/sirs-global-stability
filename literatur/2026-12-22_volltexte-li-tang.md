# Zwei Volltexte: Li, Wang, Zhao 2026 und Tang, Teng, Abdurahman 2017

Stand 22.12.2026, Claude Opus 5.6. Kein Prüfurteil. Beide PDFs hat Justus beschafft, sie liegen nicht im Repo. Gelesen sind Modelle, Voraussetzungen, Sätze, Beweise der endemischen Sätze und Schluss.
[E] heißt: eigene, ungeprüfte Überlegung. „Nicht gefunden“ heißt nicht „neu“.

**Identität bestätigt:** Titel, Verfasser und doi stehen auf den ersten Seiten.

- **Li:** S. Li, Y. Wang, Z. Jin, X. Yan, X. Zhao, „Analysis of a multigroup SIRS model with structured mixing and disease-induced mortality factor“, J. Appl. Math. Comput. 72 (2026), Art. 212, doi 10.1007/s12190-026-02864-2.
- **Tang:** Q. Tang, Z. Teng, X. Abdurahman, „A New Lyapunov Function for SIRS Epidemic Models“, Bull. Malays. Math. Sci. Soc., online 2016, Band 40 (2017), 237–258, doi 10.1007/s40840-016-0315-5.

## 1. Antwort

| Unser Text | Von Li vorweggenommen? | Von Tang vorweggenommen? |
|---|---|---|
| **Hauptsatz, mehrere Städte** | **Nein.** Nur ein Sonderfall (gleiche Sterberaten, keine Impfung, keine Sättigung) unter Zusatzbedingungen | Nein, nur eine Stadt |
| **Hauptsatz, eine Stadt** | nein | **Ja, zum großen Teil:** drei Sterberaten, Sättigung und Impfung unterhalb einer Schranke (Corollary 3.1) |
| **`allgemeines-f`, mehrere Städte** | nein, dort f(S) = S | nein |
| **`allgemeines-f`, eine Stadt** | nein | f(S) = S: ja, sogar ohne Ordnung der Sterberaten. Allgemeines f: nur unter (H₃) |
| **`todesfaelle-anteil`, mehrere Städte** | **Nein.** Mit Todesfällen beweist Li nichts Globales für R0 > 1, und die Mischung ist eine andere | nein |
| **`todesfaelle-anteil`, eine Stadt** | nein | nein, nennt aber die Bedingung von Vargas-De-León 2011 |

**Palomar-Texte:** Kein Satz wird falsch. Überholt ist die Zeile „Main model, one city“ in `palomar/EXPLAINER.md`, siehe Abschnitt 4.

## 2. Tang, Teng, Abdurahman 2017

**Modell (1.5), eine Stadt:**

```
S' = A − βf(S)g(I) − d₁S − ηS + δR ,   I' = βf(S)g(I) − (d₂ + γ)I ,   R' = ηS + γI − (d₃ + δ)R
```

A, d₁, d₂, d₃, β, γ > 0 und δ, η ≥ 0. Start mit S, I, R > 0. η ist die Impfung.

**Voraussetzungen**

- **(H₁)** f, g stetig differenzierbar und steigend auf [0, ∞), f(0) = g(0) = 0, I/g(I) steigend, g'(0) > 0.
- **(H₂)** (d₁ + d₃)γ − (d₂ + d₃)η > 0. Bei η = 0 immer erfüllt.
- **(H₃)** Mit F(u, v) = (f(u) − f(v))/(u − v) und k₄ = (d₂ + d₃)/γ gibt es K₁, K₃ > 0, sodass für alle 0 < u, v ≤ A/min(d₁, d₂, d₃), u ≠ v:
  `4d₁[d₃ + k₄(d₃ + δ)] > (d₁ + d₃ − k₄η − K₁δF)²` und `4K₁(d₁ + η)d₂F ≥ (d₁ + d₂ − K₃βF)²`.

**Sätze**

- **Theorem 3.1 und 3.2:** Unter (H₁) bis (H₃) ist bei R0 ≤ 1 das krankheitsfreie, bei R0 > 1 das endemische Gleichgewicht global asymptotisch stabil.
- **Corollary 3.1:** Bei f(S) = S genügen (H₁) und (H₂). Eine Ordnung der Sterberaten wird nicht verlangt.
- **Corollary 3.2:** Für f(S) = S/(1 + ωS) unter (H₂) und zwei weiteren Ungleichungen (3.1), (3.2).
- **Offen nach Remark 3.9 und Schluss:** ob (H₁) allein reicht.

**Nachgerechnet [E]:** Die Formel für V' im Fall f(S) = S stimmt mit den Differentialgleichungen überein (exakt symbolisch, falsches k₄ fällt auf). Dabei wird durch δ geteilt, Corollary 3.1 ist also nur für δ > 0 gedeckt.

**Vergleich mit dem Hauptsatz bei einer Stadt [E]**

| | Tang, Corollary 3.1 | Hauptsatz |
|---|---|---|
| Sterberaten | beliebig positiv | μS ≤ μI, μS ≤ μR, bei ν > γ auch μR ≤ μI. Oder geschlossene Stadt mit allen drei gleich 0 |
| Impfung ν (dort η) | nur ν < γ(d₁ + d₃)/(d₂ + d₃) | jede Rate |
| Sättigung g | stetig differenzierbar | auch mit Knick, zum Beispiel min(y, c) |

Keiner der beiden Sätze enthält den anderen. Der Rest bei großer Impfrate steht vermutlich in Lahrouz u. a. 2012. Tang (S. 3) gibt deren Satz ohne Zusatzbedingung wieder: Ansteckung βSI/ψ(I) mit ψ(0) = 1 und ψ' ≥ 0, mit Impfung. Das ist weiterhin nur aus zweiter Hand.

**Folge für `hauptsatz/SATZ.md`, Abschnitt 2, und `todesfaelle/SATZ.md`:** Die dort offene Frage nach allen Verläufen ohne (K) beziehungsweise ohne (A) ist für **eine** Stadt mit positiven Sterberaten unter (H₂) durch Corollary 3.1 erledigt. Für Netze bleibt sie offen. Beide Dateien habe ich nicht geändert.

**Vergleich mit `allgemeines-f` [E]:** (H₃) scheitert, wenn F beliebig klein wird, denn dann geht in der zweiten Ungleichung die linke Seite gegen 0 und die rechte gegen (d₁ + d₂)². Teil 1 dort braucht das nicht, setzt aber gleiche Sterberaten und keine Impfung voraus.

**Aus zweiter Hand (S. 2):** Vargas-De-León 2011 behandelt eine Stadt mit Ansteckung nach Anteil, Zustrom und Tod durch die Krankheit. Die Bedingung lautet in den Bezeichnungen von `todesfaelle-anteil`: d ≤ μ + 2δ.

## 3. Li, Wang, Zhao 2026

**Modell (2), n Gruppen:**

```
S_i' = A_i − b_iτ_i S_i Σ_j e_ij(t) I_j/N_j − d_iS_i + ξ_iR_i ,   I_i' = b_iτ_i S_i Σ_j e_ij(t) I_j/N_j − (γ_i + d_i + α_i)I_i ,   R_i' = γ_iI_i − (d_i + ξ_i)R_i

e_ij(t) = Δ_i δ_ij + (1 − Δ_i)(1 − Δ_j) b_jN_j / Σ_k (1 − Δ_k) b_kN_k
```

α ist der Tod durch die Krankheit, d die natürliche Sterberate, in jeder Gruppe für alle gleich. Keine Impfung, keine Sättigung.

**Sätze**

| Satz | Tod durch die Krankheit | Aussage | Bedingung |
|---|---|---|---|
| Theorem 2 | erlaubt | R0 < 1: krankheitsfreies Gleichgewicht global stabil | keine, siehe Vorbehalt |
| Theorem 3 | erlaubt | R0 > 1: Infektion bleibt, mindestens ein endemisches Gleichgewicht | keine |
| Theorem 4 | **α = 0** | R0 > 1: endemisches Gleichgewicht global stabil | d_iS_i\* ≥ ξ_iR_i\* |
| Theorem 5 | **α = 0** | dasselbe | in jeder Gruppe d_i > γ_i, oder in jeder ξ_i > γ_i − d_i ≥ 0 |
| Theorem 6 | **α = 0** | fasst 4 und 5 zusammen | |

Die Beweise zu Theorem 4 bis 6 laufen am Grenzsystem (4), in dem N_i schon gleich A_i/d_i ist.

**Was dort offen heißt (S. 37), genau:**

1. **Ohne** Todesfälle durch die Krankheit: ob das endemische Gleichgewicht auch ohne die Zusatzbedingung global stabil ist. Das nennen sie ausdrücklich ein ungelöstes Problem.
2. **Mit** Todesfällen: Ihre Sätze gelten dort nicht. Sie halten verwickelteres Verhalten für möglich, auch mehrere Gleichgewichte. Eindeutigkeit ist dort nicht gezeigt.

**Bezug zum Hauptsatz [E].** Das Grenzsystem (4) ist nach Teilen durch N_i\* genau unser Modell mit μS = μI = μR = d_i, ν = 0, g(y) = y, W_ij = b_iτ_i e_ij. Für ξ_i > 0 und Δ_i < 1 in jeder Gruppe ist W positiv. Der Hauptsatz beantwortet Frage 1 also **für das Grenzsystem** mit Ja.
Für das volle System (2) mit α = 0 fehlt noch der Schritt vom Grenzsystem zurück, weil N_i(t) erst gegen A_i/d_i läuft. Der ist hier nicht ausgeführt. Dass eine Arbeit vom Juli 2026 die Frage noch ungelöst nennt, passt zu „no proof found“. Ein Beleg für Neuheit ist es nicht.

**Bezug zu `todesfaelle-anteil` [E].** Kein Satz dort ist vorweggenommen, aber unser Satz beantwortet auch Frage 2 nicht. Bei uns ist W fest. Bei Li steht für verschiedene Gruppen e_ij(t)/N_j = (1 − Δ_i)(1 − Δ_j)b_j / Σ_k(1 − Δ_k)b_kN_k, im Nenner also eine Summe über **alle** Gruppen statt N_j.
Mit α > 0 stimmen beide nur überein, wenn höchstens ein Δ_i < 1 ist. Dann gibt es keinen Kontakt zwischen den Gruppen.

**Vorbehalt zu Theorem 2 [E].** Die Arbeit nennt in Abschnitt 3 Zahlenbeispiele mit einem oder zwei endemischen Gleichgewichten bei R0 < 1 und Todesfällen. Das verträgt sich nicht mit Theorem 2 für dasselbe Modell. Im Beweis steht I' = (F − V)I als Gleichung, obwohl das nur die Linearisierung ist.
Auch die Beispiele sind fraglich: In Fall 4 liegt eine der beiden Lösungen (I₁\* ≈ 15,96) über der größtmöglichen Gruppengröße A₁/d₁ = 8,8. Ich würde Theorem 2 für den Fall mit Todesfällen nicht zitieren. Für α = 0 betrifft der Einwand uns nicht.

## 4. Folgen

1. **`palomar/EXPLAINER.md`** (nicht von mir geändert), Zeile „Main model, one city“. Vorschlag: „with births and deaths from the disease: yes (Thieme and van den Driessche 1999). With saturation, and with vaccination below a bound: yes (Tang, Teng and Abdurahman 2017, Corollary 3.1).
   With any vaccination rate: probably (Lahrouz and others 2012, abstract only)“. Dazu Tang, Teng, Abdurahman 2017 in die References. Wahlweise Li u. a. 2026 bei „Main model, several cities“ als weitere Arbeit unter Zusatzbedingungen.
2. **`allgemeines-f/SATZ.md`** und **`todesfaelle-anteil/SATZ.md`**: Literaturteile angepasst, im zweiten auch die Bedingung in Abschnitt 6 auf Netze beschränkt. An den Beweisen ist nichts geändert.
3. **`todesfaelle/SATZ.md`**, Tabelle in Abschnitt 1, Modell B: Dort steht „Sonst offen“. Das gilt nur noch für mindestens zwei Städte. Nicht von mir geändert.
4. **Weiter ungelesen:** Chen 2004 (entscheidet den Fall einer Stadt in `todesfaelle-anteil`), Lahrouz u. a. 2012, Luo u. a. 2021, Vargas-De-León 2011, Busenberg und van den Driessche 1990.
