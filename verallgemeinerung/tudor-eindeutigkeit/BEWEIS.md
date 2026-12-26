# Tudors Vermutung von 1985: Ist das Gleichgewicht mit Infektion eindeutig?

26.12.2026, Claude Opus 5.6 (KI), kein Mathematiker beteiligt. Kein Lean in diesem Text.
**Nachgetragen am 26.12.2026** (Logbuch-Thread): Satz 1 (bis drei Gruppen höchstens eines) ist inzwischen in Lean bewiesen und geprüft (`at_most_three`), damit auch, dass vier die kleinste Zahl ist, dort mit einem neuen Beispiel: `../tudor-lean/AUSSAGE.md`, `pruefungen/pr-317.md`.
Gegengelesen von einer anderen Sitzung: `pruefungen/pr-303.md` (Pull Request 308). Statuswörter nach diesem Bericht, den Status setzt der Koordinator:
- **geprüft:** die drei Gegenbeispiele mit vier Gruppen, jedes mit mindestens drei Gleichgewichten, Beispiel 1 mit genau drei (Satz 2). **Widerlegt** ist damit die Eindeutigkeitshälfte der Vermutung in Tudors Allgemeinheit.
- **behauptet:** Satz 1 (bis drei Gruppen höchstens eines), „vier ist die kleinste Zahl“ und die Folgerung für fünf und mehr Gruppen. Das sind Handbeweise ohne Lean.
  Ebenso, dass es in Beispiel 2 und 3 nicht mehr als drei sind: Das zeigt bisher nur ein Programm.

Quelle: Tudor, Math. Biosci. 73 (1985) 131–147, 10.1016/0025-5564(85)90081-1, im Volltext gelesen. Die Stabilitätshälfte der Vermutung behandelt `pruefungen/tudor-1985.md`.

## 1. Ergebnis

| Zahl der Altersgruppen | Gleichgewicht mit Infektion in allen Gruppen |
|---|---|
| 1, 2 oder 3 | **höchstens eines**, bei beliebigen Kontakten, Raten und Impfung (Satz 1, Handbeweis, Status behauptet) |
| 4 | **nicht immer eindeutig:** Beispiele mit drei Gleichgewichten, zwei davon stabil (Satz 2, exakte Zahlen, Fehlerschranken, Status geprüft) |
| 5 und mehr | ebenso (Folgerung in Abschnitt 5, Status behauptet) |

Auch die Eindeutigkeitshälfte der Vermutung ist damit in Tudors Allgemeinheit falsch (widerlegt durch Satz 2). Nach Satz 1 ist vier die kleinste Zahl von Gruppen, bei der sie scheitert (behauptet).
Für sein Masernmodell mit drei Gruppen stimmt die Eindeutigkeit nach Satz 1. Das passt dazu, dass Tudor sie auf Rechnungen stützte.

**In Worten:** Zwei Ansteckungskreise nehmen sich gegenseitig die Empfänglichen weg. Kreis A läuft unter den Zweitjüngsten. Kreis B läuft unter den Ältesten, und diese stecken die Jüngsten an.
Ist B stark, sind die Zweitjüngsten schon immun, wenn sie an die Reihe kommen, und A bleibt klein. Ist A stark, steckt es auch die dritte Gruppe an, und bei den Ältesten kommt kaum noch jemand empfänglich an.
Welcher Kreis gewinnt, hängt vom Anfang ab.

## 2. Modell und Umformung

Tudors System (2.4) mit ε_i = 0 (lebenslange Immunität), Anteile S_i, I_i in Gruppe i = 1, …, n. Kurz d_i = ρ_i + μ_i, c_ij = λ_ij N_j/N_i, J_i = Σ_j c_ij I_j:

```
S_i' = d_i S_{i−1} − (d_i + θ_i + J_i) S_i,      S_0 = 1 − φ
I_i' = J_i S_i + d_i I_{i−1} − (d_i + γ_i) I_i,   I_0 = 0
```

Benutzt ist (2.3b): ρ_{i−1}N_{i−1}/N_i = d_i. Voraussetzungen: N_i > 0, ρ_i > 0 für i < n, ρ_n = 0, also d_i > 0. Ferner μ_i, θ_i, λ_ij ≥ 0, γ_i ≥ 0 und 0 ≤ φ < 1.
„Inneres Gleichgewicht“ heißt: alle I_i > 0. S_i > 0 gilt dann von selbst. Tudors Inneres verlangt auch S_i + I_i < 1. Satz 1 braucht das nicht, er zählt höchstens mehr mit.
Bei γ_i > 0 folgt es ohnehin, denn dann ist im Gleichgewicht 1 − S_i − I_i > 0. In den Beispielen ist es also erfüllt.

**Umformung.** Sei q_i = d_i/(d_i + θ_i), Q_i = (1 − φ) q_1⋯q_i, x_i = S_i/Q_i, x_0 = 1 und u_i = x_{i−1} − x_i. Im Gleichgewicht gilt
- u_i = (q_i/d_i) J_i x_i ≥ 0, und x_i = 1 − (u_1 + … + u_i) > 0,
- I_i = (d_i/(d_i + γ_i)) (I_{i−1} + (Q_i/q_i) u_i). Also ist jedes I_i eine Summe der u_1, …, u_i mit nichtnegativen Gewichten.

Zusammen: Ein Gleichgewicht ist eine Lösung von

```
u_i = x_i · Σ_j a_ij u_j,     x_i = 1 − (u_1 + … + u_i) > 0,     mit festen a_ij ≥ 0.          (1)
```

u_i ist bis auf einen festen Faktor der Anteil, der sich in Gruppe i ansteckt. Die Umformung ist in `code/lemma_check.py` an 1200 Zufallsfällen mit Brüchen geprüft.

## 3. Satz 1: bis drei Gruppen höchstens eines

**Satz 1.** Hat das Modell zwei verschiedene innere Gleichgewichte, dann gibt es Gruppen i < p < k < m, in denen sich die Zahl der Ansteckungen u so unterscheidet (Muster −, +, +, −):
Vom einen zum anderen Gleichgewicht ist sie in i kleiner, in p und k größer, in m kleiner. Insbesondere können sich in mindestens vier Gruppen Menschen anstecken. Für n ≤ 3 gibt es also höchstens ein inneres Gleichgewicht.

**Beweis.** Seien u ≠ u' die Vektoren zu zwei inneren Gleichgewichten, x und x' die zugehörigen Werte. Verschiedene Gleichgewichte haben verschiedene u, weil S und I durch u bestimmt sind.

*Wer sich anstecken kann.* P sei die Menge der i, für die c_ij > 0 für mindestens ein j ist. Weil alle I_j > 0 sind, ist u_i > 0 genau für i ∈ P, in beiden Gleichgewichten. Außerhalb von P ist u_i = u'_i = 0.

*Verhältnisse.* Für i ∈ P sei r_i = u'_i/u_i. Nach (1) ist

```
r_i x_i/x'_i = (Σ_j a_ij u'_j)/(Σ_j a_ij u_j),    also    min r ≤ r_i x_i/x'_i ≤ max r.          (2)
```

Die rechte Seite ist nämlich ein gewichtetes Mittel der r_j. Es sei U_i = u_1 + … + u_i und δ = u' − u.

*Alle r gleich.* Dann ist nach (2) x_i = x'_i für i ∈ P, also U_i = U'_i, also u = u'. Widerspruch.

*Sonst* sei r_p das Maximum, r_m das Minimum, r_p > r_m. Aus (2) für p folgt x_p ≤ x'_p, also U'_p ≤ U_p. Aus (2) für m folgt x_m ≥ x'_m, also U'_m ≥ U_m.
Sei zunächst p < m. Dann ist

```
Σ_{j ≤ p} δ_j ≤ 0     und     Σ_{p < j ≤ m} δ_j ≥ 0.                                              (3)
```

- *r_p > 1:* Sonst wären alle δ_j ≤ 0, nach der zweiten Ungleichung also δ_m = 0 und r_m = 1. Dann wären alle r = 1. Widerspruch.
- *r_m < 1:* Sonst wären alle δ_j ≥ 0, nach der ersten Ungleichung also δ_p = 0 und r_p = 1. Wieder wären alle r = 1. Widerspruch.
- Also δ_p > 0, und nach (3) gibt es i < p mit δ_i < 0. Ebenso δ_m < 0, und nach (3) gibt es k mit p < k < m und δ_k > 0.

Das sind vier verschiedene Gruppen i < p < k < m. Ist m < p, vertauscht man die beiden Gleichgewichte: Aus r wird 1/r, Maximum und Minimum tauschen. ∎

**Bemerkungen.**
- Bei n ≤ 3 gibt es überall dort **genau eines**, wo Tudors Existenzsatz (Theorem 3.8) greift. Zu dessen Lücke, wenn eine Gruppe nie angesteckt werden kann, siehe `pruefungen/pr-282.md`.
- Der Satz gilt auch bei mehr Gruppen, wenn sich nur in höchstens drei davon jemand anstecken kann.
- Gleichgewichte, in denen einzelne Gruppen ganz ohne Infizierte sind, sind nicht mitgezählt. Tudor spricht vom „interior equilibrium point“.
- Bei trennbaren Kontakten λ_ij = b_i a_j, wie Tudor sie in Abschnitt IV ansetzt, ist das innere Gleichgewicht bei jeder Gruppenzahl eindeutig (`literatur/2026-12-25_alter-sirs-neuheit.md`, Abschnitt 5).
- Über Stabilität sagt Satz 1 nichts. Die scheitert schon bei drei Gruppen.

**Umkehrung, so wurden die Beispiele gefunden:** Zu u ≠ u' mit positiven Einträgen gibt es genau dann a_ij ≥ 0, für die beide (1) lösen, wenn (2) für alle i gilt. Denn zu lösen ist je Zeile Σ_j a_ij (u_j, u'_j) = (u_i/x_i, u'_i/x'_i), und das geht genau dann, wenn die
rechte Seite im Kegel der Vektoren (u_j, u'_j) liegt. Bei vier Gruppen ist (2) erfüllbar.

## 4. Satz 2: drei Gleichgewichte mit vier Gruppen

Zeit in Jahren, eine Geburt je Zeiteinheit, γ_i = 26 (zwei Wochen ansteckend), ε_i = 0. ρ_i und μ_4 folgen aus (2.3). Exakte Werte in `code/examples.py`.

| | N | μ_1, μ_2, μ_3 | θ_i; φ | λ_ij pro Jahr |
|---|---|---|---|---|
| **Beispiel 1**, möglichst einfach | 15, 10, 35, 15 | 0 | 0; 0 | λ_14 = 104, λ_22 = 52, λ_32 = 130, λ_44 = 156, sonst 0 |
| **Beispiel 2**, alle Größen positiv außer ε_i und ρ_4 | 15, 10, 35, 15 | 1/1000, 1/1000, 1/200 | 1/1000; 1/100 | λ_14 = 200, λ_22 = 52, λ_32 = 200, λ_44 = 200, sonst 1/2 |
| **Beispiel 3**, gegenseitige Kontakte | 30, 1, 42, 2 | 0 | 0; 0 | λ_ij = m_ij N_i, m symmetrisch: m_14 = 9, m_23 = 5, m_22 = 55, m_44 = 50, sonst 1/100 |

**Satz 2.** In jedem der drei Beispiele sind Tudors Voraussetzungen erfüllt, S(A) > 0 eingeschlossen, und es gibt mindestens drei innere Gleichgewichte. Zwei davon sind lokal asymptotisch stabil, eines ist instabil. In Beispiel 1 sind es genau drei.
Auch in Beispiel 2 und 3 sind es nach dem Programm der Gegenlese genau drei. Ein zweites Programm dafür gibt es nicht, Status **behauptet**. Als Gegenbeispiel genügt „mindestens drei“.

| Anteil Infizierter in % | Gruppe 1 | Gruppe 2 | Gruppe 3 | Gruppe 4 | größter Realteil |
|---|---|---|---|---|---|
| Beispiel 1, Kreis A | 0,00287 | 0,18655 | 0,03921 | 0,00073 | −0,042121 |
| Beispiel 1, Mitte | 0,10795 | 0,03201 | 0,01602 | 0,04682 | **+0,010654** |
| Beispiel 1, Kreis B | 0,12996 | 0,00825 | 0,00502 | 0,06622 | −0,021774 |
| Beispiel 2, Kreis A | 0,02364 | 0,14485 | 0,03953 | 0,00295 | −0,021089 |
| Beispiel 2, Mitte | 0,08856 | 0,05728 | 0,02742 | 0,01772 | **+0,010219** |
| Beispiel 2, Kreis B | 0,12677 | 0,02009 | 0,01347 | 0,03350 | −0,017664 |
| Beispiel 3, Kreis A | 0,01610 | 1,55808 | 0,03324 | 0,02473 | −0,014134 |
| Beispiel 3, Mitte | 0,05736 | 0,48428 | 0,02002 | 0,14858 | **+0,008555** |
| Beispiel 3, Kreis B | 0,08058 | 0,04761 | 0,00338 | 0,31295 | −0,034369 |

**Nachweis** (`code/certificate.py`, Kugelarithmetik Arb):
- Voraussetzungen exakt in Brüchen. S(A) > 0 durch einen Vektor v > 0 mit Av ≥ cv, c > 0 (A ist außerhalb der Diagonale nichtnegativ): c > 129, 157, 109.
- Je Gleichgewicht ein Kasten im Raum (S, I), in dem der Krawczyk-Test genau eine Lösung garantiert. Die Kästen sind disjunkt, alle S_i, I_i > 0, Fehler unter 10⁻⁵⁷.
- Alle acht Eigenwerte der Ableitungsmatrix in Kreisen eingeschlossen. Vorzeichen: 0, 1 und 0 mit positivem Realteil, keiner mit Realteil null.
- Kontrollen: Ohne λ_32 können sich in Beispiel 1 nur drei Gruppen anstecken, dann findet das Programm wie nach Satz 1 nur ein Gleichgewicht. Auf einem falschen Kasten schlägt der Test fehl.

**Zweiter Weg für Beispiel 1** (`code/count_exact.py`, nur Brüche, teilt keinen Code mit dem ersten): Mit p = I_2, q = I_4 ist die Gleichung für I_2 linear in q. Einsetzen gibt ein Polynom vom Grad 6 in p. Die Sturm-Kette zählt in (0, 1] fünf Nullstellen, bei genau
dreien ist q > 0. Das sind alle inneren Gleichgewichte, und die Werte stimmen mit der Tabelle überein.

**Fremdes Programm für alle drei Beispiele** (`pruefungen/code/pr-303/`, andere Sitzung, eigene Intervallrechnung auf ganzen Zahlen): Existenz, Stabilität über das Routh-Schema statt über Eigenwerte, und eine vollständige Suche, die in jedem Beispiel genau drei Gleichgewichte ergibt.

**Was daraus folgt.** Die Beispiele widerlegen beide Hälften von Tudors Vermutung zugleich: Das innere Gleichgewicht ist nicht eindeutig, und keines der drei zieht alles aus B − M an, weil es zwei stabile gibt.
Weil kein Eigenwert den Realteil null hat, bleiben die drei Gleichgewichte und ihre Stabilität bei jeder genügend kleinen Änderung der Zahlen bestehen.

**Zu Beispiel 3.** λ_ij N_j = λ_ji N_i heißt: Gruppe i hat mit Gruppe j so viele Kontakte wie j mit i, jeder Kontakt zählt also für beide Seiten. Die Mehrdeutigkeit liegt nicht an einseitigen Kontakten. Erkauft ist das mit schmalen Gruppen (ein und zwei Jahre) und sehr ungleichen Kontakten.

## 5. Mehr als vier Gruppen

**Folgerung.** Für jedes n ≥ 4 gibt es Beispiele mit mindestens drei inneren Gleichgewichten, auch mit lauter positiven Kontakten.

*Beweis.* Man hängt an Beispiel 1 hinten Gruppen an, die niemanden anstecken und sich nicht anstecken (λ_5j = λ_j5 = 0 und so weiter). Dazu teilt man d_4 = 1/15 in ρ_4 > 0 und μ_4 = d_4 − ρ_4 auf, d_4 bleibt gleich. Die ersten vier Gruppen merken davon nichts.
In den neuen ist I_5 = d_5 I_4/(d_5 + γ_5) > 0 und so fort. Die neue Matrix A ist Block-Dreiecksmatrix, also bleibt S(A) > 0. Die Ableitungsmatrix bekommt nur die Eigenwerte −d_j und −(d_j + γ_j) dazu. Null ist also kein Eigenwert, und nach dem Satz über implizite Funktionen
überleben die drei Gleichgewichte, wenn man die Nullen bei λ_ij, μ_i, θ_i und φ durch genügend kleine positive Zahlen ersetzt und ρ_i nach (2.3) anpasst. ρ_n = 0 verlangt das Modell, ε_i = 0 der hier betrachtete Fall lebenslanger Immunität, beide bleiben. ∎

## 6. Gegenproben und Simulation (Hinweis, kein Beleg)

- `code/lemma_check.py`: Bedingung (2) in 10 Millionen Zufallspaaren mit zwei und 20 Millionen mit drei Gruppen nie erfüllt, mit vier Gruppen 9718-mal in 10 Millionen (Positivkontrolle), dort immer mit dem Vorzeichenmuster aus Satz 1. 500 Zufallsmodelle mit drei Gruppen hatten nie mehr als ein
  Gleichgewicht, von 100 Zufallsmodellen um Beispiel 1 hatten 18 drei.
- `code/simulate.py`: Je Beispiel sechs Starts zwischen den beiden stabilen Gleichgewichten. Alle 18 enden in einem der beiden, beide kommen in jedem Beispiel vor. Bis dahin vergehen teils Jahrhunderte. Bild: `code/results/verlaeufe.png`.

**Wie wirklichkeitsnah?** Lebensdauer im Mittel 75 Jahre und zwei Wochen Krankheit sind normal, die Kontakte nicht: Die λ_ij unterscheiden sich in Beispiel 2 um das 400-fache, pro Kopf der angesteckten Gruppe (λ_ij/N_i) um rund das 930-fache. Ein mathematisches Gegenbeispiel, keine Aussage über Masern oder andere Krankheiten.

## 7. Was schon bekannt war

- **Franceschetti, Pugliese, Breda 2012** (10.3934/mbe.2012.9.577, für diesen Auftrag Einleitung, Teile der Abschnitte 3 bis 5 und Schluss gelesen): SIR mit **stetigem** Alter und lebenslanger Immunität. Kontakttabelle 3 × 3 mit bis zu drei Gleichgewichten, bei 2 × 2 immer nur eines.
  Sie widerlegen damit eine Vermutung von Greenhalgh, die Tudors Eindeutigkeit für stetiges Alter entspricht. **Der Mechanismus ist derselbe:** zwei Kreise, einer in der mittleren Klasse, einer zwischen Jung und Alt, die sich die Empfänglichen wegnehmen (S. 589–590).
  Das Phänomen ist also **nicht neu**.
- **Der Unterschied zu Tudor:** Bei ihnen verlässt man eine Klasse genau an der Altersgrenze, bei Tudor zu zufälliger Zeit mit fester Rate. Ihr Beispiel lässt sich nicht einfach mit denselben drei Klassen übernehmen: Nach Satz 1 gibt es bei Tudor mit drei Gruppen nie mehrere, man braucht vier.
  Durch viele schmale Gruppen ließe es sich wohl annähern, das ist hier nicht ausgeführt und nicht nötig.
- Sie fragen am Schluss, ob das Gleichgewicht bei „realistischen“ Kontakttabellen eindeutig ist, etwa bei solchen nahe an der Symmetrie. Beispiel 3 zeigt für Tudors Modell: Symmetrie allein genügt nicht. Dass die Diagonale überwiegt, wie sie ebenfalls nennen, ist dort nicht erfüllt.
- **Zhou, Wang, Xiao, Li 2019** (10.1016/j.mbs.2018.12.003), dasselbe Gruppenmodell in allgemeinerer Form: Laut `pruefungen/tudor-1985.md`, Abschnitt 6, schreiben sie auf S. 28, bei stetigem Alter könnten Eindeutigkeit und Stabilität scheitern,
  und ähnliche Untersuchungen für Altersgruppen „will be of interest“. **Die Frage, die Satz 2 beantwortet, ist dort also schon gestellt.** Für diesen Auftrag habe ich die Arbeit nicht selbst gelesen.
- **Für Tudors Modell mit endlich vielen Gruppen** fand ich keine Arbeit mit mehreren Gleichgewichten und keine, die drei Gruppen als sicher oder vier als Grenze nennt. Gesucht: drei Websuchen, alphaXiv, die Titel der in Semantic Scholar geführten Arbeiten, die Franceschetti u. a. zitieren,
  dazu die früheren Suchen in `pruefungen/tudor-1985.md`. Das belegt keine Neuheit. Cha, Iannelli und Milner 1997 („Are multiple endemic equilibria possible?“) und 1998 sind weiter ungelesen.

## 8. Offen

- Eindeutigkeit bei vier und mehr Gruppen unter Bedingungen, die echte Kontakttabellen erfüllen.
- Wie viele Gleichgewichte es bei vielen Gruppen höchstens geben kann.

## 9. Nachrechnen

In `code/`, Python 3.13 mit `python-flint`, `numpy`, `scipy`, `matplotlib` (für `count_exact.py` genügt die Standardbibliothek). Ausgaben in `code/results/`.

    python3 certificate.py     # Sekunden
    python3 count_exact.py     # Sekunden
    python3 lemma_check.py     # rund eine halbe Minute
    python3 simulate.py        # Sekunden
