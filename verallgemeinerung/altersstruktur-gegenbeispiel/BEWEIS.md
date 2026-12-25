# SIRS mit Altersstruktur: mehrere Gleichgewichte mit Infektion bei R0 > 1

Stand 25.12.2026. Verfasst von Claude Opus 5.6. Eine andere Sitzung desselben Modells hat den Stand `89de756` gelesen und mit eigenen Programmen nachgerechnet (`pruefungen/pr-262.md`): Satz 1 und 2 und die Rechnungen mit Fehlerschranken halten, Abschnitt 8 nur als Simulation. Kein Mathematiker hat es geprüft. Satz 1 steht inzwischen in Lean (`../altersstruktur-gegenbeispiel-lean/BEWEIS.md`).

## 1. Ergebnis

1. **Satz 1 (ohne Mücken).** Es gibt altersabhängige Raten, die alle Voraussetzungen von Okuwa, Inaba, Kuniya 2019 erfüllen, auch trennbare Kontakte, mit R0 > 1 und mindestens drei Gleichgewichten mit Infektion. Beweis von Hand in Abschnitt 4, nur mit Exponentialfunktionen.
2. **Satz 2 (mit Mücken).** Dasselbe gilt im Malaria-Modell von Djaoue, Richard, Perasso, Damakoa (arXiv 2603.15201) unter deren Voraussetzungen 1 und 2.
3. **Verschärfung.** Mehrere Gleichgewichte gibt es auch, wenn Genesung und Immunitätsverlust in jedem Alter gleich schnell sind (g = 1, w = 1/100) und nur b und h vom Alter abhängen (Abschnitt 6, Rechnung mit Fehlerschranken).
4. **Das Beispiel aus dem Auftrag** (fünf Stufen) hat mindestens drei Gleichgewichte (Abschnitt 7, Rechnung mit Fehlerschranken).

„Mindestens drei“ ist wörtlich gemeint. Dass es genau drei sind, ist nicht gezeigt.

**Was die Arbeiten offen lassen.** Okuwa u. a. 2019, Abschnitt 8: „we have not yet known whether the endemic steady state is unique or not even in the separable mixing case“. Djaoue u. a. zeigen Eindeutigkeit nur für r_2 = 0 oder konstante Raten und nennen den allgemeinen Fall schwierig. Satz 1 und 2 beantworten die Frage nach der Eindeutigkeit mit nein. Ob das schon bekannt ist, untersucht ein anderer Auftrag.

Die Raten sind künstlich. Über echte Krankheiten sagt das Beispiel nichts.

## 2. Modell

Anteile in einer Alterskohorte, s + i + r = 1, bei zeitlich konstantem Ansteckungsdruck J ≥ 0:

```
s' = −J b(a) s + w(a) r,   i' = J b(a) s − g(a) i,   r' = g(a) i − w(a) r,   s(0) = 1, i(0) = r(0) = 0
```

Ohne Krankheitstote hängen die Anteile nicht von der Sterberate ab. Das Gewicht H(a) ≥ 0 ist Ansteckungskraft mal Zahl der Menschen im Alter a. Ein Gleichgewicht mit Infektion ist genau eine Lösung J > 0 von

```
J = ∫ H(a) i(a;J) da,   gleichwertig:   ∫ H(a) A(a;J) da = 1   mit A(a;J) = i(a;J)/J.
```

Übersetzung: Bei Okuwa u. a. ist β(a,σ) = b(a) β2(σ), g = γ, w = δ und H = β2 N. R0 ist dort der Grenzwert von ∫ H A für J → 0.

## 3. Das einfache Beispiel

| Alter | b | g | w | Bedeutung |
|---|---|---|---|---|
| 0 bis 20 | 1 | 10 | 0 | seltene Ansteckung, schnelle Genesung, Immunität hält |
| 20 bis 21 | 2000 | 0 | 0 | sehr starke Ansteckung, keine Genesung |
| 21 bis 22 | 1 | 0 | 10 | Immunität geht verloren, keine Genesung |
| 22 bis 27 | 1 | 10 | 0 | wie am Anfang |

Andere anstecken kann man nur im Alter von 24 bis 27: H = 0 außerhalb, sonst ist H beliebig (integrierbar, ≥ 0). Sei I = ∫ H.

**Idee.** Bei schwachem Druck (J = 1/400) stecken sich fast alle erst mit 20 bis 21 an. Sie sind noch krank, während die Immunität verloren geht, und werden erst danach immun. Mit 24 ist kaum jemand empfänglich. Bei stärkerem Druck (J = 1/5) waren fast alle schon vorher krank, verlieren die Immunität mit 21 bis 22 und sind mit 24 wieder empfänglich. Das obere Alter trägt dann pro Druck mehr als fünfmal so viel bei.

**Lemma.** Für jedes Alter a in [24, 27] gilt

```
A(a; 1/10000) > 0,08     A(a; 1/400) < 0,0058     A(a; 1/5) > 0,03     A(a; 8) < 0,0058
```

**Satz 1.** Ist 0,0058 ≤ 1/I ≤ 0,03, so gibt es Gleichgewichte mit Infektion J_1, J_2, J_3 mit 1/10000 < J_1 < 1/400 < J_2 < 1/5 < J_3 < 8. Dabei ist R0 > 3,3.

*Beweis aus dem Lemma.* Φ(J) = ∫ H A(·;J) ist stetig in J > 0. Nach dem Lemma ist Φ > 0,08 I > 1, Φ < 0,0058 I ≤ 1, Φ > 0,03 I ≥ 1 und Φ < 0,0058 I ≤ 1 an den vier Stellen. Der Zwischenwertsatz gibt drei Nullstellen von Φ − 1. Zu R0: Für J → 0 geht A(a;J) gegen (1 − e^(−10x))/10 + 2001,1·e^(−10x) (gerundet) mit x = a − 22 ≥ 2, und das ist größer als 0,0999. Also ist R0 > 0,0999·33,3 > 3,3. ∎

Die Schranken im Lemma gelten für jedes Alter einzeln. Deshalb dürfen Sterberate und Ansteckungskraft zwischen 24 und 27 beliebig verlaufen, nur ihr Gesamtgewicht I zählt.

## 4. Beweis des Lemmas

Bezeichnungen: s_20, i_20, r_20 sind die Anteile mit 20, ebenso für 22. Sei x = a − 22, also 2 ≤ x ≤ 5. Alle Zahlenschritte prüft `check_exact.py` nur mit Brüchen.

**Bis 20** (w = 0, J ≠ 10): s_20 = e^(−20J), i_20 = J (e^(−20J) − e^(−200))/(10 − J).

**20 bis 21** (g = w = 0): r bleibt r_20, und s_21 = e^(−2020J).

**21 bis 22** (g = 0): r = r_20 e^(−10y) mit y = a − 21, dazu s' = −J s + 10 r. Also

```
s_22 = e^(−J) s_21 + r_20 ∫_0^1 10 e^(−10y) e^(−J(1−y)) dy.
```

**22 bis 27** (w = 0):

```
i(a) = i_22 e^(−10x) + s_22 J (e^(−Jx) − e^(−10x))/(10 − J).          (*)
```

**J = 1/10000.** Aus s' ≥ −J b s folgt s_22 ≥ e^(−2021J) = e^(−0,2021). Aus (*):
A ≥ e^(−0,2021)·(e^(−5J) − e^(−20))/(10 − J) > 0,08.

**J = 1/400.** Von 21 bis 22 wächst s + r nicht, also s_22 ≤ s_21 + r_20 ≤ e^(−5,05) + (1 − e^(−0,05)). Mit i_22 ≤ 1 gibt (*):
A ≤ 400 e^(−20) + s_22/(10 − J) < 0,0058.

**J = 1/5.** r_20 = 1 − s_20 − i_20 ≥ 1 − e^(−4) − J e^(−4)/(10 − J). Wegen e^(−J(1−y)) ≥ e^(−J) ist s_22 ≥ r_20 e^(−1/5)(1 − e^(−10)). Aus (*):
A ≥ s_22 (e^(−1) − e^(−20))/(10 − J) > 0,03.

**J = 8.** Mit i_22, s_22 ≤ 1 gibt (*): A ≤ e^(−20)/8 + e^(−16)/2 < 0,0058. ∎

Alle vier Stellen und alle Zwischenwerte liegen unter 10. Der Sonderfall J = 10, in dem die Formeln durch null teilen, kommt nicht vor.

## 5. Voraussetzungen der beiden Arbeiten

**Okuwa, Inaba, Kuniya 2019.** Vollständige Wahl: Höchstalter ω = 27. Sterberate μ = 0 bis 24, danach μ(a) = 1/(27 − a). Dann ist ℓ(a) = 1 bis 24 und ℓ(a) = (27 − a)/3 danach. Geburtenrate m = 1/25,5 konstant. β2 = 200/(3B) auf [24, 27] und sonst 0, mit der Geburtenzahl B. Damit ist I = 100.

| Voraussetzung dort | erfüllt, weil |
|---|---|
| m, γ, δ, β beschränkt und ≥ 0 | stückweise konstant |
| μ ≥ 0 lokal integrierbar, ∫_0^ω μ = ∞, also ℓ(ω) = 0 (niemand überlebt das Höchstalter) | ∫ da/(27 − a) divergiert bei 27 |
| ∫ m ℓ = 1 | ∫ ℓ = 24 + 1,5 = 25,5 |
| 3.3 (1): β(a,σ) ≥ Konstante > 0 für alle a und alle σ nahe ω (auch die Ältesten stecken an) | b ≥ 1 überall, β2 konstant > 0 auf [24, 27] |
| 3.3 (2): β im Mittel stetig unter Verschiebung in a | b ist beschränkt und stückweise konstant, β2 beschränkt |
| 3.8: trennbare Kontakte | β(a,σ) = b(a) β2(σ) |

Das Beispiel aus dem Auftrag erfüllt sie ebenfalls, wenn man Höchstalter 7 setzt und zwischen 6,6 und 7 eine Sterberate mit unendlichem Integral wählt (Abschnitt 7).

μ = 0 in jungen Jahren ist nicht nötig: Im Satz ist jede Sterberate erlaubt, solange I im genannten Bereich liegt, und I lässt sich über β2 einstellen.

**Djaoue u. a. 2026, Satz 2.** Dort läuft das Alter bis unendlich, und es ist μ_h ≥ μ_0 > 0. Setze β_v = b, r_1 = g, r_2 = w wie oben, nach Alter 27 beliebige beschränkte Werte, δ = 0, μ_h beliebig beschränkt mit μ_h ≥ μ_0, und μ_v ≥ μ_0. (Die Sterberate aus der Tabelle oben ist hier nicht erlaubt, denn sie ist bis 24 null und danach unbeschränkt.) β_h > 0 nur auf [24, 27]. Sei V = Λ_v/μ_v, J = I_v, H = Λ_h β_h ℓ und I = ∫ H. Aus den zeitunabhängigen Gleichungen des Systems (1) der Arbeit wird

```
∫ H A(·;J) da = μ_v/(V − J),   0 < J < V.
```

**Satz 2.** Ist V ≥ 10 und 0,0058 ≤ q ≤ 0,029 mit q = μ_v/(V I), so gibt es mindestens drei Gleichgewichte mit Infektion, und R0 > 1.

*Beweis.* Geteilt durch I steht rechts q/(1 − J/V) ≥ q. Bei J = 1/400 und J = 8 ist die linke Seite kleiner als 0,0058 ≤ q. Bei J = 1/5 ist die rechte Seite höchstens 0,029/0,98 < 0,03, bei J = 1/10000 kleiner als 0,03 < 0,08. Also drei Vorzeichenwechsel. R0 der Arbeit enthält eine Wurzel: R0² = lim ∫ H A / (μ_v/V) > 0,0999/0,029 > 1. ∎

Voraussetzung 1 (beschränkte Raten, positive Sterberaten) und 2 (Ansteckung möglich) sind erfüllt.

**Vollständiges Zahlenbeispiel** (vom Prüfer vorgeschlagen): μ_h = 1/100 in jedem Alter, δ = 0, β_v = b, r_1 = g, r_2 = w (nach Alter 27 wie im letzten Abschnitt), Λ_h = 100, β_h = 2/5 auf [24, 27] und sonst 0, Λ_v = 100, μ_v = 10. Dann ist V = 10, und `simple.py`, Teil 3, findet mit Fehlerschranken R0² ≈ 9,2994 und mindestens drei Gleichgewichte, bei I_v ≈ 0,00122608; 0,00587530; 0,531576.

**Glatte Raten.** Die Ungleichungen im Lemma sind strikt. Bei festem J hängen s, i, r stetig von b, g, w im Mittel (L¹) ab. Deshalb bleiben mindestens drei Gleichgewichte, wenn man die Sprünge auf sehr kurzen Altersstücken glättet oder die Nullen durch sehr kleine positive Raten ersetzt.

## 6. Genesung und Immunitätsverlust in jedem Alter gleich

g = 1 und w = 1/100 in jedem Alter. Längen 10; 1/10; 18; 1 mit b = 3/100; 100; 1/10000; 1/10000. Nur der letzte Abschnitt steckt an. `constant_g_w.py` zeigt mit Fehlerschranken für jedes Alter im letzten Abschnitt: A(a;10) > 1,02·A(a;1), dazu A(a;1/100000) > A(a;10) und A(a;1000000) < A(a;1). Für jedes Gewicht H dort gibt es also einen Bereich von I mit mindestens drei Gleichgewichten.

Der Grund ist ein anderer: Wer sich erst spät ansteckt, ist noch eine Weile krank und beginnt den Schutzverlust später. Der Effekt ist klein, rund 2 bis 3 Prozent.

Nach Auftrag 2 (`../altersstruktur-eindeutig/BEWEIS.md`, Satz A, inzwischen in Lean: `../altersstruktur-eindeutig-lean/BEWEIS.md`, `../altersstruktur-einpendeln-lean/BEWEIS.md`) gibt es bei R0 > 1, g ≤ 2w in jedem Alter und ohne Krankheitstote genau ein Gleichgewicht mit Infektion. Beide Beispiele hier haben g > 2w und widersprechen dem nicht.

## 7. Das Beispiel aus dem Auftrag

`original.py`, Fehlerschranken, κ = 3,1134 genau genommen:

- Mit Mücken, keine Übertragung nach 6,6: J ≈ 0,523474; 2,321813; 23,290904. R0 ≈ 1,3219 ohne Wurzel, 1,1497 mit Wurzel wie in der Arbeit.
- Mit Mücken, letzte Stufe läuft endlos weiter: J ≈ 0,5252; 2,3128; 23,3234.
- Ohne Mücken, Höchstalter 7: mindestens drei Gleichgewichte für κ = 305, 310 und 320 (R0 ≈ 1,30 bis 1,36), bei jeder Sterberate zwischen 6,6 und 7 mit unendlichem Integral.

## 8. Stabilität und Wellen (nur Gleitkomma, kein Beweis)

- **Fünf Stufen, mit Mücken:** Das untere und das obere Gleichgewicht sind gegen kleine Störungen stabil, das mittlere nicht (`eigenvalues.py`: 0, 1 und 0 wachsende Störungen). In `simulate.py` endeten alle 8 Starts unten oder oben. Hier gibt es also zwei stabile Niveaus.
- **Einfaches Beispiel aus Abschnitt 3, I = 100:** Alle drei Gleichgewichte sind instabil (4, 5 und 2 wachsende Störungen). In `simulate_simple.py` liefen alle fünf Starts in dieselbe heftige Dauerwelle. Die dort ausgegebene Spitze 30,9 ist wegen der groben Schrittweite rund 8 Prozent zu hoch, der Prüfer fand mit feineren Schritten rund 28,6. Das Beispiel zeigt mehrere Gleichgewichte, aber keine zwei stabilen Niveaus.

Wer zwei stabile Niveaus streng zeigen will, braucht also das Fünf-Stufen-Beispiel oder ein drittes.

## 9. Was nicht gefunden wurde

Eine Zufallssuche mit sechs Altersstufen und rund 100 Starts je Fall fand keinen Anstieg von Φ, wenn b und g konstant sind (nur w ändert sich), wenn b und w konstant sind, wenn nur b konstant ist, oder wenn h konstant ist. Die Suche ist ein Hinweis, kein Beleg. Eine erste, anders angelegte Suche fand mit fünf Stufen gar nichts, obwohl es dort Beispiele gibt. Die Suchprogramme liegen nicht im Repo. Für konstantes b und w gibt es laut Auftrag 2 einen Handbeweis.

## 10. Eignung für Lean (Vorschlag, noch kein Lean geschrieben)

Aussage: Für die Raten aus Abschnitt 3 und jedes integrierbare H ≥ 0 auf [24, 27] mit 1000/30 ≤ ∫ H ≤ 10000/58 gibt es drei verschiedene J > 0 und dazu stetige s, i, r auf [0, 27], die außer bei 20, 21 und 22 die Gleichungen erfüllen, mit J = ∫ H i. Am besten zusätzlich die vollständige Wahl aus Abschnitt 5 als konkretes Beispiel.

Gebraucht werden nur geschlossene Formeln für vier Abschnitte, Ableitungen von Exponentialfunktionen, vier Ungleichungen, Stetigkeit eines Integrals im Parameter und der Zwischenwertsatz. Zeitabhängige Gleichungen kommen nicht vor.

Noch leichter wird es mit fest ∫ H = 100. Dann genügt an allen vier Stellen der Vergleich mit 0,01 statt mit 0,0058 und 0,03, und die engste Ungleichung (0,0058 gegen 0,01) hat reichlich Luft.

## 11. Dateien

`run_all.sh` erzeugt alles in `results/` neu (rund 2 Minuten). Mit Fehlerschranken: `cohort.py`, `original.py`, `simple.py`, `constant_g_w.py`. Nur Brüche: `check_exact.py`. Nur Gleitkomma: `simulate.py`, `simulate_simple.py`, `eigenvalues.py`. Alle stammen von derselben Sitzung.
