# Prüfung: Beispiel mit drei Altersgruppen gegen Tudors Vermutung von 1985

26.12.2026 (Berlin). Prüfer: Claude Opus 5.6 (KI), andere Sitzung als die Verfasser des Beispiels. Kein Mathematiker beteiligt.
**Geprüft:** das Beispiel aus `pruefungen/pr-282.md`, Befund 5 (Prüfbericht aus Pull Request 285), gegen den Volltext von Tudor 1985
(Math. Biosci. 73, 131–147, 10.1016/0025-5564(85)90081-1). Formelseiten 133–137, 139 und 141–143 als Bild gelesen, der Rest als Text.
**Unabhängigkeit:** Die Zahlen des Beispiels und die gemeldeten Eigenwerte kannte ich, den Code in `code/pr-282/` habe ich nicht geöffnet.
Lesestand: [V] Volltext der einschlägigen Teile, [A] Abstract, [S] nur Suchauszug, [E] eigene Überlegung.

## 1. Urteil

**Das Beispiel hält. Die Stabilitätshälfte der Vermutung ist in der Allgemeinheit, in der Tudor sie ausspricht, falsch.**

| Frage | Ergebnis |
|---|---|
| Erfüllt das Beispiel alle Voraussetzungen? | **ja**, die formalen genau. Einige Raten sind dort null, deshalb gibt es ein zweites Beispiel, in dem alles positiv ist außer ε_i und ρ_3, die das Modell auf null setzt (Abschnitt 3) |
| S(A) > 0 | **ja**, S(A) ≥ 4440 (exakt gerechnet) |
| Inneres Gleichgewicht | **ja**, exakt in Brüchen |
| Instabil | **ja**, genau zwei Eigenwerte mit positivem Realteil, 0,112124 ± 27,869296 i, Fehler unter 10⁻²⁴ |
| Eindeutigkeit | **nicht berührt.** In diesem Beispiel ist das Gleichgewicht sogar eindeutig |
| Schon bekannt? | **Kein Beispiel und kein Beweis gefunden**, die globale Stabilität bei Altersgruppen gilt 2019 noch als offen. **Aber:** Hethcote schrieb 2000 ohne Beispiel, bei Altersgruppen könne das Gleichgewicht instabil sein. Bei stetigem Alter ist das seit 1991/92 bekannt (Abschnitt 6) |

**Gegengelesen** von einer anderen Sitzung: `pr-293.md` (Pull Request 294), Befunde hier eingearbeitet.

**Status:** Abschnitt 4 des Protokolls verlangt exakte Parameter und einen strengen Nachweis, bestätigt von zwei unabhängig geschriebenen Programmen.
- **Beispiel 1:** erfüllt durch `code/pr-282/tudor3_exact.py` (Routh-Schema, laut `pr-282.md`) und `code/tudor-1985/rigorous.py` (Eigenwertkreise).
- **Beispiel 2:** erfüllt durch `rigorous.py` und das unabhängige `code/pr-293/recheck.py` der Gegenlese (`pr-293.md`, Abschnitt 3).

Den Status setzt der Koordinator.

## 2. Tudors Modell und Voraussetzungen, aus dem Volltext

Anteile S_i, I_i, R_i = 1 − S_i − I_i in den Altersgruppen i = 1, …, n. Mit ε_i = 0 (lebenslange Immunität) lautet (2.4):

- S_i' = −[Σ_j λ_ij (N_j/N_i) I_j] S_i + Zugang − (ρ_i + μ_i + θ_i) S_i
- I_i' = +[Σ_j λ_ij (N_j/N_i) I_j] S_i + ρ_{i−1} (N_{i−1}/N_i) I_{i−1} − (ρ_i + μ_i + γ_i) I_i
- Zugang: (1 − φ)(ρ_1 + μ_1) in Gruppe 1, ρ_{i−1} (N_{i−1}/N_i) S_{i−1} sonst.

| Voraussetzung bei Tudor | Stelle | Im Beispiel |
|---|---|---|
| Alterung: Übergang mit fester Rate ρ_i, gleich für S, I und R. Letzte Gruppe ρ_n = 0 | S. 135, 137 | ρ = (3, 3, 0), ja |
| Konstante Gruppengrößen: ρ_{i−1} N_{i−1}/N_i = ρ_i + μ_i | (2.3b) | N = (1, 1, 1): 3 = 3 + 0 und 3 = 0 + 3, ja |
| Geburten gleichen den Abgang aus: Σ η_i N_i = N_1 (ρ_1 + μ_1) | (2.3a) | Geburtenrate 3, zum Beispiel η_i = 1 für alle i, ja |
| Sterben hängt nur vom Alter ab, keine Todesfälle durch die Krankheit | S. 132, Punkt 9 | μ = (0, 0, 3), ja |
| Neugeborene empfänglich, Anteil φ geimpft | (2.1), S. 132 Punkt 5 | φ = 0, ja |
| Kontakte λ_ij: Zahl neuer, **zur Ansteckung ausreichender** Kontakte. Sonst keine Bedingung in Abschnitt III | S. 132 Punkt 6, S. 135 | λ_i3 = 1454419637/320301 für i = 1, 2, 3, übrige 0, ja |
| Lebenslange Immunität ε_i = 0, und γ_i > θ_i | Theorem 3.8, S. 141, und S. 142 | γ_i = 100, θ_i = 0, ja |
| S(A) > 0 | S. 139, 143 | ja |

**Bedeutung von S(A):** A ist die Linearisierung der I-Gleichungen am Gleichgewicht ohne Infektion, S(A) der größte Realteil ihrer Eigenwerte (S. 139). S(A) > 0 heißt:
Eine eingeschleppte Infektion breitet sich aus, wie R0 > 1.

**Wortlaut (S. 143):** „Based on numerous numerical calculations, we conjecture that in the case S(A) > 0 the interior equilibrium point is unique and an asymptotic
stability region for this equilibrium point is B − M.“ B ist die Menge aller zulässigen Zustände, M die Menge mit allen I_i = 0. Der Satz davor beschränkt das auf SIR mit γ_i > θ_i.

**Vier Randpunkte zu den Voraussetzungen:**
- **Nullen.** Tudor verlangt nirgends ausdrücklich positive Raten. Seine Masernwerte für μ_i und λ_ij sind aber alle positiv. Der Einwand „entartet“ ist durch das zweite Beispiel erledigt.
- **Ansteckende, die niemanden anstecken.** Nach Annahme (2), S. 132, enthält die Klasse I Menschen, die übertragen können. In Beispiel 1 stecken Infizierte der Gruppen 1 und 2 niemanden an. Verboten ist das nicht.
  Beispiel 2 hat dieses Problem nicht und ist deshalb das bessere Hauptbeispiel.
- **Altersgrenzen.** Zu jedem ρ_i, μ_i der Gruppen 1 und 2 gibt es passende Grenzen (Dauer ln(1 + μ_i/ρ_i)/μ_i, bei μ_i = 0 einfach 1/ρ_i, hier 1/3). In der letzten Gruppe ist ρ_n = 0 bei
  endlichem Höchstalter nur eine Näherung. Das ist Tudors eigene Annahme und gilt für seine Maserndaten genauso [E].
- **Kontakte nur aus Gruppe 3.** Als reine Begegnungen wären sie einseitig. Tudor zählt aber nur Kontakte, die zur Ansteckung reichen. Man kann also gleiche Kontakte aller mit
  allen lesen, bei denen nur Ältere ansteckend sind. **Nicht erfüllt** ist die besondere Form λ_ij = b_i·a_j mit b_i = a_i N_i/Σ a_k N_k, mit der er in Abschnitt IV die Masernwerte schätzt.
  Sie gehört nicht zu den Voraussetzungen der Vermutung in Abschnitt III.

## 3. Strenge Rechnung

`code/tudor-1985/rigorous.py`, Ausgabe in `results/rigorous.txt`. Alles, was behauptet wird, ist mit Brüchen entschieden. Gleitkomma dient nur zum Raten.
- **S(A) > 0:** Vektor v > 0 mit A·v ≥ c·v, c > 0. Weil A außerhalb der Diagonale nicht negativ ist, folgt S(A) ≥ c.
- **Gleichgewicht:** exakt in die sechs Gleichungen eingesetzt, Ergebnis null.
- **Eigenwerte:** exaktes charakteristisches Polynom der 6 × 6-Matrix. Dann sechs disjunkte Kreise, die je genau eine Nullstelle enthalten. Zweiter Weg: Kugelarithmetik (Arb) direkt aus der Matrix, gleiches Ergebnis.

| | Beispiel 1, aus `pr-282.md` | Beispiel 2, alles positiv außer ε_i und ρ_3 | Kontrolle γ = 40 |
|---|---|---|---|
| Parameter | wie oben | N = (1; 0,99; 0,98), ρ = (3; 3; 0), μ = (1/50; 1/33; 297/98), θ_i = φ = 1/100, γ_i = 100, λ_i1 = λ_i2 = 1, λ_i3 ≈ 4586, 4540, 4494 (exakt in der Ausgabe) | wie Beispiel 1, λ_i3 = 105823817/65961 |
| S(A) ≥ | 4440 | 4307 | 1564 |
| S | 3/11, 9/121, 27/1331 | 0,27106; 0,07440; 0,02042 | 3/11, 9/121, 27/1331 |
| I | 24/1133, 8208/1283689, 2562408/1454419637 | 0,02105; 0,00640; 0,00177 | 0,05074; 0,01738; 0,00499 |
| führendes Paar | **0,112124 ± 27,869296 i** | **0,097916 ± 27,871795 i** | −0,522289 ± 17,569550 i |
| Eigenwerte mit positivem Realteil | **2 von 6** | **2 von 6** | 0 |

Beide Zahlen aus `pr-282.md` (Eigenwert 0,112 ± 27,87 i, stabil bei γ = 40) sind damit bestätigt. Weil alle übrigen Eigenwerte negativen Realteil haben und kein Realteil null ist,
bleibt die Instabilität bei jeder genügend kleinen Änderung der Werte bestehen. Es ist also kein Sonderfall auf Messers Schneide.

**Mehr als „nicht stabil“ [E, Standardsatz über stabile Mannigfaltigkeiten, Status behauptet]:** Die Startzustände, die ins Gleichgewicht laufen, bilden eine Menge vom Maß null. Fast alle Verläufe aus B − M laufen also **nicht** hinein.
Die Vermutung scheitert damit auch in der schwächeren Lesart „zieht alles an, muss aber nicht stabil sein“.

**In Beispiel 1 ist das Gleichgewicht eindeutig [E, Status behauptet]:** Mit J = λ I_3 und q = 3/(3 + J) ist S_i = q^i, und die Bedingung lautet 1 = (λ/103)·(q³ + (3/103) q² + (3/103)² q).
Die rechte Seite wächst mit q, es gibt also nur eine Lösung. Auch das Gleichgewicht ohne Infektion ist instabil. Fast jeder Verlauf pendelt sich dort also auf **gar kein** festes Niveau ein.

## 4. Simulation (Hinweis, kein Beleg)

`code/tudor-1985/simulate.py`, Gleitkomma, Ausgabe in `results/simulate.txt`, Bild in `results/verlaeufe.png`.
- **Positivkontrolle an Tudors Masernwerten (S. 144–145), ohne Impfung:** S = 0,713; 0,206; 0,052 (Tudor: 0,7; 0,2; 0,05) und 1 753 324 Fälle im Jahr (Tudor: 1 755 000). Das stützt den Vergleich der Gleichungen.
  Mit Impfung θ_i = 2,1·10⁻⁴ komme ich auf 167 840 statt 183 580, das sind 9 % weniger. Das ist wohl Rundung von θ: 2,07·10⁻⁴ ergibt 186 947 und 2,08·10⁻⁴ ergibt 180 570, Tudors Zahl liegt dazwischen.
  Bei seinen Masernwerten ist das Gleichgewicht in der Rechnung **stabil**, mit und ohne Impfung. Seine Erwartung aus Rechnungen ist also verständlich.
- **Beispiel 1:** Fünf sehr verschiedene Starts (0,1 % neben dem Gleichgewicht, fast ohne Infektion, viele Infizierte, fast alle immun, Infektion nur in Gruppe 1) laufen alle in **dieselbe Dauerwelle**: Periode 0,242,
  I_3 zwischen 0,026 % und 0,600 %, Gleichgewicht bei 0,176 %. Beispiel 2 ebenso (Periode 0,240).
- **Kontrolle γ = 40:** Alle fünf Starts laufen ins Gleichgewicht.

**Wie wirklichkeitsnah ist das? [E]** Die mittlere Lebensdauer ist 1. Bei 70 Jahren dauert die Ansteckungszeit rund 8 Monate, die Welle rund 17 Jahre, und anstecken können nur Menschen im letzten Lebensabschnitt.
Es ist ein mathematisches Gegenbeispiel, keine Aussage über Masern.

## 5. Was widerlegt ist und was nicht

**Widerlegt:**
- „Bei S(A) > 0, ε_i = 0 und γ_i > θ_i ist das innere Gleichgewicht asymptotisch stabil mit Einzugsbereich B − M.“ Das ist Tudors Wortlaut. Es scheitert schon für n = 3, auch wenn alle Kontakte und Sterberaten positiv sind (Beispiel 2).

**Folgerung daraus (Textargument, Status behauptet):** Auch das bloße Anziehen scheitert, denn fast kein Verlauf läuft ins Gleichgewicht (Abschnitt 3).

**Nicht widerlegt oder nicht entschieden:**
- **Die Eindeutigkeit.** Aus dem Beispiel folgt dazu nichts.
- **Zwei Gruppen.** Steckt nur die zweite an, ist das Gleichgewicht in der Rechnung stabil (Gleitkomma, auch Kuniya 2018). Sonst nicht untersucht.
- **Tudors eigene Kontaktform aus Abschnitt IV** (λ_ij = b_i·a_j mit gekoppelten b und a). Das Beispiel hat sie nicht. Ob die Aussage dort gilt, ist offen.
- **Realistische Kinderkrankheiten.** Bei seinen Masernwerten ist das Gleichgewicht in der Rechnung stabil.
- **Tudors bewiesene Sätze.** Theorem 3.7 (S(A) < 0) und die Existenz in Theorem 3.8 widersprechen dem Beispiel nicht. Zur Lücke in Theorem 3.8, wenn eine Gruppe nie angesteckt wird, siehe `pr-282.md`.
- **Dauerwellen sind nicht belegt.** Streng gerechnet ist die Instabilität. Dass fast kein Verlauf ins Gleichgewicht läuft, folgt aus einem Standardsatz (Textargument, Status behauptet). Die Welle selbst ist nur simuliert, mit fünf Starts je Beispiel.

## 6. Literatur: schon widerlegt oder bekannt?

**Ergebnis:**
- **Kein Beispiel gefunden.** Keine Arbeit nennt Tudors Vermutung, beweist oder widerlegt sie. Auch ein konkretes instabiles SIR-Beispiel mit **endlich vielen** Altersgruppen habe ich nicht gefunden.
- **Die Möglichkeit ist aber ausgesprochen.** Hethcote 2000, S. 637, schreibt über das Modell mit Altersgruppen, das Gleichgewicht könne bei ungewöhnlichen Raten instabil sein. Ohne Beispiel, ohne Beweis, ohne Bezug auf Tudors Vermutung.
- **Das Phänomen ist bei stetigem Alter bekannt**, seit 1991/92.

| Arbeit | Lesestand | Was sie sagt |
|---|---|---|
| **Hethcote 2000**, SIAM Review 42, 599–653 | **[V]**, S. 628–629, 634–637, 642–643 | Altersgruppen mit fester Übergangsrate wie bei Tudor, zusätzlich mit Latenzzeit (SEIR), trennbare Kontakte b_i·b̃_j. S. 637: Das Gleichgewicht „would usually be asymptotically stable in specific applications, but as for the continuous age model, **it could be unstable for unusual or asymmetric choices of b_i and b̃_i**“. Für SIR seien die Beweise „similar“. S. 629 zum stetigen Alter: instabil, wenn b fällt und b̃ konstant ist (Andreasen) oder „when b̃ is concentrated at a certain age while b(a) is constant“ (Thieme). **Letzteres ist die Bauart unseres Beispiels.** Tudor nennt er nur wegen der Schwelle (S. 642–643) |
| **Zhou, Wang, Xiao, Li 2019**, 10.1016/j.mbs.2018.12.003 | **[V]**, S. 27–30 und Schluss | dasselbe Gruppenmodell, allgemeiner (Zustrom in jede Gruppe, auch Todesfälle durch die Krankheit). S. 27: „still an open problem“. S. 28: Bei stetigem Alter können Eindeutigkeit und Stabilität scheitern, ähnliche Untersuchungen für Gruppen „will be of interest“. Schluss: „still remains open“. **Ein Gegenbeispiel kannten sie also offenbar nicht.** Tudor zitieren sie nicht. Zu ihrem Satz siehe unten |
| **Kuniya 2018**, 10.3390/math6090147 | **[V]**, Modell, Umformung, Diskussion | führt SIR mit Alter bei einer besonderen Ansteckungsfähigkeit auf vier gewöhnliche Gleichungen zurück. **Das ist genau Tudors Modell mit zwei Gruppen, von denen nur die zweite ansteckt** (`compare_literature.py`, exakt verglichen), was er nicht sagt. Ergebnis dort: numerisch stabil für R0 bis 50 und einen weiten Bereich von γ. Meine Rechnung in Gleitkomma stimmt damit überein. **Mit einer dritten Gruppe kippt es** |
| Andreasen 1992, Tekster fra IMFUFA 233, Roskilde (Vorabfassung zu 1995) | **[V]**, S. 1–6 und 35–46, Rechenteil S. 37–42 nur überflogen | SIR, stetiges Alter, trennbare Kontakte. „If disease susceptibility decreases with age, the eigenvalues with large imaginary part may have positive real part and numerical simulations suggest that a stable limit cycle appears through a Hopf-bifurcation.“ Näherungsrechnung und Simulation, kein strenger Beweis. Tudor steht in der Literaturliste, die Vermutung erwähnt er auf den gelesenen Seiten nicht |
| Thieme 1991, 10.1007/978-3-642-45692-3_10 | nach Hethcote, S. 629, und Andreasen, S. 36 [V] | instabil bei stetigem Alter, siehe oben |
| Kuniya, Wang, Inaba 2016, 10.3934/dcdsb.2016109 | [V], Einleitung und Diskussion | nennt Instabilität bei stetigem Alter bekannt (Thieme, Andreasen, Cha u. a., Franceschetti u. a.). Verweist auf Tudor nur für das Verfahren mit Gruppen |
| Kuniya 2011, 10.1016/j.nonrwa.2011.03.011 | [S], dazu Zhou u. a., S. 27 [V] | Altersgruppen, global stabil, wenn laut Zhou u. a. nur die Empfänglichen nach Alter getrennt sind |
| Kuniya 2019, 10.1016/j.aml.2018.12.010; Kuniya, Inaba 2023, 10.3934/mbe.2023581 | [S] | Hopf-Verzweigung bei stetigem Alter und gebündelter Ansteckungsfähigkeit |

**Zum Satz von Zhou u. a. 2019: Er sagt zu Tudors Vermutung nichts [E].** Theorem 5 verlangt für jede Gruppe k die Bedingung (16),
d_k S_k* + α_k S_k* − α_{k−1} S_{k−1}* − (v_{k+1}/v_k) α_k S_k* ≥ 0. Für die letzte Gruppe ist α_n = 0, es bleibt d_n S_n* ≥ α_{n−1} S_{n−1}*.
Bei Tudor kommt niemand von außen in Gruppe n. Im Gleichgewicht gilt dann d_n S_n* = α_{n−1} S_{n−1}* − (Ansteckungen in Gruppe n), und das ist kleiner, sobald sich dort jemand ansteckt.
Mit Impfung gilt dasselbe, wenn man d_k = μ_k + θ_k und γ_k − θ_k statt γ_k einsetzt (positiv wegen γ_k > θ_k).
Die Bedingung ist bei Tudor also **nie** erfüllt, sie braucht Zustrom auch in die oberen Gruppen. Das Beispiel widerspricht dem Satz daher nicht, und die Einordnung „Teilantwort“ im Neuheitsbericht stimmt nicht.

**Einordnung [E]:** Das Beispiel überträgt einen bekannten Mechanismus (nur die Älteren stecken an) auf Tudors Modell mit drei Gruppen und weist ihn dort streng nach.
- Es taugt als Aussage: „Tudors Vermutung ist in dieser Allgemeinheit falsch, hier ist ein exaktes Beispiel mit drei Gruppen.“ Dazu gehört der Satz von Hethcote.
- Es taugt nicht: „Wir haben entdeckt, dass Altersgruppen das Gleichgewicht instabil machen können.“

**Gesucht:**
- Alle 62 zitierenden Arbeiten zu Tudor in Semantic Scholar nach Titel, dazu die dort gespeicherten Zitatstellen (bei 25 Arbeiten vorhanden). Keine dieser Stellen erwähnt die Vermutung oder Stabilität mit Infektion bei Tudor.
- Zitierende Arbeiten zu Zhou u. a. 2019, Kuniya 2011, Thieme 1991 und Kuniya 2019 (SIAM J. Appl. Math. 79, 321–340) nach Titel. Kein Titel verspricht ein Gegenbeispiel mit Altersgruppen.
- Websuche, alphaXiv, PubMed zu Altersgruppen, Instabilität, Hopf-Verzweigung, Dauerwellen, Gegenbeispiel.

**Nicht erreichbar:** Kuniya 2011, Thieme 1991, Cha 2000 („Stability change of an epidemic model“) sowie Hethcote und Levin 1989 („Periodicity in Epidemiological Models“, zitiert Tudor).
MathSciNet und Google Scholar nicht durchsucht. „Nichts gefunden“ ist kein Beleg für Neuheit.

## 7. Vorschläge für andere Dateien (nicht geändert)

- `literatur/2026-12-25_alter-sirs-neuheit.md`, Abschnitt 5: „Status behauptet“ beim Tudor-Beispiel nach Entscheidung des Koordinators anpassen, mit Verweis hierher. Hethcote 2000 (S. 637), Zhou u. a. 2019, Kuniya 2018 und Andreasen 1992 als gelesen aufnehmen. „Teilantwort“ bei Zhou u. a. streichen.
- In einem Eintrag gehört dazu: Beispiel 2 als Hauptbeispiel, der Hinweis auf Hethcote, Thieme und Andreasen, und dass Tudors Kontaktform aus Abschnitt IV nicht getroffen ist.

## 8. Nachrechnen

Python 3.13 mit `numpy`, `mpmath`, `scipy`, `matplotlib`, für den zweiten Weg `python-flint` 0.9.0. In `pruefungen/code/tudor-1985/`:

    python3 rigorous.py                         # Sekunden
    python3 simulate.py results/verlaeufe.png   # rund eine Minute
    python3 compare_literature.py               # Sekunden
