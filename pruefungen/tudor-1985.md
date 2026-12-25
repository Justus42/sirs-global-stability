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
| Erfüllt das Beispiel alle Voraussetzungen? | **ja**, die formalen genau. Einige Raten sind dort null, deshalb gibt es ein zweites Beispiel mit lauter positiven Werten (Abschnitt 3) |
| S(A) > 0 | **ja**, S(A) ≥ 4440 (exakt gerechnet) |
| Inneres Gleichgewicht | **ja**, exakt in Brüchen |
| Instabil | **ja**, genau zwei Eigenwerte mit positivem Realteil, 0,112124 ± 27,869296 i, Fehler unter 10⁻²⁴ |
| Eindeutigkeit | **nicht berührt.** In diesem Beispiel ist das Gleichgewicht sogar eindeutig |
| Schon bekannt? | Für Tudors Gruppenmodell **nichts gefunden**. Das Phänomen selbst ist seit 1991/92 bekannt, bei stetigem Alter (Abschnitt 6) |

**Status:** Abschnitt 4 des Protokolls verlangt exakte Parameter und einen strengen Nachweis, bestätigt von zwei unabhängig geschriebenen Programmen.
Mit `code/pr-282/tudor3_exact.py` (Routh-Schema, laut `pr-282.md`) und `code/tudor-1985/rigorous.py` (Eigenwertkreise) ist das nach meiner Prüfung erfüllt.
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
| Lebenslange Immunität ε_i = 0, und γ_i > θ_i | Theorem 3.8, S. 142 | γ_i = 100, θ_i = 0, ja |
| S(A) > 0 | S. 139, 143 | ja |

**Bedeutung von S(A):** A ist die Linearisierung der I-Gleichungen am Gleichgewicht ohne Infektion, S(A) der größte Realteil ihrer Eigenwerte (S. 139). S(A) > 0 heißt:
Eine eingeschleppte Infektion breitet sich aus, wie R0 > 1.

**Wortlaut (S. 143):** „Based on numerous numerical calculations, we conjecture that in the case S(A) > 0 the interior equilibrium point is unique and an asymptotic
stability region for this equilibrium point is B − M.“ B ist die Menge aller zulässigen Zustände, M die Menge mit allen I_i = 0. Der Satz davor beschränkt das auf SIR mit γ_i > θ_i.

**Drei Randpunkte zu den Voraussetzungen:**
- **Nullen.** Tudor verlangt nirgends ausdrücklich positive Raten. Seine Masernwerte für μ_i und λ_ij sind aber alle positiv. Der Einwand „entartet“ ist durch das zweite Beispiel erledigt.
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

| | Beispiel aus `pr-282.md` | Zweites Beispiel, alle Werte positiv | Kontrolle γ = 40 |
|---|---|---|---|
| Parameter | wie oben | N = (1; 0,99; 0,98), ρ = (3; 3; 0), μ = (1/50; 1/33; 297/98), θ_i = φ = 1/100, γ_i = 100, λ_i1 = λ_i2 = 1, λ_i3 ≈ 4586, 4540, 4494 (exakt in der Ausgabe) | wie Beispiel 1, λ_i3 = 105823817/65961 |
| S(A) ≥ | 4440 | 4307 | 1564 |
| S | 3/11, 9/121, 27/1331 | 0,27106; 0,07440; 0,02042 | 3/11, 9/121, 27/1331 |
| I | 24/1133, 8208/1283689, 2562408/1454419637 | 0,02105; 0,00640; 0,00177 | 0,05074; 0,01738; 0,00499 |
| führendes Paar | **0,112124 ± 27,869296 i** | **0,097916 ± 27,871795 i** | −0,522289 ± 17,569550 i |
| Eigenwerte mit positivem Realteil | **2 von 6** | **2 von 6** | 0 |

Beide Zahlen aus `pr-282.md` (Eigenwert 0,112 ± 27,87 i, stabil bei γ = 40) sind damit bestätigt. Weil alle übrigen Eigenwerte negativen Realteil haben und kein Realteil null ist,
bleibt die Instabilität bei jeder genügend kleinen Änderung der Werte bestehen. Es ist also kein Sonderfall auf Messers Schneide.

**Mehr als „nicht stabil“ [E, Standardsatz über stabile Mannigfaltigkeiten]:** Die Startzustände, die ins Gleichgewicht laufen, bilden eine Menge vom Maß null. Fast alle Verläufe aus B − M laufen also **nicht** hinein.
Die Vermutung scheitert damit auch in der schwächeren Lesart „zieht alles an, muss aber nicht stabil sein“.

**Im ersten Beispiel ist das Gleichgewicht eindeutig [E]:** Mit J = λ I_3 und q = 3/(3 + J) ist S_i = q^i, und die Bedingung lautet 1 = (λ/103)·(q³ + (3/103) q² + (3/103)² q).
Die rechte Seite wächst mit q, es gibt also nur eine Lösung. Auch das Gleichgewicht ohne Infektion ist instabil. Fast jeder Verlauf pendelt sich dort also auf **gar kein** festes Niveau ein.

## 4. Simulation (Hinweis, kein Beleg)

`code/tudor-1985/simulate.py`, Gleitkomma, Ausgabe in `results/simulate.txt`, Bild in `results/verlaeufe.png`.
- **Positivkontrolle an Tudors Masernwerten (S. 144–145), ohne Impfung:** S = 0,713; 0,206; 0,052 (Tudor: 0,7; 0,2; 0,05) und 1 753 324 Fälle im Jahr (Tudor: 1 755 000). Mein Modell ist also seines.
  Mit Impfung θ_i = 2,1·10⁻⁴ komme ich auf 167 840 statt 183 580, das sind 9 % weniger. Den Grund kenne ich nicht. Das Beispiel hat θ = 0 und ist davon nicht betroffen.
  Bei seinen Masernwerten ist das Gleichgewicht in der Rechnung **stabil**, mit und ohne Impfung. Seine Erwartung aus Rechnungen ist also verständlich.
- **Beispiel 1:** Fünf sehr verschiedene Starts (0,1 % neben dem Gleichgewicht, fast ohne Infektion, viele Infizierte, fast alle immun, Infektion nur in Gruppe 1) laufen alle in **dieselbe Dauerwelle**: Periode 0,242,
  I_3 zwischen 0,026 % und 0,600 %, Gleichgewicht bei 0,176 %. Beispiel 2 ebenso (Periode 0,240).
- **Kontrolle γ = 40:** Alle fünf Starts laufen ins Gleichgewicht.

**Wie wirklichkeitsnah ist das? [E]** Die mittlere Lebensdauer ist 1. Bei 70 Jahren dauert die Ansteckungszeit rund 8 Monate, die Welle rund 17 Jahre, und anstecken können nur Menschen im letzten Lebensabschnitt.
Es ist ein mathematisches Gegenbeispiel, keine Aussage über Masern.

## 5. Was widerlegt ist und was nicht

**Widerlegt:**
- „Bei S(A) > 0, ε_i = 0 und γ_i > θ_i zieht das innere Gleichgewicht alles aus B − M an“, schon für n = 3, auch wenn alle Kontakte und Sterberaten positiv sind.

**Nicht widerlegt oder nicht entschieden:**
- **Die Eindeutigkeit.** Aus dem Beispiel folgt dazu nichts.
- **Die ganze Vermutung für n = 2.** Nicht untersucht.
- **Tudors eigene Kontaktform aus Abschnitt IV** (λ_ij = b_i·a_j mit gekoppelten b und a). Das Beispiel hat sie nicht. Ob die Aussage dort gilt, ist offen.
- **Realistische Kinderkrankheiten.** Bei seinen Masernwerten ist das Gleichgewicht in der Rechnung stabil.
- **Tudors bewiesene Sätze.** Theorem 3.7 (S(A) < 0) und die Existenz in Theorem 3.8 widersprechen dem Beispiel nicht. Zur Lücke in Theorem 3.8, wenn eine Gruppe nie angesteckt wird, siehe `pr-282.md`.
- **Dass Dauerwellen bewiesen sind.** Bewiesen ist nur, dass fast kein Verlauf ins Gleichgewicht läuft. Die Welle selbst ist simuliert.

## 6. Literatur: schon widerlegt oder bekannt?

**Ergebnis:** Eine Arbeit, die Tudors Vermutung nennt, beweist oder widerlegt, habe ich nicht gefunden, ebenso kein instabiles Beispiel in einem SIR-Modell mit **endlich vielen** Altersgruppen.
**Das Phänomen ist bekannt**, bei stetigem Alter, seit 1991/92. Seitdem war zu erwarten, dass die Vermutung wenigstens bei sehr vielen schmalen Gruppen scheitert [E].

| Arbeit | Lesestand | Was sie sagt |
|---|---|---|
| **Andreasen 1992**, Tekster fra IMFUFA 233, Roskilde (Vorabfassung zu 1995) | **[V]**, S. 1–6 und 35–46, Rechenteil S. 37–42 nur überflogen | SIR, stetiges Alter, trennbare Kontakte. „If disease susceptibility decreases with age, the eigenvalues with large imaginary part may have positive real part and numerical simulations suggest that a stable limit cycle appears through a Hopf-bifurcation.“ Näherungsrechnung und Simulation, kein strenger Beweis. **Führt Tudor 1985 in der Literaturliste der ersten Arbeit**, die Vermutung nennt er auf den gelesenen Seiten nicht. S. 46: Bei zwei Altersklassen sei der entscheidende Term „too messy to allow for analysis“ |
| Thieme 1991, 10.1007/978-3-642-45692-3_10 | nach Andreasen, S. 3 und 36 [V], und nach dem Referat im Neuheitsbericht, Abschnitt 3 | „high disease levels can lead to instability“, bei Ansteckungsfähigkeit, die auf eine Altersklasse gebündelt ist, und gleicher Empfänglichkeit in jedem Alter. **Das ist die Bauart unseres Beispiels**, dort bei stetigem Alter |
| Hethcote 2000, SIAM Review 42, 599–653 | [S] | nennt Instabilität bei SIR mit Alter als bekannt. Behandelt auch Altersgruppen und zitiert Tudor |
| **Zhou, Wang, Xiao, Li 2019**, 10.1016/j.mbs.2018.12.003 | [A], Einleitung [S] | SIR mit diskreten Altersgruppen. Global stabil bei R0 > 1 nur „under a sufficient condition“. Laut Auszug nennen sie die globale Stabilität bei Altersgruppen in Empfänglichen **und** Infizierten noch „an open problem“. Also kannten sie 2019 offenbar kein Gegenbeispiel [E]. **Die Bedingung selbst konnte ich nicht lesen** |
| Kuniya 2011, 10.1016/j.nonrwa.2011.03.011 | [S] | dasselbe Verfahren wie Tudor (Alter in Gruppen), global stabil unter Zusatzannahmen. Kein Gegenbeispiel im Auszug |
| Kuniya 2018, 10.3390/math6090147 | [S] | führt SIR mit Alter auf vier gewöhnliche Gleichungen zurück und prüft mit Routh-Hurwitz. Laut Auszug **stabil** bei realistischen Werten. Bemerkt, dass Bündelung auf eine Altersklasse destabilisieren kann. **Nächster Kandidat für eine Vorwegnahme, Volltext nicht erreichbar** |
| Kuniya 2019, 10.1016/j.aml.2018.12.010; Kuniya, Inaba 2023, 10.3934/mbe.2023581 | [S] | Hopf-Verzweigung bei stetigem Alter, wenn die Ansteckungsfähigkeit auf ein Alter gebündelt ist |

**Einordnung [E]:** Unser Beispiel überträgt den bekannten Mechanismus (Ansteckung geht von den Älteren aus) auf Tudors Modell mit nur drei Gruppen und macht ihn dort streng.
Als Aussage taugt: „Tudors Vermutung ist in dieser Allgemeinheit falsch, hier ist ein exaktes Beispiel mit drei Gruppen.“ Nicht taugt: „Wir haben entdeckt, dass Altersstruktur das Gleichgewicht destabilisieren kann.“

**Gesucht:**
- Alle 62 zitierenden Arbeiten zu Tudor in Semantic Scholar nach Titel, dazu die dort gespeicherten Zitatstellen (bei 25 Arbeiten vorhanden). Keine erwähnt die Vermutung oder Stabilität mit Infektion bei Tudor.
- Zitierende Arbeiten zu Zhou u. a. 2019, Kuniya 2011, Thieme 1991 und Kuniya 2019 (SIAM) nach Titel. Kein Titel verspricht ein Gegenbeispiel mit Altersgruppen.
- Websuche, alphaXiv, PubMed zu Altersgruppen, Instabilität, Hopf-Verzweigung, Dauerwellen, Gegenbeispiel.

**Nicht erreichbar:** Volltexte von Zhou u. a. 2019, Kuniya 2011 und 2018, Hethcote 2000, Hethcote und Levin 1989 („Periodicity in Epidemiological Models“, zitiert Tudor), Thieme 1991 und Cha 2000. Die meisten Seiten sind in dieser Umgebung
gesperrt. MathSciNet und Google Scholar nicht durchsucht. „Nichts gefunden“ ist kein Beleg für Neuheit.

**Links für den Browser** (laut Suche frei, von mir nicht geöffnet):
- Zhou u. a. 2019: <https://sites.ualberta.ca/~myli/research/ps_files/discrete-age-MBS-2019.pdf>
- Kuniya 2018: <https://www.mdpi.com/2227-7390/6/9/147>
- Hethcote 2000: <https://www.maths.usyd.edu.au/u/marym/populations/hethcote.pdf> (Abschnitte 5 und 6)

## 7. Vorschläge für andere Dateien (nicht geändert)

- `literatur/2026-12-25_alter-sirs-neuheit.md`, Abschnitt 5: „Status behauptet“ beim Tudor-Beispiel nach Entscheidung des Koordinators anpassen, mit Verweis hierher. Andreasen 1992 als gelesen aufnehmen.
- In einem Eintrag gehört dazu: das zweite Beispiel (alle Werte positiv), der Hinweis auf Thieme und Andreasen, und dass Tudors Kontaktform aus Abschnitt IV nicht getroffen ist.

## 8. Nachrechnen

Python 3.13 mit `numpy`, `mpmath`, `scipy`, `matplotlib`, für den zweiten Weg `python-flint` 0.9.0. In `pruefungen/code/tudor-1985/`:

    python3 rigorous.py                         # Sekunden
    python3 simulate.py results/verlaeufe.png   # rund eine Minute
