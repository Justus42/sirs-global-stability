# Altersstruktur: Wie realistisch sind mehrere stabile Niveaus?

25.12.2026, Claude Opus 5.6 (KI), Auftrag 3 zum Thema Altersstruktur. Alles **nur gerechnet** (Gleitkomma), kein Mathematiker hat es gelesen. Eine andere Sitzung desselben KI-Modells hat geprüft (`pruefungen/pr-266.md`), ihre Befunde sind eingearbeitet. Ausnahme ist der Hilfssatz in Abschnitt 3: kurzer Handbeweis, Status **behauptet**. **Keine Empfehlung für echte Programme.**

## Kurz

1. **Milde Unterschiede reichen nach unserer Suche nicht.** Dürfen sich alle vier Raten mit dem Alter ändern, hat das mildeste gefundene Beispiel mit mehreren Niveaus etwa **40-fache** Unterschiede in jeder Rate. Die Raten steigen und fallen dort in einer bestimmten Reihenfolge.
2. **Malaria mit veröffentlichten Raten: keine Spur davon.** Es gibt nur ein Niveau, und auch stark übertriebene Altersunterschiede ändern das nicht.
3. **Ganz ausschließen lässt es sich für Malaria nicht allein über die Größe der Raten.** Bei weit gefassten Spannen gibt es einen konstruierten Altersverlauf mit zwei stabilen Niveaus. Er verlangt mehrere Sprünge im Abstand weniger Monate und verschwindet, wenn man sie über einige Monate verwischt.
4. **Atemwegsinfekte:** Dauert die Infektion in jedem Alter im Mittel höchstens 2 Wochen und der Schutz mindestens 6 Monate, gibt es im Modell mit trennbaren Kontakten höchstens ein Niveau, bei dem sich Empfängliche in jedem Alter seltener als rund 13-mal im Jahr anstecken würden. Das folgt aus dem Hilfssatz (Status behauptet).
5. **Befristete Maßnahme:** In den konstruierten Beispielen ja, sie kann dauerhaft auf das niedrige Niveau führen, wenn sie stark und lang genug ist. Mit den veröffentlichten Malariaraten kehrt in diesem Modell das alte Niveau zurück. Über echte Programme sagt das nichts.

## 1. Modell und Maß

Menschen werden empfänglich geboren, stecken sich im Alter a mit Rate J·b(a) an, genesen mit g(a) und verlieren den Schutz mit w(a). h(a) ist die Ansteckungskraft. Φ(J) = (1/J)·∫ h·i·(Überleben) da. Mehrere Gleichgewichte bei passender Übertragungsstärke gibt es genau dann, wenn Φ irgendwo **steigt**. Mit Mücken ist es eher schwerer: Auch dort muss Φ steigen, und zwar stärker. Gerechnet ist deshalb direkte Übertragung, der günstigste Fall für mehrere Niveaus.

Maß für den Abstand: R = [d ln Φ / d ln J] / [1 − Φ(J)/Φ(0)]. R nahe −1 heißt weit weg, R > 0 heißt mehrere Niveaus möglich.

Kontrollen: Das Programm stimmt mit einem getrennten Differentialgleichungslöser überein und findet die drei Niveaus aus dem Hinweis des Begleitchats (0,5235, 2,3218, 23,291).

## 2. Wie mild geht es?

Verhältnis größter zu kleinster Wert über das Alter, für jede veränderliche Rate gleich begrenzt. Die Zahl ist der kleinste Wert, bei dem eine Suche noch mehrere Niveaus fand.

| Was sich mit dem Alter ändert | kleinstes gefundenes Verhältnis |
|---|---|
| Empfänglichkeit, Genesung, Schutzverlust, Ansteckungskraft | **rund 41** (drei Suchläufe mit verschiedenen Starts und bis 11 Stufen) |
| ohne Schutzverlust | rund 180 |
| ohne Ansteckungskraft | rund 310 |
| ohne Empfänglichkeit | rund 740 (Suche des Prüfers, unsere fand 770) |
| nur Empfänglichkeit und Ansteckungskraft | rund 36.000 |
| alle vier, aber jede nur steigend oder nur fallend | rund 1.200 (Empfänglichkeit, Genesung und Schutzverlust fallen, Ansteckungskraft steigt) |

- Das sind Werte aus einer Suche, **keine bewiesenen Grenzen**. Es könnte mildere Beispiele geben.
- Bei den nur steigenden oder nur fallenden Raten wurden acht der sechzehn Richtungen gezielt geprüft (Ansteckungskraft steigend). Nur eine führte zum Ziel. Die übrigen acht sind offen.
- Bei 41 ist der Effekt gerade null. Ein Beispiel mit 100-fachen Unterschieden hat zwei stabile Niveaus für R0 zwischen 1,84 und 2,22. Auf 60 Lebensjahre gerechnet dauern Infektionen dort in manchen Altersstufen aber rund 70 Jahre.
- Passt zu Auftrag 2 (PR 261, behauptet): Bei g ≤ 2w gibt es immer nur ein Niveau, bei konstantem g > 2w sind mehrere möglich. Unsere Zahl dazu: Die gefundenen Beispiele haben riesige Unterschiede in Empfänglichkeit und Ansteckungskraft.

## 3. Hilfssatz für kurze Infektionen (behauptet)

**Gilt mit einer festen Zahl c > 0 in jedem Alter g ≥ (1+c)·w + (1+1/c)·J·b, dann ist Φ an der Stelle J nicht steigend.** Mit dem besten c = √(J·max b / max w) genügt √(min g) ≥ √(max w) + √(J·max b) (Randfall max w = 0: siehe unten). h und die Sterblichkeit dürfen beliebig sein.

*Beweis.* λ = J·b, N = −J·∂s/∂J, Z = i − J·∂i/∂J. Ableiten der Kohortengleichungen gibt

    N' = −(λ+w) N − w Z + λ s + w i,     Z' = λ N − g Z,     N = Z = 0 bei a = 0.

Mit U = cN − Z, also N = (U+Z)/c, wird daraus

    U' = (B/c)(U+Z) + (cw − g) U + c(λs + wi),     Z' = (λ/c)(U+Z) − g Z,     B = c g − c(1+c) w − (1+c) λ.

Nach Voraussetzung ist B ≥ 0. Das System ist linear mit nichtnegativen Kopplungen und Zuflüssen, also U, Z ≥ 0. Wegen J²Φ'(J) = −∫ h·Z·(Überleben) da folgt Φ' ≤ 0. ∎

*Randfall max w = 0* (lebenslanger Schutz, J·max b > 0). Dann gibt es kein bestes endliches c, die Bedingung lautet min g ≥ J·max b. Für jedes J' < J ist dann min g > J'·max b, also gilt g ≥ (1+1/c)·J'·b für ein genügend großes c. Damit ist Φ'(J') ≤ 0 für alle J' < J, und weil Φ' stetig ist, auch Φ'(J) ≤ 0.

*Streng fallend.* Die Bedingung wird für kleinere J nur leichter. Gilt sie mit einem c > 0 und ist Φ(J) > 0, dann ist sogar Φ'(J) < 0: Sei τ₀ das größte Alter mit ∫b = 0 über [0, τ₀]. Aus den Gleichungen folgt U' ≥ −g·U + c·λ·s und Z' ≥ (λ/c)·U − g·Z, und s ist immer positiv. Für jedes a > τ₀ ist ∫λ über [τ₀, a] positiv, also zuerst U(a) > 0 und dann, weil U auf (τ₀, a] positiv ist, auch Z(a) > 0. Bis τ₀ ist niemand infiziert. Wegen Φ(J) > 0 ist deshalb h·(Überleben) oberhalb von τ₀ auf einer Menge positiven Maßes positiv, und das Integral über h·Z·(Überleben) ist positiv. Ob Φ(J) > 0 ist, hängt nicht von J > 0 ab, und gibt es ein Gleichgewicht mit Infektion, so ist es erfüllt. Im Randfall max w = 0 fällt Φ streng auf (0, J) und wegen der Stetigkeit auch auf (0, J].

Daraus folgt: **Ist min g ≥ max w** (Genesung in jedem Alter mindestens so schnell wie der schnellste Schutzverlust), **gibt es höchstens ein Gleichgewicht mit J·max b ≤ (√min g − √max w)²**. Ohne min g ≥ max w ist das falsch: Setzt man im Malariabeispiel aus Abschnitt 4 den Schutzverlust in der vierten Altersstufe auf 40 statt 4 im Jahr, liegen drei Gleichgewichte unter der so berechneten Zahl (Gegenbeispiel des Prüfers). 3.000 Zufallsfälle am Rand der Bedingung verletzten die Aussage nicht (`lemma_test.py`).

**Zahlen dazu.** Mittlere Ausscheidung: Influenza 4,8 Tage bei Freiwilligen ([Carrat 2008](https://doi.org/10.1093/aje/kwm375), nur Abstract), RSV 4,5 Tage ([Okiro 2010](https://doi.org/10.1186/1471-2334-10-15), nur Abstract) oder 11,2 Tage ([Munywoki 2015](https://doi.org/10.1017/S0950268814001393), nur Abstract). Schutz: Bei saisonalen Coronaviren waren Zweitinfektionen nach 12 Monaten häufig ([Edridge 2020](https://doi.org/10.1038/s41591-020-1083-1), nur Abstract). Mit höchstens 14 Tagen Infektion und mindestens 6 Monaten Schutz ist die Grenze (√26,1 − √2)² ≈ 13,6 Ansteckungen pro Jahr und empfänglicher Person.

- **Beides sind unsere Annahmen für jedes Alter.** Die Quellen nennen Mittelwerte über alle Untersuchten. Carrat schreibt, dass Daten zu Kindern und Älteren fehlen, und bei Munywoki hängt die Dauer stark vom Alter ab.
- **Über Niveaus oberhalb der Grenze sagt der Hilfssatz nichts, und sie sind nicht abwegig:** Am Rand der Annahmen (14 Tage, 6 Monate, kein Altersunterschied) liegt schon das normale Niveau ab R0 ≈ 8,3 darüber. Bei kürzerer Infektion ist mehr Luft, 4,8 Tage ergeben eine Grenze von rund 53.

## 4. Malaria

**Veröffentlichte Raten** (Djaoue u. a., arXiv 2603.15201, Tabelle 1, dort teils selbst Annahmen, etwa Schutzdauer und Altersverlauf der Empfänglichkeit): Infektionsdauer 2 Jahre bei Geburt, fallend auf gut 2 Monate, Schutz 1 bis 5 Jahre. Zusätzliche Todesfälle durch Malaria sind weggelassen, laut Prüfer ändern sie das Ergebnis nicht. Ergebnis: R höchstens −0,97. Nimmt man alle Altersunterschiede in der dritten oder fünften Potenz, bleibt es dabei. Ebenso mit den aus Daten aus Ghana geschätzten Dauern nach Alter, 70 bis 179 Tage im besten Modell. Sie gelten für einzelne Parasitenstämme, nicht für die ganze Infektion eines Menschen ([Bretscher 2015](https://doi.org/10.1186/s12936-015-0813-1), Volltext).

**Jeder Altersverlauf innerhalb weiter Spannen.** Die Spannen haben wir gesetzt, angelehnt an die Tabelle und Bretscher:

| Spannen | mehrere Niveaus gefunden? |
|---|---|
| eng: Infektion 2 Monate bis 2 Jahre, Schutz 1 bis 5 Jahre, Ansteckungskraft 10-fach, bis 10 Ansteckungen im Jahr | nein, erst wenn jede Spanne nach beiden Seiten 1,4-fach geweitet wird |
| weit: Infektion 1 Monat bis 2 Jahre, Schutz 3 Monate bis 20 Jahre, Ansteckungskraft 20-fach | **ja**, im gezeigten Beispiel für R0 zwischen 2,13 und 2,17. Der Prüfer fand eines mit 2,21 bis 2,33 |
| weit, aber Übergänge über Monate verwischt (Streuung 3 oder 6 Monate) | nein. Bei 6 Monaten erst mit 2-facher Weitung (1,4-fach noch nicht) |

Die Spanne von 10 Ansteckungen im Jahr gilt nur ungefähr am Umkehrpunkt. Auf dem oberen Niveau des Beispiels sind es bis zu 20. Bretschers bestes Modell schätzt sogar 13 bis 75 neue Infektionen je Person und Jahr. Mit 75 statt 10 bleibt es laut Prüfer bei engen Spannen beim Nein, bei weiten wird der Effekt stärker.

Der gefundene Verlauf: Rund ein Jahr lang wird schnell genesen, dann etwa fünf Monate lang bei starker Ansteckung kaum. Darauf folgen fünf Monate, in denen nur Genesene ihren Schutz verlieren, dann acht Monate schneller Genesung. Erst danach sind Infizierte stark ansteckend. Für eine solche Abfolge kennen wir keinen medizinischen Grund. Verwischt man genau dieses Beispiel mit einer Streuung von gut einem Monat, ist der Effekt weg.

**Einordnung zu Griffin 2016** ([Malaria Journal 15:389](https://doi.org/10.1186/s12936-016-1437-9), Volltext ohne Zusatzdateien). Griffin rechnet mit zwei an Daten angepassten Modellen mit Alter und erworbener Immunität.
- Das Bild ist zum Teil dasselbe: Knapp über R0 = 1 beginnt es normal, weiter oben kann es zwei stabile Niveaus geben. Bei Griffin kann der obere Zustand aber auch bei R0 unter 1 bestehen bleiben, in unserem Modell nicht.
- Das Ergebnis passt zu unserem: Mit den besten Werten kommt das nicht vor. Werden höchstens 80 % der Erkrankten behandelt, gibt es in einem der beiden Modelle mit über 99 % Wahrscheinlichkeit nur ein Niveau. Für das andere gibt es keine solche Wahrscheinlichkeit, dort zeigte keine der 14 Varianten zwei Niveaus. Über 80 % Behandlung wird es laut Griffin unsicherer: Dass die Infektion auch bei R0 unter 1 bestehen bleiben kann, hat bei 90, 95 und 100 % Behandlung eine Wahrscheinlichkeit von 1, 4 und 13 %.
- Der Mechanismus ist ein anderer: Bei Griffin geht es darum, ob Immune insgesamt mehr oder weniger anstecken. Bei uns gibt es diese Wirkung nicht, nur das Alter zählt. Unser Ergebnis stützt Griffins Schluss also nicht unabhängig für echte Malaria, es widerspricht ihm nur nicht.
- Unser Modell kennt keine Mehrfachinfektionen, keine Teilimmunität und keine Behandlung. Für echte Malaria ist Griffins Modell das bessere.

**Atemwegsinfekte, gleiche Suche:** enge Spannen (Infektion 2 bis 20 Tage, Schutz 6 Monate bis 10 Jahre, Ansteckungskraft 10-fach) erst bei 3,4-facher Weitung, sehr weite Spannen (Infektion 1 bis 40 Tage, Schutz 2 Monate bis 33 Jahre, Ansteckungskraft 50-fach, bis 50 Ansteckungen im Jahr) ab 1,4-facher.

## 5. Befristete Maßnahme

**Keine Aussage über echte Programme.** Simulation: Start auf dem oberen Niveau, Übertragung für D Jahre um c gesenkt, dann alles wie vorher, danach mehrere hundert Jahre weitergerechnet.

| Beispiel | Niveaus (J) | bleibt danach unten | springt zurück |
|---|---|---|---|
| weite Malariaspannen, R0 = 2,148 | 0,59 und 1,99 | −10 % für 20 Jahre, −20 % für 10, −40 % für 5 | −10 % für 10, −20 % für 5, −40 % für 2 |
| Spannen zweifach geweitet, R0 = 1,9 | 0,13 und 4,92 | −30 % für 20 Jahre, −50 % für 10 | −20 % für 40, −30 % für 10, −50 % für 5 |
| 100-fache Unterschiede, R0 = 2,0 | 0,30 und 3,62 | −40 % für 60 Jahre | −20 % für 60, −40 % für 20 |
| **veröffentlichte Malariaraten, R0 = 5** | **nur 1,50** | **nie** | −30 % und −70 %, je 5 und 20 Jahre |

- Beide äußeren Niveaus hielten einem Stoß von 5 % stand. Dauerwellen traten in diesen Beispielen nicht auf, gezielt gesucht haben wir sie nicht.
- Im ersten Beispiel muss R0 in einem Fenster von nur 2 % Breite liegen (im Beispiel des Prüfers rund 5 %). Schon kleine Änderungen der Übertragung heben den Effekt auf.
- Das Modell hat keine Jahreszeiten, keinen Zufall und keine Einschleppung.

## 6. Grenzen

- Die Suche ist örtlich und kann mildere Beispiele übersehen. „Nicht gefunden“ ist kein Beweis.
- Trennbare Kontakte sind vorausgesetzt. Echte Kontakte (Kinder treffen vor allem Kinder) sind nicht gerechnet.
- Die Spannen sind keine systematische Auswertung der Literatur. Für die Dauer des Schutzes bei Malaria fehlt uns eine Messung, die Werte stammen aus Modellannahmen.
- Bekessy u. a. 1976 (laut Abstract steigt die Genesungsrate mit der Immunität bis zu 10-fach) lag nicht im Volltext vor.

## 7. Vorschlag für das Projekt

Für Lean und einen Eintrag trägt die mathematische Aussage, nicht die praktische. Ein Eintrag sollte offen sagen, dass die Beispiele konstruiert sind und wir bei veröffentlichten Malariaraten nur ein Niveau fanden. Ein weiterer Ausbau des Realismus lohnt nach diesem Stand nicht. Der Hilfssatz ist kurz und könnte als positive Ergänzung zu Auftrag 2 dienen, nach Gegenlesen.

## Dateien

`code/`: `kohorte.py` (Kern), `test_kohorte.py`, `lemma_test.py` (Kontrollen), `suche.py` (Suchverfahren), `fortsetzung.py`, `pulse_start.py`, `monoton2.py`, `monoton3.py` (Abschnitt 2), `weiten.py`, `glatt_suche.py`, `glaetten.py`, `malaria_tabelle.py`, `beispiele.py`, `fenster.py` (Abschnitt 4), `massnahme.py` (Abschnitt 5), `zufall.py` (siehe `versuche/altersstruktur-realismus.md`). Ausgaben in `code/ergebnisse/`. Benötigt numpy, scipy, jax, numba.
