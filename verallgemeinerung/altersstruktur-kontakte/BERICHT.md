# Wellen mit gemessenen Kontakten: Kommt das bei RSV oder Keuchhusten vor?

25.12.2026, Claude Opus 5.6 (KI). Erkundung, eine Runde. Alles **nur gerechnet** (Gleitkomma), Status **vermutet**. Kein Mathematiker hat es gelesen. Eine andere Sitzung hat gegengelesen und Fehler gefunden. Diese Fassung ist danach korrigiert (Abschnitt 7) und noch nicht wieder geprüft. Alle Aussagen gelten nur für die Modelle. **Keine Empfehlung für echte Programme.**

## Kurz

1. **Mit den gemessenen Kontakten allein: nein, solange Infektion und Schutz mit fester Rate enden.** In 1.600 Zufallsfällen ohne Auffrischung (gemessene oder daraus abgeleitete Kontakte, veröffentlichte und weiter gefasste Raten) war das Gleichgewicht nie instabil. Auch eine gezielte Suche nach dem ungünstigsten Fall fand nichts. Jeder Kontakt überträgt dabei gleich gut, nur bei RSV ab 2 Jahren schwächer. **Feste Rate** heißt: Manche verlieren den Schutz sofort, andere erst nach sehr langer Zeit. Ist die Dauer gleichmäßiger, wird es enger: Ein Keuchhusten-Fall kippt dann hauchdünn (+0,001 pro Jahr), mit Einjahresklassen aber nicht.
2. **Bei RSV hängt alles daran, wie gleichmäßig der Schutz endet.** Endet er mit fester Rate, klingen Schwingungen rasch ab, das Gleichgewicht ist weit von der Instabilität entfernt. Verlieren ihn alle nach ähnlich langer Zeit (im Modell ab 7 Stufen, Streuung höchstens 38 % des Mittels), ist es **instabil**. Das gilt für einen gerechneten Fall. Welche Verteilung echt ist, haben wir nicht nachgeschlagen. Der Schutz ist in diesen Modellen auch gar nicht lang: Entweder hält er rund ein halbes Jahr, oder er ist lebenslang, aber unvollständig.
3. **Keuchhusten: gedämpft, aber langsam.** Eine Störung schwingt mit Abständen von meist 2 bis 6 Jahren nach und verliert je Schwingung im Mittel ein Drittel. Von selbst dauerhaft wird daraus im Modell nichts.
4. **Eine Ausnahme mit anderer Ursache.** Nimmt man an, dass Kontakt mit dem Erreger nachlassenden Schutz wieder auffrischt, gibt es instabile Fälle, mit gemessenen Kontakten bei R0 zwischen etwa 2 und 5. Sie liegen nicht nur am Rand: Auch die besten veröffentlichten Schätzwerte für Dauer und Auffrischung sind mit den deutschen Kontakten bei R0 2 bis 2,4 knapp instabil. Bei R0 12 bis 19, das zu diesem Modell veröffentlicht ist, war es mit gemessenen Kontakten stabil. Mischen sich alle gleich, wie dort angenommen, ist es am Rand der Spannen auch bei R0 12 und 16 instabil. Die gemessenen Kontakte dämpfen hier also. Dass Auffrischung Wellen erzeugt, ist bekannt.
5. **Bei Keuchhusten ist das „Nein“ nicht robust.** Was wir nicht wissen: ob Menschen bei *gleich vielen* Kontakten je nach Alter verschieden empfänglich oder ansteckend sind. Kommen solche Unterschiede zu den gemessenen Kontakten hinzu, können im Modell schon kleine genügen: Bei veröffentlichtem R0 (1,98 bis 2,43) und sehr langem Schutz (130 Jahre) kippten einzelne, eigens gesuchte Altersverläufe ab dem **1,5-fachen**, mit den deutschen Kontakten sehr knapp schon ab dem **1,2- bis 1,3-fachen**. Eine Untergrenze kennen wir nicht. In einem schlichten Beispiel (Kinder unter 2 Jahren empfänglicher, 2- bis 3-Jährige um denselben Faktor ansteckender) braucht es mehr: rund das 1,7-fache bei R0 2,43. Glättet man dort (2-fach) die scharfen Altersgrenzen über 3 Jahre, ist es wieder stabil, mit den Matrizen nach Mistry ebenfalls. Bei RSV mit fester Verlustrate fand die Suche auch bei 30-fachen Unterschieden nichts. Ob Keuchhusten solche Unterschiede hat, haben wir nicht nachgeschlagen.

![Dämpfung in allen Zufallsfällen](daempfung.png)

Jeder Punkt ist ein Fall. Fälle ohne gefundene Schwingung fehlen im Bild, dort ist nur nachgezählt, dass nichts anwächst.

## 1. Drei Dinge, die man nicht verwechseln darf

| | Was es heißt | Was wir dazu sagen |
|---|---|---|
| **Gleichgewicht instabil** | Schon eine winzige Störung wächst, ohne Anstoß von außen | gerechnet mit Eigenwerten (Abschnitte 3 bis 5) |
| **Welle nur simuliert** | Eine große Welle läuft weiter, das Gleichgewicht kann trotzdem stabil sein | einzelne lange Simulationen (Abschnitt 4) |
| **Welle durch Jahreszeiten** | Die Übertragung schwankt übers Jahr und treibt die Welle an | hier **nicht** gerechnet. Die meisten veröffentlichten Wellen zu RSV und Keuchhusten sind von dieser Art (Abschnitt 6) |

## 2. Modell, Kontakte, Raten

Jeder Jahrgang wird mit seinem genauen Alter verfolgt (85 Altersklassen für die Kontakte, 0 bis 84). Wer sich ansteckt, wird immun und verliert den Schutz wieder. Die Kontakte sind **nicht trennbar**. Übertragung je Kontakt ist überall gleich, außer wo unten anders angegeben. Impfung, Jahreszeiten, Zufall und Todesfälle durch die Krankheit fehlen.

**Kontakte.** Je Fall zufällig gewählt:
- **POLYMOD**, Tagebücher aus acht europäischen Ländern ([Mossong 2008](https://doi.org/10.1371/journal.pmed.0050074), Rohdaten [Zenodo 3874557](https://doi.org/10.5281/zenodo.3874557)): 7.225 Teilnehmer mit Altersangabe. Drei Fassungen: alle Kontakte, nur Berührungen, einzelne Länder (DE, LU, GB, FI, IT). Die Messunsicherheit ist eingerechnet, indem die Teilnehmer jedes Mal neu gezogen werden. Die Bevölkerung ist für alle Länder zusammen aus sechs der acht Länder gemittelt.
- **Mistry u. a.** ([2021](https://doi.org/10.1038/s41467-020-20544-y), Daten [Zenodo 4287574](https://doi.org/10.5281/zenodo.4287574)): 34 Länder, Jahrgang für Jahrgang. Das sind **keine Messungen**, sondern Matrizen aus Zensus- und Befragungsdaten.

**Raten.** Jede Zahl ist an der genannten Stelle nachgelesen, wo nicht anders vermerkt:

| Satz | Spannen | Quelle |
|---|---|---|
| **RSV, voller Schutz für kurze Zeit** (SEIRS) | Latenz 2–6 Tage, ansteckend 7–12 Tage, Schutz 148–230 Tage, ab 2 Jahren Empfänglichkeit und Ansteckungskraft je 0,5–0,8. R0 1,2–3 | [Moore 2014](https://doi.org/10.1371/journal.pone.0100422). R0 1,2–1,9 aus [White 2007](https://doi.org/10.1016/j.mbs.2006.08.018) (dortige Modelle 3, 5 und 7), nach oben von uns erweitert |
| **RSV, lebenslanger Teilschutz** | mütterlicher Schutz 12–20 Wochen, ansteckend 10, 7 und 5 Tage (±30 %), Empfänglichkeit nach der 1., 2., 3. Infektion 0,6–0,9, 0,45–0,75, 0,25–0,55, Ansteckungskraft 0,5–1 und 0,25–1, R0 6–12 | [Pitzer 2015](https://doi.org/10.1371/journal.ppat.1004591): 16 Wochen, 10/7/5 Tage, 0,76/0,6/0,4, 0,75/0,51, R0 8,9–9,2. White 2007: R0 rund 9,3. Die Spannen darum sind **unsere Wahl** |
| **Keuchhusten, nachlassender Schutz** | Latenz 8 Tage (±30 %), ansteckend 15–29 Tage, Schutz 7–192 Jahre, Zweitinfektionen 0,5- bis 1-mal so ansteckend, R0 1,98–19 | [Wearing und Rohani 2009](https://doi.org/10.1371/journal.ppat.1000647): 8 und 15 Tage, Schutz mindestens 30, am besten 60–100 Jahre, ansteckende Zeit dort in 4 Stufen, Schutz auch mit 2 Stufen getestet, 7–20 Jahre dort aus einer Übersicht zitiert. [Lavine 2013](https://doi.org/10.1371/journal.pone.0072086): 2,8–4,2 Wochen, bis 192 Jahre (Schutz ohne Auffrischung dort in 2 Stufen), R0 bis 19. [Brett 2026](https://doi.org/10.1371/journal.pcbi.1014538): R0 1,98–2,52. ±30 % und 0,5–1 sind unsere Wahl |
| **Keuchhusten, Schutz wird aufgefrischt** | ansteckend 2,8–4,2 Wochen, Schutz 17–66 Jahre, Auffrischung 0,66- bis 69-mal so leicht wie Ansteckung, R0 1,98–19 | Lavine 2013, dort R0 **12–19**. Der untere Teil des R0 stammt aus Brett 2026, einem Modell **ohne** Auffrischung |
| **Weit gefasst** (SIRS) | ansteckend 2–40 Tage, Schutz 0,3–200 Jahre, R0 1,05–20 | keine Krankheit, unsere Wahl |

Innerhalb der Spannen ist unabhängig gewürfelt. Das deckt auch Kombinationen ab, die zusammen nicht zu Daten passen. Es ist **keine** Wahrscheinlichkeitsaussage über echte Krankheiten. Alle Dauern enden hier mit fester Rate (eine Stufe). Was mehr Stufen ändern, steht am Ende von Abschnitt 3.

## 3. Zufallssuche: 2.000 Fälle, keiner instabil

| Satz, je 400 Fälle | instabil | Abstand der Schwingungen | Verlust je Schwingung | kleinste Dämpfung |
|---|---|---|---|---|
| RSV, voller Schutz | 0 | 0,6 bis 1,7 Jahre | 76 bis 89 % | 1,02 pro Jahr |
| RSV, Teilschutz | 0 | 1,7 bis 4,5 Jahre (75 Fälle) | 21 bis 100 % | 0,11 |
| Keuchhusten | 0 | 1,9 bis 6,3 Jahre (332 Fälle) | 15 bis 57 % | 0,014 |
| Keuchhusten, Auffrischung | 0 | 2,0 bis 6,3 Jahre (262 Fälle) | 8 bis 40 % | 0,0014 |
| weit gefasst | 0 | 0,4 bis 12,6 Jahre (367 Fälle) | 12 bis 95 % | 0,005 |

Spannen: mittlere 90 % der Fälle, in denen eine Schwingung gefunden wurde. In jedem Fall ist zusätzlich gezählt, ob irgendein Eigenwert rechts der Null liegt (Argumentprinzip). 62 Zählungen waren zuerst unsauber und wurden mit längerem Weg wiederholt, danach waren alle 2.000 sauber.

Langsames Abklingen heißt: Jede Störung von außen und jeder Zufall kann solche Schwingungen immer wieder anstoßen. Das ist für Keuchhusten bekannt (Abschnitt 6) und etwas anderes als eine Welle, die sich selbst erhält.

**Gezielte Suche** nach der kleinsten Dämpfung innerhalb der Spannen, vier feste Matrizen (`code/worst.py`, örtliche Suche):

| Satz | POLYMOD | nur Berührungen | Großbritannien (Mistry) | Japan (Mistry) |
|---|---|---|---|---|
| RSV, voller Schutz | −0,95 | −0,97 | −0,95 | −0,97 |
| RSV, Teilschutz | −0,12 | −0,29 | −0,50 | −0,39 |
| Keuchhusten | −0,024 | −0,017 | −0,12 | −0,038 |
| Keuchhusten, Auffrischung | **+0,011** | **+0,002** | −0,11 | −0,032 |
| weit gefasst | −0,003 | −0,004 | −0,004 | −0,004 |

Größte gefundene Wachstumsrate pro Jahr, minus heißt gedämpft. Die Zufallsfälle kamen bei anderen Matrizen teils näher an null. In der letzten Zeile landet die Suche am Rand (rund 200 Jahre Schutz, R0 knapp über 1), wo jede Schwingung langsam abklingt.

**Mehr Stufen, also gleichmäßigere Dauern** (`code/review.py`, Hinweis der Gegenlese, nur diese Einzelfälle gerechnet):

| Fall | Stufen | Wachstumsrate pro Jahr |
|---|---|---|
| Keuchhusten, deutsche Berührungen, 15,5 Tage ansteckend, Schutz 152 Jahre, R0 2,2, Altersklassen von 2 Jahren | je 1 | −0,013 |
| | ansteckend 4 | −0,004 |
| | Schutz 2 | −0,007 |
| | ansteckend 4, Schutz 2 | **+0,001** |
| ebenso, Altersklassen von 1 Jahr | ansteckend 4, Schutz 2 | −0,009 |
| RSV, 7 Tage ansteckend, Schutz 230 Tage, R0 1,8, POLYMOD | Schutz 1 / 2 / 4 / 6 | −1,36 / −0,89 / −0,33 / −0,01 |
| | Schutz 7 / 8 / 10 | **+0,10 / +0,19 / +0,33** |

4 und 2 Stufen kommen in den veröffentlichten Keuchhusten-Modellen vor (Abschnitt 2). Der instabile Keuchhusten-Fall ist so knapp, dass schon entscheidet, wie die wenigen Tagebücher zu Altersklassen zusammengefasst werden. An der Feinheit allein liegt es nicht: Nach der Gegenlese bleibt er instabil (+0,002), wenn man die Kontakte aus den Zweijahresklassen glatt auf Halbjahre verteilt (dort gerechnet, hier nicht wiederholt). Bei RSV ist der Umschlag deutlich, er kommt aber von der Schutzdauer und nicht vom Alter. Für 7 oder mehr Stufen bei RSV haben wir keine Quelle gesucht. Zufallssuchen mit mehreren Stufen gibt es nicht.

## 4. Die Ausnahme: Auffrischung

Schutz 17 Jahre, ansteckend 19,6 Tage, beides am Rand der veröffentlichten Spannen, R0 4,4, Auffrischung 4,9:

- **Instabil** mit POLYMOD, alle Kontakte: Wachstumsrate +0,011 pro Jahr. Das zweite Programm bestätigt es (+0,011).
- **Dauerwelle, nur simuliert:** Spitzen alle 4,6 Jahre, 5,6-mal so hoch wie das Mittel, dazwischen 2 % davon, unverändert nach 600 Jahren.
- **Hängt an Kleinigkeiten.** Zieht man die Teilnehmer der Umfrage neu, bleiben 36 von 50 Ziehungen instabil. Nur mit Berührungen ist an dieser Stelle keine von 50 instabil, bei etwas anderen Raten aber knapp doch (+0,002). Von fünf einzelnen Ländern ist es nur Luxemburg (+0,003), von fünf Matrizen nach Mistry keine.
- **Nicht nur am Rand.** Mit den besten Schätzwerten von Lavine 2013 (25,9 Tage, 34 Jahre, Auffrischung 6,6) und den deutschen Kontakten in Altersklassen von 2 Jahren ist es bei R0 1,98, 2,2 und 2,4 knapp instabil (+0,002 bis +0,004), bei 3 und 12 stabil. Das dort geschätzte R0 ist aber 16.
- **Mit gemessenen Kontakten nur bei kleinem R0.** Mit POLYMOD, bei kürzester Infektion und kürzestem Schutz und bester Auffrischung (7 Werte geprüft) ist es bei R0 2, 3 und 4,4 instabil, bei 6, 8, 12, 16 und 19 stabil.
- **Welle neben stabilem Gleichgewicht, nur simuliert:** Bei R0 6 und Auffrischung 5 ist das Gleichgewicht knapp stabil (−0,002), eine große Welle läuft trotzdem über 1.000 Jahre weiter. Mit halbiertem Zeitschritt ebenso (600 Jahre).
- **Ursache ist die Auffrischung, nicht das Alter.** Ohne sie ist derselbe Fall stabil (−0,10). Mischen sich alle gleich, wächst die Störung viermal so schnell (+0,043). Dann reicht der instabile Bereich auch weiter: Bei 19,65 Tagen, 17,15 Jahren und Auffrischung 5,5 ist es bei R0 12,4 (+0,026) und 16 (+0,007) instabil, mit POLYMOD bei R0 12,4 stabil (−0,12).
- **Hängt an der Breite der Altersklassen.** Fasst man die unter 20-Jährigen in Klassen von 1, 2 oder 5 Jahren zusammen, ergibt derselbe Fall +0,011, +0,013 und **−0,015**. Fünfjahresklassen verdecken ihn also.

**Große Wellen neben einem stabilen Gleichgewicht?** 56 Simulationen über 200 Jahre, von einem Ausbruch aus: 28 mit den Raten vom Rand und R0 2 bis 16, 28 zufällige (Keuchhusten mit und ohne Auffrischung, RSV mit vollem Schutz). Ohne Auffrischung klangen alle 16 ab, eine davon langsam. Mit Auffrischung schwangen einige nach 200 Jahren noch stark. Drei davon haben wir auf 1.000 Jahre verlängert: Zwei klangen ab, nur R0 6 mit Auffrischung 5 blieb.

## 5. Wie weit ist es bis zur Instabilität durch das Alter?

Hier dürfen Empfänglichkeit und Ansteckungskraft **zusätzlich** zu den gemessenen Kontakten mit dem Alter springen, beide höchstens um den Faktor F (elf Altersstufen, R0 frei zwischen 1,1 und 19). Gefragt ist, ab welchem F eine Suche ein instabiles Gleichgewicht findet.

| Raten | F = 2 | 3 | 6 | 12 | 30 |
|---|---|---|---|---|---|
| RSV, 7 Tage, Schutz 230 Tage | stabil | stabil | stabil | stabil | stabil |
| Keuchhusten, Schutz 7 Jahre | stabil | stabil | instabil | instabil | instabil |
| Keuchhusten, Schutz 30 Jahre | **instabil** mit POLYMOD* | **instabil** | instabil | instabil | instabil |
| ebenso, R0 mindestens 12 | stabil | **instabil** | instabil | instabil | instabil |
| Keuchhusten, Schutz 130 Jahre | instabil nur mit POLYMOD, in Einzelfällen schon bei 1,2 bis 1,5* | **instabil** | instabil | instabil | instabil |
| konstruiert: 7 Tage, Schutz 10 Jahre | instabil nur mit POLYMOD | instabil | instabil | instabil | instabil |

Gerechnet mit POLYMOD und mit Großbritannien nach Mistry, wo nicht anders vermerkt mit gleichem Ergebnis. Die Suche mit nur Berührungen lief allein für Schutz 30 Jahre, die Angabe 1,2 bis 1,5 bei 130 Jahren stammt aus den Fällen der Gegenlese darunter. Einige Läufe sind bei den größten F vorzeitig beendet. Dort gilt das Ergebnis vom kleineren F mit, weil derselbe Verlauf erlaubt bleibt. RSV mit lebenslangem Teilschutz ist hier nicht gerechnet. „Stabil“ heißt nur: Die Suche fand nichts. **Sie ist örtlich und blieb nachweislich stecken:** Die mit * markierten Fälle hatte sie ganz oder teilweise übersehen, die Gegenlese fand sie von Hand oder mit einer eigenen Suche. Auch die übrigen „stabil“ sind deshalb schwache Hinweise. Keuchhusten: 8 Tage Latenz, 15 Tage ansteckend.

**Das schlichte Beispiel der Gegenlese** (`code/review.py`): Empfänglichkeit im Alter 0 und 1 F-fach, Ansteckungskraft im Alter 2 und 3 F-fach, sonst überall gleich.

| Kontakte, Schutz | F | Ergebnis (Wachstumsrate pro Jahr) |
|---|---|---|
| nur Berührungen, 30 Jahre | 2 | R0 1,5: −0,05. R0 2: **+0,002**. R0 2,43: **+0,038**. R0 2,8: **+0,046**. R0 3,5: **+0,025**. R0 5, 8, 12: stabil |
| alle Kontakte, 30 Jahre | 2 | R0 2,43: −0,023. R0 3,5: **+0,018**. R0 5: −0,007 |
| nur Berührungen, 30 Jahre, R0 2,43 | 1,5 / 1,6 / 1,7 | −0,018 / −0,009 / **+0,002** |
| nur Berührungen, 130 Jahre, R0 2,43 | 1,6 / 1,65 | −0,003 / **+0,003** |
| nur Berührungen, 130 Jahre, R0 3,5 | 1,3 / 1,4 | −0,004 / **+0,006** |
| nur Berührungen, 130 Jahre, R0 4 | 1,3 / 1,4 / 1,5 | −0,011 / −0,002 / **+0,008** |
| nur Berührungen, 30 Jahre, R0 2,8, geglättet über 3 / 5 Jahre | 2 | −0,008 / −0,033 |
| Großbritannien, Deutschland, Japan nach Mistry, 30 Jahre, R0 2,8 | 2 | stabil |

Die Schwellen in dieser Tabelle gelten nur für dieses Beispiel.

**Freie Verläufe kippen früher.** Die Gegenlese hat mit eigener Suche nach ungünstigen Altersverläufen gesucht (elf Altersstufen, Schutz 130 Jahre, Verläufe in `code/review.py`). Unser Programm bestätigt alle vier als instabil:

| Fall | F | R0 | Wachstumsrate, Altersklassen von 2 Jahren / 1 Jahr | instabil nach Neuziehen der Teilnehmer (nur Gegenlese) |
|---|---|---|---|---|
| A, deutsche Kontakte | 1,2 | 1,98 | **+0,002** / **+0,001** | 3 von 20 |
| B, deutsche Kontakte | 1,3 | 2,43 | **+0,003** / −0,003 | 1 von 20 |
| C, deutsche Kontakte | 1,5 | 1,98 | **+0,009** / **+0,008** | 11 von 20 |
| D, nur Berührungen, alle Länder | 1,5 | 2,43 | nicht gerechnet / **+0,005** | 8 von 20 |

A und B sind hauchdünn und hängen an der Zusammensetzung der Umfrage. Eine Untergrenze für F folgt daraus nicht.

R0 1,98 bis 2,52 ist für Keuchhusten veröffentlicht (Brett 2026). Der instabile Bereich liegt also teils bei veröffentlichten Werten. Er hängt an der Form des Altersverlaufs und an der Matrix.

**Wie sehen die Verläufe aus der Suche aus** (Schutz 30 Jahre, F = 3, `code/contrast.py`)?

| Verlauf | instabil bei R0 | geglättet über 3 / 5 / 7 Jahre |
|---|---|---|
| Zickzack in den ersten Lebensjahren, R0 mindestens 12 (Großbritannien) | 8 bis 16 | stabil / stabil / stabil |
| freie Suche (POLYMOD, bestes R0 1,4) | 1,2 bis 1,5 | instabil / stabil / stabil |
| **ohne Zickzack:** Empfänglichkeit fällt, Ansteckungskraft steigt mit dem Alter (POLYMOD) | 1,5 | instabil / stabil / stabil |
| ebenso mit F = 6 | 1,2 bis 2 | instabil / instabil / instabil |

Geprüfte R0: 1,2, 1,5, 2, 3, 4, 6, 8, 12, 16. Geglättet wurde beim R0, bei dem die Suche den Verlauf fand.

- **Bei hohem R0 (12 und mehr) fand die Suche mit F = 3 nur einen Zickzack von Jahr zu Jahr.** Er wirkt medizinisch nicht plausibel (unsere Einschätzung), und nach dem Glätten ist nichts mehr instabil.
- **Bei kleinem R0 genügt ein schlichter Verlauf:** Kleine Kinder sind bei gleichem Kontakt empfänglicher, Größere und Erwachsene ansteckender. Mit 6-fachem Unterschied hält das mit POLYMOD auch dem Glätten stand. Die Wellen kämen alle 9 bis 10 Jahre. Ein R0 um 2 ist für Keuchhusten veröffentlicht (Brett 2026), 12 bis 19 aber auch (Lavine 2013).
- **Beides muss zusammenkommen.** Nur die Empfänglichkeit oder nur die Ansteckungskraft zu ändern, ergab in diesen Beispielen nichts Instabiles.
- **Mit den Kontakten für Großbritannien nach Mistry** genügt der schlichte Verlauf erst ab F = 12, das Ergebnis hängt also an der Matrix.
- Bei steigender Empfänglichkeit fand die Suche mit POLYMOD auch bei F = 30 nichts. Fallen beide Kurven, wird es mit POLYMOD ab F = 12 instabil.
- Unsere erste Fassung nannte für F = 2 nur R0 1,13 und 1,26. Das war falsch, siehe das schlichte Beispiel oben.
- Das zweite Programm bestätigt drei der Beispiele (Abschnitt 7).

## 6. Was andere schon beschrieben haben

**Welle durch Jahreszeiten:**
- RSV: Der Zweijahresrhythmus entsteht bei [Moore 2014](https://doi.org/10.1371/journal.pone.0100422) und [Pitzer 2015](https://doi.org/10.1371/journal.ppat.1004591) im Modell mit jahreszeitlichem Antrieb. Nach [Hogan 2016](https://doi.org/10.1016/j.tpb.2016.04.003) (nicht im Volltext gelesen) muss der Antrieb dafür eine Schwelle überschreiten.
- Keuchhusten: [Rozhnova und Nunes 2012](https://arxiv.org/abs/1104.5112) und [Black und McKane 2010](https://doi.org/10.1098/rsif.2009.0514) (nicht im Volltext gelesen) erklären mehrjährige Wellen als Schwingungen, die der Zufall immer wieder anstößt. Lavine 2013 schreibt, das einfache Modell mit nachlassendem Schutz schwinge nur gedämpft auf den Jahresrhythmus ein. Das passt zu Abschnitt 3.

**Gleichgewicht instabil, ohne Jahreszeit und ohne Lebensalter:**
- Keuchhusten: [Hethcote, Li und Jing 1999](https://doi.org/10.1016/s0895-7177%2899%2900196-x) (nicht im Volltext gelesen) finden in zwei von drei Modellen Wellen von rund vier Jahren bei Werten, die sie für plausibel halten. Welche Annahme das auslöst, konnten wir nicht nachlesen. **Das ist für uns die wichtigste Lücke.**
- Auffrischung: [Dafilis u. a. 2012](https://doi.org/10.1017/S1446181113000023) (nicht im Volltext gelesen) beschreiben Dauerwellen und Wellen neben einem stabilen Gleichgewicht, [Dafilis u. a. 2014](https://doi.org/10.1016/j.jtbi.2014.07.028) (nicht im Volltext gelesen) nennen beides ausdrücklich für das Modell ohne Jahreszeit. Auch Rozhnova und Nunes erwähnen es.
- Atemwegsvirus mit Antikörperstufen, ohne Alter: [Tobin, McCaw und Shearer 2025](https://arxiv.org/abs/2511.15070) (in Auszügen gelesen) finden einen instabilen Bereich ohne Jahreszeit.

**Mit Lebensalter und Auffrischung, unser nächster Vorläufer:** [Lavine, King und Bjørnstad 2011](https://doi.org/10.1073/pnas.1014394108) (nicht im Volltext gelesen) haben für Keuchhusten ein Modell mit Alter und Auffrischung und nennen die Möglichkeit von Wellen. Nach Lavine 2013 sagt es Wellen **neben** einem stabilen Gleichgewicht voraus. Abschnitt 4 ist also im Kern **nicht neu**.

**Nicht gefunden** haben wir eine Arbeit, die für nachlassenden Schutz mit Lebensalter und gemessenen Kontakten, ohne Jahreszeit und ohne Auffrischung, prüft, ob das Gleichgewicht instabil wird. Das ist kein Beleg, dass es keine gibt. **Lücke:** Eine Suche genau dazu hat ein Sicherheitsfilter gestoppt, sie wurde nicht umformuliert. Google Scholar und MathSciNet sind nicht durchsucht.

Zum Lesestand: Moore, White, Wearing und Rohani und Lavine 2013 im Volltext, Pitzer, Brett sowie Rozhnova und Nunes in den einschlägigen Abschnitten, Mistry nur Abstract und Datenbeschreibung, Mossong über die Rohdaten. Angaben zu PubMed-Artikeln stammen aus PubMed und PubMed Central.

## 7. Kontrollen und Grenzen

| Kontrolle | Ergebnis |
|---|---|
| Bekannte instabile Beispiele M10, M5, M2 (PR 278) | Eigenwerte auf 10⁻¹⁰ getroffen, je als instabil gezählt |
| Suche mit gleicher Mischung (F = 3, Schutz 10 Jahre) | findet das Instabile wieder |
| Zweites, getrennt geschriebenes Programm (Simulation, `simulate.py`) | Wachstumsraten: M10 0,0598 statt 0,0597. Mit POLYMOD und Altersstufen 0,1073 wie die Eigenwertrechnung. Keuchhusten −0,184 statt −0,183. RSV −1,627 statt −1,630. Auffrischung 0,0109 statt 0,0108. Keuchhusten mit 3-fachen Altersunterschieden 0,0273 statt 0,0274, bei R0 13,5 0,0863 statt 0,0862 |

Beide Programme sind vom selben KI-Modell und derselben Sitzung.

- **„Nie instabil“ heißt: in dieser Stichprobe.** Schmale Bereiche kann Würfeln übersehen, das zeigt Abschnitt 4: Dort fand erst die gezielte Suche etwas.
- **Gegenlese.** Eine andere Sitzung (Gegenlese zu PR 298) fand die Fälle mit mehreren Stufen, das schlichte Beispiel und die freien Verläufe in Abschnitt 5, die Auffrischung mit den besten Schätzwerten und den Einfluss der Altersklassen. `code/review.py` rechnet sie mit unserem Programm nach, die Zahlen im Bericht stammen daraus. Mit dem zweiten Programm sind sie nicht geprüft.
- **Dauern mit mehreren Stufen** sind nur in den Einzelfällen am Ende von Abschnitt 3 gerechnet. Viele Stufen oder eine feste Schutzdauer begünstigen Wellen auch ohne Alter (`verallgemeinerung/IMMUNSTUFEN_LEAN.md`).
- **Altersklassen.** Knappe Fälle kippen mit der Klassenbreite, in beide Richtungen (Abschnitte 3 und 4).
- Kontaktzahlen für Säuglinge beruhen auf wenigen Tagebüchern. Tagebuchkontakte sind nicht dasselbe wie Ansteckungen.
- Lange Simulationen gibt es nur für rund 60 Fälle. Große Wellen neben einem stabilen Gleichgewicht sind sonst nicht ausgeschlossen.

## 8. Vorschlag

- Den Altersmechanismus **nicht** als Erklärung für RSV oder Keuchhusten anbieten. In einem Eintrag zur Altersstruktur genügt: Mit gemessenen Kontakten und veröffentlichten Raten war das Gleichgewicht bei beiden Krankheiten in der Stichprobe stabil, solange Infektion und Schutz mit fester Rate enden, keine Auffrischung stattfindet und Kontakte in jedem Alter gleich gut übertragen, bei RSV ab 2 Jahren schwächer (nur gerechnet).
- Falls es weitergehen soll, sind **zwei** Fragen an die Literatur entscheidend. Bei Keuchhusten: Gibt es veröffentlichte Werte, wie stark Empfänglichkeit und Ansteckungskraft bei Keuchhusten **je Kontakt** vom Alter abhängen? Eine sichere Grenze, unter der nichts passiert, haben wir nicht. Einzelne Fälle kippten schon bei 1,2-fach. Bei RSV: Wie stark streut die Schutzdauer von Mensch zu Mensch?

## Dateien

`code/`, Ausgaben in `code/results/`. Benötigt numpy, scipy, pandas, matplotlib. Die Kontaktdaten lädt `fetch_data.sh` (POLYMOD unter CC BY-NC 4.0, deshalb nicht im Repo). `core.py` Eigenwerte, `simulate.py` Gegenprogramm, `control.py` und `check_simulation.py` Kontrollen, `ranges.py` Spannen, `scan.py` und `recheck.py` Abschnitt 3, `worst.py` gezielte Suche, `boosting.py` und `outbreak.py` Abschnitt 4, `distance.py` und `contrast.py` Abschnitt 5, `review.py` die Fälle der Gegenlese. Was nicht ging: `versuche/altersstruktur-kontakte.md`.
