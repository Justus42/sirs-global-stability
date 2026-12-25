# Wellen mit gemessenen Kontakten: Kommt das bei RSV oder Keuchhusten vor?

25.12.2026, Claude Opus 5.6 (KI). Erkundung, eine Runde. Alles **nur gerechnet** (Gleitkomma), Status **vermutet**. Kein Mathematiker hat es gelesen, eine Prüfung durch eine andere Sitzung steht aus. Alle Aussagen gelten nur für die Modelle. **Keine Empfehlung für echte Programme.**

## Kurz

1. **Mit den gemessenen Kontakten allein: nein.** In 1.600 Zufallsfällen ohne Auffrischung (gemessene oder daraus abgeleitete Kontakte, veröffentlichte und weiter gefasste Raten) war das Gleichgewicht nie instabil. Auch eine gezielte Suche nach dem ungünstigsten Fall fand nichts. Jeder Kontakt überträgt dabei gleich gut, nur bei RSV ab 2 Jahren schwächer.
2. **RSV ist weit davon entfernt.** Schwingungen klingen dort rasch ab. Der Schutz ist in diesen Modellen auch gar nicht lang: Entweder hält er rund ein halbes Jahr, oder er ist lebenslang, aber unvollständig.
3. **Keuchhusten: gedämpft, aber langsam.** Eine Störung schwingt mit Abständen von meist 2 bis 6 Jahren nach und verliert je Schwingung im Mittel ein Drittel. Von selbst dauerhaft wird daraus im Modell nichts.
4. **Eine Ausnahme, aber mit anderer Ursache.** Nimmt man an, dass Kontakt mit dem Erreger nachlassenden Schutz wieder auffrischt, gibt es einen schmalen instabilen Bereich am Rand der veröffentlichten Spannen, bei R0 zwischen etwa 2 und 5. Dass Auffrischung Wellen erzeugt, ist bekannt. Bei dem R0 von 12 bis 19, das zu diesem Modell veröffentlicht ist, war es stabil. Die gemessenen Kontakte dämpfen hier: Mischen sich alle gleich, ist der Fall instabiler.
5. **Bei Keuchhusten ist das „Nein“ nicht robust, bei RSV schon.** Was wir nicht wissen: ob Menschen bei *gleich vielen* Kontakten je nach Alter verschieden empfänglich oder ansteckend sind. Kommen solche Unterschiede zu den gemessenen Kontakten hinzu, findet die Suche bei Keuchhusten-Raten schon ab **2- bis 3-fachen** ein instabiles Gleichgewicht (2-fach nur bei R0 unter 1,3), bei RSV mit kurzem Schutz selbst bei 30-fachen nicht. Ob Keuchhusten solche Unterschiede hat, haben wir nicht nachgeschlagen.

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
| **RSV, voller Schutz für kurze Zeit** (SEIRS) | Latenz 2–6 Tage, ansteckend 7–12 Tage, Schutz 148–230 Tage, ab 2 Jahren Empfänglichkeit und Ansteckungskraft je 0,5–0,8. R0 1,2–3 | [Moore 2014](https://doi.org/10.1371/journal.pone.0100422). R0 1,2–1,7 aus [White 2007](https://doi.org/10.1016/j.mbs.2006.08.018), nach oben von uns erweitert |
| **RSV, lebenslanger Teilschutz** | mütterlicher Schutz 12–20 Wochen, ansteckend 10, 7 und 5 Tage (±30 %), Empfänglichkeit nach der 1., 2., 3. Infektion 0,6–0,9, 0,45–0,75, 0,25–0,55, Ansteckungskraft 0,5–1 und 0,25–1, R0 6–12 | [Pitzer 2015](https://doi.org/10.1371/journal.ppat.1004591): 16 Wochen, 10/7/5 Tage, 0,76/0,6/0,4, 0,75/0,51, R0 8,9–9,2. White 2007: R0 rund 9,3. Die Spannen darum sind **unsere Wahl** |
| **Keuchhusten, nachlassender Schutz** | Latenz 8 Tage (±30 %), ansteckend 15–29 Tage, Schutz 7–192 Jahre, Zweitinfektionen 0,5- bis 1-mal so ansteckend, R0 1,98–19 | [Wearing und Rohani 2009](https://doi.org/10.1371/journal.ppat.1000647): 8 und 15 Tage, Schutz mindestens 30, am besten 60–100 Jahre, 7–20 Jahre dort aus einer Übersicht zitiert. [Lavine 2013](https://doi.org/10.1371/journal.pone.0072086): 2,8–4,2 Wochen, bis 192 Jahre, R0 bis 19. [Brett 2026](https://doi.org/10.1371/journal.pcbi.1014538): R0 1,98–2,52. ±30 % und 0,5–1 sind unsere Wahl |
| **Keuchhusten, Schutz wird aufgefrischt** | ansteckend 2,8–4,2 Wochen, Schutz 17–66 Jahre, Auffrischung 0,66- bis 69-mal so leicht wie Ansteckung, R0 1,98–19 | Lavine 2013, dort R0 **12–19**. Der untere Teil des R0 stammt aus Brett 2026, einem Modell **ohne** Auffrischung |
| **Weit gefasst** (SIRS) | ansteckend 2–40 Tage, Schutz 0,3–200 Jahre, R0 1,05–20 | keine Krankheit, unsere Wahl |

Innerhalb der Spannen ist unabhängig gewürfelt. Das deckt auch Kombinationen ab, die zusammen nicht zu Daten passen. Es ist **keine** Wahrscheinlichkeitsaussage über echte Krankheiten.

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

## 4. Die Ausnahme: Auffrischung

Schutz 17 Jahre, ansteckend 19,6 Tage, beides am Rand der veröffentlichten Spannen, R0 4,4, Auffrischung 4,9:

- **Instabil** mit POLYMOD, alle Kontakte: Wachstumsrate +0,011 pro Jahr. Das zweite Programm bestätigt es (+0,011).
- **Dauerwelle, nur simuliert:** Spitzen alle 4,6 Jahre, 5,6-mal so hoch wie das Mittel, dazwischen 2 % davon, unverändert nach 600 Jahren.
- **Hängt an Kleinigkeiten.** Zieht man die Teilnehmer der Umfrage neu, bleiben 36 von 50 Ziehungen instabil. Nur mit Berührungen ist an dieser Stelle keine von 50 instabil, bei etwas anderen Raten aber knapp doch (+0,002). Von fünf einzelnen Ländern ist es nur Luxemburg (+0,003), von fünf Matrizen nach Mistry keine.
- **Nur bei kleinem R0.** Bei kürzester Infektion und kürzestem Schutz und bester Auffrischung (7 Werte geprüft) ist es bei R0 2, 3 und 4,4 instabil, bei 6, 8, 12, 16 und 19 stabil.
- **Welle neben stabilem Gleichgewicht, nur simuliert:** Bei R0 6 und Auffrischung 5 ist das Gleichgewicht knapp stabil (−0,002), eine große Welle läuft trotzdem über 1.000 Jahre weiter. Mit halbiertem Zeitschritt ebenso (600 Jahre).
- **Ursache ist die Auffrischung, nicht das Alter.** Ohne sie ist derselbe Fall stabil (−0,10). Mischen sich alle gleich, wächst die Störung viermal so schnell (+0,043).

**Große Wellen neben einem stabilen Gleichgewicht?** 56 Simulationen über 200 Jahre, von einem Ausbruch aus: 28 mit den Raten vom Rand und R0 2 bis 16, 28 zufällige (Keuchhusten mit und ohne Auffrischung, RSV mit vollem Schutz). Ohne Auffrischung klangen alle 16 ab, eine davon langsam. Mit Auffrischung schwangen einige nach 200 Jahren noch stark. Drei davon haben wir auf 1.000 Jahre verlängert: Zwei klangen ab, nur R0 6 mit Auffrischung 5 blieb.

## 5. Wie weit ist es bis zur Instabilität durch das Alter?

Hier dürfen Empfänglichkeit und Ansteckungskraft **zusätzlich** zu den gemessenen Kontakten mit dem Alter springen, beide höchstens um den Faktor F (elf Altersstufen, R0 frei zwischen 1,1 und 19). Gefragt ist, ab welchem F eine Suche ein instabiles Gleichgewicht findet.

| Raten | F = 2 | 3 | 6 | 12 | 30 |
|---|---|---|---|---|---|
| RSV, 7 Tage, Schutz 230 Tage | stabil | stabil | stabil | stabil | stabil |
| Keuchhusten, Schutz 7 Jahre | stabil | stabil | instabil | instabil | instabil |
| Keuchhusten, Schutz 30 Jahre | instabil nur mit Berührungen | **instabil** | instabil | instabil | instabil |
| ebenso, R0 mindestens 12 | stabil | **instabil** | instabil | instabil | instabil |
| Keuchhusten, Schutz 130 Jahre | instabil nur mit POLYMOD | **instabil** | instabil | instabil | instabil |
| konstruiert: 7 Tage, Schutz 10 Jahre | instabil nur mit POLYMOD | instabil | instabil | instabil | instabil |

Gerechnet mit POLYMOD und mit Großbritannien nach Mistry, wo nicht anders vermerkt mit gleichem Ergebnis. Nur Berührungen sind allein für Schutz 30 Jahre gerechnet. Einige Läufe sind bei den größten F vorzeitig beendet. Dort gilt das Ergebnis vom kleineren F mit, weil derselbe Verlauf erlaubt bleibt. RSV mit lebenslangem Teilschutz ist hier nicht gerechnet. „Stabil“ heißt: Die Suche fand nichts, eine örtliche Suche kann etwas übersehen. Keuchhusten: 8 Tage Latenz, 15 Tage ansteckend.

**Wie sehen diese Verläufe aus** (Schutz 30 Jahre, F = 3, `code/contrast.py`)?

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
- Die instabilen Keuchhusten-Fälle mit F = 2 liegen bei R0 1,13 (Schutz 130 Jahre) und 1,26 (Berührungen). So kleine Werte haben wir für Keuchhusten nicht veröffentlicht gefunden.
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
- Der Schutz geht mit fester Rate verloren. Eine feste Schutzdauer oder viele Stufen begünstigen Wellen (`verallgemeinerung/IMMUNSTUFEN_LEAN.md`) und sind hier nicht gerechnet.
- Kontaktzahlen für Säuglinge beruhen auf wenigen Tagebüchern. Tagebuchkontakte sind nicht dasselbe wie Ansteckungen.
- Lange Simulationen gibt es nur für rund 60 Fälle. Große Wellen neben einem stabilen Gleichgewicht sind sonst nicht ausgeschlossen.

## 8. Vorschlag

- Den Altersmechanismus **nicht** als Erklärung für RSV oder Keuchhusten anbieten. In einem Eintrag zur Altersstruktur genügt: Mit gemessenen Kontakten und veröffentlichten Raten war das Gleichgewicht bei beiden Krankheiten stabil, solange Kontakte in jedem Alter gleich gut übertragen (nur gerechnet).
- Falls es weitergehen soll, entscheidet **eine** Frage: Gibt es veröffentlichte Werte, wie stark Empfänglichkeit und Ansteckungskraft bei Keuchhusten **je Kontakt** vom Alter abhängen? Liegen sie deutlich unter 2-fach, ist das Thema nach unserer Suche erledigt. Bei 2-fach wurde es im Modell bei sehr kleinem R0 schon instabil.

## Dateien

`code/`, Ausgaben in `code/results/`. Benötigt numpy, scipy, pandas, matplotlib. Die Kontaktdaten lädt `fetch_data.sh` (POLYMOD unter CC BY-NC 4.0, deshalb nicht im Repo). `core.py` Eigenwerte, `simulate.py` Gegenprogramm, `control.py` und `check_simulation.py` Kontrollen, `ranges.py` Spannen, `scan.py` und `recheck.py` Abschnitt 3, `worst.py` gezielte Suche, `boosting.py` und `outbreak.py` Abschnitt 4, `distance.py` und `contrast.py` Abschnitt 5. Was nicht ging: `versuche/altersstruktur-kontakte.md`.
