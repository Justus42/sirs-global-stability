# Für welche Krankheiten gelten die Bedingungen des Netzsatzes?

Stand 23.12.2026, Claude Opus 5.6. **Entwurf, von niemandem geprüft.** Rechnung: `python3 palomar-netzsatz/krankheiten.py`.
Literaturangaben laut PubMed. Mit [E] markiert: eigene Überlegung oder Umrechnung.

## Ergebnis

Zugrunde liegt die **voraussichtliche** Bedingung der Endfassung, Stand 23.12.2026, 22:23 UTC. Je Stadt genügt eine von dreien:

1. **δ_A ≤ δ_I**: Aus dem zweiten Stadium genest man mindestens so schnell wie aus dem ersten.
2. **γ + ν ≤ δ_I**: Verlust der Immunität und Impfung zusammen sind nicht schneller als die Genesung im zweiten Stadium.
3. **γ = 0**: Die Immunität hält lebenslang. Bei gleichen Raten ist das **schon bekannt** (Theorem 14 in arXiv 2202.02993), also nichts Neues.

**Status: Diese Fassung ist nur von Hand bewiesen (behauptet), noch nicht in Lean.** Für 1 und 3 siehe Pull Request 166, geprüft in 169. 2 folgt für δ_A > δ_I aus der dritten Zeile „SAIRS mit ν < γ < κ“ in `verallgemeinerung/impfung/SATZ.md`, Teil B, denn dort ist δ(κ − ν) ≤ (γ − ν)(κ − ν) < (γ − ν)(α + κ − ν) (Buchstaben der Bibliothek).

| Krankheit | erstes Stadium = Latenzzeit | erstes Stadium = ansteckend ohne Symptome |
|---|---|---|
| Covid-19, Influenza, RSV, Keuchhusten | **gilt immer** (1), denn aus der Latenzzeit genest niemand | **gilt in allen gefundenen Bereichen, solange pro Tag weniger als rund 4 % der noch Empfänglichen geimpft werden** (2) |

„Überall“ stimmt also nur mit dieser Grenze für die Impfrate. Der Anteil der Symptomlosen und die Dauer ihrer Ansteckung spielen dann keine Rolle mehr.

## Wie schnell darf geimpft werden?

Nur nötig, wenn δ_A > δ_I ist. Größte erlaubte Impfrate ist 1/T − 1/D, mit T ansteckende Zeit ab Symptombeginn und D Dauer der Immunität, jeweils im Mittel.

| Krankheit | T höchstens (Tage) | D mindestens | erlaubt, Anteil der Empfänglichen pro Tag | ebenso, falls D nur 60 Tage ist [E] |
|---|---|---|---|---|
| Covid-19, anzüchtbares Virus | 9 [14] | 7,7 Monate [4, E] | 10,7 % | 9,4 % |
| Covid-19, nach PCR | 15,8 [3] | 7,7 Monate [4, E] | 5,9 % | 4,7 % |
| RSV, alle Altersgruppen | 13,5 [8] | 87 Tage [9, E] | 6,3 % | 5,7 % |
| RSV, nur Säuglinge | 18 [8] | 87 Tage [9, E] | 4,4 % | **3,9 %** |
| Influenza | 5,3 [5] | 5 Jahre [6, E] | 18,8 % | 17,2 % |
| Keuchhusten | 15 [10] | 4 Jahre [12] | 6,6 % | 5,0 % |

T ist bei RSV und Influenza die ganze Ausscheidung, also vorsichtig zu lang.

**Wie schnell wird wirklich geimpft?** Eine besonders schnelle Kampagne war Israel im Dezember 2020: am 29.12. über 150 000 Menschen bei 9,3 Millionen Einwohnern, also 1,6 % der **Bevölkerung** pro Tag, in den ersten knapp zwei Wochen im Mittel rund 1 % der Ungeimpften pro Tag [17, E]. Das liegt unter allen Grenzen der Tabelle.

**Wo es knapp werden kann [E]:**

- Die Grenze zählt Impfungen je **Empfänglichem**. Ist nur noch ein kleiner Teil empfänglich und geht der ganze Impfstoff dorthin, steigt die Rate: 1,6 % der Bevölkerung pro Tag überschreiten 3,9 %, sobald weniger als etwa 41 % empfänglich sind.
- Impfaktionen, die die Hälfte der Empfänglichen in rund zwei Wochen erreichen, liegen bei etwa 5 % pro Tag. Das reißt die Grenze bei Säuglingen mit RSV, und bei nur 60 Tagen Immunität auch die für Covid-19 nach PCR.
- Für Influenza, RSV und Keuchhusten habe ich **keine gemessenen Impfraten** gesucht oder belegt. Dass sie unter der Grenze liegen, ist eine Annahme.

Jenseits der Grenze sagt der Satz nichts, falls zugleich δ_A > δ_I ist. Das heißt nicht, dass die Wellen dort nie aufhören. Für eine einzelne Stadt pendelt sich das Modell für R0 > 1 immer ein (`lean/ChallengeSAIRS.lean`).

---

# Zum Vergleich: die jetzige Fassung in Lean, Bedingung (d)

Alles ab hier bis zu „Was das Modell weglässt“ gilt für die engere Bedingung in `lean/ChallengeNetworkSAIRS.lean`. **Es entfällt, wenn die neue Fassung in Lean steht.** Kurz: Mit der Latenzzeit gilt (d) überall, die Immunität müsste nur etwa drei Wochen halten. Mit „ansteckend ohne Symptome“ gilt sie bei Covid-19 meist, bei RSV wahrscheinlich nicht, bei Influenza ist es offen, bei Keuchhusten nur unter einer Annahme. (e) hilft nicht, denn auch sie verlangt δ_A ≤ δ_I.

## Die Bedingung in Worten

Für jede Impfrate reicht Bedingung (d) in der Fassung mit γ ≤ ω. In Tagen ausgedrückt [E]:

- **Lesart 1:** Die Immunität hält im Mittel mindestens so lange wie Latenz und ansteckende Zeit zusammen, und mindestens (L + T)·max(L, T)/T, mit L Latenzzeit und T ansteckender Zeit.
- **Lesart 2:** zusätzlich, abgesehen von Sterbefällen,

  > Anteil ohne Symptome × (ansteckende Zeit der Symptomatischen insgesamt − ansteckende Zeit der Symptomlosen) ≤ ansteckende Tage vor den Symptomen

  Das ist genau δ_A ≤ δ_I, wenn man die Raten so wählt, dass Anteil und mittlere Dauern stimmen. Sind Symptomlose ebenso lange ansteckend wie die anderen, gilt es immer.

**Wie ansteckend** die Stadien sind, spielt für (d) keine Rolle, solange R0 > 1 ist. Unsichere Ansteckungsraten stören hier also nicht.

## Lesart 1: erstes Stadium = Latenzzeit

| Krankheit | Latenzzeit (Tage) | ansteckend (Tage) | Immunität im Mittel | nötige Immunität | Bedingung |
|---|---|---|---|---|---|
| Covid-19 | 2,65 (Omikron) [1] bis 6,0 (Delta, Median) [2] | 6,5 bis 15,8 [3] | 8 bis 9 Monate [4, E] | 9 bis 22 Tage | gilt |
| Influenza | 0,5 bis 1 [5] | 4,3 bis 5,3 [5] | 5 bis 10 Jahre [6, E] | 5 bis 6 Tage | gilt |
| RSV | höchstens 4,9 [7, E] | 3,4 bis 14,0 [8] | 3 bis 7 Monate [9, E] | 4 bis 19 Tage | gilt |
| Keuchhusten | 8 [10] | 14 bis 15 [10, 11] | 4 bis 20 Jahre [12], nach Modellrechnung mindestens 30 [10] | 22 bis 23 Tage | gilt |

Der Abstand ist so groß, dass grobe Fehler bei der Dauer der Immunität nichts ändern. **Aber:** Für diese Lesart ist eine ältere Arbeit zu mehreren Gruppen mit Impfung bekannt (Fan u. a. 2018), deren Bedingungen wir nicht kennen. Sie ist also nicht der Teil, den wir als bisher offen beschreiben dürfen.

## Lesart 2: erstes Stadium = ansteckend ohne Symptome

| Krankheit | bleibt ohne Symptome | ansteckend vor Symptomen | Symptomlose ansteckend | ab Symptomen ansteckend | Bedingung |
|---|---|---|---|---|---|
| Covid-19, anzüchtbares Virus | 15 bis 25 % [13] | 1 bis 4 Tage [3] | 6,5 bis 9,5 Tage [3] | höchstens 9 Tage [14] | **gilt** (bis 29 % auch im ungünstigsten Fall) |
| Covid-19, nach PCR | 15 bis 25 % [13] | 1 bis 4 | 6,5 bis 9,5 | 10,9 bis 15,8 [3] | **teils**: scheitert bei kurzer Zeit vor den Symptomen und langer Ausscheidung danach |
| Covid-19, viele Symptomlose | 50 % [13], 85 % (Südafrika) [15] | 1 bis 4 | 6,5 bis 9,5 | höchstens 9 | **teils**, bei 85 % in den meisten Kombinationen nicht |
| RSV | 42 % [8] | nicht gefunden | 7,8 [8] | insgesamt 13,5 [8] | **wahrscheinlich nicht**: Es müssten mindestens 2,4 Tage vor den Symptomen sein |
| Influenza | 11 % [16], 33 % [5] | 0,4 bis 0,9 [5, 7, E] | kürzer, ohne Zahl [16] | insgesamt 4,3 bis 5,3 [5] | **offen**: gilt, wenn Symptomlose bei 33 % höchstens 1,2 bis 2,7 Tage, bei 11 % höchstens 3,6 bis 8,2 Tage kürzer ausscheiden |
| Keuchhusten | bis 75 % (Modellannahme) [11] | nicht gefunden | 14 (Modellannahme) [11] | insgesamt 14 (Modellannahme) [11] | gilt **unter der Annahme** gleicher Dauer, gemessen ist sie dort nicht |

Die Aussage „gilt“ heißt: an allen gerechneten Punkten des Bereichs, auch an seinen Ecken.

## Was das Modell weglässt

- **Verschiedene Verläufe:** Vorzeitige und dauerhafte Symptomlosigkeit liegen im selben Stadium. In Lesart 2 fehlt die Latenzzeit ganz, in Lesart 1 fehlen die Symptomlosen.
- **Immunität:** Sie ist im Modell vollständig und geht dann auf einmal verloren, nach Impfung und Infektion gleich schnell. Wirklich lässt sie allmählich nach, schützt länger vor schwerer Krankheit als vor Ansteckung [4], und die Raten unterscheiden sich, etwa bei Keuchhusten [12].
- **Impfung:** Geimpft werden nur Empfängliche, mit fester Rate und voller Wirkung. Impfkalender für Säuglinge, Auffrischungen und Impfungen, die nur vor Krankheit schützen (vermutet für azelluläre Keuchhustenimpfstoffe [11]), kommen nicht vor.
- **Jahreszeiten, Schulferien, Altersgruppen, neue Virusvarianten, Verhalten, Tod durch die Krankheit, Zufall.** Gerade bei Influenza und RSV machen die Jahreszeiten die Wellen. Der Satz sagt nur, dass sich das Modell **ohne** sie einpendelt.
- **Verteilung der Dauern:** Das Modell nimmt exponentiell verteilte Zeiten an. Wirkliche Dauern streuen weniger.
- **R0 enthält die Impfung.** Wird so viel geimpft, dass R0 ≤ 1 ist, stirbt die Infektion im Modell aus. Das ist ein eigener Satz (Pull Request 165) und in der jetzigen Lean-Fassung dieses Eintrags noch nicht enthalten.
- **Ausscheidung ist nicht Ansteckung.** Die meisten Zahlen messen Virusnachweis.

Die Tabelle ist keine Empfehlung zu Impfungen oder anderen Maßnahmen.

## Umrechnungen [E]

- **Covid-19, Immunität:** Schutz vor erneuter Ansteckung mit Omikron 65,2 % nach 3 und 24,7 % nach 12 Monaten, nach Infektion und Auffrischung 68,6 % nach 3 und 46,5 % nach 6 Monaten [4]. Exponentieller Abfall ergibt 9,3 und 7,7 Monate.
- **Influenza, Immunität:** halber Schutz nach 3,5 bis 7 Jahren [6], also im Mittel 5 bis 10 Jahre. Nach Impfung ist der Schutz kürzer, dazu habe ich keine Zahl belegt. Nötig wären nur Tage.
- **RSV, Immunität:** 15 Erwachsene, absichtlich angesteckt: nach 2 Monaten etwa die Hälfte, nach 8 Monaten zwei Drittel wieder infiziert [9]. Das ergibt grob 3 bis 7 Monate, bei sehr kleiner Zahl.
- **RSV, Latenz:** Eine gemessene Latenzzeit habe ich nicht gefunden. Als Obergrenze dient die mittlere Inkubationszeit, 4,4 Tage (3,9 bis 4,9) [7], weil die Ausscheidung vor der Krankheit beginnen kann [8]. Die Untergrenze 0,5 im Programm ist frei gewählt.
- **Influenza, vor Symptomen:** Inkubation 1,4 Tage [7] minus Beginn der Ausscheidung nach 0,5 bis 1 Tag [5].

## Quellen

Gelesen: V Volltext, A Abstract.

1. Jiang u. a. 2023, Omikron [A]. [doi 10.3760/cma.j.cn112150-20220926-00925](https://doi.org/10.3760/cma.j.cn112150-20220926-00925)
2. Ma u. a. 2022, Delta [A]. [doi 10.1002/iid3.664](https://doi.org/10.1002/iid3.664)
3. Byrne u. a. 2020, Übersicht zur ansteckenden Zeit [A]; 13,4 Tage (10,9 bis 15,8) bis zu zwei negativen PCR; vor Symptomen „unter 1 bis 4 Tage“. [doi 10.1136/bmjopen-2020-039856](https://doi.org/10.1136/bmjopen-2020-039856)
4. Bobrovitz u. a. 2023, Schutz nach Infektion [V]. [doi 10.1016/S1473-3099(22)00801-5](https://doi.org/10.1016/S1473-3099(22)00801-5)
5. Carrat u. a. 2008, freiwillig Infizierte [A]. [doi 10.1093/aje/kwm375](https://doi.org/10.1093/aje/kwm375)
6. Ranjeva u. a. 2019 [A]. [doi 10.1038/s41467-019-09652-6](https://doi.org/10.1038/s41467-019-09652-6)
7. Lessler u. a. 2009, Inkubationszeiten [A]. [doi 10.1016/S1473-3099(09)70069-6](https://doi.org/10.1016/S1473-3099(09)70069-6)
8. Munywoki u. a. 2015, Haushalte in Kenia [V]; PCR 11,2 Tage (Methoden: 8,6 bis 14,0), ältere Verfahren 3,4 bis 7,4. [doi 10.1017/S0950268814001393](https://doi.org/10.1017/S0950268814001393)
9. Hall u. a. 1991 [A]. [doi 10.1093/infdis/163.4.693](https://doi.org/10.1093/infdis/163.4.693)
10. Wearing, Rohani 2009 [V]; Latenz und ansteckende Zeit sind dort übernommene Modellwerte. [doi 10.1371/journal.ppat.1000647](https://doi.org/10.1371/journal.ppat.1000647)
11. Althouse, Scarpino 2015 [V]; 25 % mit Symptomen und 14 Tage sind Modellannahmen. [doi 10.1186/s12916-015-0382-8](https://doi.org/10.1186/s12916-015-0382-8)
12. Wendelboe u. a. 2005 [A]; nach Infektion 4 bis 20, nach Impfung 4 bis 12 Jahre. [doi 10.1097/01.inf.0000160914.59160.41](https://doi.org/10.1097/01.inf.0000160914.59160.41)
13. Buitrago-Garcia u. a. 2022, Übersicht [V in Teilen]; 19 % (15 bis 25) in Kontaktstudien, über alle Studien Quartile 14 bis 50 %, sehr uneinheitlich. [doi 10.1371/journal.pmed.1003987](https://doi.org/10.1371/journal.pmed.1003987)
14. Cevik u. a. 2021, Übersicht [A]; kein anzüchtbares Virus nach Krankheitstag 9. [doi 10.1016/S2666-5247(20)30172-5](https://doi.org/10.1016/S2666-5247(20)30172-5)
15. Cohen u. a., PHIRST-C, Südafrika [A]. Vorabdruck [doi 10.1101/2021.07.20.21260855](https://doi.org/10.1101/2021.07.20.21260855), Zeitschrift [doi 10.1016/S1473-3099(22)00069-X](https://doi.org/10.1016/S1473-3099(22)00069-X)
16. Ip u. a. 2017, Hongkong [A]; dazu 13 % mit nur einem Symptom. [doi 10.1093/cid/ciw841](https://doi.org/10.1093/cid/ciw841)
17. Rosen u. a. 2021, Israel [V in Teilen]. [doi 10.1186/s13584-021-00440-6](https://doi.org/10.1186/s13584-021-00440-6)

Keine systematische Übersicht. Die Quellen wurden gezielt je Rate gesucht, andere Arbeiten können andere Zahlen nennen.
