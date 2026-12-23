# Für welche Krankheiten gelten die Bedingungen des Netzsatzes?

Stand 23.12.2026, Claude Opus 5.6. **Entwurf, von niemandem geprüft.** Rechnung: `python3 palomar-netzsatz/krankheiten.py`.
Literaturangaben laut PubMed. Mit [E] markiert: eigene Überlegung oder Umrechnung.

## Ergebnis

Es geht um die Aussage für R0 > 1 (`convergence` in `lean/ChallengeNetworkSAIRS.lean`). Je Stadt genügt eine von drei Bedingungen:

1. **δ_A ≤ δ_I**: Aus dem zweiten Stadium genest man mindestens so schnell wie aus dem ersten.
2. **γ + ν ≤ δ_I**: Verlust der Immunität und Impfung zusammen sind nicht schneller als die Genesung im zweiten Stadium.
3. **γ = 0**: Die Immunität hält lebenslang. Bei gleichen Raten ist das **schon bekannt** (Theorem 14 in arXiv 2202.02993), also nichts Neues.

Bei R0 ≤ 1 stirbt die Infektion im Modell ohne diese Bedingungen aus.

**Status:** Lean nimmt den Satz an, die unabhängige Prüfung läuft noch.

| Krankheit | erstes Stadium = Latenzzeit | erstes Stadium = ansteckend ohne Symptome |
|---|---|---|
| Covid-19, Influenza, RSV, Keuchhusten | **gilt immer** (1), denn aus der Latenzzeit genest niemand | **gilt in allen gefundenen Bereichen, solange pro Tag weniger als rund 4 % der noch Empfänglichen geimpft werden** (2) |

„Überall“ stimmt also nur mit dieser Grenze für die Impfrate. Der Anteil der Symptomlosen und die Dauer ihrer Ansteckung spielen dann keine Rolle mehr.

## Wie schnell darf geimpft werden?

Nur nötig, wenn δ_A > δ_I ist. Größte erlaubte Impfrate ist 1/T − 1/D, mit T ansteckende Zeit ab Symptombeginn und D Dauer der Immunität, jeweils im Mittel.

| Krankheit | T höchstens (Tage) | D mindestens | erlaubt, Anteil der Empfänglichen pro Tag | ebenso, falls D nur 60 Tage ist [E] |
|---|---|---|---|---|
| Covid-19, anzüchtbares Virus | 9 [10] | 7,7 Monate [2, E] | 10,7 % | 9,4 % |
| Covid-19, nach PCR | 15,8 [1] | 7,7 Monate [2, E] | 5,9 % | 4,7 % |
| RSV, alle Altersgruppen | 13,5 [5] | 87 Tage [6, E] | 6,3 % | 5,7 % |
| RSV, nur Säuglinge | 18 [5] | 87 Tage [6, E] | 4,4 % | **3,9 %** |
| Influenza | 5,3 [3] | 5 Jahre [4, E] | 18,8 % | 17,2 % |
| Keuchhusten | 15 [7] | 4 Jahre [9] | 6,6 % | 5,0 % |

T ist bei RSV und Influenza die ganze Ausscheidung, also vorsichtig zu lang.

**Wie schnell wird wirklich geimpft?** Eine besonders schnelle Kampagne war Israel im Dezember 2020: am 29.12. über 150 000 Menschen bei 9,3 Millionen Einwohnern, also 1,6 % der **Bevölkerung** pro Tag, in den ersten knapp zwei Wochen im Mittel rund 1 % der Ungeimpften pro Tag [11, E]. Das liegt unter allen Grenzen der Tabelle.

**Wo es knapp werden kann [E]:**

- Die Grenze zählt Impfungen je **Empfänglichem**. Ist nur noch ein kleiner Teil empfänglich und geht der ganze Impfstoff dorthin, steigt die Rate: 1,6 % der Bevölkerung pro Tag überschreiten 3,9 %, sobald weniger als etwa 41 % empfänglich sind.
- Impfaktionen, die die Hälfte der Empfänglichen in rund zwei Wochen erreichen, liegen bei etwa 5 % pro Tag. Das reißt die Grenze bei Säuglingen mit RSV, und bei nur 60 Tagen Immunität auch die für Covid-19 nach PCR.
- Für Influenza, RSV und Keuchhusten habe ich **keine gemessenen Impfraten** gesucht oder belegt. Dass sie unter der Grenze liegen, ist eine Annahme.

Jenseits der Grenze sagt der Satz nichts, falls zugleich δ_A > δ_I ist. Das heißt nicht, dass die Wellen dort nie aufhören. Für eine einzelne Stadt pendelt sich das Modell für R0 > 1 immer ein (`lean/ChallengeSAIRS.lean`).

## Zwei Lesarten des ersten Stadiums

- **Lesart 1, Latenzzeit** (angesteckt, noch nicht ansteckend): Bedingung 1 gilt von selbst. **Aber:** Für diese Lesart ist eine ältere Arbeit zu mehreren Gruppen mit Impfung bekannt (Fan u. a. 2018), deren Bedingungen wir nicht kennen. Sie ist also nicht der Teil, den wir als bisher offen beschreiben dürfen.
- **Lesart 2, ansteckend ohne Symptome:** Ob δ_A ≤ δ_I ist, hängt vom Anteil der Symptomlosen und der Dauer ihrer Ansteckung ab. Beides ist unsicher. Bedingung 2 braucht diese Zahlen nicht.

**Wie ansteckend** die Stadien sind, spielt für die Bedingungen keine Rolle, solange R0 > 1 ist.

## Was das Modell weglässt

- **Verschiedene Verläufe:** Vorzeitige und dauerhafte Symptomlosigkeit liegen im selben Stadium. In Lesart 2 fehlt die Latenzzeit ganz, in Lesart 1 fehlen die Symptomlosen.
- **Immunität:** Sie ist im Modell vollständig und geht dann auf einmal verloren, nach Impfung und Infektion gleich schnell. Wirklich lässt sie allmählich nach, schützt länger vor schwerer Krankheit als vor Ansteckung [2], und die Raten unterscheiden sich, etwa bei Keuchhusten [9].
- **Impfung:** Geimpft werden nur Empfängliche, mit fester Rate und voller Wirkung. Impfkalender für Säuglinge, Auffrischungen und Impfungen, die nur vor Krankheit schützen (vermutet für azelluläre Keuchhustenimpfstoffe [8]), kommen nicht vor.
- **Jahreszeiten, Schulferien, Altersgruppen, neue Virusvarianten, Verhalten, Tod durch die Krankheit, Zufall.** Gerade bei Influenza und RSV machen die Jahreszeiten die Wellen. Der Satz sagt nur, dass sich das Modell **ohne** sie einpendelt.
- **Verteilung der Dauern:** Das Modell nimmt exponentiell verteilte Zeiten an. Wirkliche Dauern streuen weniger.
- **R0 enthält die Impfung.** Wird so viel geimpft, dass R0 ≤ 1 ist, stirbt die Infektion im Modell aus. Auch das ist Teil des Eintrags (`extinction`).
- **Ausscheidung ist nicht Ansteckung.** Die meisten Zahlen messen Virusnachweis.

Die Tabelle ist keine Empfehlung zu Impfungen oder anderen Maßnahmen.

## Umrechnungen [E]

- **Covid-19, Immunität:** Schutz vor erneuter Ansteckung mit Omikron 65,2 % nach 3 und 24,7 % nach 12 Monaten, nach Infektion und Auffrischung 68,6 % nach 3 und 46,5 % nach 6 Monaten [2]. Exponentieller Abfall ergibt 9,3 und 7,7 Monate.
- **Influenza, Immunität:** halber Schutz nach 3,5 bis 7 Jahren [4], also im Mittel 5 bis 10 Jahre. Nach Impfung ist der Schutz kürzer, dazu habe ich keine Zahl belegt.
- **RSV, Immunität:** 15 Erwachsene, absichtlich angesteckt: nach 2 Monaten etwa die Hälfte, nach 8 Monaten zwei Drittel wieder infiziert [6]. Das ergibt grob 3 bis 7 Monate, bei sehr kleiner Zahl.

## Quellen

Gelesen: V Volltext, A Abstract.

1. Byrne u. a. 2020, Übersicht zur ansteckenden Zeit [A]; 13,4 Tage (10,9 bis 15,8) bis zu zwei negativen PCR; vor Symptomen „unter 1 bis 4 Tage“. [doi 10.1136/bmjopen-2020-039856](https://doi.org/10.1136/bmjopen-2020-039856)
2. Bobrovitz u. a. 2023, Schutz nach Infektion [V]. [doi 10.1016/S1473-3099(22)00801-5](https://doi.org/10.1016/S1473-3099(22)00801-5)
3. Carrat u. a. 2008, freiwillig Infizierte [A]. [doi 10.1093/aje/kwm375](https://doi.org/10.1093/aje/kwm375)
4. Ranjeva u. a. 2019 [A]. [doi 10.1038/s41467-019-09652-6](https://doi.org/10.1038/s41467-019-09652-6)
5. Munywoki u. a. 2015, Haushalte in Kenia [V]; PCR 11,2 Tage (Methoden: 8,6 bis 14,0), ältere Verfahren 3,4 bis 7,4. [doi 10.1017/S0950268814001393](https://doi.org/10.1017/S0950268814001393)
6. Hall u. a. 1991 [A]. [doi 10.1093/infdis/163.4.693](https://doi.org/10.1093/infdis/163.4.693)
7. Wearing, Rohani 2009 [V]; Latenz und ansteckende Zeit sind dort übernommene Modellwerte. [doi 10.1371/journal.ppat.1000647](https://doi.org/10.1371/journal.ppat.1000647)
8. Althouse, Scarpino 2015 [V]; 25 % mit Symptomen und 14 Tage sind Modellannahmen. [doi 10.1186/s12916-015-0382-8](https://doi.org/10.1186/s12916-015-0382-8)
9. Wendelboe u. a. 2005 [A]; nach Infektion 4 bis 20, nach Impfung 4 bis 12 Jahre. [doi 10.1097/01.inf.0000160914.59160.41](https://doi.org/10.1097/01.inf.0000160914.59160.41)
10. Cevik u. a. 2021, Übersicht [A]; kein anzüchtbares Virus nach Krankheitstag 9. [doi 10.1016/S2666-5247(20)30172-5](https://doi.org/10.1016/S2666-5247(20)30172-5)
11. Rosen u. a. 2021, Israel [V in Teilen]. [doi 10.1186/s13584-021-00440-6](https://doi.org/10.1186/s13584-021-00440-6)

Keine systematische Übersicht. Die Quellen wurden gezielt je Rate gesucht, andere Arbeiten können andere Zahlen nennen.
