# Das Auffrischungs-Dilemma: wenige Infizierte oder kleine Wellen?

Stand 25.12.2026, Claude Opus 5.6 (KI). Eine Erkundungsrunde: Literatur, Rechnung, Handbeweise (`SATZ.md`). **Status: behauptet**, wo ein Beweis dasteht, sonst Hinweis aus Rechnungen. Eine andere Sitzung desselben KI-Modells hat es geprüft (`../../pruefungen/pr-245.md`), alle Befunde sind eingearbeitet. Kein Mathematiker hat das geprüft.
Es geht um ein stark vereinfachtes Modell. **Daraus folgt keine Empfehlung für echte Impfprogramme.**

## 1. Antwort

**Ja, im Modell gibt es den Zielkonflikt, auch bei plausiblen Raten. Er tritt aber vor allem bei sehr regelmäßigen Abständen auf und ist nicht die Regel.**

1. **Weniger Infizierte.** Bei gleich vielen Impfungen gab es mit regelmäßigen Abständen in allen 213 verglichenen Fällen weniger Infizierte im Gleichgewicht als mit rein zufälligen. In 47 Fällen verschwand die Infektion ganz, in den übrigen 166 waren es typisch ein Viertel weniger, in 38 davon weniger als halb so viele. Für genau feste Abstände gibt es dazu einen Handbeweis (Satz 2). Er setzt voraus, dass die Gefahr, den Schutz zu verlieren, mit der Zeit nicht kleiner wird. Verlieren ihn die meisten schnell und wenige sehr spät, kann es umgekehrt sein: In einem Beispiel gab es mit festen Abständen 2,07 % Infizierte, mit rein zufälligen 1,25 %.
2. **Aber Wellen.** Bei regelmäßigen Abständen (Streuung ±10 %) kann das Gleichgewicht kippen, dann kommt die Infektion dauerhaft in Wellen. Beispiel in der Abbildung links: im Mittel 0,23 % statt 0,49 % Infizierte bei gleich vielen verbrauchten Impfungen, im Gipfel aber 1,1 %.
3. **Der Mittelweg vermeidet den Konflikt meistens.** Mit ungefähr regelmäßigen Abständen (±25 %) blieb es in 14 von 16 simulierten Fällen ruhig, bei fast so wenigen Infizierten. In den beiden anderen Fällen gab es Wellen.
4. **Zwei Umstände, die wichtig scheinen.** Alle Wellen hier entstanden unter der Annahme, dass (a) **auch noch Geschützte geimpft werden** und (b) eine Infektion den nächsten Impftermin verschiebt. Fehlt eine davon, fand ich in 8 Beispielen kein instabiles Gleichgewicht (ohne (a) verschwand die Infektion in 5 davon ganz). Acht Beispiele sind wenig: Dass der Effekt beide Umstände braucht, ist damit nicht gezeigt.
5. **Allgemeiner Satz (Handbeweis).** Bei genau festen Abständen ist das Gleichgewicht immer instabil, wenn der Schutz im Verhältnis zur Ansteckungsdauer lang genug hält. Wie lang das ist, hängt vom Fall ab. Es kann weit jenseits medizinisch möglicher Werte liegen. Bei rein zufälligen Abständen ist es stabil, wenn der Schutz ganz oder gar nicht verloren geht und seine Dauer eine bestimmte Bedingung erfüllt, die grob „von Mensch zu Mensch unterschiedlich genug“ heißt (Abschnitt 4).

![Zielkonflikt](results/auffrischung.png)

Links: R0 = 2, 7 Tage ansteckend, Schutz im Mittel 1 Jahr und rein zufällig verloren. Alle drei Abstände sind auf 0,5 Impfungen je Person und Jahr im Gleichgewicht eingestellt. In den Wellen werden es 0,48, weil Infizierte ihren Termin verschieben.
Rechts: größte Streuung der Abstände, bei der ich noch ein instabiles Gleichgewicht fand, über 15 Kombinationen von R0 (1,5 bis 8) und Schutzdauer (½, 1, 2 Jahre). 100 % heißt rein zufällig, mehr habe ich nicht gerechnet. **Auch über der Linie kann ein größerer Ausbruch Wellen auslösen, und das Raster kann schmale Bereiche übersehen.**

## 2. Das Modell

Eine Stadt mit gleichbleibender Bevölkerung. Wer sich ansteckt, ist im Mittel 7 Tage ansteckend. Danach ist man geschützt, und der Schutz lässt nach, nach Infektion und Impfung gleich.

- **Wer wird geimpft?** Alle, die gerade nicht infiziert sind, **auch wer noch geschützt ist**. Der Impfstatus wird nicht geprüft.
- **Wann?** Jeder hat eine Uhr. Sie startet bei jeder Genesung und jeder Impfung neu, und nach einem gezogenen Abstand kommt die nächste Impfung. Die Verteilung der Abstände ist frei wählbar: rein zufällig (Streuung 100 %), mittel (50 %, 25 %), regelmäßig (10 %) oder genau fest.
- **Gleich viele Impfungen** heißt: gleich viele Dosen je Person und Jahr, während die Infektion umgeht.
- **Wie lässt der Schutz nach?** Zwei Fassungen. „Ganz oder gar nicht“: Jeder ist voll geschützt, bis der Schutz nach einer zufälligen Zeit endet. „Allmählich“: Bei allen sinkt er langsam. Die Wahrheit liegt vermutlich dazwischen.

Nicht im Modell: Alter, Geburten, Todesfälle, Jahreszeiten, neue Varianten, Zufall, Reisen, eine unterschiedliche Wirkung von Impfung und Infektion.

**Plausible Raten.** Gerechnet habe ich mit R0 von 1,5 bis 8, Schutz im Mittel ½ bis 5 Jahre und ¼ bis 2 Impfungen je Person und Jahr. Das ist meine Einschätzung einer vernünftigen Spanne für Atemwegsinfekte, keine Anpassung an eine Krankheit. Quellen dafür habe ich in dieser Runde nicht gesucht.

## 3. Ergebnisse

### Gleichgewicht (400 Kombinationen je Fassung)

| Streuung der Abstände | endemisch | instabil, ganz oder gar nicht | instabil, allmählich |
|---|---|---|---|
| 100 % (rein zufällig) | 213 | 11 | 25 |
| 50 % | 185 | 9 | 27 |
| 25 % | 172 | 12 | 46 |
| 10 % (regelmäßig) | 166 | 31 | 94 |

Bei den rein zufälligen Abständen traten die instabilen Fälle in diesem Raster nur auf, wenn alle ihren Schutz etwa gleichzeitig verlieren (Streuung der Schutzdauer höchstens 35 %). Betrachtet man nur Fälle mit größerer Streuung (ab 50 %), bei denen die Infektion mit beiden Abständen bleibt, war das Gleichgewicht mit rein zufälligen Abständen in keinem von 109 instabil, mit regelmäßigen in 13 (ganz oder gar nicht) und 47 (allmählich).

### Wellenhöhe (Simulation über 240 Jahre)

„Zufällig“ ist der ruhige Wert bei rein zufälligen Abständen mit genauso vielen Impfungen, wie die Welle verbraucht. Schutz ganz oder gar nicht, Abstände ±10 %, Anteile Infizierter in Prozent.

| R0 | Schutz, Streuung | Dosen/Jahr | Mittel | Gipfel | Tal | alle … Tage | zufällig |
|---|---|---|---|---|---|---|---|
| 2 | 1 Jahr, 100 % | 0,48 | 0,23 | 1,11 | 0,005 | 607 | 0,49 |
| 2 | 1 Jahr, 70 % | 0,50 | 0,07 | **0,22** | 0,006 | 679 | 0,37 |
| 3 | 2 Jahre, 100 % | 0,49 | 0,10 | 0,42 | 0,004 | 665 | 0,32 |
| 3 | 1 Jahr, 50 % | 0,38 | 0,61 | 7,45 | 0,0000007 | 514 | 0,85 |
| 5 | 1 Jahr, 70 % | 0,97 | 0,37 | 1,56 | 0,02 | 308 | 0,84 |
| 3 | ½ Jahr, 50 % | 0,81 | 1,10 | 6,77 | 0,004 | 262 | 1,62 |
| 3 | 2 Jahre, 50 % | 0,25 | 0,20 | 0,53 | 0,04 | 542 | 0,37 |
| 8 | 1 Jahr, 50 % | 1,00 | 0,32 | keine Welle | | | 0,91 |

- **Im Mittel** lag die Welle in allen Läufen unter dem zufälligen Wert, auch bei allmählich nachlassendem Schutz.
- **Im Gipfel** lag sie bei ±10 % meist darüber, 1,3- bis 9-mal so hoch, aber nicht immer (zweite Zeile). In zwei Läufen mit 2 Jahren Schutz war es das 15- und 17-Fache, aber nur rechnerisch: Im Tal war dort weniger als ein Mensch auf der ganzen Erde infiziert, real wäre die Infektion erloschen.
- **Der Takt** ist etwas kürzer als der Impfabstand, in der vorletzten Zeile etwa halb so lang.
- **Wellen trotz stabilem Gleichgewicht** kommen vor: R0 = 3, Schutz 1 Jahr (50 %), Abstände ±15 %. Nach einem kleinen Anstoß wird es ruhig, nach einem großen bleiben Wellen bis 2,6 %. In der vorletzten Zeile gibt es je nach Start eine zweite Welle mit Gipfel 7,2 %. Sie ist nur rechnerisch: Ihr Tal liegt bei einem Billiardstel der Bevölkerung, real wäre die Infektion erloschen.
- **Sehr tiefe Täler** wie in der vierten Zeile hieße: in einer echten Stadt stirbt die Infektion dort aus oder wird neu eingeschleppt. Mit ständiger schwacher Einschleppung blieben die Wellen, in dieser Zeile mit Gipfel 5,1 %.

### Gegenprobe

- Bei plausiblen Raten ist der Effekt **nicht die Regel**: Mit ganz oder gar nicht verlorenem Schutz war das Gleichgewicht bei regelmäßigen Abständen in 135 von 166 Fällen stabil, mit allmählichem in 72 von 166.
- Werden **nur Ungeschützte** geimpft, hängt die Zahl der Infizierten gar nicht von den Abständen ab (Satz 4). In 5 von 8 Beispielen verschwand die Infektion, in den drei anderen war das Gleichgewicht stabil. Mit gleich vielen Impfungen war diese Regel dort die wirksamste.
- Läuft der **Impfkalender trotz Infektion weiter**, blieb das Gleichgewicht in denselben 8 Beispielen stabil, und regelmäßige Abstände bringen trotzdem weniger Infizierte. In echten Programmen dürfte es dazwischen liegen.
- Mit realistischerem Infektionsverlauf (drei Stufen oder 3 Tage Latenz) war das Gleichgewicht bei regelmäßigen Abständen in 5 und 6 von 8 Beispielen instabil, im Grundmodell in 7 von 8.

### Warum entstehen die Wellen?

Eine Welle stellt bei vielen Menschen gleichzeitig die Uhr. Sind die Abstände sehr regelmäßig, werden diese Menschen später auch gleichzeitig wieder geimpft. Dadurch schwankt die Zahl der Empfänglichen im Takt des Impfabstands. Passt er zum eigenen Takt der Epidemie, schaukelt sich beides auf. Streuen die Abstände, verwischt sich das.

## 4. Wie unterschiedlich müssen Schutzdauer oder Abstände sein?

- **Abstände rein zufällig:** Bei ganz oder gar nicht verlorenem Schutz reicht eine Streuung der Schutzdauer ab 71 % aus, **wenn die Schutzdauer Gamma-verteilt ist** (Handbeweis, Satz 1). Gamma-verteilt heißt: eine übliche Kurvenform mit einem Gipfel oder stetigem Abfall, bei der Mittelwert und Streuung alles festlegen. Für andere Formen reicht die Streuung allein nicht: Hält der Schutz bei der einen Hälfte kurz und bei der anderen genau 19/3-mal so lang, streut er um 73 %, und trotzdem fand sich ein instabiles Gleichgewicht (R0 = 3, `SATZ.md`, Abschnitt 3). Gerechnet lag die Grenze zwischen 35 und 50 %, bei allmählichem Verlust zwischen 50 und 70 %.
- **Abstände ±10 %:** Unterschiedliche Schutzdauer allein hilft dann wenig. Selbst bei 100 bis 140 % Streuung fand ich noch instabile Gleichgewichte (bei 140 % nur für R0 bis 2).
- **Abstände genau fest:** Hier reicht keine Streuung der Schutzdauer, wenn der Schutz lang genug hält (Satz 3, für glatte Schutzkurven). „Lang genug“ kann aber extrem lang sein: Bei hohem R0 und seltenen Impfungen blieb das Gleichgewicht in manchen Fällen selbst beim 3000-Fachen der Ansteckungsdauer stabil.
- **Umgekehrt helfen unregelmäßige Abstände schnell.** Bei 71 % oder 100 % Streuung der Schutzdauer habe ich gezielt nach Instabilität gesucht, mit R0 bis 20 und Schutz bis zum 3000-Fachen der Ansteckungsdauer. Das ist absichtlich extrem und **medizinisch nicht plausibel** (bei einer Woche Ansteckung fast 60 Jahre Schutz), es soll nur die Vermutung auf die Probe stellen. Bei Abständen ±35 % fand ich in 1969 Rechnungen keine, bei ±25 % nur 8 in 2152, alle bei allmählichem Verlust.

## 5. Literatur: ist das schon bekannt?

**Nicht gefunden, aber auch nicht ausgeschlossen.** Gelesen, soweit angegeben:

| Arbeit | Was sie sagt | Gelesen |
|---|---|---|
| Foutel-Rodier, Charpentier, Guérin, J. Math. Biol. 2024, arXiv 2306.13633 | Dasselbe Impfmodell. Gleichmäßigere Abstände senken die mittlere Empfänglichkeit ohne Infektion. Prop. 4 beweist für jeden Impfplan: Genau ein Gleichgewicht mit Infektion gibt es genau dann, wenn R0 über einer Schwelle liegt. Seine Stabilität zu beweisen, scheine außer Reichweite. Ihre Simulationen legten nahe, dass es immer stabil ist (Abschnitt 3.3, gerechnet mit Abständen ±50 %). **Als allgemeine Aussage widerspricht dem unser Satz 3** für genau feste Abstände, ihren Rechnungen widerspricht er nicht | Teile, Textsuche |
| El Khalifi, Britton, arXiv 2211.09062 | Am besten impft man, sobald der Schutz unter eine Schwelle fällt. Nichts zu Wellen | Teile |
| Guérin, Zotsa-Ngoufack, arXiv 2505.00601 | Gleiches Impfmodell, Schwelle für das Überdauern, Stabilität nur für einen einfacheren Fall | Teile |
| Zotsa-Ngoufack, arXiv 2609.04601 | Impfkampagnen zu zufälligen Zeitpunkten, Aussterben oder Überdauern | Teile |
| arXiv 2512.02788 | Wellen bei langem Schutz, Impfung nur der Empfänglichen. Dass es auf den Zeitpunkt der Auffrischung ankommt, wird erwähnt, nicht gerechnet | Teile |
| Kovacevic u. a., arXiv 2511.05688 | Impfung ab einem Immunitätsalter, Wellen je nach Kontaktrate. Kein Vergleich der Abstände | Teile |
| arXiv 2501.17305 | Regelmäßige Wiederimpfung, mehrere Gleichgewichte | nur Abstract |

**Lücken.** Die gezielte Websuche nach genau diesem Zielkonflikt hat der Sicherheitsfilter gestoppt (24.12.2026, gegen 23:08 UTC). Sie wurde nicht umformuliert. Die Liste der Arbeiten, die 2306.13633 zitieren, war nicht abrufbar. Nicht gesucht: MathSciNet, zbMATH, Google Scholar, PubMed.
Dass genau feste **Schutzdauer** ohne Impfung Wellen macht, ist seit Langem bekannt (nach meiner Erinnerung Hethcote, Stech, van den Driessche 1981, nicht nachgelesen). Satz 3 ist damit verwandt. Fachleuten kann er bekannt sein.

## 6. Vermutung

**Schon als Handbeweis da (behauptet):** Zu jedem R0 > 1 gibt es bei rein zufälligem Schutzverlust und genügend langem Schutz den Zielkonflikt zwischen genau festen und rein zufälligen Abständen, verglichen bei gleich vielen Impfungen im Gleichgewicht (`SATZ.md`, Abschnitt 6).

**Vermutung (offen).** Im Modell aus Abschnitt 2, für beide Fassungen des Schutzverlusts: Sind Schutzdauer und Impfabstand Gamma-verteilt, streut die Schutzdauer um mindestens 71 % ihres Mittelwerts und der Impfabstand um mindestens 35 %, dann ist jedes Gleichgewicht mit Infektion stabil, für jedes R0, jede Schutzdauer und jede Zahl von Impfungen.
Die 71 % kommen aus Satz 1, die 35 % nur aus der Rechnung. Eine erste Fassung mit 25 % hat die Suche widerlegt (`versuche/auffrischung.md`).

## 7. Teilziele

1. **Wie viel Streuung der Abstände löscht die Wellen?** Satz 3 auf fast feste Abstände ausweiten. Hinweis aus 25 Rechnungen mit ganz oder gar nicht verlorenem Schutz: Instabil war es nur, solange die Streuung in Tagen kleiner war als etwa ein Viertel des eigenen Takts der Epidemie (2π/√(Fγ), F = Ansteckungsgefahr). Ein Beweis gäbe eine einfache Faustregel im Modell.
2. **Satz 1 von rein zufälligen auf mäßig streuende Abstände ausdehnen**, zuerst für ganz oder gar nicht verlorenen Schutz. Das wäre der Kern der Vermutung.
3. **Mittelwert in der Welle:** Beweisen oder widerlegen, dass auch der Durchschnitt über eine Welle nie über dem ruhigen Wert mit zufälligen Abständen und gleich vielen Impfungen liegt. In allen Simulationen war es so, Satz 2 sagt es nur für Gleichgewichte.

**Mein Rat:** zuerst die Sätze 1 bis 3 von einer anderen Sitzung prüfen lassen, dann Teilziel 1.

## 8. Verlässlichkeit

- **Zwei Rechenwege** für die Stabilität (`model.py`, `stages.py`): 51 Zufallsfälle und 3 Rasterfälle, keine Abweichung in der Zahl der Nullstellen. Die Simulation (`simulate.cpp`) rechnet ohne Linearisierung. Sie zeigt dieselben ruhigen Werte auf 5 % genau, und der Gipfel einer Welle ändert sich bei viermal feinerer Schrittweite nicht nennenswert.
- **Exaktes Beispiel** mit strengen Fehlerschranken: `SATZ.md`, Abschnitt 7.
- **Positivkontrolle** der Suche zur Vermutung: Bei ±10 % findet sie 527 instabile von 2361.
- Raster und Suche sind Hinweise, kein Beleg. Alles neu erzeugen: `run_all.sh`.
