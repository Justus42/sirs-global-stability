# Wann entstehen Epidemiewellen von selbst, und was macht Impfen damit?

Stand 23.12.2026, Claude Opus 5.6. Literatur und Rechnung, **kein Prüfurteil**. Der Handbeweis zur Regel steht in `SATZ.md`. Kein Mathematiker hat das geprüft.
Zeichen: [V] Volltext, [T] Teile, [A] nur Abstract oder Suchauszug, [E] eigene, ungeprüfte Überlegung, [N] eigene Rechnung (Numerik ist ein Hinweis, kein Beleg).

## 1. Antwort

1. **Zwei Fragen, die man trennen muss.** Kann das Gleichgewicht instabil sein, sodass kleinste Störungen zu Wellen wachsen? Und gibt es Dauerwellen, die erst ein größerer Ausbruch auslöst, während das Gleichgewicht stabil bleibt? Beides kommt vor.
   Eine frühere Fassung hat das vermischt. Der Prüfer hat es gefunden (`pruefungen/pr-163.md`).
2. **Ohne Impfung [N].** Instabil wird das Gleichgewicht nur, wenn der Schutz bei fast allen ähnlich lang hält: Die Streuung lag bei Gamma-verteilter Schutzdauer in allen gerechneten Fällen höchstens bei 61 % des Mittelwerts.
   Dauerwellen nach einem Ausbruch gibt es auch bei etwas größerer Streuung. Ab 71 % gibt es in einer Stadt ohne Impfung keine: Dort läuft jeder infizierte Start ins Gleichgewicht (`../immunstufen/SATZ.md`, Satz 3 Teil 1). Für den Bereich darunter habe ich keine Grenze. Lässt der Schutz exponentiell nach, gibt es keine Dauerwellen (`../immunstufen/SATZ.md`, Satz 3, dort für eine Stadt ohne Impfung).
3. **Impfen kann Wellen einschalten, aber selten [N].** Mittleres Impfen macht das Gleichgewicht in 12 von 75 Rasterfällen instabil. In **10 dieser 12** gibt es nach einem Ausbruch schon ohne Impfung Dauerwellen, und die sind höher als die mit Impfung.
   In zwei Rasterfällen und im Beispiel der Abbildung fand ich ohne Impfung aus keinem Start Wellen, mit Impfung immer. Im Beispiel der Abbildung liegt der Gipfel mit Impfung auf Dauer über dem ruhigen Wert ohne Impfung, in den beiden Rasterfällen je nach Impfrate darüber oder darunter.
   Das Beispiel ist empfindlich: Schon bei R0 = 2,8 statt 3 gibt es auch ohne Impfung Dauerwellen. Im Mittel sinkt die Zahl der Infizierten immer.
4. **Wann das nicht passieren kann [E].** Ist der Schutz nach Infektion so breit gestreut, dass er das Gleichgewicht bei keinem R0 instabil macht, dann tut es auch Impfen der Empfänglichen in einer Stadt nicht (Abschnitt 4, Handbeweis in `SATZ.md`). Über Wellen nach großen Ausbrüchen sagt das nichts.
5. **Mehrere Städte [N].** In 52 gerechneten Paaren, in denen jede Stadt allein ein stabiles Gleichgewicht hat, blieb es auch gekoppelt stabil. Dass die Kopplung allein es instabil machen kann, zeigt das exakte Beispiel in `../immunstufen/SATZ.md`.
   Impfen in nur einer Stadt machte es in 2 dieser 52 Paare instabil, Impfen in beiden in 14. Ob dort schon ohne Impfung Wellen möglich sind, habe ich nicht geprüft.
6. **Echte Krankheiten.** Für Covid mit R0 = 8,2 müsste die Streuung ohne Impfung unter 5 bis 11 % liegen, damit das Gleichgewicht instabil wird. Mit Impfung liegt die Grenze bei etwa 15 %, **wenn der Impfschutz so lange hält wie der Schutz nach Infektion**.
   Hält er länger, liegt sie höher: bei doppelter Dauer bis etwa 20 %, bei fünffacher bis etwa 32 %. Eine Streuung unter 20 % halte ich für unplausibel, eine Quelle dafür habe ich nicht. Wie lange der Impfschutz im Vergleich hält, habe ich nicht geprüft. Für Grippe hängt das Ergebnis stark von Einzelheiten ab.
   Für RSV fehlt uns eine belegte Zahl für R0. Die Winterwellen erklärt das Modell nicht, denn Jahreszeiten und neue Varianten fehlen darin.

**Stand:** Die Sätze in `SATZ.md` hat eine andere Sitzung geprüft und für richtig befunden, der Status bleibt „behauptet“, weil es kein Lean gibt. Die letzten Textänderungen an diesem Bericht (Befunde 11 bis 15 der Nachprüfung) liegen nach dem geprüften Stand.
**Einschätzung:** Die Regel ist klar, aber ihr Beweis ist kurz und sie kann Fachleuten bekannt sein. Der praktische Wert ist begrenzt: Sie sagt, welche Größe man messen müsste, nicht, wie man impfen soll.

![Wellen und Impfung](results/wellen.png)

Oben: größte Streuung (Standardabweichung durch Mittelwert), bei der das Gleichgewicht ohne Impfung instabil ist. Nicht jeder Punkt unter einer Linie ist instabil, und **über den Linien kann es nach einem Ausbruch trotzdem Dauerwellen geben**.
Unten: R0 = 3, 7 Tage ansteckend, Schutz im Mittel 1 Jahr, Streuung 25 %. Beide Kurven beginnen mit demselben Ausbruch, gezeigt ist der Zustand lange danach. Ohne Impfung 1,26 % Infizierte, mit Impfung im Mittel 0,50 %, im Gipfel 3,1 %, im Tal 0,004 %.
Der erste Ausbruch selbst ist in beiden Fällen viel höher und nicht gezeigt.

## 2. Modell

- Wer sich ansteckt, ist im Mittel eine Zeiteinheit ansteckend und danach voll geschützt. P(t) ist der Anteil, der nach der Zeit t noch geschützt ist, T der Mittelwert der Schutzdauer. Danach ist man wieder voll empfänglich.
- **Impfart A:** Nur Empfängliche werden geimpft, Rate p, eigene Schutzkurve P_v mit Mittel T_v. **Impfart B:** Alle nicht Infizierten werden geimpft, unabhängig vom Status, der Schutz beginnt neu.
- **„Instabil“** heißt: Das Gleichgewicht mit Infektion ist linear instabil (Nullstelle mit positivem Realteil). **„Dauerwellen“** heißt: Die Simulation schwingt am Ende gleichmäßig weiter. Eine Impfrate „schaltet Wellen ein“ nur, wenn ohne Impfung aus allen gerechneten Starts Ruhe folgt. Das ist ein Hinweis, kein Beweis.
- In den Programmen und Ausgabedateien `survey`, `vaccination`, `theorem_check`, `rule` und `cities` heißt „waves“ nur: instabiles Gleichgewicht. `simulate` startet nur nahe am Gleichgewicht.
- Es fehlen: Jahreszeiten, neue Varianten, Geburten, Altersgruppen, Zufall, teilweiser Schutz und Impfkampagnen zu festen Zeiten. Schutz ist „alles oder nichts“.

Charakteristische Gleichung für Impfart A [E], mit P̂ als Laplace-Transformierter und F = (R0 − 1 − pT_v)/(1 + T):

```
z (1 + p P̂_v(z)) + F (1 + P̂(z)) = 0
```

## 3. Ergebnisse der Rechnung [N]

**Größte Streuung mit instabilem Gleichgewicht ohne Impfung, in Prozent des Mittelwerts** (Auszug, `results/survey.txt`)

| Schutzdauer / Ansteckungsdauer | R0 = 1,28 | 2 | 3 | 5 | 8,2 |
|---|---|---|---|---|---|
| 20 | 0 | 37 | 28 | 17 | 11 |
| 52 | 45 | 27 | 16 | 12 | 8 |
| 150 | 53 | 19 | 12 | 8 | 6 |
| 450 | 24 | 9 | 8 | 5 | 4 |

- **Der Verlauf der Ansteckung zählt mit.** Mit Latenzzeit steigt der Wert bei 380 und R0 = 1,28 von 23 auf 55 %.
- **Impfen kann den Wert erhöhen** (`results/bounds.txt`, größter Wert über alle Impfraten, **Impfschutz genauso verteilt wie der Schutz nach Infektion**): Covid von 5 bis 11 auf 14 bis 15 %, Grippe mit R0 = 1,28 von 14 bis 57 auf 53 bis 57 %.
  Bei anderer Dauer des Impfschutzes verschiebt sich die Grenze. Werte des Prüfers für R0 = 8,2 ohne Latenzzeit (`pruefungen/pr-163.md`, Befund 11, Schutz nach Infektion 39, 52 und 167 Ansteckungsdauern):

  | Impfschutz, verglichen mit dem Schutz nach Infektion | Grenze für die Streuung des Schutzes nach Infektion |
  |---|---|
  | halb so lang | 10 bis 13 % |
  | gleich lang | 11 bis 15 % |
  | doppelt so lang | 16 bis 20 % |
  | fünfmal so lang | 28 bis 32 % |
  | fünfzigmal so lang (Grenzfall) | 42 bis 51 % |

  Sehr langer Impfschutz braucht nur eine kleine Impfrate und wirkt fast wie ein kleineres R0, und dort liegt die Grenze höher. Bei Grippe (380, R0 = 1,28) ist der Effekt klein: 44 bis 58 %.

- **Impfen macht das Gleichgewicht instabil:** 12 von 75 Fällen bei Impfart A, 8 von 75 bei B (`results/vaccination.txt`). Das Raster ist willkürlich, die Quote ist keine Wahrscheinlichkeit.
- **Bei genügend hoher Impfrate ist es immer wieder stabil [E],** noch bevor die Infektion verschwindet. Für F gegen 0 bei p > 0 kann eine Nullstelle mit Re z ≥ 0 nur gegen 0 gehen, dort ist sie aber negativ (Begründung aus dem Prüfbericht). Manchmal geschieht das erst bei 98 bis 99 % der Rate, die ausrottet.

**Gibt es die Wellen schon ohne Impfung?** Die 12 Fälle bei Impfart A, je 12 Starts vom Gleichgewicht bis zum Ausbruch (`results/cases.txt`, Stufenzahl ganzzahlig neben der Streuung):

| Schutzdauer | Streuung | R0 | ohne Impfung: Starts mit Dauerwellen | Gipfel ohne Impfung | Gipfel mit Impfung (Mitte des instabilen Bereichs) |
|---|---|---|---|---|---|
| 52 | 10 % | 8,2 | 0 von 12 | ruhig bei 1,66 % | 6,0 % |
| 52 | 20 % | 3 | 4 | 27 % | 4,3 % |
| 52 | 30 % | 2 | 10 | 13 % | 4,0 % |
| 380 | 10 % | 3 | 5 | 28 bis 30 % | 2,3 % |
| 380 | 10 % | 5 | 4 | 46 % | 0,53 % |
| 380 | 10 % | 8,2 | 0 von 12 | ruhig bei 0,23 % | 0,14 % |
| 380 | 20 % | 2 | 5 | 15 % | 0,17 % |
| 380 | 20 % | 3 | 3 | 26 % | 0,10 % |
| 380 | 30 % | 1,28 | 8 | 2,5 % | 0,21 % |
| 380 | 30 % | 2 | 3 | 12 % | 0,07 % |
| 380 | 41 % | 1,28 | 8 | 2,0 % | 0,24 % |
| 380 | 50 % | 1,28 | 8 | 1,0 % | 0,18 % |

Mit Impfung endeten alle 12 Starts in jedem Fall in Dauerwellen. Die Gipfel in der letzten Spalte gelten nur für die eine gerechnete Impfrate. Der Prüfer hat weitere Raten gerechnet (Befund 12):
In den beiden Fällen ohne Wellen vor der Impfung (R0 = 8,2) liegt der Gipfel je nach Rate über oder unter dem ruhigen Wert. Bei Schutzdauer 380 sind es 0,82 bis 0,31 % bei 90 bis 94 % der ausrottenden Rate, statt 0,23 %. In den zehn übrigen Fällen ist er bei keiner Rate höher als ohne Impfung.

**Das Beispiel der Abbildung** (R0 = 3, 16 Stufen, Schutzdauer 52, vom Prüfer vorgeschlagen, `results/starts.txt`):

| Dosen je 100 Personen und Jahr | Starts | Ergebnis | Mittel infiziert | Gipfel | Tal |
|---|---|---|---|---|---|
| 0 | 200 | alle ruhig | 1,26 % | 1,26 % | 1,26 % |
| 40 | 200 | alle dieselbe Dauerwelle, alle 1,25 Jahre | 0,50 % | 3,1 % | 0,004 % |
| 62 | 200 | alle ruhig | 0,09 % | 0,09 % | 0,09 % |

- Die Starts reichen von einem Infizierten auf 1 Milliarde bis 50 %, mit bis zu 94 % Geschützten, die gleichmäßig, gebündelt oder zufällig verteilt sind.
- Hört man in der Dauerwelle auf zu impfen (24 verschiedene Zeitpunkte), wird es jedes Mal ruhig. Senkt man die Impfrate schrittweise, verschwindet die Welle zwischen 65 und 60 % von 40 Dosen.
- **Das Beispiel ist empfindlich.** Schon bei R0 = 2,8 statt 3 oder bei 19 statt 16 Stufen (Streuung 23 statt 25 %) gibt es auch ohne Impfung Dauerwellen, mit Gipfel um 19 bzw. 23 % (Prüfbericht, Befund 13).
- Die beiden Rasterfälle ohne Wellen (R0 = 8,2, Streuung 10 %) blieben ohne Impfung auch aus je 150 solchen Starts immer ruhig.
- **Das frühere Beispiel hielt nicht:** Bei R0 = 2 und Streuung 33 % endeten ohne Impfung 57 von 60 Starts in Dauerwellen mit Gipfel 10,8 %. Impfen mit 15 Dosen senkt den Gipfel dort auf 4,9 %.
- **Sehr tiefe Täler:** Ohne Impfung fällt der Anteil Infizierter in den Dauerwellen oft unter eins zu einer Milliarde, teils weit unter eine Person auf der Erde. In Wirklichkeit wäre die Infektion dort verschwunden. Das Modell kennt kein Aussterben.

**Warum Impfen beides kann [E].** Kleine Schwankungen haben eine Eigenperiode von etwa 2π/√F. Sie wachsen, wenn die Menschen, die ihren Schutz verlieren, gebündelt und im richtigen Takt zurückkommen. Impfen dämpft direkt, senkt aber F und verlängert die Periode. Dadurch kann das System in den passenden Takt hineinrutschen und bei mehr Impfung wieder heraus.
Als Faustregel für das Gleichgewicht, wenn F klein ist und auch |E e^(−i√F·T)| klein bleibt: instabil, wenn −√F·E[sin(√F·T)] > F + p(1 − E[cos(√F·T_v)]), T und T_v als zufällige Schutzdauern. Im Zufallstest (9.000 Fälle, `results/rule.txt`) war sie bei 7 von 1.565 Meldungen „instabil“ falsch, übersah aber 1.001 von 2.559 instabilen Fällen. Sie taugt zum Verstehen, nicht als Grenze.

## 4. Die Regel

Aussage, Voraussetzungen und Handbeweis stehen in `SATZ.md`, **Status behauptet**, von einer anderen Sitzung geprüft, ohne Lean.

- **Eine Stadt:** Macht der Schutz nach Infektion allein das Gleichgewicht bei keinem R0 instabil (Bedingung (B) dort), dann auch nicht zusammen mit Impfung der Empfänglichen, bei jeder Impfrate und jeder Schutzkurve der Impfung.
- **Mehrere Städte:** Dasselbe, wenn in jeder Stadt auch die Impfung ihre Bedingung (B_v) erfüllt. Darin steckt die **Impfrate**: Dieselbe Schutzkurve kann sie bei kleiner Rate erfüllen und bei großer verletzen. Ganz weglassen kann man sie nicht (Gegenbeispiel im Prüfbericht).
- **Gegenstück:** ein exaktes Beispiel, in dem mittleres Impfen das Gleichgewicht instabil macht.
- **Wann die Bedingung gilt:** bei Gamma-Verteilung mit Streuung ab 71 % immer. Bei fester Dauer nur bis T ≈ 4,6 Ansteckungsdauern, also bei keiner der drei Krankheiten.
- **Test [N]:** 10.268 Zufallsfälle mit Voraussetzung, nie instabil, ohne sie 1.182 von 9.732. Städte: 483 Fälle, nie instabil, ohne Voraussetzung 32 in 1.299 (`results/theorem_check.txt`).

## 5. Abstand zu echten Krankheiten

| | Ansteckung | Schutz | R | Folge |
|---|---|---|---|---|
| Covid | Omikron: am Tag 7 noch 52 % Virus in Kultur ([Keske 2023](https://doi.org/10.1016/j.cmi.2022.07.009) [A]); gerechnet mit 7 Tagen | Schutz vor erneuter Infektion nach 40 Wochen 78,6 % (vor Omikron), 36,1 % (BA.1) ([Stein 2023](https://doi.org/10.1016/S0140-6736%2822%2902465-5) [A]); bei exponentiellem Verlauf im Mittel 3,2 bzw. 0,75 Jahre [E] | im Mittel 8,2, eine Übersicht ([Liu, Rocklöv 2022](https://doi.org/10.1093/jtm/taac037) [A]) | instabil nur bei Streuung unter 5 bis 11 % ohne, unter 14 bis 15 % mit Impfung bei gleich langem Impfschutz, bei längerem höher |
| Grippe | Virusausscheidung 4,8 Tage ([Carrat 2008](https://doi.org/10.1093/aje/kwm375) [A]) | halbiert in 3,5 bis 7 Jahren ([Ranjeva 2019](https://doi.org/10.1038/s41467-019-09652-6) [T]) | saisonal im Median 1,28 ([Biggerstaff 2014](https://doi.org/10.1186/1471-2334-14-480) [A]) | Schutz im Mittel 5 bis 10 Jahre: instabil nur unter 14 bis 57 % ohne, unter 53 bis 57 % mit Impfung bei gleich langem Impfschutz, je nach Ansteckungsverlauf. Dauerwellen auch darüber |
| RSV | Ausscheidung 4,5 Tage bei Kindern ([Okiro 2010](https://doi.org/10.1186/1471-2334-10-15) [A]), Abstand zwischen Fällen 7,5 Tage ([Vink 2014](https://doi.org/10.1093/aje/kwu209) [A]) | nach 2 Monaten etwa die Hälfte, nach 8 Monaten zwei Drittel erneut infizierbar, 15 Erwachsene ([Hall 1991](https://doi.org/10.1093/infdis/163.4.693) [A]) | keine belegte Zahl | früher, abflachender Verlust spricht gegen Wellen |

- **Die Streuung der Schutzdauer ist für keine der drei Krankheiten gemessen, soweit ich sah.** Ranjeva u. a. setzen für einen Teil des Schutzes einen exponentiellen Verlauf voraus. Das ist eine Annahme, kein Messergebnis.
- R bei Grippe ist der Wert in einer teils immunen Bevölkerung, nicht R0. Das echte R0 liegt höher, dann wird die Grenze strenger.
- Schutz lässt eher allmählich nach als schlagartig. Ob die Regel dann gilt, ist nicht gerechnet.
- Bei saisonalen Coronaviren waren erneute Infektionen nach 12 Monaten häufig ([Edridge 2020](https://doi.org/10.1038/s41591-020-1083-1) [A]).

## 6. Was schon bekannt ist

| Arbeit | Inhalt | Abstand zu uns |
|---|---|---|
| [Blyuss, Kyrychko 2012, arXiv 1201.4587](https://arxiv.org/abs/1201.4587) [V] | Eine Stadt, verteilte Schutzdauer, Wellen numerisch | Keine Impfung. **Sie nennen die Wirkung der Impfung ausdrücklich als offene Frage.** Vorsicht: Abb. 4 dort zeigt laut Prüfbericht Instabilität bei exponentiellem Schutz, das ließ sich nicht nachvollziehen |
| [Brauer, van den Driessche, Wang 2008](https://doi.org/10.1016/j.mbs.2008.05.001) [A] | Feste Schutzdauer, zwei Städte: Reisen kann Wellen dämpfen, verstärken oder verschieben | Dass zwei ruhige Städte zusammen Wellen machen, steht dort nicht. Im Repo stand bisher „nur Titel“ |
| [Leung u. a. 2018, arXiv 1708.02809](https://arxiv.org/abs/1708.02809) [V] | Keuchhusten: höhere Impfquote führt zu Wellen und höheren Gipfeln | **„Impfen kann Wellen auslösen“ ist also nicht neu.** Dort braucht es aber eine starke Auffrischung durch Kontakt, hier nicht |
| [Heffernan, Keeling 2009](https://doi.org/10.1098/rspb.2009.0057) [A] | Masern: Nachlassen über 40 bis 80 Jahre und Impfquote über 70 % ergeben große Schwingungen | Ebenfalls mit Auffrischung |
| [Scarabel u. a. 2025, arXiv 2511.09196](https://arxiv.org/abs/2511.09196) [V] | Gamma-Dauer, eine Stadt, mehrere stabile Verläufe möglich | Keine Impfung, als Erweiterung genannt. Warnung vor gerundeter Stufenzahl siehe unten |
| [2411.02146](https://arxiv.org/abs/2411.02146) [V] | Form der Verteilung bestimmt die Wellen | Keine Impfung |
| [2512.02788](https://arxiv.org/abs/2512.02788) [V] | Impfung, fester Schutz und danach exponentieller Verlust, Wellen ab einer Dauer | Keine Aussage zum Einfluss der Impfrate |
| [Kovacevic u. a., arXiv 2511.05688](https://arxiv.org/abs/2511.05688) [T] | Impfung nach Immunitätsalter, numerisch | Keine Bedingung für Wellen |
| [2603.24107](https://arxiv.org/abs/2603.24107) [V] | Impfbereitschaft reagiert auf Infektionen und fördert Wellen | Anderer Mechanismus |
| [El Khalifi, Britton 2022, arXiv 2211.09062](https://arxiv.org/abs/2211.09062) [V], [2501.17305](https://arxiv.org/abs/2501.17305) [T] | Allmähliches Nachlassen, Impfung | Impfbedarf bzw. Gleichgewichte, keine Wellenbedingung |
| [Nakata u. a. 2014](https://doi.org/10.55937/sut/1424972727) [A] | Hinreichende Bedingung für Stabilität ohne Impfung | Volltext ließ sich nicht laden. **Vor einem Beweis lesen** |

- **Neuheit:** Eine Wellenbedingung für beliebige Schutzkurven mit Impfung habe ich nicht gefunden. „Nicht gefunden“ heißt nicht „neu“.
- **Zur Warnung aus 2511.09196, am Original geprüft:** Dort entstehen falsche Verläufe, wenn man eine nicht ganzzahlige Formzahl auf ganze Stufen rundet. Die Grenzen hier rechnen mit der echten Formzahl, die Simulationen nur mit ganzzahligen.
- **Suchweg:** alphaXiv, PubMed, Crossref-Titelsuche, Websuche. Semantic Scholar wies die Abfrage der Zitate von 1201.4587 ab (429). mdpi.com und doi.org waren nicht direkt erreichbar. Nicht gelesen: „Hopf Bifurcation in a Delayed Epidemic Model with Vaccination“ (2022, doi 10.23919/ascc56756.2022.9828194). MathSciNet, zbMATH und Google Scholar habe ich nicht durchsucht.

## 7. Kontrollen

`run_all.sh` erzeugt alles neu, etwa sechs Minuten auf vier Kernen.

| Kontrolle (`results/controls.txt`) | Ergebnis |
|---|---|
| Bekannte Schwellen aus dem Repo (4,6033; 324; 75,9; 12,6) | alle getroffen |
| Zählung der Nullstellen gegen Eigenwerte des Stufenmodells, Impfart A | 4.000 Fälle, 501 instabil, keine Abweichung |
| dasselbe für Impfart B | 1.500 Fälle, 201 instabil, keine Abweichung |
| dasselbe für zwei Städte | 300 Fälle, 103 instabil, keine Abweichung |
| Zwei-Städte-Beispiel aus `SATZ.md` (`results/cities.txt`) | 0, 0 und gekoppelt 2, wie erwartet |

Beide Rechenwege stammen von derselben Sitzung. Das ist eine Gegenrechnung, keine unabhängige Prüfung.

**Vorfall fürs Logbuch:** Am 23.12.2026 gegen 21:35 Uhr UTC lehnte der Sicherheitsfilter der Websuche eine Literaturanfrage zu gekoppelten Bevölkerungen mit fester Immunitätsdauer ab (Kennzeichen „bio“). Ich habe die Anfrage nicht umformuliert.
