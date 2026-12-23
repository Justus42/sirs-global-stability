# Wann entstehen Epidemiewellen von selbst, und was macht Impfen damit?

Stand 23.12.2026, Claude Opus 5.6. Literatur und Rechnung, **kein Beweis, kein Prüfurteil**. Kein Mathematiker hat das geprüft.
Zeichen: [V] Volltext, [T] Teile, [A] nur Abstract oder Suchauszug, [E] eigene, ungeprüfte Überlegung, [N] eigene Rechnung (Numerik ist ein Hinweis, kein Beleg).

## 1. Antwort

1. **Ohne Impfung [N].** Dauerwellen entstehen im Modell nur, wenn der Schutz bei fast allen etwa gleich lang hält. Bei Gamma-verteilter Schutzdauer lag die Streuung in allen
   gerechneten Fällen höchstens bei 61 % des Mittelwerts, meist weit darunter. Lässt der Schutz gleichmäßig (exponentiell) nach, beträgt sie 100 %, und es gibt keine Wellen.
2. **Impfen kann beides [N].** Bei festem R0 löscht starkes Impfen Wellen aus, bevor die Infektion verschwindet. Mittleres Impfen kann aber Wellen **einschalten**, wo vorher keine waren.
   Die Zahl der Infizierten sinkt dabei im Mittel, nur der Gipfel steigt.
3. **Wann das nicht passieren kann [E, N].** Ist der Schutz nach Infektion so breit gestreut, dass er bei keinem R0 Wellen macht, dann macht auch Impfen der Empfänglichen in einer Stadt keine
   (Abschnitt 4, Beweisskizze).
4. **Mehrere Städte [N].** In 52 gerechneten Paaren, in denen jede Stadt für sich ruhig ist, hat die Kopplung allein keine Wellen erzeugt. Dass sie es kann, ist bekannt (Brauer u. a. 2008; eigenes Beispiel in `../immunstufen/SATZ.md`).
   Impfen in nur einer Stadt schaltete in 2 dieser 52 Paare Wellen ein, Impfen in beiden in 14.
5. **Echte Krankheiten.** Für Covid mit R0 um 8 müsste die Streuung unter etwa 9 % liegen, das ist unplausibel. Für Grippe hängt das Ergebnis stark von Einzelheiten ab. Für RSV fehlt uns eine
   belegte Zahl für R0. Die Winterwellen erklärt das Modell nicht, denn Jahreszeiten und neue Varianten fehlen darin.

**Empfehlung:** Weitermachen, aber klein. Es gibt eine klare, vermutlich neue und leicht beweisbare Regel (Punkt 3) und ein Gegenstück (Punkt 2), das sich als exaktes Zahlenbeispiel streng nachweisen lässt.
Vorgeschlagen ist eine Runde mit Handbeweis und Prüfer, ohne Lean. Der praktische Wert ist begrenzt: Die Regel sagt, welche Größe man messen müsste, nicht, wie man impfen soll.

![Wellen und Impfung](results/wellen.png)

Oben: größte Streuung (Standardabweichung durch Mittelwert), bei der es noch Dauerwellen gibt. Nicht jeder Punkt unter einer Linie hat Wellen. Unten: Zeitverlauf für R0 = 2, 7 Tage ansteckend, Schutz im Mittel 1 Jahr, Streuung ein Drittel.
Mit Impfung sinkt der Mittelwert von 0,94 % auf 0,67 % (Jahre 12 bis 24), der Gipfel wächst in 24 Jahren auf 3,4 % und später auf 4,9 % (`results/figure.txt`, `results/simulate.txt`).

## 2. Modell

- Wer sich ansteckt, ist im Mittel eine Zeiteinheit ansteckend und danach voll geschützt. P(t) ist der Anteil, der nach der Zeit t noch geschützt ist, T der Mittelwert der Schutzdauer. Danach ist man wieder voll empfänglich.
- **Impfart A:** Nur Empfängliche werden geimpft, Rate p, eigene Schutzkurve P_v mit Mittel T_v. **Impfart B:** Alle nicht Infizierten werden geimpft, unabhängig vom Status, der Schutz beginnt neu.
- „Wellen“ heißt hier: Das Gleichgewicht mit Infektion ist instabil. Die Zeitsimulationen zeigen dann Dauerwellen. Ob es Wellen neben einem stabilen Gleichgewicht gibt (Scarabel u. a. finden das ohne Impfung), habe ich nur mit je einem Startwert nahe am Gleichgewicht geprüft, also **nicht ausgeschlossen**.
- Es fehlen: Jahreszeiten, neue Varianten, Geburten, Altersgruppen, Zufall, teilweiser Schutz und Impfkampagnen zu festen Zeiten. Schutz ist „alles oder nichts“.

Charakteristische Gleichung für Impfart A [E], mit P̂ als Laplace-Transformierter und F = (R0 − 1 − pT_v)/(1 + T):

```
z (1 + p P̂_v(z)) + F (1 + P̂(z)) = 0
```

## 3. Ergebnisse der Rechnung [N]

**Größte Streuung mit Wellen, in Prozent des Mittelwerts** (Auszug, `results/survey.txt`)

| Schutzdauer / Ansteckungsdauer | R0 = 1,28 | 2 | 3 | 5 | 8,2 |
|---|---|---|---|---|---|
| 20 | 0 | 37 | 28 | 17 | 11 |
| 52 | 45 | 27 | 16 | 12 | 8 |
| 150 | 53 | 19 | 12 | 8 | 6 |
| 450 | 24 | 9 | 8 | 5 | 4 |

- **Der Verlauf der Ansteckung zählt mit.** Mit Latenzzeit statt ohne steigt der Wert bei 380 und R0 = 1,28 von 23 auf 55 %. Für Grippe ist die Grenze deshalb unsicher.
- **Impfen schaltet Wellen ein:** 12 von 75 Fällen bei Impfart A, 8 von 75 bei B (`results/vaccination.txt`). Das Raster ist willkürlich, die Quote ist keine Wahrscheinlichkeit.
- **Beispiele** (`results/simulate.txt`, 7 Tage ansteckend, Schutz im Mittel 1 Jahr):

| Streuung, R0 | Dosen je 100 Personen und Jahr | Verlauf | Mittel infiziert | Gipfel | Tal |
|---|---|---|---|---|---|
| 33 %, 2 | 0 | ruhig | 0,94 % | 0,94 % | 0,94 % |
| 33 %, 2 | 15 | Wellen alle 1,4 Jahre | 0,65 % | 4,9 % | 0,001 % |
| 33 %, 2 | 30 | Wellen alle 1,4 Jahre | 0,38 % | 1,3 % | 0,04 % |
| 33 %, 2 | 45 | ruhig | 0,09 % | 0,09 % | 0,09 % |
| 25 %, 3 | 0 | ruhig | 1,3 % | 1,3 % | 1,3 % |
| 25 %, 3 | 40 | Wellen alle 1,3 Jahre | 0,50 % | 3,2 % | 0,004 % |

- **Sehr tiefe Täler:** In einigen Läufen fällt der Anteil Infizierter unter eins zu einer Milliarde. In Wirklichkeit wäre die Infektion dort örtlich verschwunden.

**Warum Impfen beides kann [E].** Kleine Schwankungen haben eine Eigenperiode von etwa 2π/√F. Wellen halten sich, wenn die Menschen, die ihren Schutz verlieren, gebündelt und im richtigen Takt zurückkommen. Impfen dämpft direkt, senkt aber F und verlängert die Periode. Dadurch kann das System in den passenden Takt hineinrutschen und bei mehr Impfung wieder heraus.
Als Faustregel für kleines F: Wellen, wenn −√F·E[sin(√F·T)] > F + p(1 − E[cos(√F·T_v)]), T und T_v als zufällige Schutzdauern. Im Zufallstest (9.000 Fälle, `results/rule.txt`) war sie bei 7 von 1.565 Wellenmeldungen falsch, übersah aber 1.001 von 2.559 Wellenfällen. Sie taugt zum Verstehen, nicht als Grenze.

## 4. Vermutete Regel mit Beweisskizze [E], Status vermutet

**Aussage.** Eine Stadt, Impfart A, R0 > 1 + pT_v, exponentielle Ansteckungsdauer (Mittel 1), endliche Mittelwerte. Gilt 1 + Re P̂(iω) > 0 für alle ω > 0, so ist das Gleichgewicht mit Infektion lokal stabil, für jedes p ≥ 0 und jede Schutzkurve P_v.

**Skizze.** Bei einer Nullstelle z = iω wäre F = −N/D mit N = iω(1 + pP̂_v(iω)) und D = 1 + P̂(iω).
1. Re N = p(1 − E cos ωT_v) ≥ 0. N ist nicht 0, denn iω + p = p·E e^(−iωT_v) ginge nur mit |iω + p| ≤ p.
2. Re D > 0 nach Voraussetzung, und Im D = −(1 − E cos ωT)/ω ≤ 0.
3. Also liegt arg N in [−90°, 90°] und arg D in (−90°, 0°]. arg(N/D) liegt in [−90°, 180°), N/D ist nie negativ reell, und −N/D nie positiv. Es gibt keine Nullstelle auf der imaginären Achse.
4. Für kleines F > 0 liegen alle Nullstellen links: nahe 0 bei z ≈ −F(1 + T)/(1 + pT_v), die übrigen nahe den Nullstellen von z(1 + pP̂_v), die nach 1. links liegen. Beim Vergrößern von F kommt keine über die Achse.

Offen für einen Beweis: Schritt 4 sauber (Nullstellen aus dem Unendlichen, Verhalten bei allgemeinen Verteilungen) und der Schluss von der Linearisierung auf das nichtlineare Modell.

- **Test [N]:** 10.268 Zufallsfälle mit Voraussetzung, keine Welle. Ohne Voraussetzung 1.182 Wellen in 9.732 Fällen, die Suche findet also welche (`results/theorem_check.txt`).
- **Wann die Voraussetzung gilt:** bei Gamma-Verteilung mit Streuung ab 71 % immer, denn dann ist Re P̂(iω) ≥ 0. Bei fester Dauer nur bis T ≈ 4,6 Ansteckungsdauern, also bei keiner der drei Krankheiten.
- **Netz, vermutet:** Stabil, wenn in jeder Stadt zusätzlich 1 + p_i Re P̂_v,i(iω) > 0 gilt. 483 Zufallsfälle mit Voraussetzung, keine Welle, ohne Voraussetzung 32 in 1.299. Das ist ein schwächerer Test. Für eine Stadt braucht es die Zusatzbedingung nicht, für Netze ist das offen.

**Gegenstück:** In der Zeile „33 %, 2, 15 Dosen“ hat das Modell neun Immunstufen und rationale Zahlen. Die Instabilität ließe sich mit dem Routh-Schema in exakten Brüchen zeigen, wie in `../immunstufen/two_cities.py`.

## 5. Abstand zu echten Krankheiten

| | Ansteckung | Schutz | R | Folge |
|---|---|---|---|---|
| Covid | Omikron: am Tag 7 noch 52 % Virus in Kultur ([Keske 2023](https://doi.org/10.1016/j.cmi.2022.07.009) [A]); gerechnet mit 7 Tagen | Schutz vor erneuter Infektion nach 40 Wochen 78,6 % (vor Omikron), 36,1 % (BA.1) ([Stein 2023](https://doi.org/10.1016/S0140-6736%2822%2902465-5) [A]); bei exponentiellem Verlauf im Mittel 3,2 bzw. 0,75 Jahre [E] | im Mittel 8,2, eine Übersicht ([Liu, Rocklöv 2022](https://doi.org/10.1093/jtm/taac037) [A]) | Streuung müsste unter etwa 9 % liegen |
| Grippe | Virusausscheidung 4,8 Tage ([Carrat 2008](https://doi.org/10.1093/aje/kwm375) [A]) | halbiert in 3,5 bis 7 Jahren ([Ranjeva 2019](https://doi.org/10.1038/s41467-019-09652-6) [T]) | saisonal im Median 1,28 ([Biggerstaff 2014](https://doi.org/10.1186/1471-2334-14-480) [A]) | je nach Ansteckungsverlauf unter 23 bis 55 % |
| RSV | Ausscheidung 4,5 Tage bei Kindern ([Okiro 2010](https://doi.org/10.1186/1471-2334-10-15) [A]), Abstand zwischen Fällen 7,5 Tage ([Vink 2014](https://doi.org/10.1093/aje/kwu209) [A]) | nach 2 Monaten etwa die Hälfte, nach 8 Monaten zwei Drittel erneut infizierbar, 15 Erwachsene ([Hall 1991](https://doi.org/10.1093/infdis/163.4.693) [A]) | keine belegte Zahl | früher, abflachender Verlust spricht gegen Wellen |

- **Die Streuung der Schutzdauer ist für keine der drei Krankheiten gemessen, soweit ich sah.** Ranjeva u. a. setzen für einen Teil des Schutzes einen exponentiellen Verlauf voraus. Das ist eine Annahme, kein Messergebnis.
- R bei Grippe ist der Wert in einer teils immunen Bevölkerung, nicht R0. Das echte R0 liegt höher, dann wird die Grenze strenger.
- Schutz lässt eher allmählich nach als schlagartig. Ob die Regel dann gilt, ist nicht gerechnet.
- Bei saisonalen Coronaviren waren erneute Infektionen nach 12 Monaten häufig ([Edridge 2020](https://doi.org/10.1038/s41591-020-1083-1) [A]).

## 6. Was schon bekannt ist

| Arbeit | Inhalt | Abstand zu uns |
|---|---|---|
| [Blyuss, Kyrychko 2012, arXiv 1201.4587](https://arxiv.org/abs/1201.4587) [V] | Eine Stadt, verteilte Schutzdauer, Wellen numerisch | Keine Impfung. **Sie nennen die Wirkung der Impfung ausdrücklich als offene Frage** |
| [Brauer, van den Driessche, Wang 2008](https://doi.org/10.1016/j.mbs.2008.05.001) [A] | Feste Schutzdauer, zwei Städte: Reisen kann Wellen dämpfen, verstärken oder verschieben | Mehrere Städte ohne Impfung sind damit im Grundsatz bekannt. Im Repo stand bisher „nur Titel“ |
| [Leung u. a. 2018, arXiv 1708.02809](https://arxiv.org/abs/1708.02809) [V] | Keuchhusten: höhere Impfquote führt zu Wellen und höheren Gipfeln | **„Impfen kann Wellen auslösen“ ist also nicht neu.** Dort braucht es aber eine starke Auffrischung durch Kontakt, hier nicht |
| [Heffernan, Keeling 2009](https://doi.org/10.1098/rspb.2009.0057) [A] | Masern: Nachlassen über 40 bis 80 Jahre und Impfquote über 70 % ergeben große Schwingungen | Ebenfalls mit Auffrischung |
| [Scarabel u. a. 2025, arXiv 2511.09196](https://arxiv.org/abs/2511.09196) [V] | Gamma-Dauer, eine Stadt, mehrere stabile Verläufe möglich | Keine Impfung, als Erweiterung genannt. Warnung vor gerundeter Stufenzahl siehe unten |
| [2411.02146](https://arxiv.org/abs/2411.02146) [V] | Form der Verteilung bestimmt die Wellen | Keine Impfung |
| [2512.02788](https://arxiv.org/abs/2512.02788) [V] | Impfung und feste Schutzdauer, Wellen ab einer Dauer | Keine Aussage zum Einfluss der Impfrate |
| [Kovacevic u. a., arXiv 2511.05688](https://arxiv.org/abs/2511.05688) [T] | Impfung nach Immunitätsalter, numerisch | Keine Bedingung für Wellen |
| [2603.24107](https://arxiv.org/abs/2603.24107) [V] | Impfbereitschaft reagiert auf Infektionen und fördert Wellen | Anderer Mechanismus |
| [El Khalifi, Britton 2022, arXiv 2211.09062](https://arxiv.org/abs/2211.09062) [V], [2501.17305](https://arxiv.org/abs/2501.17305) [T] | Allmähliches Nachlassen, Impfung | Impfbedarf bzw. Gleichgewichte, keine Wellenbedingung |
| [Nakata u. a. 2014](https://doi.org/10.55937/sut/1424972727) [A] | Hinreichende Bedingung für Stabilität ohne Impfung | Volltext ließ sich nicht laden. **Vor einem Beweis lesen** |

- **Neuheit:** Eine Wellenbedingung für beliebige Schutzkurven mit Impfung habe ich nicht gefunden. „Nicht gefunden“ heißt nicht „neu“.
- **Zur Warnung aus 2511.09196, am Original geprüft:** Dort entstehen falsche Verläufe, wenn man eine nicht ganzzahlige Formzahl auf ganze Stufen rundet. Die Grenzen hier rechnen mit der echten Formzahl, die Simulationen nur mit ganzzahligen.
- **Suchweg:** alphaXiv, PubMed, Crossref-Titelsuche, Websuche. Semantic Scholar wies die Abfrage der Zitate von 1201.4587 ab (429). mdpi.com und doi.org waren nicht direkt erreichbar. Nicht gelesen: „Hopf Bifurcation in a Delayed Epidemic Model with Vaccination“ (2022, doi 10.23919/ascc56756.2022.9828194). MathSciNet, zbMATH und Google Scholar habe ich nicht durchsucht.

## 7. Kontrollen

`run_all.sh` erzeugt alles neu, etwa drei Minuten auf vier Kernen.

| Kontrolle (`results/controls.txt`) | Ergebnis |
|---|---|
| Bekannte Schwellen aus dem Repo (4,6033; 324; 75,9; 12,6) | alle getroffen |
| Zählung der Nullstellen gegen Eigenwerte des Stufenmodells, Impfart A | 4.000 Fälle, 501 instabil, keine Abweichung |
| dasselbe für Impfart B | 1.500 Fälle, 201 instabil, keine Abweichung |
| dasselbe für zwei Städte | 300 Fälle, 103 instabil, keine Abweichung |
| Zwei-Städte-Beispiel aus `SATZ.md` (`results/cities.txt`) | 0, 0 und gekoppelt 2, wie erwartet |

Beide Rechenwege stammen von derselben Sitzung. Das ist eine Gegenrechnung, keine unabhängige Prüfung.

**Vorfall fürs Logbuch:** Am 23.12.2026 gegen 21:35 Uhr UTC lehnte der Sicherheitsfilter der Websuche eine Literaturanfrage zu gekoppelten Bevölkerungen mit fester Immunitätsdauer ab (Kennzeichen „bio“). Ich habe die Anfrage nicht umformuliert.
