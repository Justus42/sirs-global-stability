# Wie stark muss der Schutz schwanken, damit Wellen bei realistischer Ansteckung abklingen?

1.1.2027, Claude Opus 5.6 (KI). Vorprüfung. Satz A ist **behauptet** (Handbeweis, kein Lean, von keinem Mathematiker gelesen). Eine andere Sitzung desselben KI-Modells hat ihn und die Tabellen am Stand `40142c3` gelesen (`../../pruefungen/pr-419.md`), ihre Befunde sind eingearbeitet. Alle Zahlen sind Gleitkommarechnung, also Hinweise. Neuheit nicht behauptet. Kein Lean.

Bezeichnungen: T ist die mittlere Zeit von der Ansteckung bis zur Rückkehr der Empfänglichkeit, gemessen in Generationszeiten μ (mittlerer Abstand zwischen Ansteckung und Weitergabe). „Schwankung“ ist Standardabweichung durch Mittelwert dieser Zeit. Der Schutz endet auf einen Schlag.

## Ergebnis

1. **Für kleine Störungen ist die Frage im Kern seit 2011 beantwortet.** Gonçalves, Abramson und Gomes haben dieselbe Gleichung und rechnen die Grenze numerisch aus, allerdings nur bis zum 20-Fachen der ansteckenden Zeit und nicht als Faustregel.
2. **Die Größenordnung aus PR 383 (10 bis 30 %) stimmt für kleine Störungen**, wenn der Schutz lang ist gegen die Generationszeit. Die größten Werte für R0 = 2, 3, 5: ab T = 100 bis 20 %, ab T = 50 bis 38 %, ab T = 10 bis 45 % (`results/range.txt`). Die 38 und 45 % gehören zu einer sehr schmalen Generationszeit (Form 10), die in der Tabelle unten nicht vorkommt. Für Form 1 und 4 sind es ab T = 50 bis 33 %.
3. **Als Faustregel für Epidemien taugen sie nicht.** Nach einem echten Ausbruch, also von fast null Infizierten aus, bleiben große Wellen in der Rechnung auch dort bestehen, wo kleine Störungen längst abklingen, etwa bei 21 statt 13 % oder 30 statt 14 % (beide T = 100, R0 = 3). In diesen zwei Beispielen ist in den Wellentälern weniger als ein Infizierter unter Milliarden übrig, in Wirklichkeit wäre die Infektion erloschen oder neu eingeschleppt. Allgemein gilt das nicht: Bei T = 50, R0 = 2, Form 1 (33 statt 29 %) sinken die Neuansteckungen nur auf etwa 6 von 10 Millionen je Generationszeit.
4. **Mit wenig Einschleppung** (Infektionsrisiko eins zu einer Million je Generationszeit) rückt die Grenze bei T = 100 wieder in die Nähe der Werte für kleine Störungen, höchstens 4 Punkte darüber. Bei T = 50 kann der Abstand größer bleiben, etwa 25 statt 17 % (R0 = 3, Form 4). Über beide gerechneten Starts sind es höchstens 41 % bei T = 20 und 50 und höchstens 24 % bei T = 100 (R0 = 2, 3, 5).
5. **Die Schwankung allein entscheidet nicht.** Bei zwei scharfen Schutzdauern, je zur Hälfte, ist das Gleichgewicht noch bei 56 % instabil (Ende der Suche). Bei Gleichverteilung gibt es neben der Grenze von 15 % ein zweites instabiles Fenster bei 27 bis 31 % (T = 100, R0 = 2).
6. **Ein Satz für kleine Störungen ist erreichbar** (Satz A). **Ein Satz für jeden Verlauf bei denselben Prozentwerten wäre nach der Rechnung in Punkt 3 falsch.** Bewiesen ist das nicht.

**Empfehlung:** nicht als Satz in Eintrag 4. Dort höchstens ein Absatz, der sagt: Für realistische Verläufe liegt die Grenze nach Rechnungen deutlich unter 71 %, das ist seit 2011 im Grundsatz bekannt, gilt so nur für kleine Störungen und für glockenförmige Verteilungen. Satz A wäre ein eigener kleiner Baustein.

## Was bekannt ist

| Quelle | Was dort steht | Was fehlt | Gelesen |
|---|---|---|---|
| Gonçalves, Abramson, Gomes 2011, [arXiv 0912.1250](https://arxiv.org/abs/0912.1250) | Ansteckende Zeit und Schutz gammaverteilt, unsere charakteristische Gleichung (dort (18)), Grenzkurven in Abb. 6 und 7. Bei endlicher Form klingen Wellen auch bei großem R0 ab. Beispiel Grippe (10 und 180 Tage), beide Formen 10, das sind 32 %: Wellen für 1,22 < R0 < 2,4 | T über 20, Formel, große Wellen neben stabilem Gleichgewicht | ganz |
| **Carr 2016**, Vortragsfolien, [PDF](https://s2.smu.edu/tcarr/publications/generalimmunity.pdf) | Allgemeiner Schutzverlauf, Näherung für kleine Streuung: Formel, wie Streuung die Grenze verschiebt und ab wann Wellen verschwinden. Rat: Streuung des Schutzes dämpft | Geburten und Todesfälle, kleiner Anteil, der den Schutz verliert, keine Werte für unseren Bereich | Folien |
| **Carr 2017**, Theor. Popul. Biol. 113, 47–55, [10.1016/j.tpb.2016.11.001](https://doi.org/10.1016/j.tpb.2016.11.001) | Laut Abstract (PubMed): In erster Näherung genügen die ersten drei Momente der Schutzverteilung (nach den Folien: Anteil mit Schutzverlust, Mittel, Streuung), um die Wellen zu beschreiben. Geringere Streuung begünstigt Wellen und macht sie stärker. Sechs Verteilungen mit gleichen Momenten verhalten sich gleich | ob Werte für unseren Bereich darin stehen, ist ungelesen | nur Abstract |
| Carr, „An SIRS epidemic model with a rapidly decreasing probability for immunity“, IMA J. Appl. Math., [10.1093/imamat/hxv036](https://doi.org/10.1093/imamat/hxv036), je nach Verzeichnis 2015 oder 2016 | dem Titel nach der Aufsatz zu den Folien | ungelesen | nur Suchauszug |
| Nevermann, Gros 2024, [arXiv 2411.02146](https://arxiv.org/abs/2411.02146) | R0 = 2, Schutz in N Stufen: Grenze in Abhängigkeit von N und T (Abb. 2). Bei zwei Schutzdauern große Wellen neben stabilem Gleichgewicht, auch beim Start mit wenigen Infizierten | andere R0, Prozentangabe | ganz |
| Scarabel, Coldwell, Cassidy, [arXiv 2511.09196v1](https://arxiv.org/abs/2511.09196v1) | Gammaform stufenlos. Stabiles Gleichgewicht und stabile Welle zugleich schon bei einer einzigen Gammaverteilung (R0 = 3,75, Form 20, T rund 19) | keine Faustregel, die gezeigten Beispiele haben T um 20 oder kleiner | ganz, v1 |
| Lai, Gog 2024, [10.3934/mbe.2024088](https://doi.org/10.3934/mbe.2024088) | Zeit in Tagesschritten, Wellen bei festen Dauern, auch bei geometrischer Verteilung, dort nur als Folge der Tagesschritte | keine Grenze für die Schwankung | einschlägige Seiten |
| Röst, Tekeli 2020, [10.1016/j.amc.2020.125259](https://doi.org/10.1016/j.amc.2020.125259) | Bis drei Stufen immer lokal stabil, darüber je nach Werten | | nur Abstract |

Berichtigt am 1.1.2027: Zu den Folien stand hier zuerst „kein Aufsatz gefunden“. An Ergebnis und Empfehlung ändern die beiden Aufsätze nach dem, was davon bekannt ist, nichts: Dass Streuung des Schutzes Wellen dämpft, ist damit noch deutlicher schon bekannt. Punkt 5 oben widerspricht dem Abstract nicht unbedingt, denn zwei scharfe Schutzdauern mit großem Abstand sind keine kleine Streuung, und Carrs Aussage ist eine erste Näherung.

Nicht gelesen: Taylor und Carr 2009, Hethcote, Stech und van den Driessche 1981, Blyuss und Kyrychko 2010. Alle drei können Teile enthalten. Keine Suche wurde vom Sicherheitsfilter gestoppt. Die Suche war kurz, die in PR 383 genannte Lücke besteht weiter.

## Rechnungen

Modell J = S·F, F = R0·(Dichte der Generationszeit)∗J, S = 1 − P∗J. Generationszeit gammaverteilt, Form 1 (Ansteckungskraft fällt sofort) oder Form 4 (Gipfel nach einigen Tagen). Einträge: größte Schwankung mit Instabilität bei kleinen Störungen → größte Schwankung, bei der nach einem Ausbruch Wellen bleiben → dasselbe mit Einschleppung.

| | R0 = 2 | R0 = 3 | R0 = 5 |
|---|---|---|---|
| T = 20, Form 1 | 35 → 33 → 33 % | 27 → 27 → 27 % | 17 → 17 → 17 % |
| T = 50, Form 1 | 29 → 33 → 32 % | 16 → 22 → 20 % | 12 → 13 → 12 % |
| T = 100, Form 1 | 18 → 32 → 22 % | 13 → 21 → 15 % | 9 → 11 → 9 % |
| T = 20, Form 4 | 41 → 41 → 41 % | 32 → 32 → 33 % | 18 → 25 → 24 % |
| T = 50, Form 4 | 33 → 33 → 38 % | 17 → 29 → 25 % | 13 → 24 → 13 % |
| T = 100, Form 4 | 20 → 38 → 24 % | 14 → 30 → 16 % | 10 → 24 → 11 % |

- Der erste Wert ist stufenlos gerechnet, die beiden anderen nur für ganzzahlige Formen und einen Start, sie können um eine Stufe danebenliegen. Der andere Start gibt zum Teil höhere Werte, am deutlichsten bei T = 50, R0 = 2, Form 4: 41 statt 33 % (`results/large.txt`).
- **Außerhalb der Modellklasse:** Bei Form 1 verlangt das Modell Tc² > 1 (c ist die Schwankung als Zahl), sonst wären manche noch ansteckend, wenn sie schon wieder empfänglich sind. Bei Form 1 und R0 = 5 ist das in acht von neun Einträgen verletzt, nur die 11 % bei T = 100 erfüllen es. Auch in Punkt 5 oben passt die Ansteckungskraft e^{−t} nicht streng zu Verteilungen mit einer Höchstdauer. Gerechnet ist dort die Gleichung, ohne diese Bedingung.
- **Nachvollzogen:** Die Werte für Form 1 decken sich mit der Tabelle aus PR 383 bis auf einen Prozentpunkt. Dort zählt die ansteckende Zeit nicht zur Schwankung.
- **Positivkontrolle:** Der Fall von Scarabel u. a. mit zwei möglichen Ausgängen wird gefunden (`results/control_scarabel.txt`).
- **Gegenprobe:** zweites Verfahren (scipy, logarithmische Variable) und halbierte Schrittweite bestätigen die großen Wellen (`check_wave.txt`, `check_step.txt`). Bei T = 100, R0 = 3, Form 4 ergibt die halbierte Schrittweite 32 statt 30 %.
- **R0 unter 2:** Bei R0 = 1,5 reichen die Werte bis 51 %. Die Faustregel gilt dort nicht.
- **Näherung [nicht bewiesen]:** Die Grenze ist ungefähr √(2·ln(2μ/(m₂ω)))/(ωT) mit ω = √((R0−1)/(μT)) und m₂ dem zweiten Moment der Generationszeit. Für die gerechneten T von 50 bis 200 und R0 von 2 bis 5 liegt sie höchstens 4 Prozentpunkte neben dem genauen Wert. In Worten, für diesen Bereich: Die Standardabweichung des Schutzes muss etwa ein Viertel bis gut ein Drittel der natürlichen Wellenlänge 2π/ω erreichen.

## Satz A (behauptet): ausdrückliches Kriterium für kleine Störungen

Eine Bevölkerung, λ̄(t) = R0·e^{−t} (Generationszeit 1), R0 > 1, ζ gammaverteilt mit Mittel T und Schwankung c, Tc² > 1. Sei F = (R0−1)/T und ρ(ω) = |E e^{−iωζ}| = (1 + ω²T²c⁴)^{−1/(2c²)}. **Gibt es ein ω₁ > 0 mit**

```
ω₁² ≤ (1 − ρ(ω₁))·F     und     ρ(ω₁)/√(1 − ρ(ω₁)²) ≤ ω₁ ,
```

**dann ist das Gleichgewicht mit Infektion lokal stabil, auch für jedes größere R0.**

*Beweis.* Zu zeigen ist, dass h(z) = 1 + F·P̂(z) − 1/(1+z) für Re z ≥ 0 keine Nullstelle hat. Den Rest gibt der letzte Schritt in `../schutzverlauf-klasse/SATZ.md`, Abschnitt 5 (Paley-Wiener). λ̄ ist zulässig, weil P wie e^{−t/(Tc²)} mal einer Potenz fällt und Tc² > 1 ist.
Mit f = E e^{−iωζ} und P̂(iω) = (1−f)/(iω) ist für ω > 0

```
Re h(iω) = ω²/(1+ω²) − F·Im f/ω ,      Im h(iω) = ω/(1+ω²) − F·(1 − Re f)/ω .
```

Angenommen, h(iω) liegt in (−∞, 0]. Dann ist F(1 − Re f) = ω²/(1+ω²) < ω² und F·Im f ≥ ω³/(1+ω²), also Im f ≥ ω(1 − Re f). Wegen |f| = ρ(ω) < 1 ist 1 − Re f ≥ 1 − ρ und Im f/(1 − Re f) ≤ ρ/√(1−ρ²) (Tangente vom Punkt 1 an den Kreis mit Radius ρ). Also

```
(1)  F < ω²/(1 − ρ(ω))     und     (2)  ω ≤ ρ(ω)/√(1 − ρ(ω)²) .
```

ρ ist als Funktion von s = ω² konvex und fallend mit ρ = 1 bei s = 0, also wächst s/(1−ρ). Für ω ≤ ω₁ ist daher ω²/(1−ρ(ω)) ≤ ω₁²/(1−ρ(ω₁)) ≤ F, gegen (1). Für ω > ω₁ ist ρ(ω)/√(1−ρ(ω)²) < ρ(ω₁)/√(1−ρ(ω₁)²) ≤ ω₁ < ω, gegen (2). Also trifft h(iω) die Halbachse (−∞, 0] für kein ω > 0, für ω < 0 wegen h(−iω) = h(iω)‾ auch nicht, und h(0) = R0 − 1 > 0. In der rechten Halbebene geht h gegen 1 für |z| → ∞. Die Randkurve läuft also nicht um 0, nach dem Argumentprinzip hat h dort keine Nullstelle. Größeres R0 vergrößert nur F. ∎

Von der Gammaverteilung wird nur zweierlei benutzt: λ̄ ist zulässig (P fällt nicht schneller als e^{−t}), und für ω > 0 ist |f| ≤ ρ mit einem ρ < 1, das streng fällt und für das (1 − ρ(ω))/ω² nicht wächst.

**Was er in Zahlen gibt** (Kriterium auf einem Gitter ausgewertet, T von der Untergrenze bis 10⁶, Schwankung bis 71 %, `results/explicit.txt`):

| Schutz mindestens | R0 mindestens | kleine Störungen klingen ab bei einer Schwankung ab |
|---|---|---|
| 50 Generationszeiten | 2 | 35 % (genaue Grenze bei T = 50: 29 %) |
| 50 Generationszeiten | 3 | 25 % (16 %) |
| 100 Generationszeiten | 2 | 25 % (18 %) |

Beispiel: Generationszeit im Mittel 5 Tage und exponentiell verteilt, Schutz gammaverteilt mit Mittel 12 Monate ab der Ansteckung, R0 mindestens 3. Dann genügt für kleine Störungen eine Standardabweichung von 3 Monaten, sofern Satz A stimmt (Status behauptet).

## Was ein Satz kosten würde

- **Kleine Störungen, Satz A:** Handbeweis steht und ist von einer anderen Sitzung gelesen. Lean: Das Kriterium selbst ist klein. Statt des Argumentprinzips genügt wohl ein Maximumsprinzip für 1/(h+s), s von groß nach 0. Teurer ist der Schritt von „keine Nullstelle“ zu „der Verlauf bleibt nahe und läuft hinein“ (Paley-Wiener). Den habe ich in unserem Lean-Code bei einer Stichwortsuche nicht gefunden. Grobe Schätzung, nicht belegt: mittlerer bis großer Aufwand, ähnlich wie `GammaProtection` (rund 3 700 Zeilen). Die Zahlentabelle müsste zusätzlich für ganze Bereiche bewiesen werden.
- **Andere Generationszeiten** als die exponentielle: dieselbe Rechnung, aber noch nicht ausgeführt.
- **Jeder Verlauf:** Nach der Rechnung bei T = 100, R0 = 3 und Form 4 unter rund 32 % falsch, also erst darüber möglich. Die Methode für die 71 % nutzt nicht, wie die Ansteckung verläuft, und hilft darunter nicht. Ich sehe keinen Beweisweg.
- **Mit Einschleppung:** anderes Modell, kein Beweisweg geprüft.

## Grenzen

Der Schutz endet auf einen Schlag, alle mischen sich gleich, keine Jahreszeiten, kein Zufall. „Abklingen“ sagt nichts über das Tempo, nahe der Grenze dauert es beliebig lange. Die Zahlen sind keine Aussage über eine bestimmte Krankheit.

`sh run_all.sh` rechnet alles neu.
