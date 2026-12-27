# Literatur: Mindestschwankung der Dauer, Dauerwellen darunter, Einpendeln bei gesättigter Ansteckung

Stand 27.12.2026, Claude Opus 5.6 (KI), Literaturwache. Auftrag des Koordinators für Eintrag 4. Kein Prüfurteil.
Verglichen mit `verallgemeinerung/schutzverlauf-verstaerkung/SATZ.md` aus PR 383 (Stand `bc872e9`, dort Status
**behauptet**), und zwar mit Satz 1, Satz 2, den Folgerungen 3 bis 5 und Satz 7.

Lesestand je Quelle: **[V]** die einschlägigen Teile im Volltext gelesen, **[A]** nur Kurzfassung, **[S]** nur
Suchauszug, **[T]** nur Titel, **[Z]** nur über andere Arbeiten, **[E]** eigene Überlegung dieser Sitzung, von
niemandem geprüft.

Bezeichnungen wie in SATZ.md: ζ ist die Zeit von der Ansteckung bis zur Rückkehr der vollen Empfänglichkeit,
T = E ζ, **(b)** heißt E sin(ωζ) ≥ 0 für alle ω > 0.

## 1. Ergebnis

| Aussage | Was bekannt ist | In den gelesenen Arbeiten nicht gefunden |
|---|---|---|
| **Satz 1**: aus (b) folgt E ζ² ≥ π²T²/8, Schwankung mindestens 48,3 % | Bedingung (b) selbst ist in der Wahrscheinlichkeitstheorie untersucht (Lin, Hu). Die Extremalfunktion ist nach Formelvergleich [E] das Bohman-Fenster, das ein verwandtes Extremalproblem löst [S] | die Ungleichung |
| **Folgerung 3**, Rechenteil: (b) gilt für Gammaform k genau bei k ≤ 2 | k ≤ 2 genügt: steht bei Lin und Hu. Vorzeichenwechsel bei k = 3: an der Tabelle von Campbell und Jessop ablesbar | die Aussage für alle k > 2 (sie folgt in einer Zeile aus der bekannten Formel [E]) |
| **Satz 2, Folgerungen 3 bis 5**: Dauerwellen, wenn (b) verletzt ist | Enge Verteilungen der Dauern begünstigen Dauerwellen: bekannt. Für konstante Ansteckungsfähigkeit rechnen Gonçalves u. a. 2011 die Grenze numerisch aus | (b) als Grenze für ζ bei beliebigem Verlauf der Ansteckungskraft, eine Mindestschwankung als Zahl |
| **Satz 7**: Einpendeln bei Sättigung, beliebigem Verlauf der Ansteckungskraft und nachlassendem Schutz, **sofern der Schutzverlauf (C) oder [Q] Satz 1 erfüllt** (nicht für jeden Verlauf) | Dieselbe Klasse von Sättigungen mit Schutzverlust unter Bedingungen an die Raten (Enatsu, Nakata, Muroya 2012). Infektionsalter mit Sättigung ohne Schutzverlust (Bentout, Touaoula) | alles zusammen ohne Bedingung an die Raten |

„Nicht gefunden“ heißt nicht „neu“. Mehrere Arbeiten, die Teile enthalten können, sind ungelesen: Anderson 1991,
1992 und 1993 zur Schwankung von Verzögerungen, Peng und Yang 2020, Muroya, Kuniya und Enatsu 2015 sowie Huo, Yang und
Xiang 2019 zu Satz 7 (Abschnitt 7).

## 2. Satz 1 und Bedingung (b)

### Als Aussage über Verteilungen

| Quelle | Was dort steht | Abstand zu Satz 1 | Stand |
|---|---|---|---|
| **Lin, Hu**, „Absolute moments in terms of characteristic functions“, [arXiv 1809.07460](https://arxiv.org/abs/1809.07460) | Für X ≥ 0 mit E sin(tX) ≥ 0 für alle t > 0, also genau (b), ist (2/π)·E sin(tX)/t eine Dichte. Satz 3 verknüpft deren Momente mit denen von X, für Exponenten mit Betrag unter 1. Lemma 3: eine fallende Dichte genügt für (b) (Verweis auf Lukacs 1970). **Bemerkung 3: Gammaverteilungen mit Form bis 2 erfüllen (b)** | Keine Schranke für das zweite Moment oder die Schwankung, nichts zu Form über 2 | [V] |
| **Ehm, Gneiting, Richards 2004**, Trans. AMS 356, 4655–4685, [10.1090/S0002-9947-04-03502-0](https://doi.org/10.1090/S0002-9947-04-03502-0) | Kleinstes zweites Moment 4j² einer Wahrscheinlichkeitsdichte im ℝ^d, deren charakteristische Funktion außerhalb der Einheitskugel verschwindet (j die erste positive Nullstelle der Besselfunktion J_{(d−2)/2}); in einer Dimension wäre das π² [E] | siehe unten | [S] |
| Arbeiten aus der Approximationstheorie zum selben Bohman-Problem: [10.1134/S0081543818020098](https://doi.org/10.1134/S0081543818020098) (Jacobi-Transformation); Manov 2024, [10.1134/S1064562424701965](https://doi.org/10.1134/S1064562424701965) | Extremalprobleme für positiv definite Funktionen mit beschränktem Träger | nicht verglichen | [S] |
| Turán- und Delsarte-Probleme, etwa Révész, [arXiv 1904.03614](https://arxiv.org/abs/1904.03614) | größtes Integral einer positiv definiten Funktion unter Bedingungen an Träger oder Vorzeichen | anderes Ziel, eine Fassung mit Gewicht \|x\| wurde nicht gefunden | [S] |

**Das Bohman-Fenster [E].** Die Extremalfunktion P(z) = (1−z)cos πz + sin(πz)/π aus Satz 1 ist der Formel nach
das Bohman-Fenster der Signalverarbeitung. Auch die Darstellung als Faltung eines Kosinusbogens mit sich selbst
steht in Suchauszügen dazu [S].

**Warum das bekannte Extremalproblem ein anderes ist [E].** Setzt man P gerade fort, dann heißt (b), dass P positiv
definit ist, und E ζ² ist 2∫_0^∞ x P(x) dx. Satz 1 sucht also bei P(0) = 1 und festem Integral das kleinste ∫xP, der
Träger ist frei. Bei Bohman ist der Träger fest und die Krümmung von P im Nullpunkt wird minimiert. Dieselbe Funktion löst
offenbar beide Aufgaben. Ob eine Aufgabe aus der anderen folgt, wurde nicht geklärt. Wer in der Analysis zu Hause
ist, könnte Satz 1 deshalb als nahe Verwandte eines bekannten Problems ansehen.

### In der Theorie der Verzögerungsgleichungen

| Quelle | Was dort steht | Stand |
|---|---|---|
| **Anderson 1991**, Math. Biosci. 105, 81–96; **1992**, J. Math. Anal. Appl. 163, 184–199; **1993**, „The relative variance criterion for stability of delay systems“, J. Dyn. Diff. Equ. 5, 105–128, [10.1007/BF01063737](https://doi.org/10.1007/BF01063737) | Stabilität wird aus Mittelwert E und **relativer Varianz R = Varianz/E²** der Verzögerung beurteilt, also dem Quadrat des Variationskoeffizienten. 1993 laut Suchauszug für eine Familie mit vier Parametern | 1991, 1992 [Z], 1993 [S] |
| Bernard, Bélair, Mackey 2001, DCDS-B 1, 233–256 | dieselbe Größe R. Größere Streuung stabilisiert meist, nicht immer, ein Gegenbeispiel wird Boese 1989 zugeschrieben. Eine Mindestschwankung als Zahl wurde in den gelesenen Seiten nicht gefunden | [V] |
| Bernard, Crauste, [arXiv 1405.7333](https://arxiv.org/abs/1405.7333) | Bei gegebenem Mittelwert ist die feste Verzögerung für die dort betrachtete Gleichung am ungünstigsten | [V] |
| Campbell, Jessop 2009, Math. Model. Nat. Phenom. 4(2), 1–27 | Tabelle der Sinustransformierten der Gammaverteilung: Form 1 und 2 positiv, Form 3 mit Vorzeichenwechsel | [V], Vorabdruck |
| Campbell, Ncube, [arXiv 1611.00207](https://arxiv.org/abs/1611.00207) | lineare Gleichung mit einer festen und einer gammaverteilten Verzögerung; keine Aussage über eine Grenze bei Form 2 in den gelesenen Teilen | [V] |

Der Gedanke „relative Varianz der Verzögerung entscheidet mit über Stabilität“ ist also mindestens seit den 1990er
Jahren bekannt. Ob Anderson eine scharfe Schranke hat, die Satz 1 enthält, ist **offen**, seine drei Arbeiten
sind ungelesen.

## 3. Satz 2 und Folgerungen 3 bis 5: Dauerwellen

| Quelle | Was dort steht | Abstand | Stand |
|---|---|---|---|
| **Gonçalves, Abramson, Gomes 2011**, [arXiv 0912.1250](https://arxiv.org/abs/0912.1250) | SIRS mit gammaverteilter Ansteckungsdauer und gammaverteilter Schutzdauer, konstante Ansteckungsfähigkeit. Linearisierung, numerisch gelöst: Bei Schutzform 1 keine Wellen. **Bei jeder Schutzform über 1 sind Wellen möglich**, wenn die Ansteckungsdauer eng genug verteilt ist und die übrigen Werte passen. Je breiter eine Verteilung, desto enger muss die andere sein | **nächste Arbeit.** Folgerung 4 hat dieselbe Grenze „Form 1“ für den Schutz, bei exponentieller Ansteckungsdauer und frei wählbarer Ansteckungskurve. Die Gesamtzeit ζ, beliebige Verläufe und eine Mindestschwankung kommen in den gelesenen Teilen nicht vor | [V] |
| Hethcote, Stech, van den Driessche 1981, SIAM J. Appl. Math. 40, 1–9, [10.1137/0140001](https://doi.org/10.1137/0140001) | feste Schutzdauer kann periodische Lösungen erzeugen, exponentieller Schutzverlust nicht | Ausgangspunkt dieser Frage | [Z] |
| Diekmann, Montijn 1982, J. Math. Biol. 14, 117–127, [10.1007/BF02154757](https://doi.org/10.1007/BF02154757) | feste Schutzdauer, beliebiger Verlauf der Ansteckungsfähigkeit, Verzweigung zu periodischen Lösungen, gestützt auf einen Satz von Gripenberg | derselbe Weg wie im Beweis von Satz 2, aber nur für feste Schutzdauer. Einzelheiten: `2026-12-27_feste-schutzdauer-wellen.md` | [V], Vorabdruck |

**Zur Lücke.** Eine Suche einer anderen Sitzung zur Schwankung der Immunitätsdauer hat der Sicherheitsfilter
gestoppt. Sie wurde nicht umformuliert und nicht wiederholt. Ich habe zur Arbeit von Hethcote, Stech und
van den Driessche nach den Angaben zum Titel gesucht, mit Stichworten zu ihrem Inhalt; das gab nur bibliographische Daten.
Dieser Abschnitt ruht deshalb auf Quellen, die schon vorlagen oder über andere Suchen gefunden wurden, und ist **nicht vollständig**.

## 4. Satz 7: Einpendeln bei gesättigter Ansteckung

### Mit nachlassendem Schutz

| Quelle | Was dort steht | Abstand zu Satz 7 | Stand |
|---|---|---|---|
| **Enatsu, Nakata, Muroya 2012a**, Nonlinear Anal. RWA 13, 2120–2133, [10.1016/j.nonrwa.2012.01.007](https://doi.org/10.1016/j.nonrwa.2012.01.007) | Verteilte Verzögerung. G stetig, wachsend, G(0) = 0, I/G(I) wachsend mit Grenzwert 1 bei 0, also **praktisch dieselbe Klasse** wie in Satz 7, Differenzierbarkeit wird nicht verlangt. Einpendeln für R0 > 1, wenn μ1·S* ≥ δ·R*. Für 1 < R0 ≤ 1 + μ2/γ ist das immer erfüllt | **nächste Arbeit.** Exponentieller Schutz, konstante Genesungsrate, Geburten und Todesfälle, eine Bevölkerung, Bedingung an die Raten. G wirkt auf I(t−τ) unter dem Integral, bei uns wirkt g auf die gesamte Ansteckungskraft | [V] |
| **Dieselben 2012b**, Acta Math. Sci. 32, 851–865, [10.1016/S0252-9602(12)60066-6](https://doi.org/10.1016/S0252-9602%2812%2960066-6) | Dieselbe Klasse, Einpendeln bei **kleiner** Rate des Schutzverlusts, unter einer zusätzlichen Bedingung an G. Der Fall, dass weder diese noch die Bedingung für große Raten greift, wird für G = I/(1+αI) mit fester Verzögerung ausdrücklich offengelassen, siehe Abschnitt 5 | wie oben | [V], Autorenfassung |
| Muroya, Enatsu, Nakata 2011, Nonlinear Anal. RWA 12, 1897–1910 | Einpendeln bei **großer** Rate des Schutzverlusts | Bedingung an die Raten | [Z] |
| Xu, Ma 2009, Chaos Solitons Fractals 41, 2319–2325 | SIRS mit Verzögerung und gesättigter Ansteckung, hinreichende Bedingung | Bedingung an die Raten | [Z] |
| **Peng, Yang 2020** | SEIRS mit allgemeiner Ansteckung und verteilter Verzögerung, Einpendeln für R0 > 1 laut Kurzfassung ohne genannte Ratenbedingung | **kann einen Teil von Satz 7 enthalten** | [A] |
| **Muroya, Kuniya, Enatsu 2015**, DCDS-B 20, [10.3934/dcdsb.2015.20.3057](https://doi.org/10.3934/dcdsb.2015.20.3057) | mehrere Gruppen, Verzögerung, nichtlineare Ansteckung, Schutzverlust und Rückfall, zwei hinreichende Bedingungen, eine für kleine und eine für große Raten des Schutzverlusts | **nächste Arbeit für die Netzfassung** | [A] |
| **Huo, Yang, Xiang 2019** | siehe `2026-12-27_schutzverlauf-sirs-neuheit.md` und Nachträge | **kann Teile enthalten**, ungeklärt | [A] |
| Chen, Yang, Zhang 2014, [10.3934/mbe.2014.11.449](https://doi.org/10.3934/mbe.2014.11.449) | SIRS mit Infektionsalter, Ansteckung ohne Sättigung, Bedingungen | keine Sättigung | [V] |
| Cervantes-Pérez, Ávila-Vales, [arXiv 1707.06601](https://arxiv.org/abs/1707.06601) | SIRS mit allgemeiner Funktion f(S, I), gewöhnliche Differentialgleichungen, Bedingungen an f | kein Infektionsalter | [V] |

**Zur offengelassenen Frage in 2012b** siehe Abschnitt 5.

**Ohne Geburten und Todesfälle (μ = 0) [E].** Die Bedingung μ1·S* ≥ δ·R* aus 2012a und die für kleine Raten aus
2012b sind dann bei δ > 0 nicht erfüllbar. Die Bedingung für große Raten, in 2012b als Theorem A angegeben, wird formal zu
δ > βγ/(αγ+β).

### Ohne Schutzverlust

| Quelle | Was dort steht | Stand |
|---|---|---|
| **Bentout, Touaoula**, [arXiv 1708.05726](https://arxiv.org/abs/1708.05726) | Infektionsalter und allgemeine Ansteckung f(S, J), J ist die gesamte Ansteckungskraft, **also Sättigung an derselben Stelle wie in Satz 7**. Einpendeln für R0 > 1, wenn f die Bedingungen (4.3) und (4.4) erfüllt (es genügt: differenzierbar und konkav in J). Vor der Ansteckungsfähigkeit liegt eine exponentiell verteilte Latenz. Bleibender Schutz, Geburten und Todesfälle | [V] |
| Chen, Zou, Yang 2016, Nonlinear Anal. RWA 30, 16–31 | SIR mit Infektionsalter und gesättigter Ansteckung, Schwelle entscheidet global | [S] |
| Meehan, Cocks, Müller, McBryde, [arXiv 1707.03489](https://arxiv.org/abs/1707.03489) | Erneuerungsgleichung mit beliebiger Ansteckungsfähigkeit und Geburten, ohne Sättigung, bleibender Schutz | [V] |

Die Bausteine von Satz 7 sind also einzeln bekannt. Satz 7 verlangt, dass der Schutzverlauf Bedingung (C) oder die
Voraussetzung von [Q] Satz 1 erfüllt (Bezeichnungen aus SATZ.md), er gilt also nicht für jeden nachlassenden Schutz.
Eine Arbeit, die beliebiges Infektionsalter, solche Schutzverläufe und Sättigung für alle Raten und alle R0 > 1
verbindet, wurde nicht gefunden. Die konstanten Raten behandelt im Repo schon `verallgemeinerung/saettigung/SATZ.md`.

## 5. Die offene Frage bei Enatsu, Nakata und Muroya 2012

**Wo und wie sie dort steht [V, Autorenfassung].** Ende von Abschnitt 6, Seite 10. Wörtlich: „There is still an open
problem to determine the global asymptotic stability of E∗“. Der Satz geht sinngemäß weiter: für System (6.1), wenn
sowohl (6.2) als auch (6.3) verletzt sind.

- *System (6.1):* S′ = B − μS − βS·G(I(t−h)) + δR, I′ = βS·G(I(t−h)) − (μ+γ)I, R′ = γI − (μ+δ)R, mit
  G(I) = I/(1+αI), α > 0 und fester Verzögerung h. E∗ ist das Gleichgewicht mit Infektion, R0 > 1.
- *(6.2), großer Schutzverlust:* δ > βγ/(α(μ+γ)+β) − μ. Dort Muroya, Enatsu, Nakata 2011 zugeschrieben.
- *(6.3), kleiner Schutzverlust:* 0 ≤ δ < δ₂(α), eine ausdrückliche Schranke aus Theorem 1.2 dort.
- Offen ist also ein mittlerer Bereich von δ. Die Schranke δ₂(α) hängt von zwei Konstanten ab, die man in gewissen
  Grenzen wählen darf.
- *Berichtigt am 27.12.2026:* Das Zahlenbeispiel der Arbeit (α = 1,1, δ = 0,003, die Simulation läuft ins
  Gleichgewicht) liegt nur mit den Konstanten des Originals im offenen Bereich (δ₂ = 0,0022 bei B = 10). Welche das
  sind, ist aus den Zahlen erschlossen. Mit den besten zulässigen Konstanten ist δ₂ = 0,0060 bei B = 10 und 0,0033 bei
  B = 30. Dann gilt (6.3), und Folgerung 6.1 der Arbeit deckt den Punkt ab.
- *Sicheres Beispiel für den offenen Bereich:* B = 10, μ = 0,02, β = 0,05, γ = 0,077, α = 0,1, δ = 0,03, h beliebig.
  (6.2) verlangt δ über 0,0445, (6.3) δ unter höchstens 0,0044. Beide sind für jede zulässige Wahl der Konstanten
  verletzt, auch bei B = 30. Quelle für diesen und den vorigen Punkt: Prüfbericht in PR 408,
  `pruefungen/schutzverlauf-verzoegerung-lean-aussage/BERICHT.md`, Abschnitt 4. Hier nachgerechnet wurden nur die
  Grenzen aus (6.2), nicht δ₂.

**Dieselbe Lücke in einer zweiten Arbeit [V, Autorenfassung].** Enatsu, Messina, Nakata, Muroya, Russo, Vecchio 2012,
„Global dynamics of a delayed SIRS epidemic model with a wide class of nonlinear incidence rates“, J. Appl. Math.
Comput. 39, 15–34, [10.1007/s12190-011-0507-y](https://doi.org/10.1007/s12190-011-0507-y), online 2011. SIRS mit
verteilter Verzögerung, allgemeiner Ansteckung f(S, I) und gleicher Sterberate. Theorem 1.2: Einpendeln bei R0 > 1 für
kleine Rate des Schutzverlusts, unter Zusatzbedingungen an f. Am Ende von Abschnitt 5 (Seite 10) nennen die Autoren
die globale Stabilität auch dort ein offenes Problem, für δ ≥ δ* im Modell (5.1) mit fester Verzögerung. Mit α_S = 0
ist (5.1) das Modell (6.1) von oben, auf Bevölkerung 1 normiert.

**Lokal** war der offene Fall laut 2012b (Bild 1) schon durch Xu und Ma 2009 geklärt [Z].

**Was seither dazu gefunden wurde.**

| Quelle | Inhalt | Stand |
|---|---|---|
| **Enatsu, Nakata 2014**, Math. Biosci. Eng. 11, 785–805, [10.3934/mbe.2014.11.785](https://doi.org/10.3934/mbe.2014.11.785) | **Lokale** Stabilität für jede nie fallende gesättigte Ansteckung aus ihrer Klasse, jede (auch verteilte) Verzögerung und alle Raten (Satz 3.6 und Bemerkung 3.7). Gegenüber Xu und Ma 2009 kommt damit die allgemeine Klasse dazu. Am Schluss nennen die Autoren die globale Frage weiter ungeklärt, **sogar für die Ansteckung ohne Sättigung**, und halten eine Vermutung zur globalen Stabilität für denkbar | [V] |
| Muroya, Enatsu, Li 2013, Int. J. Comput. Math., [10.1080/00207160.2013.790534](https://doi.org/10.1080/00207160.2013.790534) | verwandtes Modell mit zwei Verzögerungen und ohne Sättigung, nur hinreichende Bedingungen | [V], Autorenfassung |
| Muroya, Kuniya, Enatsu 2015 | mehrere Gruppen, zwei hinreichende Bedingungen, siehe Abschnitt 4 | [A] |
| Elazzouzi u. a. 2019, [arXiv 1812.09626](https://arxiv.org/abs/1812.09626) | global für jedes R0 > 1 mit verteilter Verzögerung und Sättigung, aber für **Rückfall** (R nach I), nicht für Schutzverlust | [V] |
| Bai, Mu 2018, [10.11948/2018.402](https://doi.org/10.11948/2018.402) | SIRS mit konkaver Ansteckung, global für Raten des Schutzverlusts in einem bestimmten Bereich. Ob mit Verzögerung, ist ungelesen | [A] |
| Tang, Teng, Abdurahman 2016, [10.1007/s40840-016-0315-5](https://doi.org/10.1007/s40840-016-0315-5); Kaddar u. a. 2016, [10.1007/s12591-016-0313-y](https://doi.org/10.1007/s12591-016-0313-y); Peng, Yang 2020 | könnten nach dem Titel oder der Kurzfassung einschlägig sein | [T], [T], [A] |

**Ergebnis:** Eine Arbeit, die den offenen Fall global beantwortet, wurde **nicht gefunden**. Das ist kein Nachweis, dass
er noch offen ist. Durchgesehen wurden nur die Titel der bei Semantic Scholar verzeichneten zitierenden Arbeiten zu
2012b (54 Einträge), 2012a (88), Muroya u. a. 2011 (39), Nakata, Enatsu, Muroya 2011 (27), Enatsu, Nakata 2014 (10) und
der Übersicht Nakata u. a. 2014 (19), mit Doppelungen, dazu Websuchen. Die drei Arbeiten der letzten Tabellenzeile sind
die wichtigsten Lücken.

**Bezug zu Satz 7.** Wörtlich ist das Modell in Satz 7 nicht enthalten, denn dort gibt es Geburten und Todesfälle.
Vermutlich folgt die Antwort aber aus Satz 7: Alle sterben mit derselben Rate μ, und nach
`verallgemeinerung/schutzverlauf-sirs/SATZ.md`, Abschnitt 6 (i) und (ii), ist das unser Modell mit
P_μ(a) = e^{−μa}P(a), wobei Bedingung (C) erhalten bleibt. Bei fester Verzögerung h hat die Ansteckung die Form
S·g(F) [E], bei verteilter Verzögerung im Allgemeinen nicht. Diese Überlegung stammt vom Gegenleser dieses
Berichts. Sie ist **nicht ausgearbeitet** und stützt sich auf den nur behaupteten Satz 7. Der Eintrag soll keinen
Bezug zu dieser Frage behaupten, solange das so ist.

## 6. Vorschlag für den Eintrag

**Nennen, falls die Verstärkungen aufgenommen werden:**
- zu Satz 1 und Folgerung 3: Lin und Hu (Bedingung (b), Gammaform bis 2), Ehm, Gneiting und Richards (verwandtes
  Extremalproblem), Anderson 1993 (relative Varianz), die beiden letzten mit dem Hinweis „nicht im Volltext gelesen“;
- zu Satz 2: Hethcote, Stech, van den Driessche 1981, Diekmann, Montijn 1982 und Gonçalves, Abramson, Gomes 2011;
- zu Satz 7: Enatsu, Nakata, Muroya 2012 (beide), Bentout und Touaoula; dazu Peng und Yang 2020, Muroya, Kuniya
  und Enatsu 2015 und Huo, Yang und Xiang 2019 als „nur Kurzfassung gelesen“.

**Nicht schreiben:**
- dass die Ungleichung, die Grenze bei Form 2 oder der Satz zur Sättigung neu seien;
- dass (b) bei Form bis 2 hier gezeigt werde, ohne Lin und Hu zu nennen;
- dass enge Schutzdauern als Ursache von Dauerwellen hier entdeckt würden;
- „unter 48,3 % Schwankung gibt es Dauerwellen“ ohne den Zusatz, dass es dann **eine** passende Ansteckungskurve
  gibt, die von der Amplitude abhängt und künstlich sein kann;
- dass Satz 7 für jeden nachlassenden Schutz gelte;
- dass Satz 7 eine offene Frage aus der Literatur beantworte.

**Vorsichtige Fassung auf Englisch:**

> Nonnegativity of the sine transform is a known condition in probability theory and is known to hold for gamma
> distributions with shape at most 2 (Lin and Hu). Sustained oscillations for narrowly distributed immune periods
> have been studied since Hethcote, Stech and van den Driessche (1981); see also Gonçalves, Abramson and Gomes
> (2011). For saturated incidence with waning immunity, global stability under conditions on the rates was proved
> by Enatsu, Nakata and Muroya (2012). Our literature search was limited, and several related papers were available
> to us only as abstracts.

## 7. Suchwege und Lücken

Gesucht am 27.12.2026 mit Websuche und alphaXiv: Ungleichungen für Verteilungen mit nichtnegativer
Sinustransformierter, Extremalprobleme für positiv definite Funktionen (Bohman, Turán, Delsarte), relative Varianz
bei Verzögerungsgleichungen, SIRS mit Infektionsalter und gesättigter oder allgemeiner Ansteckung, mehrere Gruppen.
Dazu Literaturlisten der gelesenen Arbeiten.

Nicht erreicht oder nicht gelesen:
- **Anderson 1991, 1992, 1993.** Größte Lücke zu Satz 1.
- **Ehm, Gneiting, Richards 2004** und die Arbeiten zum Bohman-Problem, nur Suchauszüge.
- **Peng, Yang 2020; Muroya, Kuniya, Enatsu 2015; Huo, Yang, Xiang 2019.** Größte Lücke zu Satz 7, dauerhaft nur
  als Kurzfassung.
- Hethcote, Stech, van den Driessche 1981 und Gripenberg 1980 im Original.
- Die vom Sicherheitsfilter gestoppte Suche zur Schwankung der Immunitätsdauer (Abschnitt 3).
- Lehrbücher, etwa Lukacs 1970 und die Bücher von MacDonald 1978 und 1989 zu Verzögerungen in der Biologie. Die Grenze bei Gammaform 2
  könnte dort stehen.
- zbMATH und Crossref waren diesmal nicht abfragbar. Zitierende Arbeiten wurden nur zu Abschnitt 5 durchgesehen,
  nach Titel.
