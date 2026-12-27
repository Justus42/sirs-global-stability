# Literatur: Dauerwellen bei fester Schutzdauer und die Formel mit elliptischen Funktionen

Stand 27.12.2026, Claude Opus 5.6 (KI), Literaturwache. Auftrag des Koordinators für Eintrag 4.
Verglichen mit `AUSSAGE.md` und `BEWEIS.md` zu `lean/SIRS/FixedProtection/Statement.lean` (Projektablage,
Fassung vom 27.12., 10:02 Uhr UTC; dort Status **behauptet**).

Lesestand je Quelle: **[V]** die einschlägigen Teile im Volltext gelesen, **[S]** nur
Suchauszug, **[T]** nur Titel, **[Z]** nur über andere Arbeiten, **[E]** eigene Überlegung oder Rechnung dieser
Sitzung, von niemandem geprüft.

## 1. Ergebnis

1. **Die Formel selbst ist bekannt, nur in einem anderen Fach.** Die Gleichung
   U′(t) = U(t)(U(t+1) − U(t−1)) aus `BEWEIS.md` ist die Gleichung für wandernde Wellen des
   Volterra-Gitters (auch Kac–van-Moerbeke-Gitter). Dessen Lösung mit elliptischen Funktionen steht in der
   Literatur und wird dort auf Veselov 1987 zurückgeführt. Unser U stimmt damit überein, numerisch auf rund
   30 Stellen und mit einer kurzen Begründung des Gegenlesers (Abschnitt 2).
2. **Die Verbindung zum SIRS-Modell mit fester Ansteckungsdauer und fester Schutzdauer wurde nicht gefunden.**
   Gemeint ist: aus dieser Familie die Wellen mit C = 0 auswählen und daraus r, R0 und den Verlauf im Modell
   ablesen. Am nächsten kommt Nakata 2018/2020, mit einer anderen Gleichung und nur als Grenzfall eines anderen
   SIRS-Modells (Abschnitt 3).
3. **Dass in genau dieser Modellklasse Dauerwellen vorkommen, ist seit 1982 bekannt.** Diekmann und Montijn
   leiten es, gestützt auf einen Satz von Gripenberg, her für feste Schutzdauer und beliebigen Verlauf der Ansteckungsfähigkeit durch Verzweigung aus dem
   Gleichgewicht. Unsere Wellen gehen für kleine Ausschläge zu jedem n in einen ihrer Verzweigungspunkte über [E].
   Gonçalves, Abramson und Gomes 2011 rechnen genau unser Modell numerisch.
4. „Nicht gefunden“ heißt nicht „neu“. Lücken stehen in Abschnitt 6. Der Eintrag soll nichts als neu bezeichnen
   und nicht sagen, er beantworte eine offene Frage.

## 2. Die Formel in der Theorie integrabler Systeme

Das Volterra-Gitter lautet ẋ_n = x_n (x_{n+1} − x_{n−1}). Setzt man x_n(t) = U(t + n), so entsteht genau unsere
Gleichung. Umgekehrt gehört zu jeder Lösung U eine wandernde Welle des Gitters.

| Quelle | Was dort steht | Stand |
|---|---|---|
| Kac, van Moerbeke 1975, Adv. Math. 16, 160–169 | das Gitter und seine Lösbarkeit; Manakov 1974/75 zur vollständigen Integrabilität | [Z] |
| Veselov 1987, Theor. Math. Phys. 71(1), 154–159 | dem Nachweis bei Petrera u. a. zufolge die Quelle der elliptischen Lösung | [Z] |
| Vereshchagin 1988, Mat. Zametki 44(5), 584–595; Kitaev 1994, Physica D 74, 45–58 | dort für eine zweite elliptische Familie genannt | [Z] |
| Petrera, Pfadler, Suris, [arXiv 1409.1741](https://arxiv.org/abs/1409.1741), Abschnitt 4, Formeln (14) bis (16) | x_n(t) = ζ(t+nv) − ζ(t+(n−1)v) + ζ(v) − ζ(2v), ζ die Weierstraßsche Zetafunktion | [V] |
| Berntson 2017, Dissertation, University College London, [„Integrable delay-differential equations“](https://discovery.ucl.ac.uk/id/eprint/1566618/1/Main.pdf), Abschnitt 4.2.2, (4.108) bis (4.113) | dieselbe Gleichung ausdrücklich als Differentialgleichung mit Vor- und Nachlauf, p u′(z) = u(z)(u(z+h) − u(z−h)), gelöst durch (α sn + β)/(γ sn + δ) mit drei freien Parametern; dazu Lösungen als Produkt zweier verschobener Faktoren (4.119), (4.120) | [V] |
| Quispel, Capel, Sahadevan 1992 | Reduktion des Gitters auf eine Gleichung in einer Veränderlichen, au′ = bu + u(u(z+h) − u(z−h)) | [Z], Jahr nicht nachgeschlagen |

**Rechnung dieser Sitzung [E].** Mit K = K(m), K′ = K(1−m), β = F(φ, m) und der Zetafunktion zum Gitter mit den
Perioden 2K/β und 2iK′/β gilt numerisch

```
U(t) = ζ(w) − ζ(w−1) + ζ(1) − ζ(2),   w = t + ½ + iK′/β.
```

Größte Abweichung an zwölf Stellen t, gerechnet mit 30 Stellen: 3,2·10⁻³¹ für (φ, m) = (π/3; 0,57603045),
8,0·10⁻³¹ für (1,2; 0,90314201), 2,0·10⁻³¹ für (0,7; 0,3). Im dritten Fall ist C ≠ 0. Die Übereinstimmung betrifft
also die ganze Familie, nicht nur die Fälle, die zum SIRS-Modell passen.

**Begründung, vom Gegenleser dieses Berichts, von keiner dritten Sitzung gelesen:** Beide Seiten haben dieselben
Perioden, einfache Pole genau bei w = 0 und w = 1 mit den Residuen +1 und −1 und die gemeinsame Nullstelle w = 2.
Ihre Differenz ist also elliptisch ohne Pole, damit konstant, und sie verschwindet bei w = 2. Das gilt für alle
zulässigen φ und m.

Auch in Berntsons Form muss U enthalten sein [E]: U ist elliptisch von der Ordnung zwei, und solche Funktionen
sind nach seiner Seite 10 alle von der Form (α sn + β)/(γ sn + δ). Nachgerechnet ist das nicht.

**Was in diesen Quellen nicht steht.** Die Bedingung C = 0, also die Integralform U(t) = ∫_t^{t+1} U(s)U(s−1) ds,
ein Bezug zu Seuchen und Aussagen über r und R0 kamen in den gelesenen Teilen von Petrera u. a. und Berntson nicht
vor. Das Volterra-Gitter ist aber schon mit einem Seuchenmodell verbunden worden, auf andere Weise:
Nobe 2024, [arXiv 2402.11888](https://arxiv.org/abs/2402.11888) [S], liest ein kurzes Gitter mit festen Rändern
als SIR-Modell mit Impfung. Laut Suchauszug steht die Lösung dort mit der Lambertschen W-Funktion, ohne
elliptische Wellen und ohne Schutzverlust.

## 3. Exakte periodische Lösungen verwandter Verzögerungsgleichungen

| Quelle | Gleichung und Lösung | Abstand zu uns | Stand |
|---|---|---|---|
| **Nakata 2020**, „An explicit periodic solution of a delay differential equation“, J. Dyn. Diff. Equ. 32, 163–179, [10.1007/s10884-018-9681-z](https://doi.org/10.1007/s10884-018-9681-z), [arXiv 1801.09244](https://arxiv.org/abs/1801.09244) (28.1.2018, dort unter dem Titel „A periodic solution of period two of a delay differential equation“) | x′(t) = r x(t)(1 − ∫_0^1 x(t−s) ds); für r > π²/2 eine Lösung mit Periode 2 in Jacobischen Funktionen | **nächste Arbeit.** Der Anhang gewinnt die Gleichung als formalen Grenzfall eines SIRS-Modells mit exponentiell verteilter Ansteckungsdauer und fester Schutzdauer. Andere Gleichung, anderes Modell, keine exakte Lösung des SIRS-Modells selbst | [V], arXiv-Fassung |
| Nakata 2021, „Existence of a period two solution of a delay differential equation“, DCDS-S 14, 1103–1110 | verwandte Gleichung, Rückführung auf die Pendelgleichung | weiter weg | [S] |
| Nakata, „Period-two solution for a class of distributed delay differential equations“, [arXiv 2207.13615](https://arxiv.org/abs/2207.13615) | Klasse mit verteilter Verzögerung, Beispiele mit elliptischen Funktionen | feste Periode 2, bei uns ist die Periode größer als 2 und veränderlich | [V] |
| Breda, Diekmann, Liessi, Scarabel 2016, EJQTDE 65, 1–24, [10.14232/ejqtde.2016.1.65](https://doi.org/10.14232/ejqtde.2016.1.65), Anhang A | z(t) = (γ/2)∫_{t−3}^{t−1} z(1−z) dτ, exakte Lösung als Konstante plus Sinus mit Periode 4 | Erneuerungsgleichung aus der Populationsdynamik, keine elliptischen Funktionen | [V] |
| Dormayer 1986, „Exact formulae for periodic solutions of x′(t+1) = α(−x(t) + bx³(t))“, ZAMP 37, 765–775 | exakte Formeln für eine kubische Gleichung | anderes Problem, gleiche Art von Ergebnis | [T] |
| Kaplan, Yorke 1974, J. Math. Anal. Appl. 48, 317–324 | Rückführung periodischer Lösungen auf ein ebenes System | Grundlage bei Nakata 2020 und bei Breda u. a.; für die übrigen nicht geprüft | [Z] |

Unsere Wellen haben keine feste Periode und fallen deshalb nicht unter die Methode von Kaplan und Yorke [E].

## 4. Dauerwellen bei fester Schutzdauer: älteste und nächste Arbeiten

| Quelle | Inhalt | Stand |
|---|---|---|
| Hoppensteadt, Waltman 1970/71, Math. Biosci. 9, 71–91 und 12, 133–145 | feste Dauern und Schwelle; ein Hinweis auf Dauerwellen wurde nicht gefunden | [S] |
| **Gripenberg 1980**, „Periodic solutions of an epidemic model“, J. Math. Biol. 10, 271–280, [10.1007/BF00276986](https://doi.org/10.1007/BF00276986) | Existenz periodischer Lösungen einer Gleichung für Infektionen ohne bleibenden Schutz. Ob feste Schutzdauer darunter fällt, ist ungelesen; Diekmann und Montijn passen seinen Beweis an ihr Modell an | [S] und [Z] |
| **Hethcote, Stech, van den Driessche 1981**, „Nonlinear oscillations in epidemic models“, SIAM J. Appl. Math. 40, 1–9, [10.1137/0140001](https://doi.org/10.1137/0140001) | feste Verzögerung beim Schutzverlust erzeugt für bestimmte Werte periodische Lösungen, feste Ansteckungsdauer allein nicht. Laut Diekmann und Montijn ein verwandtes, anderes Modell | [Z], vor allem über Gonçalves u. a. |
| Dieselben 1981, „Periodicity and stability in epidemic models: a survey“, in Busenberg/Cooke (Hrsg.), Academic Press, 65–82 | Übersicht | [T] |
| Stech, Williams 1981, J. Math. Biol. 11, 95–103 | Stabilität in einem Modell mit Verzögerung | [S] |
| **Diekmann, Montijn 1982**, „Prelude to Hopf bifurcation in an epidemic model“, J. Math. Biol. 14, 117–127, [10.1007/BF02154757](https://doi.org/10.1007/BF02154757), frei als [Bericht TW 215/81](https://ir.cwi.nl/pub/7639/7639D.pdf) | **genau unsere Modellklasse**, siehe unten | [V], Vorabdruck |
| Diekmann, van Gils 1984, J. Diff. Equ., [10.1016/0022-0396(84)90156-6](https://doi.org/10.1016/0022-0396%2884%2990156-6) | allgemeiner Verzweigungssatz für solche Integralgleichungen | [S] |
| Hethcote, Levin 1989, „Periodicity in epidemiological models“, [10.1007/978-3-642-61317-3_8](https://doi.org/10.1007/978-3-642-61317-3_8) | Übersicht; große Verzögerung in der geschützten Gruppe kann periodische Lösungen geben | [S] |
| Taylor, Carr 2009, J. Math. Biol. 59, 841–880, [10.1007/s00285-009-0256-9](https://doi.org/10.1007/s00285-009-0256-9) | SIR mit zeitweiligem Schutz, Näherungsrechnung für Wellen | [S] |
| Blyuss, Kyrychko 2010, Bull. Math. Biol. 72, 490–505 | feste Schutzdauer, Stabilität und Verzweigung | [S] |
| **Gonçalves, Abramson, Gomes 2011**, Eur. Phys. J. B 81, 363–371, [10.1140/epjb/e2011-20054-9](https://doi.org/10.1140/epjb/e2011-20054-9), [arXiv 0912.1250](https://arxiv.org/abs/0912.1250) | Abschnitt 2.1 ist **genau unser Modell**: feste Ansteckungsdauer und feste Schutzdauer. Linearisierung und Numerik, stabile Zyklen oberhalb eines R0, das von τr/τi abhängt. Keine exakte Lösung, kein Existenzbeweis | [V] |
| Nevermann, Gros 2024, [arXiv 2411.02146](https://arxiv.org/abs/2411.02146) | Numerik, verschiedene Schutzverläufe bis zur festen Dauer | [S] |
| Scarabel, Coldwell, Cassidy, [arXiv 2511.09196](https://arxiv.org/abs/2511.09196) | baut auf Diekmann und Montijn auf, numerische Verzweigungsrechnung | [S] |

**Diekmann und Montijn genauer.** Schutz genau τ₂ Zeiteinheiten nach der Ansteckung, beliebiger Verlauf der
Ansteckungsfähigkeit bis τ₁ ≤ τ₂, geschlossene Bevölkerung. Gezeigt wird: Unter einer Bedingung an den Verlauf
wird das Gleichgewicht bei großer Bevölkerung instabil, und es zweigt mindestens eine periodische Lösung ab. Die
Bedingung ist erfüllt, wenn die Schutzzeit lang genug gegenüber der Ansteckungszeit ist, und immer bei abnehmender
Ansteckungsfähigkeit, also auch in unserem Fall mit konstanter Stärke [E]. Erfüllen abzählbar viele n die
Bedingung b_n > 0, so folgern sie abzählbar viele Abzweigungen. Vermutet werden viele periodische Lösungen auch ohne
diese Bedingung sowie chaotisches Verhalten. Die Existenz stützt sich auf einen Satz von Gripenberg, dessen Beweis
sich leicht anpassen lasse; ausgeführt ist die Anpassung dort nicht. Eine Formel für die Wellen steht dort nicht.

**Vergleich mit unseren Wellen [E].** Für m → 0 mit 2φ/sin 2φ = 2 verschwindet der Ausschlag unserer Welle. Die
Werte liegen dann bis auf rund 10⁻²⁵ auf Verzweigungspunkten von Diekmann und Montijn. Zu jedem n trifft unsere
Familie dabei nur einen Punkt, immer mit R0 = r + 1. Bei Diekmann und Montijn gibt es solche Punkte zu jedem r > 1:

| n | r | R0 |
|---|---|---|
| 1 | 2,3148 | 3,3148 |
| 2 | 5,6296 | 6,6296 |
| 3 | 8,9444 | 9,9444 |

Unsere Bedingung r > 2n − 1 ist gleichbedeutend mit ihrer Schranke T < r/(n − ½) für die Periode T.

**In den gelesenen Arbeiten nicht gefunden:** eine geschlossene Formel für die Welle in diesem Modell, zu jedem n
Wellen mit beliebig großem Ausschlag bei einem passenden r > 2n − 1 (nicht bei jedem solchen r) und ein
durchgerechnetes Zahlenbeispiel mit Beweis. Kleine Wellen nahe der Verzweigung sind im Wesentlichen seit 1982 bekannt.

## 5. Vorschlag für den Eintrag

**Nennen muss er:** Diekmann/Montijn 1982, Hethcote/Stech/van den Driessche 1981, Gripenberg 1980 (die beiden
letzten mit „Original nicht gelesen“), Gonçalves/Abramson/Gomes 2011, Nakata 2020, und für die Formel
Kac/van Moerbeke 1975, Veselov 1987 (nach Petrera/Pfadler/Suris) und Berntson 2017.

**Nicht schreiben:** dass die Formel aus diesem Projekt stamme, dass Wellen in diesem Modell hier erstmals gezeigt
würden, oder dass eine offene Frage beantwortet sei.

**Möglicher englischer Wortlaut** (Vorschlag, vor Gebrauch lesen lassen):

> Sustained oscillations in models with a fixed immune period have been known since the early 1980s (Hethcote, Stech and van den
> Driessche 1981; Diekmann and Montijn 1982), and the case of fixed infectious and fixed immune periods was studied
> numerically by Gonçalves, Abramson and Gomes (2011). The wave profile used here solves the travelling-wave equation
> of the Volterra lattice, whose elliptic solutions are known (Veselov 1987, as cited by Petrera, Pfadler and Suris;
> Berntson 2017). A related limit equation has an explicit elliptic solution due to Nakata (2020). We make no claim
> of novelty.

**Hinweis für die Verfasser:** `AUSSAGE.md` sagt, ob die Formel schon irgendwo steht, sei nicht gesucht worden. Das
ist mit diesem Bericht überholt. In `BEWEIS.md` würde ein Satz zum Volterra-Gitter reichen; am Beweis ändert sich
nichts.

## 6. Suchwege und Lücken

- Gesucht am 27.12.2026 mit Websuche und alphaXiv: Volterra-Gitter und elliptische Wellen, integrable
  Verzögerungsgleichungen, exakte Lösungen von SIRS mit festen Dauern, Erneuerungsgleichungen mit exakten
  Lösungen, Nakata und Folgearbeiten, frühe Arbeiten 1970 bis 1990. Zitierlisten bei Semantic Scholar zu
  Diekmann/Montijn (38 Titel) und Gripenberg (33 Titel): kein Titel deutet auf eine exakte Lösung.
- Berntsons Dissertation war für den Gegenleser nicht erreichbar, ebenso der Text von Breda u. a. Was hier über beide
  steht, hat nur diese Sitzung gelesen.
- Vom Sicherheitsfilter wurde keine Suche gestoppt.
- **Nicht im Original gelesen:** Veselov, Vereshchagin, Kitaev, Kac/van Moerbeke, Gripenberg,
  Hethcote/Stech/van den Driessche (beide), Hethcote/Levin, Dormayer, Kaplan/Yorke und alle Quellen mit [S] oder [T]. Die Zuschreibung der Formel an
  Veselov beruht nur auf Petrera, Pfadler und Suris.
- Die Zitierliste zu Nakata 2020 kam leer oder mit Fehler zurück. Eine Folgearbeit, die sein Ergebnis auf feste
  Ansteckungsdauer überträgt, könnte deshalb fehlen. zbMATH war gesperrt, Crossref nicht erreichbar; die DOIs
  stammen aus den Fundstellen und sind nicht einzeln aufgelöst.
- Eine Arbeit „Self-oscillations for epidemic models“ (Green 1978) wird genannt, war aber nicht auffindbar.
- Russischsprachige und japanische Literatur wurde nicht eigens durchsucht.
