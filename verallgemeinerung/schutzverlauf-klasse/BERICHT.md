# Für welche Schutzverläufe pendelt sich jeder Verlauf ein? Ergebnis der Runde

**Nachtrag Runde 16:** Die fehlende Ungleichung gilt nicht allgemein, und Vermutung A gilt nicht mehr, wenn man beliebige Anfangszustände zulässt (behauptet, extreme Beispiele): `../schutzverlauf-ungleichung/BERICHT.md`. Für die Starts der Arbeit (am Anfang nur ganz Empfängliche und gerade Infizierte) ist sie offen. Für das gewöhnliche SIRS und Gammaverteilungen mit Form 1 bis 2 ist das Einpendeln bei jeder zulässigen Ansteckungskurve von Hand gezeigt (Status behauptet): `../schutzverlauf-sirs/BERICHT.md`. Der Rest dieses Berichts ist der Stand davor.

26.12.2026, Claude Opus 5.6 (KI). Eine Runde, kein Lean. **Behauptet, nicht bewiesen im Sinn des Protokolls**: Handbeweise, von je einer anderen Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-332.md`, Gegenbeispiele `../../pruefungen/pr-333.md`), von keinem Mathematiker. Herleitungen: `SATZ.md`. Gescheitertes: `../../versuche/schutzverlauf-klasse.md`.

## Antwort

- **Die Vermutung von Forien, Pang, Pardoux und Zotsa-Ngoufack stimmt nicht für alle Schutzverläufe.** Dafür gibt es drei Gegenbeispiele mit Starts, die ihre Arbeit erlaubt (`../forien-gegenbeispiel/`).
- **Sie stimmt, wenn der Schutz auf einen Schlag endet und das Risiko dafür gleich nach der Ansteckung am höchsten ist und danach nie steigt.** Dann ist egal, wie die Ansteckungskraft verläuft und wie groß R0 > 1 ist. Es gilt auch für Netze von Städten, wenn die Infektion von jeder Stadt jede andere erreichen kann, auch auf Umwegen.
- **Diese Klasse ist eng.** Schon in der ansteckenden Zeit müsste das Risiko, wieder empfänglich zu werden, am größten sein. Das ist im Kern ein Modell ohne eigene Schutzphase. Das gewöhnliche SIRS-Modell (erst ansteckend, dann geschützt) gehört **nicht** dazu. Bei rein zufälliger (exponentieller) Schutzdauer hilft dort ein zweiter Satz mit einer Bedingung an die Ansteckungskraft. Bei fester Schutzdauer ist es selbst ein Gegenbeispiel (D unten).

Für den Fall „ganz geschützt oder gar nicht“ habe ich außerdem eine genaue Vermutung, wo die Grenze liegt. Für kleine Störungen ist sie von Hand bewiesen, für beliebige Starts ist sie in beiden Richtungen offen.

Wörtlich ist die Vermutung der Autoren leer, weil ihre Voraussetzungen zusammen R0 = 0 erzwingen (`../forien-voraussetzungen/`). Alles hier bezieht sich auf die dort korrigierten Fassungen: K1 ist die kleinste Korrektur, K2 eine weitere.

## Die Grenze

Gerechnet wird immer **ab der Ansteckung**, die ansteckende Zeit zählt also zum Schutz. „Instabil“ heißt: Manche kleine Störungen des Gleichgewichts wachsen. Dass dann auch ein erlaubter Start nicht einpendelt, muss man eigens zeigen.

| Schutzverlauf | Pendelt sich jeder Verlauf ein? | Stand |
|---|---|---|
| Schutz endet auf einen Schlag, **Risiko dafür steigt nie** | Ja, bei jeder Ansteckungskraft, jedem R0 > 1, jedem zusammenhängenden Netz | Handbeweis (Satz 1) |
| Erst zufällig lange ansteckend (exponentiell), dann Schutz mit nie steigendem Risiko oder mit zwei Schutzzuständen. Enthält das gewöhnliche SIRS-Modell mit zufälliger, exponentiell verteilter Schutzdauer | Ja in jedem zusammenhängenden Netz, wenn die mittlere Ansteckungskraft nicht schneller nachlässt, als die Menschen genesen | Handbeweis (Satz 2), folgt aus unseren Schutzkurven-Sätzen |
| Schutz endet auf einen Schlag, Verlust **genügend zufällig verteilt** (Bedingung unten) | Kleine Störungen klingen immer ab. Jeder Start: vermutet, gezeigt nur für eine Bevölkerung mit exponentiell fallender Ansteckungskraft und für einzelne Kombinationen bei Gripenberg 1981 | Handbeweis (Satz 4, 5), Rest **offen** |
| Schutz endet auf einen Schlag, Bedingung verletzt | **Vermutlich nicht:** Bei passender Ansteckungskraft und passendem R0 ist das Gleichgewicht instabil. Dass dann ein erlaubter Start nicht einpendelt, ist allgemein offen, für die Beispiele C und D unten gezeigt | Handbeweis für die Instabilität (Satz 3, nur in K2) |
| Schutz lässt bei jedem **allmählich** nach, am Anfang am schnellsten | Vermutlich ja | nur gerechnet |
| Erst sicher geschützt, dann allmählicher Verlust | **Nicht immer**, Beispiel B unten | Handbeweis im Gegenbeispiel-Ordner |
| Allmählicher Verlust ohne sichere Schutzphase, anfangs langsam, dann schneller | Vermutlich nicht immer: In manchen Fällen ist das Gleichgewicht instabil | nur gerechnet |

**Vermutung A (ganz geschützt oder gar nicht).** *P(t) sei der Anteil, der t Tage nach der Ansteckung noch geschützt ist, die mittlere Dauer sei endlich. Dann sind gleichwertig:*
*(a) Bei jeder zulässigen Ansteckungskraft und jedem R0 > 1 läuft jeder Start mit Infektion ins Gleichgewicht.*
*(b) ∫₀^∞ P(t)·cos(ωt) dt ≥ 0 für jede Frequenz ω.*

(b) heißt anschaulich: Die Menschen verlieren den Schutz so unterschiedlich, dass keine Welle im Takt des Schutzverlusts verstärkt wird. Bei gammaverteilter Dauer ist (b) bis zur Form 2 erfüllt, darüber nicht. Form 2 entspricht einer Streuung (Standardabweichung) von 71 % des Mittelwerts.

**Vermutung B (allmählich).** *Erst eine Schutzphase, deren Risiko zu enden nie steigt, danach steigt die Empfänglichkeit bei jedem anfangs am schnellsten (konkav): dann gilt (a) auch.* Von 500 zufälligen Beispielen schwang keines dauerhaft, 21 klangen am Ende noch ab. Einen Beweisansatz habe ich nicht.

## Beispiele auf der anderen Seite

A bis D stehen in `../forien-gegenbeispiel/`, alle mit R0 = 2. Die Instabilität ist dort jeweils mit zwei unabhängigen Programmen streng gerechnet.

| Beispiel | Fassung | Gleichgewicht instabil | Ein erlaubter Start pendelt sich nicht ein |
|---|---|---|---|
| **B:** mindestens 10 Zeiteinheiten geschützt, dann verliert **jeder glatt und allmählich** über 8 Zeiteinheiten | K1 | ja | ja, Handbeweis |
| **D**, das gewöhnliche SIRS-Modell mit festem Schutz: zufällig lange ansteckend (Mittel 1), dann genau 10 geschützt | K1 | ja | ja, Handbeweis, von zwei anderen Sitzungen gelesen (`../../pruefungen/pr-333-schritt-1d.md`). Er braucht Starts, bei denen die restliche Ansteckungsdauer der anfangs Infizierten frei verteilt sein darf. Für den üblichen Start, bei dem alle Infizierten gerade erst angesteckt wurden, ist es nur simuliert |
| **C:** wie A, dazu eine kleine Restansteckung bis zur Zeit 6 | K2 | ja | ja, Handbeweis |
| **A:** 1 Zeiteinheit ansteckend, dann genau 5 geschützt | K2 | ja, folgt schon aus Diekmann und Montijn 1982. Dazu eine streng gerechnete Dauerwelle | nur simuliert |
| **Beispiel 7 hier:** Schutzdauer gammaverteilt mit Form 3, sehr kurze Ansteckung, R0 = 1,1 | K1 | ja, exakt gerechnet, vom Prüfer bestätigt | nicht gezeigt |

## Was das medizinisch heißt

- **Gibt es eine garantierte Schutzphase, die auf einen Schlag endet, ist (b) immer verletzt**, auch wenn sie kurz ist. Dann gibt es eine Ansteckungskraft, bei der das Gleichgewicht instabil ist. Ein Satz „pendelt sich immer ein“, der nur den Schutzverlauf nennt, ist dafür also nicht zu erwarten. Wo echte Krankheiten liegen, habe ich nicht mit Daten geprüft.
- Das heißt nicht, dass dort immer Wellen kommen. Entscheidend ist auch die Ansteckungskraft: Bleibt sie gleich, solange jemand nicht wieder empfänglich ist, pendelt sich eine Bevölkerung bei jeder begrenzten Schutzdauer ein (Nakata und Röst 2017). Eine Bevölkerung pendelt sich auch ein, wenn die Menschen exponentiell lange und **gleichbleibend** ansteckend sind und **danach** im Mittel kürzer geschützt, als sie ansteckend waren (Gripenberg 1981). Lässt die Ansteckungskraft in dieser Zeit schnell nach, gilt das nicht mehr. Sonst zählt, wie lange der Schutz im Verhältnis zur ansteckenden Zeit hält. Zahlen dazu: `../schutzkurven-spaet/SATZ.md`, Abschnitt 6.
- **Allmählicher Verlust allein garantiert kein Einpendeln.** Das zeigt Beispiel B. In Rechnungen, zum Teil mit unrealistisch hohen Raten, dämpfte vor allem, wenn die Menschen ihren Schutz zu verschiedenen Zeiten verlieren.

Das Modell kennt keine Geburten, Jahreszeiten oder neuen Varianten.

## Ist der positive Satz erreichbar?

- **Satz 1: ja, er liegt als gegengelesener Handbeweis vor.** Er ist kurz und wäre ein Kandidat für Lean. Medizinisch ist die Klasse aber eng.
- **Vermutung A, „(b) genügt“: aussichtsreich, aber nicht sicher.** Es fehlt nur Ungleichung (∗) in `SATZ.md`, Abschnitt 6. Zwei gezielte Suchen nach Ausnahmen fanden keine (44 Läufe hier, 90 beim Prüfer, Gleitkomma). Machbar wirkt als Nächstes der Fall, in dem die meisten den Schutz früh verlieren (die Häufigkeit der Verlustzeiten steigt nie). Er enthält das gewöhnliche SIRS-Modell mit beliebiger Ansteckungskraft noch nicht.
- **Vermutung A, „(b) ist nötig“: vermutlich erreichbar.** Die Instabilität ist da. Es fehlt der Schritt zu erlaubten Starts, und dafür gibt es ein Verfahren aus dem Gegenbeispiel-Ordner. Ob es allgemein trägt, habe ich nicht versucht.
- **Vermutung B: derzeit nicht erreichbar.** Der Beweis von Satz 1 überträgt sich nicht.

## Neuheit

Nicht belegt, aber die wichtigste Lücke ist kleiner geworden. **Gripenberg 1981**, *On some epidemic models* ([doi](https://doi.org/10.1090/qam/636238)), ist jetzt im Volltext gelesen. Vergleich mit Fundstellen: `SATZ.md`, Abschnitt 11, gegengelesen in `../../pruefungen/pr-339.md`.

- **Gleiches Modell** für eine Bevölkerung mit Schutz auf einen Schlag und beliebiger Ansteckungskraft. Netze und allmählicher Verlust kommen nicht vor.
- **Sein Satz ist anders gebaut:** Jeder Verlauf pendelt sich ein, wenn Schutzkurve und Ansteckungskraft in einem technischen Sinn nahe genug beieinander liegen. Wichtigster Fall: zufällig (exponentiell) lange und gleichbleibend ansteckend, danach im Mittel **kürzer geschützt als ansteckend**, bei beliebiger Verteilung der Schutzdauer.
- **Unser Satz 1 steht dort nicht.** Kein Schutzverlauf erfüllt seine Bedingung bei jeder Ansteckungskraft. Für eine Bevölkerung überschneiden sich beide Arbeiten aber, auch bei Satz 2 und 5.
- Die Grenze (b), Vermutung A, die Netze und die Gegenbeispiele stehen dort auch nicht. Für Dauerwellen verweist er auf seine Arbeit von 1980 (*Periodic solutions of an epidemic model*, J. Math. Biol. 10, 271–280). **Die hat hier niemand gelesen**, sie betrifft die Neuheit der Dauerwelle in Beispiel A.

Bekannt ist außerdem:
- Stech und Williams 1981: im Kern Satz 5 (Original nicht gelesen).
- Diekmann und Montijn 1982: für feste Schutzdauer und beliebige Ansteckungskraft, wann das Gleichgewicht instabil wird. Zur abzweigenden Dauerwelle sagen sie, der Satz von Gripenberg passe nicht wörtlich, sein Beweis lasse sich leicht anpassen, und führen das nicht aus.
- Nakata und Röst 2017 ([arXiv 1704.04225](https://arxiv.org/abs/1704.04225)): Einpendeln, wenn die Ansteckungskraft bis zur Rückkehr der Empfänglichkeit gleich bleibt.
- Scarabel, Coldwell und Cassidy 2025 ([arXiv 2511.09196](https://arxiv.org/abs/2511.09196)): dasselbe Modell für eine Bevölkerung, nur numerisch. Dort bestehen auch ein stabiles Gleichgewicht und eine stabile Dauerwelle nebeneinander. Stabil gegen kleine Störungen heißt also noch nicht, dass jeder Start einpendelt.
- Earn und McCluskey, PNAS 2025 ([arXiv 2512.11003](https://arxiv.org/abs/2512.11003)): Einpendeln für eine sehr große Klasse mit **lebenslangem** Schutz nach Infektion. Sie schreiben, dass man diese Annahme nicht weglassen kann.

Einen Satz wie Satz 1 für Netze oder die Grenze (b) für jede Ansteckungskraft fanden Verfasser und Prüfer nicht. Gesucht wurde nur kurz.

## Empfehlung

1. Gripenberg 1981 ist gelesen und nimmt Satz 1 nicht vorweg. Bei (∗) hilft er nach meiner Einschätzung nicht direkt.
2. Als Nächstes eine Runde für Ungleichung (∗). Gelingt sie, ist gezeigt, dass (b) genügt. Dass (b) auch nötig ist, bliebe der zweite Schritt.
3. Den allmählichen Fall beim Gegenbeispiel belassen, bis es eine neue Idee gibt.
