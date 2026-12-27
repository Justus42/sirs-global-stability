# Wie wird der SIRS-Satz stärker und nützlicher? Rangliste

27.12.2026, Claude Opus 5.6 (KI). Erkundung mit Auswahl, noch kein Ausbau. Alles hier ist **behauptet** oder nur gerechnet. Die Handbeweise zu Empfehlung 1 und 3 hat eine andere Sitzung desselben KI-Modells gelesen (`../../pruefungen/pr-383.md`), diesen Bericht nicht. Neuheit nicht behauptet. Herleitungen in `SATZ.md`.

Ausgangspunkt: Bei gewöhnlicher SIRS-Immunität pendelt sich jede Infektion mit R0 > 1 ein, egal wie die Ansteckungskraft nach der Ansteckung verläuft.

## Empfehlung 1: Wie unterschiedlich lang muss der Schutz sein, damit sich alles einpendelt?

**Aussage.** (a) Schwankt die Schutzdauer von Mensch zu Mensch um weniger als etwa 48 Prozent ihres Mittelwerts, gibt es immer einen denkbaren Ansteckungsverlauf mit dauerhaften Wellen. (b) Für die übliche Familie der Gammaverteilungen ist die Grenze genau: ab 71 Prozent pendelt sich jeder Verlauf ein, darunter gibt es Wellen.
- **Stand:** beides von Hand bewiesen (Satz 1, Satz 2, Folgerung 3), ausgerechnete Wellen passen dazu.
- **Schwierigste Stelle:** die Existenz der Wellen (Satz über implizite Funktionen).
- **Lean:** die 48-Prozent-Schranke klein bis mittel. Die Wellen mittel bis groß. Die Richtung „ab 71 Prozent pendelt sich alles ein“ mittel: Der Lean-Beweis hat bisher nur zwei exponentielle Phasen, darin Form 2, aber nicht die Formen dazwischen.
- **Bekannt:** Gonçalves, Abramson und Gomes ([arXiv 0912.1250](https://arxiv.org/abs/0912.1250)) haben für kleine Störungen gerechnet, dass Gammaformen über 1 im Schutz schwingen können. Nevermann und Gros ([arXiv 2411.02146](https://arxiv.org/abs/2411.02146)) sehen Wellen, wenn der Schutz scharf endet, nur numerisch. Gripenberg 1980 zu periodischen Lösungen ist nicht gelesen.
- **Für Ärzte:** Entscheidend ist nicht nur, wie lange Schutz im Mittel hält, sondern wie unterschiedlich lange. Ein einziger Mittelwert reicht nicht, um regelmäßige Wellen vorherzusagen.
- **Vorbehalt:** „Es gibt einen Ansteckungsverlauf“ ist nicht „bei dieser Krankheit“. Nahe 71 Prozent brauchen die Wellen künstliche Verläufe und R0 knapp über 1.

## Empfehlung 2: Kurz und lang Geschützte gemischt, mit Krankheitstoten

**Aussage (Vermutung 8).** Das Einpendeln gilt auch, wenn manche kurz, manche lange und manche lebenslang geschützt sind und ein Teil der Infizierten stirbt, bei jedem Ansteckungsverlauf. Dabei muss der Schutz in jeder Gruppe zufällig enden (exponentiell verteilt). Bei zwei scharfen Schutzdauern gibt es Wellen, wie Nevermann und Gros im Anhang rechnen.
- **Stand:** offen. Gezielte Gegenbeispielsuche in 13 Fällen fand nichts, sie ist bei sehr kurzen Perioden schwach. Bei Zusatzbedingungen schon behauptet (`../schutzverlauf-klasse`, `../todesfaelle`).
- **Schwierigste Stelle:** eine neue Ungleichung. Die einfache Beweisidee reicht nach der Rechnung nicht.
- **Lean:** erst nach dem Handbeweis. Danach mittel, weil der Rest wiederverwendet werden kann.
- **Für Ärzte:** die wirklichkeitsnächste Erweiterung. Bei RSV waren nach 2 Monaten etwa die Hälfte, nach 8 Monaten zwei Drittel von 15 absichtlich ausgesetzten Erwachsenen wieder infiziert ([Hall u. a. 1991](https://doi.org/10.1093/infdis/163.4.693), nur Abstract). Das passt zu einem Risiko, das mit der Zeit fällt, belegt es bei 15 Personen aber nicht. Die Vermutung verlangt mehr, nämlich eine Mischung aus Exponentialzeiten. Ein plötzlicher Abfall des Risikos kann Wellen erlauben (Gegenbeispiel in `SATZ.md`, Abschnitt 4).
- **Risiko:** kann scheitern.

## Empfehlung 3: Menschen werden bei hohen Fallzahlen vorsichtiger

**Aussage (Satz 7).** Das Einpendeln bleibt, wenn der Ansteckungsdruck bei vielen Infizierten weniger als proportional steigt, solange er insgesamt nicht sinkt.
- **Stand:** Handbeweis vollständig aufgeschrieben. Der Übertragungsschritt stammt vom Prüfer, eine dritte Sitzung hat ihn gelesen (`../../pruefungen/pr-386.md`). „Jeder Ansteckungsverlauf“ verlangt, dass g überall differenzierbar ist. Für konstante Raten schon in `../saettigung`.
- **Lean:** eher klein, baut auf dem vorhandenen Beweis auf.
- **Für Ärzte:** Freiwillige Vorsicht dieser Art erzeugt im Modell keine Wellen. Wer Wellen mit Verhalten erklärt, braucht Verzögerung oder Überreaktion.

## Nicht empfohlen

- **Allmählich nachlassender Schutz:** medizinisch wichtig, aber kein gangbarer Beweisweg. Thieme und Yang 2002 ([Abstract](https://doi.org/10.1016/s0025-5564(02)00102-5)) haben dazu schon Stabilitätsbedingungen. El Khalifi und Britton ([arXiv 2211.09062](https://arxiv.org/abs/2211.09062)) zeigen Aussagen zum Gleichgewicht, aber kein Einpendeln jedes Verlaufs.
- **Ungleiche Sterberaten bei beliebigem Ansteckungsverlauf** und eine zusätzliche Latenzzeit im Schutzverlauf: nicht vom Beweis getragen.
- **Gemessene Verläufe als eigener Satz:** eher ein erklärender Absatz, siehe unten.

## Gemessene Schutzverläufe

Quellen über PubMed, nur Abstracts gelesen.
- Townsend u. a. 2021 ([DOI](https://doi.org/10.1016/S2666-5247(21)00219-6)) schätzen für SARS-CoV-2 3 Monate bis 5,1 Jahre bis zur Wiederansteckung (5- bis 95-Prozent-Bereich). Mit einer Lognormalverteilung, meine Annahme, entspricht das einer Schwankung von gut 110 Prozent, bei den Erkältungscoronaviren 50 bis 75 Prozent. Das ist die Zeit bis zur Wiederansteckung, nicht die reine Schutzdauer. Die Wartezeit bis zum Kontakt steckt mit drin und vergrößert die Schwankung vermutlich.
- COVID-19 Forecasting Team 2023 ([DOI](https://doi.org/10.1016/S0140-6736(22)02465-5)): Schutz vor Wiederansteckung nach 40 Wochen 78,6 Prozent bei den Varianten vor Omikron (ohne Beta), 36,1 Prozent bei Omikron BA.1.
- Solche Kurven sind Mittelwerte. Sie unterscheiden nicht, ob alle halb oder die Hälfte ganz geschützt ist. Ob eine gemessene Krankheit unter den Satz fällt, lässt sich daraus **nicht** sagen.

**Realistische Größen, nur gerechnet und nur für kleine Störungen.** Ansteckungskraft während einer kurzen ansteckenden Zeit konstant, danach gammaverteilter Schutz. Größte Schwankung des Schutzes, bei der das Gleichgewicht noch instabil ist (in Klammern: ansteckende Zeit weniger zufällig, Form 4):

| Schutz : ansteckende Zeit | R0 = 1,5 | R0 = 2 | R0 = 3 | R0 = 5 |
|---|---|---|---|---|
| 50 (etwa 1 Woche und 1 Jahr) | 45 % (50 %) | 28 % (19 %) | 16 % (17 %) | 12 % (11 %) |
| 100 | 41 % (19 %) | 19 % (19 %) | 13 % (13 %) | 9 % (8 %) |
| 200 | 20 % (23 %) | 14 % (14 %) | 10 % (9 %) | 7 % (6 %) |

Bei kurzen Infektionen und R0 von 2 bis 5 dämpfen also schon 10 bis 30 Prozent Schwankung kleine Störungen. Die 71 Prozent braucht man für die Garantie bei jedem Ansteckungsverlauf.

## Lücken

- Eine Literatursuche zur Schwankung der Immunitätsdauer und Dauerschwingungen wurde vom Sicherheitsfilter gestoppt und nicht umformuliert.
- Peng/Yang 2020, Huo u. a. 2019, Muroya/Kuniya/Enatsu 2015: nur Abstract gelesen. Gripenberg 1980: nicht gelesen.
