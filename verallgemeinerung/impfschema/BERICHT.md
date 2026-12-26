# Wann senkt ein Impfschema die Infektionen, ohne Wellen auszulösen?

Vorprüfung, 26.12.2026, Claude Opus 5.6 (KI), Auftrag von Justus. Eine Stadt, kein Lean.
**Keine Empfehlung für echte Impfprogramme.** Alles sind einfache Rechenmodelle mit ausgedachten Schutzkurven.
Fassung nach der Gegenlese (`../../pruefungen/pr-319.md`, Pull Request 321). Beweise und Formeln: `SATZ.md`. Literatur: `../../literatur/2026-12-26_auffrischung-wellen.md`. Sackgassen: `../../versuche/impfschema.md`.

## Ergebnis

**Im Modell ist ein wichtiger Auslöser für Wellen, dass eine Infektion den nächsten Impftermin verschiebt. Feste Termine beseitigen diesen Auslöser, garantieren aber keine Ruhe.**

- Zählt der Abstand ab der letzten Impfung **oder Infektion**, geraten die Impfuhren vieler Menschen in den Gleichtakt. Dann kann es Wellen geben, auch bei etwas streuenden Abständen.
- Bleibt der Termin, wo er war, ist das Gleichgewicht bei kleiner Ansteckungsgefahr und kurzer Infektion stabil, auch bei genau festen Abständen. Kleine Ansteckungsgefahr heißt: Jeder steckt sich zwischen zwei Terminen nur selten an. Dafür gibt es einen Handbeweis, für ein leicht vereinfachtes Modell und für Termine, die gleichmäßig über die Bevölkerung verteilt sind. Eine Kampagne, bei der alle am selben Tag geimpft werden, ist nicht erfasst.
- **Bei großer Ansteckungsgefahr und seltener Impfung kann es trotzdem Wellen geben.** Das hat der Prüfer an einem Beispiel mit R0 = 4,85 gezeigt, ich habe es mit einem eigenen Programm bestätigt. Meine Vermutung, feste Termine seien bis R0 = 10 immer ruhig, ist damit widerlegt.
- Der Preis fester Termine: Auch frisch Genesene bekommen eine Dosis. In 10 von 12 gerechneten Fällen gab es deshalb bei gleicher Dosenzahl mehr Infizierte als beim besten stabilen Schema mit verschobenen Terminen (8 bis 175 %).

![Drei Schemata im Vergleich](results/wellen.png)

*Gerechnet. 7 Tage ansteckend, R0 = 3, anfangs 80 % Schutz, der im Mittel nach 2 Jahren verloren geht. Die Dosenzahl ist nicht gleich: etwa 0,40, 0,50 und 0,50 je Person und Jahr. Das Bild vergleicht also Wellen, nicht Wirksamkeit.*

## Wie sicher ist das?

| Stufe | Aussage |
|---|---|
| **Bewiesen im Sinn des Projekts** (geprüft) | **Noch nichts.** |
| **Behauptet** (Handbeweis, einmal gegengelesen, nicht in Lean) | **A.** Schützt eine Impfung ganz oder gar nicht, genügt bei kurzer Infektion jede noch so kleine glatte Streuung der Abstände. |
| | **Preis.** In diesem Fall kostet Stabilität bei kurzer Infektion beliebig wenig: gleiche Dosenzahl, fast keine zusätzlichen Infizierten. Voraussetzung: Lange Geschützte verlieren den Schutz mindestens so leicht wie frisch Geschützte. |
| | **E.** Lässt der Schutz allmählich nach, stimmt A nicht mehr. Es gibt Beispiele, die bei jeder genügend kurzen Infektion instabil sind. |
| | **F.** Verschiebt die Infektion den Termin nicht, ist es bei kleiner Ansteckungsgefahr und kurzer Infektion stabil, auch bei genau festen Abständen. Gilt für das vereinfachte Modell und gleichmäßig verteilte Termine. |
| | **B.** Impfung nach Alter ändert die Formel für die Zahl B nicht. |
| **Gerechnet** | Vergleich der Schemata, Suche nach Gegenbeispielen, Zeitsimulation. Das Gegenbeispiel zu meiner zweiten Vermutung: zwei unabhängige Programme, beide mit strenger Fehlerkontrolle im Grenzfall sehr kurzer Infektion. |
| **Vermutet** | Der Kasten unten. |

„Stabil“ heißt überall: Kleine Störungen klingen ab. Über große Störungen sagt keiner der Sätze etwas.

## Deine drei Fragen

**1. Was ist bekannt?** Eine Antwort auf die Leitfrage habe ich nicht gefunden.
- Bewiesen ist für ein sehr ähnliches Modell, wann die Infektion ganz verschwindet, und dass gleichmäßige Abstände dafür am besten sind. Dass es dann genau ein Gleichgewicht mit Infektion gibt, ist für die beiden hier benutzten Arten des Schutzverlusts bewiesen, sonst nur gerechnet ([Foutel-Rodier u. a. 2024](https://doi.org/10.1007/s00285-024-02171-z)). Ob der Dauerzustand stabil ist, nennen die Autoren selbst außer Reichweite, sie simulieren nur.
- Wellen durch nachlassenden Schutz sind oft simuliert und in Modellen ohne Impfschema auch bewiesen.
- Eine Suche hat der Sicherheitsfilter gestoppt. Ich habe sie nicht umformuliert. Das ist eine Lücke.

**Zu Dots Hinweis, [Penn und Donnelly 2023](https://doi.org/10.1007/s11538-023-01179-8):** Bewiesen ist dort, dass mehr und früheres Impfen die gewichtete Gesamtzahl der Infektionen am Ende nie erhöht, und dass voller Einsatz optimal ist. **Ja, der Beweis bricht, sobald der Schutz nachlässt.** Er vergleicht zwei Epidemien, die von selbst enden, und braucht, dass die Zahl der Empfänglichen nur sinkt. Die Autoren schreiben selbst, dass die Ergebnisse nur ohne nachlassende Wirksamkeit gelten. Einen Dauerzustand gibt es in ihrem Modell nicht, also auch keine Aussage über Wellen. Schon Geschützte werden dort nicht noch einmal geimpft.

**2. Gibt es ein berechenbares Kriterium?** Ja, für eine Stadt bei sehr kurzer Infektion (behauptet). Es hat zwei Teile:
- Die Zahl **B** muss positiv sein. Das dämpft die schnellen Wellen im eigenen Takt der Epidemie.
- Eine zweite Funktion darf rechts der Achse keine Nullstelle haben. Das schließt langsame Wellen im Takt des Impfschemas aus. Dieser Teil ist neu gegenüber unserer Vorarbeit und nötig: Im Gegenbeispiel E ist B positiv, trotzdem wachsen Wellen.

Zum Alter: Bei Schutz von 10 oder 30 Jahren fand die Rechnung keine Wellen durch Impfung nach Alter. Bei 100 Jahren und mehr können Impfungen an genauen Geburtstagen Wellen auslösen, ein Teil dieser Wellen ist aber auch ohne Impfung da. Alter zusammen mit allmählich nachlassendem Schutz ist offen.

**3. Welches Schema ist bei gleicher Dosenzahl am besten und stabil?** Nur gerechnet, und die Antwort hängt davon ab, **wie** der Schutz nachlässt.

| Schutz | Genau feste Abstände ab letzter Impfung oder Infektion | Bestes stabiles Schema |
|---|---|---|
| ganz oder gar nicht (16 Fälle) | Wellen in 13 von 16 | feste Abstände mit kleinem Zeitfenster, höchstens 0,7 % mehr Infizierte |
| allmählich, anfangs vollständig (16 Fälle) | Wellen in 15 von 16 | ebenso, höchstens 2,8 % mehr |
| allmählich, meist anfangs schon unvollständig (12 Fälle) | niedrigste Zahl, aber meist mit Wellen | viel Streuung nötig, 4 bis 401 % mehr. Feste Termine waren in diesen 12 Fällen stabil, in 10 von 12 Fällen mit noch mehr Infizierten, in 2 mit weniger |

## Die Vermutung

> Eine Stadt, Schutz **ganz oder gar nicht**, geimpft werden alle nicht Infizierten, auch Geschützte. **Hängen die Termine nicht davon ab, ob man inzwischen infiziert war, dann ist das Gleichgewicht bei genügend kurzer Infektion stabil**, egal wie die Abstände verteilt sind und wie hoch R0 ist.

Lässt der Schutz **allmählich** nach, stelle ich keine Vermutung mehr auf. Für häufige Termine fand meine Rechnung keine Wellen, das ist nur ein Hinweis.

**Kleinster beweisbarer Teil:** Satz F, also allmählicher Verlust bei kleiner Ansteckungsgefahr. Der Kern ist eine Zeile: Wessen letzte Impfung länger her ist, der ist auch später mindestens so empfänglich.

**Versuche, sie zu widerlegen:**
1. Erste Fassung („etwas Streuung genügt immer“): **widerlegt** durch Beispiel E.
2. Zweite Fassung („feste Termine genügen, bei allmählichem Verlust bis R0 = 10“): **widerlegt** vom Prüfer. Im Beispiel sinkt der Schutz in zwei steilen Schritten, geimpft wird selten, im Mittel erst nach dem Fünffachen der Zeit bis zum vollen Verlust, und der Ansteckungsdruck ist hoch. Ich habe es nur aus den genannten Zahlen neu programmiert und komme auf dieselbe wachsende Welle. Meine eigene Suche hatte diesen Bereich nicht abgedeckt. Dieselbe Schutzkurve macht auch ganz ohne Impfung Wellen, die Ursache ist also der Schutzverlust und nicht die Impfung.
3. Die Fassung im Kasten hat etwa 5800 gezielte Rechnungen von mir und etwa 5200 vom Prüfer überstanden. Das ist ein Hinweis, kein Beweis.

## Grenzen

- „Genügend kurz“ ist keine Zahl. Bei 7 Tagen kann es anders aussehen als im Grenzfall. Das Bild oben zeigt so einen Fall.
- Keine Jahreszeiten, Varianten, Zufall, Städte oder echten Daten. Feste Bevölkerung.
- Nebenbefund: Eine veröffentlichte Vermutung ([arXiv 2109.05605](https://arxiv.org/abs/2109.05605)) ist in der dort geschriebenen Allgemeinheit falsch. Das haben beide Sitzungen exakt nachgerechnet. Nichts davon geht nach außen.

## Lohnt es sich?

Meine Einschätzung: **ja, aber mit kleinerem Ziel als zuerst gedacht**. Eine einfache Regel „feste Termine, dann keine Wellen“ gibt es im Modell nicht. Satz F ist klein und hält der Gegenlese stand, er wäre ein möglicher Kandidat für Lean. Eine nützliche offene Frage wäre: Was passiert, wenn feste Termine bleiben, frisch Genesene ihre Dosis aber auslassen? Das würde Dosen sparen, und ob es stabil bleibt, ist offen.
