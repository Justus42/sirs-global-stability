# Wann senkt ein Impfschema die Infektionen, ohne Wellen auszulösen?

Vorprüfung, 26.12.2026, Claude Opus 5.6 (KI), Auftrag von Justus. Eine Stadt, kein Lean.
**Keine Empfehlung für echte Impfprogramme.** Alles sind einfache Rechenmodelle mit ausgedachten Schutzkurven.
Beweise und Formeln: `SATZ.md`. Literatur: `../../literatur/2026-12-26_auffrischung-wellen.md`. Sackgassen: `../../versuche/impfschema.md`.

## Ergebnis

**Im Modell kommt es weniger auf den Impfabstand an als auf die Frage, ob eine Infektion den nächsten Termin verschiebt.**

- Zählt der Abstand ab der letzten Impfung **oder Infektion**, geraten die Impfuhren vieler Menschen in den Gleichtakt. Dann kann es Wellen geben, auch bei etwas streuenden Abständen.
- Bleibt der Termin, wo er war, fand ich keine Wellen, auch nicht bei genau festen Abständen. Für wenige Infizierte und kurze Infektion habe ich dafür einen Beweis.
- Der Preis fester Termine: Auch frisch Genesene bekommen eine Dosis. In 10 von 12 gerechneten Fällen gab es deshalb bei gleicher Dosenzahl mehr Infizierte als beim besten stabilen Schema mit verschobenen Terminen (8 bis 175 %).

![Drei Schemata im Vergleich](results/wellen.png)

*Gerechnet. 7 Tage ansteckend, R0 = 3, anfangs 80 % Schutz, der im Mittel nach 2 Jahren verloren geht. Die Dosenzahl ist nicht gleich: etwa 0,40, 0,50 und 0,50 je Person und Jahr. Das Bild vergleicht also Wellen, nicht Wirksamkeit.*

## Wie sicher ist das?

| Stufe | Aussage |
|---|---|
| **Bewiesen im Sinn des Projekts** (geprüft) | **Noch nichts.** |
| **Behauptet** (Handbeweis, noch nicht gegengelesen) | **A.** Schützt eine Impfung ganz oder gar nicht, genügt bei kurzer Infektion jede noch so kleine glatte Streuung der Abstände. |
| | **Preis.** In diesem Fall kostet Stabilität bei kurzer Infektion beliebig wenig: gleiche Dosenzahl, fast keine zusätzlichen Infizierten. |
| | **E.** Lässt der Schutz allmählich nach, stimmt A nicht mehr. Es gibt Beispiele, die bei jeder genügend kurzen Infektion instabil sind. |
| | **F.** Verschiebt die Infektion den Termin nicht, ist es bei wenigen Infizierten und kurzer Infektion stabil, auch bei genau festen Abständen. |
| | **B.** Impfung nach Alter ändert die Formel für die Zahl B nicht. |
| **Gerechnet** | Vergleich der Schemata, Suche nach Gegenbeispielen, Zeitsimulation. |
| **Vermutet** | Der Kasten unten. |

„Stabil“ heißt überall: Kleine Störungen klingen ab. Über große Störungen sagt keiner der Sätze etwas.

## Deine drei Fragen

**1. Was ist bekannt?** Eine Antwort auf die Leitfrage habe ich nicht gefunden.
- Bewiesen ist für ein sehr ähnliches Modell, wann die Infektion ganz verschwindet, und dass gleichmäßige Abstände dafür am besten sind ([Foutel-Rodier u. a. 2024](https://doi.org/10.1007/s00285-024-02171-z)). Ob der Dauerzustand stabil ist, nennen die Autoren selbst außer Reichweite, sie simulieren nur.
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
| allmählich, meist anfangs schon unvollständig (12 Fälle) | niedrigste Zahl, aber meist mit Wellen | viel Streuung nötig, 4 bis 401 % mehr. Feste Termine waren immer stabil, in 10 von 12 Fällen mit noch mehr Infizierten, in 2 mit weniger |

## Die Vermutung

> Eine Stadt, der Schutz lässt mit der Zeit nur nach, geimpft werden alle nicht Infizierten, auch Geschützte. **Hängen die Termine nicht davon ab, ob man inzwischen infiziert war, dann ist das Gleichgewicht bei genügend kurzer Infektion stabil**, egal wie die Abstände verteilt sind. Bei Schutz „ganz oder gar nicht“ für jedes R0, bei allmählichem Verlust für R0 bis 10.

**Kleinster beweisbarer Teil:** Satz F, also der Fall weniger Infizierter. Der Kern ist eine Zeile: Wessen letzte Impfung länger her ist, der ist auch später mindestens so empfänglich.

**Versuche, sie zu widerlegen:**
1. Meine erste Fassung („etwas Streuung genügt immer“) ist **widerlegt**, durch Beispiel E.
2. Die zweite Fassung ohne Grenze für R0 ist **ebenfalls widerlegt** (gerechnet): Bei R0 über 20 gibt es sogar ohne jede Impfung schwache Wellen. Daher die Grenze bei 10. Sie ist nur die Grenze meiner Suche.
3. Gegen die Fassung im Kasten liefen etwa 15 500 gezielte Rechnungen. Kein Gegenbeispiel. Das ist ein Hinweis, kein Beweis.

## Grenzen

- „Genügend kurz“ ist keine Zahl. Bei 7 Tagen kann es anders aussehen als im Grenzfall. Das Bild oben zeigt so einen Fall.
- Keine Jahreszeiten, Varianten, Zufall, Städte oder echten Daten. Feste Bevölkerung.
- Nebenbefund: Eine veröffentlichte Vermutung ([arXiv 2109.05605](https://arxiv.org/abs/2109.05605)) ist in der dort geschriebenen Allgemeinheit falsch, exakt nachgerechnet, noch nicht gegengelesen. Nichts davon geht nach außen.

## Lohnt es sich?

Meine Einschätzung: **ja, als Fernziel**. Die Frage ist anschaulich, ich fand keine Antwort in der Literatur, und Satz F ist klein genug für einen Beweis in Lean. Zuerst müssen die Handbeweise A, D, E und F gegengelesen werden. Die nützlichste nächste Frage wäre: Was passiert, wenn feste Termine bleiben, frisch Genesene ihre Dosis aber auslassen? Das würde Dosen sparen, und ob es stabil bleibt, ist offen.
