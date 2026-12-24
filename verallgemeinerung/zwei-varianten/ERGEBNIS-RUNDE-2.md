# Zwei Varianten im Städtenetz: Was wäre der Satz, was ist bekannt, lohnt sich Lean?

Stand 24.12.2026, zweite Runde. **Status: behauptet, ungeprüft.** Hergeleitet und gerechnet von Claude Opus 5.6 (KI), von niemandem gegengelesen. Wo diese Seite von [ERGEBNIS.md](ERGEBNIS.md) abweicht, gilt diese.

## Kurz
- **Der Satz:** Für zwei Varianten gilt unser Hauptsatz nicht mehr. Schon drei Städte reichen, auch wenn Infektion und Immunität überall und für beide Varianten gleich lange dauern.
- **Bekannt:** Diese Aussage habe ich nirgends gefunden. Die Suche hat aber Lücken.
- **Lean:** Ja, für dieses eine Gegenbeispiel. Vorher sollten die zwei noch fehlenden Arbeiten gelesen sein.

## 1. Was wäre der Satz?
Drei Städte, Genesungsrate 1 und Rate des Immunitätsverlusts 1/100, überall und für beide Varianten gleich. Wer genesen ist, ist gegen beide immun. Ansteckungsraten (Zeile: Stadt der Angesteckten, Spalte: Stadt der Ansteckenden):

| Variante 1 | | | | Variante 2 | | |
|---|---|---|---|---|---|---|
| 3 | 1 | 1 | | 2 | 6 | 0 |
| 0 | 2 | 4 | | 0 | 5 | 2 |
| 3 | 0 | 1 | | 1 | 0 | 0 |

**Satz (behauptet).** In diesem Netz pendelt sich jede Variante allein ein, das sagt unser Hauptsatz. Jede kann in das Gleichgewicht der anderen eindringen. Es gibt genau ein gemeinsames Gleichgewicht, und es ist **instabil**: Beliebig nahe daran gibt es Verläufe, die sich davon entfernen.

Die Instabilität ist exakt mit Brüchen nachgewiesen, mit zwei Programmen, die verschiedene Verfahren benutzen und keinen Code teilen. Das Eindringen und dass es genau ein gemeinsames Gleichgewicht gibt, ist bisher nur mit je einem Programm exakt gerechnet.

![Zwei Varianten in drei Städten](drei_staedte.png)

**Nur gerechnet:** Danach wechseln sich die Varianten dauerhaft ab, Periode rund 355 Infektionsdauern. Bei einer Woche Infektion und knapp zwei Jahren Immunität sind das etwa 7 Jahre. Zwei Lösungsverfahren und zwei verschiedene Starts ergeben dieselbe Welle. Instabil ist das Gleichgewicht hier, sobald die Immunität länger als etwa 66 Infektionsdauern hält.

**Zu deiner Frage nach zwei Städten: Nein, das lässt sich nicht beweisen, denn es ist falsch.** Es gibt ein Gegenbeispiel mit zwei Städten, in dem ebenfalls alle Raten gleich sind (exakt nachgewiesen wie oben, Zahlen in [HERLEITUNGEN.md](HERLEITUNGEN.md)). Es ist aber extrem: Die Immunität hält 1000-mal so lange wie die Infektion, und die Städte sind sehr ungleich verbunden. Unter einer Million Zufallsnetzen traf ich einen solchen Fall, der ohne Immunität stabil wäre, nur einmal. Deshalb können 450.000 Versuche ihn leicht verfehlen. Bis zum 200-Fachen fand auch die gezielte Suche keinen Fall (Hinweis).

**Das Beispiel der Begleitsitzung stimmt.** Mein eigenes Programm findet dasselbe Gleichgewicht, denselben instabilen Eigenwert (0,0035 ± 0,0269 i) und mit LSODA und Radau dieselbe Welle, Periode 274. Das neue Beispiel ist einfacher: ganze Zahlen und gleiche Genesungsrate.

## 2. Was ist bekannt?
- **„Epidemic cycling“** (Zhang 2016, jetzt im Volltext gelesen [11]) nimmt uns das nicht vorweg. Dort gibt es keine Städte, sondern eine Bevölkerung mit festen Kontaktpartnern, und beide Varianten sind gleich. Die Wellen entstehen durch die Kontaktstruktur und kommen dort schon mit einer Variante vor. Bei vollem Kreuzschutz laufen die Varianten im Gleichtakt, statt sich abzulösen. Alles ist simuliert, nichts bewiesen.
- **Ohne Immunität** (SIS) streben fast alle Verläufe einem Gleichgewicht zu, Dauerwellen sind dort also die Ausnahme [1]. Unser Beispiel ist ohne Immunität stabil. Der Wechsel kommt hier vom Nachlassen der Immunität.
- **Verdrängung** in Städten ist im Kern bekannt [12].
- **Lücken:** Zwei Arbeiten sind noch ungelesen [13, 14]. Eine gezielte Suche nach solchen Dauerwellen hat ein Sicherheitsfilter gestoppt, ich habe sie nicht umformuliert. „Nicht gefunden“ heißt deshalb nicht „neu“.

## 3. Lohnt sich Lean?
**Ja, aber nur für das Gegenbeispiel mit drei Städten.**
- **Aufwand: überschaubar.** Das Repo enthält schon das passende Werkzeug (`not_stableIn_of_growth`) und einen gleichartigen Beweis für drei Immunstufen mit rund 440 Zeilen. Hier hat das System 9 statt 4 Unbekannte. Ob es wirklich glatt geht, ist eine Schätzung.
- **Nutzen:** Der Satz zeigt genau, wo unser Hauptsatz endet. Er passt als kurzer Zusatz dazu. Praktisch sagt er: Varianten können sich über Jahre ablösen, ohne Jahreszeiten, ohne neue Mutationen und ohne Unterschiede in der Immunität.
- **Nicht in Lean:** die Dauerwelle selbst (viel schwerer) und der Satz „beide bleiben in allen Städten“ (braucht mehr Theorie). Der Verdrängungssatz wäre leicht, bringt aber wenig Neues.

**Reihenfolge, falls du Ja sagst:** erst [13] und [14] lesen, dann ein unabhängiger Prüfer für das Zahlenbeispiel, dann Lean.

## Literatur
Nummern wie in [ERGEBNIS.md](ERGEBNIS.md). [1] im Wesentlichen gelesen, [11] und [12] ganz, [13] und [14] ungelesen. [11] stammt aus PubMed Central: [10.1186/s12976-016-0040-7](https://doi.org/10.1186/s12976-016-0040-7), PMC4836137.
