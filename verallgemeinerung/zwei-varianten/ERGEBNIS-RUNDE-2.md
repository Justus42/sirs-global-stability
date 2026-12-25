# Zwei Varianten im Städtenetz: Was wäre der Satz, was ist bekannt, lohnt sich Lean?

Stand 24.12.2026, zweite Runde, nach dem Prüfbericht berichtigt. **Status:** Die exakten Aussagen zu den beiden Beispielen sind **geprüft** ([Prüfbericht](../../pruefungen/pr-206.md), Pull Request 208): das genau eine gemeinsame Gleichgewicht, seine Instabilität, seine Stabilität ohne Immunität und das Eindringen beider Varianten. Alles andere ist behauptet oder ein Hinweis. Verfasser und Prüfer sind dasselbe KI-Modell (Claude Opus 5.6) in getrennten Sitzungen, kein Mathematiker hat es gelesen. Wo diese Seite von [ERGEBNIS.md](ERGEBNIS.md) abweicht, gilt diese.

## Kurz
- **Der Satz:** Für zwei Varianten gilt unser Hauptsatz nicht mehr. Schon zwei Städte reichen, auch wenn Infektion und Immunität überall und für beide Varianten gleich lange dauern. Das übersichtlichere Beispiel hat drei Städte und ganze Zahlen.
- **Bekannt:** Diese Aussage habe ich nirgends gefunden. Die Suche hat aber Lücken.
- **Lean:** Ja, für dieses eine Gegenbeispiel. Vorher sollten die zwei noch fehlenden Arbeiten gelesen sein.

## 1. Was wäre der Satz?
Drei Städte, Genesungsrate 1 und Rate des Immunitätsverlusts 1/100, überall und für beide Varianten gleich. Wer genesen ist, ist gegen beide immun. Ansteckungsraten (Zeile: Stadt der Angesteckten, Spalte: Stadt der Ansteckenden):

| Variante 1 | | | | Variante 2 | | |
|---|---|---|---|---|---|---|
| 3 | 1 | 1 | | 2 | 6 | 0 |
| 0 | 2 | 4 | | 0 | 5 | 2 |
| 3 | 0 | 1 | | 1 | 0 | 0 |

**Satz (geprüft).** In diesem Netz kann jede Variante in das Gleichgewicht der anderen eindringen. Es gibt genau ein gemeinsames Gleichgewicht, und es ist **instabil**: Beliebig nahe daran gibt es Verläufe, die sich davon entfernen.

Alles in diesem Satz haben Verfasser und Prüfer mit getrennt geschriebenen Programmen exakt mit Brüchen gerechnet. Zum Vergleich: Jede Variante allein pendelt sich nach unserem Hauptsatz ein. Ob dessen Lean-Fassung genau diese Raten abdeckt, hat der Prüfer nicht geprüft.

![Zwei Varianten in drei Städten](drei_staedte.png)

**Nur simuliert:** Danach wechseln sich die Varianten dauerhaft ab, Periode rund 355 Infektionsdauern. Bei einer Woche Infektion und knapp zwei Jahren Immunität sind das etwa 7 Jahre. Zwei verschiedene Starts ergeben dieselbe Welle. Zwei Lösungsverfahren stimmen über die ersten 4.000 von 20.000 Infektionsdauern überein, den späten Teil hat der Prüfer mit einem dritten Verfahren bestätigt. Instabil ist das Gleichgewicht hier, sobald die Immunität länger als etwa 66 Infektionsdauern hält (Gleitkomma).

**Zu deiner Frage nach zwei Städten: Nein, das lässt sich nicht beweisen, denn es ist falsch.** Es gibt ein Gegenbeispiel mit zwei Städten, in dem ebenfalls alle Raten gleich sind (ebenso geprüft, Zahlen in [HERLEITUNGEN.md](HERLEITUNGEN.md)). Es ist aber extrem: Die Immunität hält 1000-mal so lange wie die Infektion, und die Städte sind sehr ungleich verbunden. Unter einer Million Zufallsziehungen traf ich einen solchen Fall, der ohne Immunität stabil wäre, nur einmal. Deshalb können 450.000 Versuche ihn leicht verfehlen. Eine gezielte Suche fand beim 50-, 100- und 200-Fachen keinen Fall, beim 300-Fachen einen. Das war je ein einziger Lauf in einem begrenzten Suchbereich, also nur ein Hinweis.

**Das Beispiel der Begleitsitzung stimmt, soweit gerechnet (nur Gleitkomma, kein exakter Nachweis).** Mein eigenes Programm findet dasselbe Gleichgewicht, denselben instabilen Eigenwert (0,0035 ± 0,0269 i) und mit LSODA und Radau dieselbe Welle, Periode 274. Das neue Beispiel ist einfacher: ganze Zahlen und gleiche Genesungsrate.

## 2. Was ist bekannt?
- **„Epidemic cycling“** (Zhang 2016, jetzt im Volltext gelesen [11]) nimmt uns das nicht vorweg. Dort gibt es keine Städte, sondern eine Bevölkerung mit festen Kontaktpartnern, und beide Varianten sind gleich. Die Wellen entstehen durch die Kontaktstruktur und kommen dort schon mit einer Variante vor. Bei vollem Kreuzschutz laufen die Varianten im Gleichtakt, statt sich abzulösen. Alles ist simuliert, nichts bewiesen.
- **Ohne Immunität** (SIS) streben fast alle Verläufe einem Gleichgewicht zu, Dauerwellen sind dort also die Ausnahme [1]. Das gemeinsame Gleichgewicht in unserem Beispiel ist ohne jede Immunität stabil, ebenso bei kurzer Immunität. Es kippt erst, wenn die Immunität lange hält, bevor sie nachlässt.
- **Verdrängung** in Städten ist im Kern bekannt [12].
- **Lücken:** Die Arbeiten [13] und [14] waren hier noch ungelesen. Inzwischen sind beide gelesen, [13] am 25.12.2026 ([Vergleich](../../literatur/2026-12-25_chen-wu-volltext.md)), [14] siehe `../zwei-varianten-beide-bleiben/HERLEITUNGEN.md`. Keine beschreibt den Effekt. Eine gezielte Suche nach solchen Dauerwellen hat ein Sicherheitsfilter gestoppt, ich habe sie nicht umformuliert. „Nicht gefunden“ heißt deshalb nicht „neu“.

## 3. Lohnt sich Lean?
**Ja, aber nur für das Gegenbeispiel mit drei Städten.**
- **Aufwand: überschaubar.** Das Repo enthält schon das passende Werkzeug (`not_stableIn_of_growth`) und einen gleichartigen Beweis für drei Immunstufen mit rund 440 Zeilen. Hier hat das System 9 statt 4 Unbekannte. Ob es wirklich glatt geht, ist eine Schätzung.
- **Nutzen:** Der Satz zeigt, dass sich unser Hauptsatz nicht auf zwei Varianten übertragen lässt. Er passt als kurzer Zusatz dazu. Er sagt nur, dass das gemeinsame Gleichgewicht instabil ist. Dass sich die Varianten danach über Jahre ablösen, ohne Jahreszeiten, neue Mutationen oder Unterschiede in der Immunität, zeigt allein die Simulation.
- **Nicht in Lean:** die Dauerwelle selbst (viel schwerer) und der Satz „beide bleiben in allen Städten“ (braucht mehr Theorie). Der Verdrängungssatz wäre leicht, bringt aber wenig Neues.

**Reihenfolge, falls du Ja sagst:** erst [13] und [14] lesen, dann Lean. Die unabhängige Prüfung der Zahlenbeispiele ist erledigt.

## Literatur
Nummern wie in [ERGEBNIS.md](ERGEBNIS.md). [1] im Wesentlichen gelesen, [11] und [12] ganz, [13] und [14] damals ungelesen, inzwischen gelesen (siehe Lücken). [11] stammt aus PubMed Central: [10.1186/s12976-016-0040-7](https://doi.org/10.1186/s12976-016-0040-7), PMC4836137.
