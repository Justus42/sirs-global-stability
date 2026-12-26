# Auffrischung und Wellen: was ist bewiesen, was nur simuliert?

26.12.2026, Claude Opus 5.6 (KI), Vorprüfung zum Fernziel „Impfschema ohne Wellen“. **Kein Prüfurteil.** „Nicht gefunden“ heißt nicht „neu“.

Leseart: **[V]** Volltext, **[T]** Volltext in Teilen, **[A]** nur Abstract oder Suchauszug, **[E]** eigene Folgerung. DOIs am 26.12. bei Crossref abgeglichen, keine Rücknahme vermerkt.

## 1. Antwort

**Die Leitfrage ist in keiner gefundenen Arbeit beantwortet**: Wann ist das Gleichgewicht mit Infektion stabil, wenn auch noch Geschützte nach einem Schema geimpft werden und der Schutz nachlässt?

- **Bewiesen** sind Schwellen (wann die Infektion verschwindet), Existenz und Eindeutigkeit des Gleichgewichts, Stabilität in Sonderfällen und Wellen (Hopf-Verzweigung) in Modellen ohne Impfschema oder mit Impfung nur der Empfänglichen.
- **Nur simuliert** sind Wellen bei Auffrischung nach Zeitplan.

## 2. Penn und Donnelly 2023

[Optimality of Maximal-Effort Vaccination, Bull. Math. Biol. 85:73](https://doi.org/10.1007/s11538-023-01179-8). **[T]** Gelesen: medRxiv-Fassung v3 (Modell, Sätze, Beweisgang, Diskussion), nicht Zeile für Zeile. PubMed Central: PMC10290047.

**Bewiesen.** SIR mit mehreren Gruppen, unvollkommener Impfstoff, eine Dosis, nur Ungeimpfte werden geimpft, keine Geburten, kein Schutzverlust.
- Satz 1: Hat ein Plan in jeder Gruppe zu jeder Zeit höchstens so viele Impfungen ausgegeben wie ein anderer, dann ist seine gewichtete Endzahl von Infektionen oder Todesfällen mindestens so groß.
- Satz 2: Gibt es einen optimalen Plan, dann auch einen mit vollem Einsatz. Satz 3: dasselbe mit Kosten, voller Einsatz bis zu einem Endzeitpunkt.
- Beweisweg: Vergleich des aufsummierten Infektionsdrucks beider Pläne bis zur ersten Zeit, zu der die Ordnung bricht.
- Laut den Autoren gilt das nicht für die Zahl zu einem festen früheren Zeitpunkt und nur, wenn die Wirksamkeit nicht nachlässt.

**Bricht der Beweis bei nachlassendem Schutz und Impfung Geschützter? Ja. [E]**
- Er braucht, dass Infektion und Impfung nur in eine Richtung führen: S fällt, R wächst und bleibt beschränkt, die Epidemie endet. Kehren Menschen zu S zurück, fällt alles drei weg. Die „Endzahl“ ist dann unendlich und nicht mehr das richtige Maß.
- Ein Gleichgewicht mit Infektion gibt es in ihrem Modell nicht, also auch keine Aussage über Stabilität oder Wellen.
- Impfung schon Geschützter kommt nicht vor. Man kann sie hineindeuten, sie hätte dort aber keine Wirkung.
- Auch die Aussage selbst wird mit nachlassendem Schutz fraglich: In der Vorarbeit (`verallgemeinerung/auffrischung/`) entscheidet nicht nur die Menge der Impfungen, sondern auch ihr Zeitplan, und regelmäßige Abstände können Wellen auslösen. Ein Gegenbeispiel zu „mehr Impfung schadet nie“ habe ich aber nicht gesucht.

Der Begleittext [Asymptotic Analysis of Optimal Vaccination Policies](https://doi.org/10.1007/s11538-022-01114-3) ist nicht gelesen.

## 3. Nächste Nachbarn

| Arbeit | Modell | Bewiesen | Nur gerechnet | Leseart |
|---|---|---|---|---|
| [Foutel-Rodier, Charpentier, Guérin 2024](https://doi.org/10.1007/s00285-024-02171-z), arXiv 2306.13633 | Uhr seit letzter Infektion oder Impfung, beliebiger Schutzverlauf, auch Geschützte geimpft. **Unser Modell** | Schwelle, gleichmäßige Abstände am besten für die Schwelle. Genau ein Gleichgewicht darüber nur für feste (nicht zufällige) oder stufenförmige Schutzkurven (Prop. 4), das deckt unsere beiden Fassungen ab. Sonst nur numerisch | Stabilität. Die Autoren halten einen Beweis für außer Reichweite | [T] |
| [Forien, Pang, Pardoux, Zotsa-Ngoufack](https://arxiv.org/abs/2210.04667), arXiv 2210.04667 (vom Prüfer gefunden) | Schutz und Ansteckung zufällige Funktionen der Zeit seit Infektion, allmählicher Verlust, **ohne Impfung** | Schwelle. Läuft die Lösung oberhalb der Schwelle überhaupt gegen einen Grenzwert, dann ist es das eindeutige Gleichgewicht | Conjecture 4.1: Oberhalb der Schwelle läuft jede Lösung gegen das Gleichgewicht. **Hinweis [E], nicht geprüft:** Das Beispiel ohne Impfung mit R0 = 4,84 (`verallgemeinerung/impfschema/results/counterexample.txt`, Teil 5, Gleitkomma) spricht dagegen. Ob es alle Voraussetzungen dort erfüllt, ist offen | [T] |
| [Elgart 2021](https://arxiv.org/abs/2109.05605) | viele Immunstufen, Impfung | stabil bei genügend langsamem Schutzverlust | Vermutung: stabil für alle Stufenzahlen. **Falsch [E]**, `verallgemeinerung/impfschema/SATZ.md`, Abschnitt 9 | [T] |
| [Kovacevic, Stilianakis, Veliov 2026](https://doi.org/10.1007/s11538-026-01686-4), arXiv 2511.05688 | Uhr seit Infektion und Uhr seit Impfung | kein Stabilitätssatz gefunden | Schwingungen | [T] |
| [Hou, Tian 2025](https://arxiv.org/abs/2512.02788) | nur Empfängliche geimpft, Schutz auf Zeit | Stabilität und Hopf-Verzweigung | Beispiele | [A] |
| [Páez Chávez, Gökçe, Götz 2025](https://arxiv.org/abs/2501.17305) | periodische Impfkampagnen, nachlassende Wirkung | kein Satz gefunden | numerische Verzweigungsanalyse | [A] |
| [Arino, Cooke, van den Driessche, Velasco-Hernández 2004](https://doi.org/10.3934/dcdsb.2004.4.479) | SIS (keine Immunität nach Infektion), beliebiger Verlauf des Impfschutzes, **nur Empfängliche** und Neugeborene geimpft | Schwelle für das Verschwinden bei beliebigem Verlauf. Gleichgewicht mit Infektion: stabil bei exponentiellem Verlust (oberhalb der Schwelle global) und bei genau fester Schutzdauer, wenn der Impfstoff ganz schützt (Satz 5.1, lokal) | bei undichtem Impfstoff zwei Gleichgewichte unterhalb der Schwelle, feste Schutzdauer | [T], Sätze und Beweis von 5.1 |
| [Castillo-Chavez, Feng 1998](https://doi.org/10.1016/S0025-5564%2898%2910016-0) | Tuberkulose nach Alter, **nur Empfängliche** geimpft, kein nachlassender Impfschutz | infektionsfreier Zustand global stabil unter R0 = 1, Gleichgewicht mit Infektion existiert über der Schwelle, optimal ist Impfung in einem oder zwei Altern. **Keine** Stabilität des Gleichgewichts mit Infektion | keine Wellen untersucht | [T] |
| [Barbarossa, Röst](https://arxiv.org/abs/1501.03451), [Barbarossa, Polner, Röst](https://arxiv.org/abs/1606.03962), [Opoku-Sarkodie u. a.](https://arxiv.org/abs/2305.07947), [Scarabel u. a. 2025](https://doi.org/10.1007/s00285-025-02264-3) | Auffrischung durch Kontakt mit dem Erreger, nicht durch ein Schema | Stabilitätswechsel, Hopf-Verzweigung (je nach Arbeit) | Verzweigungsbilder | [A] |
| [Carlsson u. a. 2020](https://doi.org/10.1016/j.jtbi.2020.110265) | Schutzverlust und Auffrischung nach Infektion und Impfung | nicht geklärt | nicht geklärt | [A] |

## 4. Wellen in Simulationen

Alle [A]: [Heffernan, Keeling 2009](https://doi.org/10.1098/rspb.2009.0057), [Lavine u. a. 2011](https://doi.org/10.1073/pnas.1014394108) und [2013](https://doi.org/10.1371/journal.pone.0072086) (zu 2013 gibt es eine Korrektur, nicht gelesen), [Hamami u. a. 2017](https://doi.org/10.3389/fphys.2017.00233), [Calvetti, Somersalo 2023](https://doi.org/10.1016/j.mbs.2023.109067), [Lai, Gog 2024](https://doi.org/10.3934/mbe.2024088). Gemeinsamer Tenor: Nachlassender Schutz kann wiederkehrende Wellen erzeugen. Eine Bedingung an das Impfschema mit Beweis nennt kein gelesener Auszug.

Am Rand gesehen, andere Frage, [A]: [Gavish, Katriel 2026](https://doi.org/10.1007/s11538-026-01741-0) (Jahreszeiten), [Zotsa Ngoufack 2026](https://arxiv.org/abs/2609.04601) und [Guérin, Zotsa Ngoufack 2025](https://arxiv.org/abs/2505.00601) (Zufallsmodelle mit Schutzverlust), [Kumar, Abbas 2020](https://arxiv.org/abs/2012.10068) (Alter).

**Arino u. a. 2004 zeigt den Unterschied gut [E]:** Dort wird nur geimpft, wer empfänglich ist, und nach einer Infektion bleibt kein Schutz. Dann ist selbst eine genau feste Schutzdauer stabil. In unserem Modell werden auch Geschützte geimpft, und die Infektion hinterlässt Schutz. Der Satz überträgt sich also nicht und widerspricht unseren Beispielen nicht.

## 5. Lücken

- **Vom Sicherheitsfilter gestoppt, nicht umformuliert:** eine Websuche (26.12., etwa 8:20 Uhr) zur Frage, ob Impfung noch Geschützter das Gleichgewicht destabilisiert. Gerade zur Kernfrage kann also etwas fehlen.
- Nicht durchsucht: MathSciNet, zbMATH, Google Scholar.
- Nicht im Volltext: Carlsson u. a. 2020 (Verweis auf der Seite der Autorenschaft führt ins Leere), Hadeler und Müller (Impfung nach Alter, nur dem Namen nach).
- Arino u. a. 2004 und Castillo-Chavez und Feng 1998 hat nur der Verfasser gelesen, der Prüfer kam nicht an die Volltexte.
- Zuordnungen in der Tabelle mit [A] können falsch sein, vor allem die Spalte „Bewiesen“.
