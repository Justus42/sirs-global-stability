# Lange Immunität mit Altersstruktur: Pendelt es sich ein?

25.12.2026, Claude Opus 5.6 (KI). Sätze **behauptet** (Handbeweise in `BEWEIS.md`, kein Lean, noch nicht gegengelesen), Rechnungen in Gleitkomma, wenn nicht anders gesagt. Neuheit **nicht geklärt**. Keine Empfehlung für echte Programme.

## Kurz

1. **Nicht immer.** Drei Beispiele mit einem Schutz von 10, 5 und 2 Jahren und einer Infektion von einer Woche haben genau ein Gleichgewicht, und es ist instabil. Das ist mit Fehlerschranken nachgewiesen, bisher mit einem Programm. In der Simulation läuft dort eine Dauerwelle mit 2 bis 5 Jahren Abstand.
2. **Zwei einfache Bedingungen verhindern das bei kurzer Infektion.** Es genügt **eine** davon:
   - Die Empfänglichkeit sinkt mit dem Alter höchstens so schnell, wie der Schutz schwindet.
   - Der Beitrag eines Alters zur Ansteckung steigt mit dem Alter höchstens doppelt so schnell, wie der Schutz schwindet.

   Dann ist das Gleichgewicht gegen kleine Störungen stabil.
3. **Alle Verläufe pendeln sich ein**, wenn der Beitrag höchstens so schnell steigt, wie der Schutz schwindet, und die Schutzuhr ab der Ansteckung läuft statt ab der Genesung. Die Empfänglichkeit darf dabei beliebig vom Alter abhängen. Für das übliche SIRS ist dieser volle Satz offen.
4. **Mit einer realistischen Kontaktkurve fanden wir keine Instabilität.** Die Beispiele sind konstruiert.

## 1. Was die Bedingungen bedeuten

„Beitrag“ ist die Ansteckungskraft eines Alters mal dem Anteil, der dieses Alter erreicht. „So schnell, wie der Schutz schwindet“ heißt bei mittlerem Schutz von T Jahren: höchstens um den Anteil 1/T pro Jahr.

| Schutz im Mittel | Empfänglichkeit darf sich frühestens halbieren in | Beitrag darf sich frühestens verdoppeln in |
|---|---|---|
| 1 Jahr | 0,7 Jahren | 0,35 Jahren |
| 2 Jahre | 1,4 Jahren | 0,7 Jahren |
| 10 Jahre | 7 Jahren | 3,5 Jahren |
| 50 Jahre | 35 Jahren | 17 Jahren |

- **Kürzerer Schutz macht es stabiler.** Bei lebenslangem Schutz sagen beide Bedingungen fast nichts mehr.
- **Zahlen aus Kontaktstudien passen dazu.** Laut Text der POLYMOD-Studie ([Mossong 2008](https://doi.org/10.1371/journal.pmed.0050074), über PubMed gelesen) steigen die Kontakte bei Kindern allmählich, haben ihren Gipfel mit 10 bis 19 Jahren, fallen dann auf ein Plateau und nach 50 stark. Mit den Mittelwerten der Tabelle 1 (**aus dem Gedächtnis, nicht am Original geprüft**) steigen sie auf knapp das Doppelte in rund zehn Jahren. Die zweite Bedingung wäre damit bei einem Schutz bis rund 30 Jahre erfüllt, falls die Ansteckungskraft je Kontakt mit dem Alter nicht steigt. Gerechnet: kein instabiler Eigenwert in 24 Fällen (Schutz 1 bis 50 Jahre, R0 1,1 bis 4,1).
- **Die Grenze ist scharf berechenbar.** Bei glatten Kurven und kurzer Infektion entscheidet eine Zahl B: Ist B < 0, ist das Gleichgewicht instabil. Sind Altersgruppen mit höherer Empfänglichkeit immer auch ansteckender, ist B > 0. Instabilität vom schnellen Typ verlangt also, dass die Empfänglichen und die Ansteckenden verschiedene Altersgruppen sind.

## 2. Die Beispiele

Infektion eine Woche, alle leben 75 Jahre.

| | M10 | M5 | M2 |
|---|---|---|---|
| Schutz im Mittel | 10 Jahre | 5 Jahre | 2 Jahre |
| Altersgruppen | 0–2, 2–4, ab 4 | 0–1,5, 1,5–3, ab 3 | 0–1, 1–2, ab 2 |
| Empfänglichkeit | 4, 3, 1 | 5, 3, 1 | 15, 6, 1 |
| Ansteckungskraft | 1, 4, 1 | 1, 5, 1 | 1, 15, 1 |
| R0 | 1,29 | 1,29 | 1,30 |
| Dauerwelle, Abstand (nur simuliert) | 4,6 Jahre | 3,3 Jahre | 2,3 Jahre |
| Spitze und Tal, verglichen mit dem Gleichgewicht | 6,2-fach und 1 % | 4,6-fach und 5 % | 7,8-fach und 0,5 % |

**Mechanismus:** Wer sich als Kleinkind ansteckt, ist kurz darauf geschützt, also genau in dem Alter, in dem Kinder hier besonders ansteckend wären. Eine große Welle heute nimmt der Ansteckung eine Altersgruppe später den Nachschub, danach staut er sich wieder auf.

**Wie mild geht es?** Kleinster gefundener Unterschied zwischen größter und kleinster Rate, für Empfänglichkeit und Ansteckungskraft gleich begrenzt, Infektion etwa eine Woche, meist drei Altersgruppen:

| Schutz im Mittel | instabil gefunden ab Faktor |
|---|---|
| 20 Jahre | 2,5 |
| 10 Jahre | 3 |
| 5 Jahre | 3,5 (acht Gruppen), 4,5 (drei Gruppen) |
| 2 Jahre | 8 |
| 1 Jahr | 20 |

Das sind Ergebnisse einer örtlichen Suche, keine bewiesenen Grenzen. Es könnte mildere geben. Für **mehrere Niveaus** lag die Suche aus `../altersstruktur-realismus/BERICHT.md` bei etwa 40-fachen Unterschieden. Wellen brauchen also viel weniger.

**Was die Instabilität wieder beseitigt** (`code/results/robustness.txt`):
- Eine realistische Sterblichkeit ändert fast nichts.
- Werden die Altersgrenzen über 1,6 Jahre verwischt, bleibt nur M10 instabil. Über 1 Jahr bleiben es alle drei.
- Dauert die Infektion zwei Wochen, ist nur M2 noch instabil, bei drei Wochen keines.
- Bei doppeltem Ansteckungsdruck (R0 rund 1,6) ist nur M2 noch instabil.

Die Wellen kommen im Modell also nur bei kleinem R0, kurzer Infektion und schmalen Altersgruppen mit klar getrennten Rollen vor.

## 3. Was davon über Bekanntes hinausgeht

Bekannt ist für **lebenslange** Immunität (Belege in `literatur/2026-12-25_alter-sirs-neuheit.md`):
- Instabilität, wenn die Ansteckungskraft in einer Altersgruppe gebündelt ist: Thieme 1991, nicht im Volltext gelesen. Hopf-Verzweigung und simulierte Wellen: Kuniya und Inaba 2023.
- Instabilität durch mit dem Alter sinkende Empfänglichkeit, mit simulierter Dauerwelle: Andreasen 1992, siehe Abschnitt 4.
- Einpendeln bei altersabhängiger Empfänglichkeit mit derselben Art von Funktion V: Melnik und Korobeinikov 2013, siehe Abschnitt 4.

Darüber hinaus gehen, soweit unsere Suche reicht:
- **Beispiele mit deutlichem Schutzverlust.** Man verliert den Schutz im Mittel alle 10, 5 oder 2 Jahre, also vielfach im Leben. Dass Thiemes Instabilität bei *sehr* langsamem Schutzverlust bestehen bleibt, war zu erwarten und ist nicht das Neue.
- **Der Schutzverlust in der Zahl B** (der Zusatzterm w·∫H b²) und die beiden Bedingungen, die Altersverlauf und Schutzverlust vergleichen. B ohne Schutzverlust ist Andreasens Formel.
- **Satz 1**, also V mit Schutzverlust **und** altersabhängiger Ansteckungskraft. Ohne beides steht der Satz bei Melnik und Korobeinikov.

Das ist kein Beleg für Neuheit. In der Kurzsuche fanden sich zu „SIRS mit Lebensalter“ und Wellen nur Arbeiten, in denen „Alter“ die Zeit seit Infektion oder Genesung ist, oder solche ohne Schutzverlust.

## 4. Die beiden wichtigsten Vorarbeiten

**Andreasen 1992**, „Instability in an SIR-model with age-dependent susceptibility“, [IMFUFA-Text 233, S. 35–48](https://rucforsk.ruc.dk/ws/portalfiles/portal/2051357/IMFUFA_233.pdf), Volltext gelesen (Scan). Die Buchfassung von 1995 (Wuerz, S. 3–14) nicht.
- Dasselbe Modell mit trennbaren Kontakten und kurzer Infektion, aber **lebenslanger** Immunität. Formel (12) dort ist unser −B/(2A) für w = 0, Formel (11) unsere Frequenz. Satz 2 ist im Kern seine Methode, erweitert um den Schutzverlust.
- Sein Schluss: Dauerwellen gibt es bei trennbaren Kontakten nur, wenn die Empfänglichkeit „im Mittel“ mit dem Alter sinkt. Er hält das für biologisch unwahrscheinlich.
- Über die langsamen Eigenwerte schreibt er, sie seien im Allgemeinen nicht bekannt. Dafür haben wir in Satz 2 die Bedingungen, die P(z) ≠ 0 sichern.
- Schutzverlust kommt nicht vor.

**Melnik und Korobeinikov 2013** ([10.3934/mbe.2013.10.369](https://doi.org/10.3934/mbe.2013.10.369)), Modell und Hauptsatz gelesen. SIR und SEIR, Empfänglichkeit beliebig vom Alter abhängig, **alle Infizierten gleich ansteckend**, kein Schutzverlust. Bei R0 > 1 pendelt sich dort alles ein. Die Funktion V ist dieselbe Bauart wie unsere.

**Nicht gelesen:** Thieme 1991, Andreasen 1995, Cha, Iannelli und Milner 2000 („Stability change of an epidemic model“, bei Kuniya und Inaba zitiert), Inabas Buch von 2017. Google Scholar und MathSciNet nicht durchsucht.

## 5. Was hält, was fehlt, nächster Schritt

| | Stand |
|---|---|
| Satz 1: alle Verläufe, Schutzuhr ab Ansteckung | Handbeweis, 12 Zufallsfälle passen |
| Satz 2: kleine Störungen, übliches SIRS, kurze Infektion | Handbeweis, Eigenwerte passen auf etwa 0,002 |
| Satz 3: drei instabile Beispiele | Fehlerschranken, ein Programm. Die Eindeutigkeit stützt sich auf den Hilfssatz aus dem Realismus-Bericht (behauptet) |
| Dauerwelle | nur simuliert |
| Alle Verläufe im üblichen SIRS | **offen** |
| Kontakte zwischen Altersgruppen (Kinder treffen vor allem Kinder) | nicht behandelt |

**Nebenergebnis für „zwei stabile Niveaus“:** Läuft die Schutzuhr ab der Ansteckung, gibt es bei beliebigen Altersverläufen immer nur ein Gleichgewicht. Mehrere Niveaus hängen also ganz an dieser Modellannahme.

**Vorschlag:** Zuerst Gegenlesen durch eine andere Sitzung, mit eigenem Programm für Satz 3. Danach wäre Satz 1 der beste Kandidat für Lean: Der Beweis ist kurz und kommt ohne Näherung aus. Satz 3 wäre der zweite.

## Dateien

`code/`, Ausgaben in `code/results/`. Benötigt numpy, scipy, sympy, python-flint, für `search_contrast.py` auch jax. Welche Datei was prüft, steht in `BEWEIS.md`, Abschnitt 5.
