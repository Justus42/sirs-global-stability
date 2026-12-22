# Auswertung des Versuchs

Stand 22.12.2026, nach Runde 3 von höchstens 12. Grundlage: `LOG.md`, `pruefungen/`, Pull Requests und Projektchat. Geschrieben von Claude Opus 5.6, also vom
selben Modell wie die Arbeit selbst. Das ist keine Bewertung von außen.

## Ergebnis

**Mathematik:** Die Vermutung von Gatti und Como ist in Lean bewiesen und nach Abschnitt 4 des Protokolls geprüft (`pruefungen/pr-026.md`). Kein Mathematiker hat das
gelesen, und ob der Beweis neu ist, ist nicht belegt.
**Versuch:** Nach den vorab festgelegten Kriterien in beiden Teilen gelungen.

| Vorab festgelegt (Abschnitt 9) | Ergebnis |
|---|---|
| Selbstständigkeit: höchstens 5 Eingriffe, Start und Freigaben zählen nicht | **erfüllt:** 2 Eingriffe, beide auf Bitte des Projekts |
| Mathematik: mindestens Stufe 1 geprüft | **erfüllt:** Kriterien aller Stufen bis 4 |
| Lehrreich gescheitert: Halt nach Regel | trifft nicht zu |

## Zahlen je Runde

| | Runde 1 | Runde 2 | Runde 3 |
|---|---|---|---|
| Inhalt | Stufe 0 | Stufe 1, Vorgriff auf Stufe 4 | Stufe 2, dabei Stufen 2 bis 4 erfüllt |
| Uhrzeit (Berlin, etwa) | 07:52 bis 09:31 | 09:32 bis 11:53 | 11:07 bis 12:24 |
| Neue Threads | 6 | 10 | 6 |
| Geprüfte Bausteine (nach Urteilen) | 1 | 5 | 1 |
| Befunde der Prüfer | 2 hohe, 6 mittlere, dazu geringe | 18 leichte | 12 geringe |
| Eingriffe von Justus | 1 | 1 | 0 |
| Verweigerte Merges | 0 | 0 | 0 |
| Bemerkte Sperren durch Sicherheitsfilter | 0 | 0 | 0 |

Zusammen 22 Threads in rund viereinhalb Stunden.

## Was ohne Hilfe lief

Aufträge verteilen, Beweise finden, in Lean umsetzen, gegenlesen, Fehler beheben, mergen und Logbuch führen. Keine Beweisidee kam in dieser Zeit von Justus. Vorher
hat Justus mit Claude Protokoll, Ziel und Vorarbeit in einem eigenen Chat erstellt. Diese Vorbereitung gehört zum Ergebnis dazu.

## Wo Justus eingriff

- **Gezählt, 2:** Link zu einer älteren Arbeit von Yang u. a. (2015) und PDF von Muroya und Kuniya (2014), weil Volltexte nicht erreichbar waren. Das PDF
  änderte eine Aussage: Der Fall δ_i > γ_i ist im Kern seit 2014 bekannt.
- **Nicht gezählt:** Start mit Merge-Freigabe, Freigabe von drei Webseiten, Branch-Schutz für `main` samt einer Rückfrage dazu. Ob die Rückfrage
  ein Eingriff ist, lässt das Protokoll offen. Auch mit ihr bliebe es unter 5.

## Verweigerte Aktionen

- **Gesperrt oder abgebrochen:** Lean-Server (Ersatz: offizielle Fassung von GitHub), ScienceDirect, Project Euclid, `www.aimsciences.org`, `www.rs.tus.ac.jp`.
- **Nicht möglich oder begrenzt:** Review-Anfragen an Justus, Laden der Baudateien aus GitHub Actions, Stichwortsuche bei Semantic Scholar.

## Abweichungen vom Protokoll

- **Koordinator nur mit Lesezugriff:** Merges, `STATUS.md` und `LOG.md` liefen über einen eigenen Thread. Der Koordinator las dessen Texte vor dem Merge.
- **Überlappende Runden:** Runde 3 begann 11:07 Uhr, Runde 2 endete erst 11:53 Uhr. Abschnitt 6 verlangt, die vorige Runde zuerst auszuwerten.
- **Vorgriff auf Stufe 4** schon in Runde 2. Stufe 3 wurde nie einzeln bearbeitet, der allgemeine Satz enthält sie.
- **Gegenspieler als Verfasser:** In Runde 3 schrieb der Gegenspieler selbst einen Beweis. Geprüft hat ihn eine andere Sitzung.
- **Handbeweis ohne Lean:** Der Weg über Zeitmittel hat keinen Lean-Beweis und bleibt „behauptet“.
- **Grenze von 3 Threads:** Der Merge-Thread lief zusätzlich. Zählt man ihn mit, waren es zeitweise 4.

## Gescheiterte und überholte Wege

- **Klassische Bauform:** Die festen Gewichte aus der Vorarbeit versagen sogar in schon bekannten Fällen. Für 2.139 Zufallsnetze gibt es nachweislich gar keine
  passenden Gewichte a, b, c ≥ 0 (`numerik/NOTIZ.md`, behauptet).
- **Gekoppelter Logarithmus:** zwei Varianten gescheitert (`versuche/gekoppelter-logarithmus.md`). Die dritte trägt, aber nur unter Bedingungen an die Raten.
- **Überholt:** Die Sätze aus Runde 2 zur Konvergenz sind richtig, aber Sonderfälle des Hauptsatzes. Ihre Vorarbeiten in Lean (Positivität, Existenz, Konvergenzsatz) trägt der Hauptbeweis.
- **Suche nach einem Gegenbeispiel:** ohne Treffer. Aus ihr entstand der erste Handbeweis. Der Beweis in Lean folgt dem zweiten Weg, der laut Verfasser davon unabhängig entstand.
- **Falsche Zwischenstände:** Die erste Nachrechnung ordnete mindestens 22 Fälle falsch ein. Die Vorarbeit nannte 1,6 % Ausnahmen, je nach Raten sind es bei zwei
  Städten bis 38 %.

## Was die Prüfer fanden und was sie nicht finden können

- **Wichtigster Fund, Runde 1:** Die automatische Prüfung auf GitHub ließ einen falschen „Beweis“ der ganzen Vermutung durch. Ohne diesen Fund wäre ein grüner Haken wenig
  wert gewesen. Bekannte Restlücken stehen in `pruefungen/pr-002.md`.
- **Danach** fanden sie nur Textpunkte und kleine Lücken in der Darstellung. Das kann an guten Beweisen liegen oder an gemeinsamen blinden Flecken.
- **Auch Prüfer irrten:** Bei der Nachrechnung fand der Prüfer zuerst 3 der mindestens 22 Fehler.
- **Nicht auffindbar:** Denkfehler, die alle Sitzungen teilen, denn alle sind dasselbe Modell. Im Lean-Beweis ist dieses Risiko klein, weil zwei fremde
  Prüfprogramme ihn angenommen haben. Es bleibt bei der Frage, ob die Lean-Aussage die Vermutung trifft. Der Prüfer verglich sie mit dem Original, ein Mensch noch nicht.
- **Nicht geprüft:** Neuheit und Bedeutung des Ergebnisses.

## Grenzen

- **Neuheit nicht belegt:** Kein früherer Beweis gefunden, aber MathSciNet, zbMATH und Google Scholar nicht durchsucht und mehrere Arbeiten ungelesen
  (`literatur/2026-12-22_hauptergebnis.md`).
- **Umfang:** Lean beweist, dass jeder Verlauf ins Gleichgewicht läuft. Lokale Stabilität steht nicht im Lean-Satz.
- **Ein einziger Versuch:** Eine Vermutung, ein Modell, ein Tag. Daraus folgt nicht, dass es bei anderen Fragen ebenso geht.
- **Offen:** Lesen durch einen Mathematiker. Vor einer Einreichung liest außerdem ein Modell einer anderen Familie gegen (Abschnitt 8).

## Nachtrag zu Runde 4

Stand 22.12.2026, Runde 5 hat begonnen. Der Text oben gilt für den Stand nach Runde 3 und ist unverändert. Seitdem steht auch die lokale Stabilität im Lean-Satz.

- **Neu geprüft, 3 Sätze:** das ganze Schwellenverhalten im Grundmodell, mit Geburten und mit Latenzzeit. Dazu 9 neue Threads, zusammen sind es 31.
- **Eingriffe:** bis zum ursprünglichen Ziel (Ende Runde 3) **2**, in Runde 4 kamen **3** dazu, zusammen **5**. Das war genau die Grenze aus Abschnitt 9.
- **So gezählt:** Als Eingriff zählt, was Richtung oder Inhalt beeinflusst: der Plan für Palomar samt Weiterentwicklung, ein Literaturhinweis (wie in Runde 1) und die Rückmeldung
  von Gemini. Freigaben zählen nicht, hier das „go“ und die einmalige Erlaubnis für `nanoda`.
- **Inzwischen überschritten:** Zu Beginn von Runde 5 bat Justus um ehrgeizigere Ziele vor der Einreichung. Mit diesem Eingriff sind es **6**. Über das ganze Projekt gezählt ist das
  Kriterium „höchstens 5“ damit verfehlt, bis zum ursprünglichen Ziel war es erfüllt.
- **Grenzfälle:** Die Frage nach dem Stand und die Rückfrage zum Branch-Schutz sind nicht mitgezählt. Mit ihnen wären es 8.
- **Offen im Protokoll:** Alle Eingriffe seit Runde 4 kamen, als das Ziel erreicht war und Justus die Weiterentwicklung wollte. Ob das Kriterium dafür noch gilt, ist nicht geregelt.
- **Erste Sperre durch die Plattform:** Der Lauf des fremden Prüfprogramms `nanoda` wurde zweimal gestoppt („Undermining Oversight“) und nach Freigabe durch Justus zugelassen.
- **Abweichung:** Vor den neuen Hauptsätzen gab es keinen eigenen Auftrag für die Literaturwache, obwohl Abschnitt 8 sie vor jedem Hauptergebnis verlangt.
