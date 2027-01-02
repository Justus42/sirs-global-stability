# Logbuch

Höchstens zehn Zeilen je Runde. Nur ergänzen, nie umschreiben.

Je Runde: Aufträge und Ergebnis, Zahl der Threads, Dauer, geprüfte Bausteine, vom Prüfer gefundene Fehler,
Eingriffe von Justus mit Grund, verweigerte Aktionen, Sperren durch Sicherheitsfilter.

## 22.12.2026, Gründung

Repo angelegt. Protokoll, Ziel und Vorarbeit stammen aus einem Chat von Justus mit Claude Opus 5.6.

## 22.12.2026, Runde 1 (Stufe 0)

- **Aufträge:** 6 Threads, höchstens 3 gleichzeitig, etwa 07:52 bis 09:31 Uhr Berliner Zeit. Denkstufe mittel: Literatur, Nachrechnung, Lean-Grundlage, Merge und Logbuch. Denkstufe high: zwei Prüfer. Modell Opus 5.6.
- **Ergebnis:** Stufe 0 erfüllt. Aussagen bauen in Lean, der Spezialfall wird als Positivkontrolle erkannt. Geprüfte Bausteine: 1.
- **Fehler, Lean:** Die GitHub-Prüfung ließ falsche Beweise durch (behoben, Restlücken in `pruefungen/pr-002.md`).
- **Fehler, Nachrechnung:** Mindestens 22 Fälle falsch eingeordnet (behoben; der Prüfer fand zuerst nur 3).
- **Fehler, Literatur:** Eine Voraussetzung bei Lin und So fehlte (behoben).
- **Offen, gering:** Die Numeriknotiz stützt sich in einem Satz auf das Suchprogramm des Prüfers, das 17 von 23 neuen Fällen selbst übersehen hätte.
- **Eingriffe von Justus:** Freigabe von drei Webseiten (Freigaben zählen nach Abschnitt 9 nicht mit) und ein Literaturhinweis.
- **Verweigert:** mehrere Webseiten und Lean-Server, Review-Anfragen an Justus. Kein Merge. Sicherheitsfilter: keiner bemerkt.
- **Abweichung:** Der Koordinator-Chat hat nur Lesezugriff. Merges und Logbuch laufen über einen eigenen Thread.

## 22.12.2026, Runde 2 (Stufe 1, dazu Vorgriff auf Stufe 4)

- **Aufträge:** 10 neue Threads, dazu weitergeführt Literatur sowie Merge und Logbuch. Etwa 09:32 bis 11:53 Uhr Berliner Zeit. Modell Opus 5.6.
- **Denkstufe:** high für vier Beweiser (klassisch, gekoppelt, Konvergenz, schneller Immunitätsverlust), Gegenspieler und fünf Prüfer. Mittel für Literatur, Merge und Logbuch.
- **Ergebnis:** Stufe 1 erfüllt: „Gilt die Bedingung, sinkt V“ ist geprüft (`pr-009`, `pr-010`), die Konvergenz bei zwei Städten auch (`pr-013`, `pr-019`).
- **Vorgriff auf Stufe 4:** Konvergenz für beliebig viele Städte bei schnellem Immunitätsverlust geprüft (`pr-014`). Anstoß war ein Argument des Gegenspielers. Stufe 4 ist damit nicht erfüllt.
- **Geprüfte Bausteine:** 5 (gezählt nach Urteilen, nicht nach Sätzen).
- **Vom Prüfer gefundene Fehler:** keine schweren oder mittleren, 18 leichte Textpunkte (5, 3, 5, 3 und 2 je Urteil).
- **Gegenspieler:** nichts widerlegt, aber Einschränkungen bei Reichweite und Neuheit gefunden. Literatur danach: Der Fall δ_i > γ_i ist im Kern bekannt (Muroya und Kuniya 2014).
- **Eingriffe von Justus:** Branch-Schutz eingerichtet (Freigabe), Arbeit von Muroya und Kuniya als PDF hochgeladen (auf Bitte).
- **Verweigert:** Lean-Server, ScienceDirect, Project Euclid, Review-Anfragen an Justus. Kein Merge. Sicherheitsfilter: keiner bemerkt.

## 22.12.2026, Runde 3 (Stufe 2, dabei Kriterien der Stufen 2 bis 4 erfüllt)

- **Aufträge:** 6 neue Threads, dazu weitergeführt Literatur sowie Merge und Logbuch. Etwa 11:07 bis 12:24 Uhr Berliner Zeit, der Anfang überschneidet sich mit dem Ende von Runde 2. Modell Opus 5.6.
- **Denkstufe:** high für zwei Beweiser (Bauform, Lean), Gegenspieler und drei Prüfer. Mittel für Literatur, Merge und Logbuch.
- **Ergebnis:** Die ganze Vermutung ist in Lean bewiesen und geprüft (`pr-026`). Zwei Handbeweise dazu, vom Prüfer ohne wesentlichen Fehler gelesen, bleiben „behauptet“: Zeitmittel (`pr-023`) vom Gegenspieler, der ein Gegenbeispiel suchte, und Funktion V (`pr-024`), Grundlage des Lean-Beweises.
- **Geprüfte Bausteine:** 1 (die Urteile zu den Handbeweisen zählen nicht, sie erfüllen Abschnitt 4 nicht).
- **Vom Prüfer gefundene Fehler:** keine schweren oder mittleren, 12 geringe zu Text und Darstellung (4 in `pr-023`, 5 in `pr-024`, 3 in `pr-026`).
- **Literatur:** kein früherer Beweis gefunden, Neuheit nicht belegt. Teile beider Methoden sind bekannt (`literatur/2026-12-22_hauptergebnis.md`).
- **Eingriffe von Justus:** keine.
- **Verweigert:** `www.aimsciences.org` gesperrt, `www.rs.tus.ac.jp` bricht ab, Semantic Scholar begrenzte die Stichwortsuche, Baudateien aus GitHub Actions nicht ladbar. Kein Merge. Sicherheitsfilter: in den Berichten keiner genannt.

## 22.12.2026, Runde 4 (über das Ziel hinaus: ganzer Schwellensatz, Geburten, Latenzzeit, Vorbereitung Palomar)

- **Aufträge:** 9 neue Threads, dazu weitergeführt Merge und Logbuch. Etwa 13:22 bis 14:52 Uhr Berliner Zeit. Der Palomar-Umbau pausiert, weil Justus vor der Einreichung größere Ziele prüfen will. Modell Opus 5.6.
- **Denkstufe:** mittel für Palomar-Fassung, Merge und Logbuch. High für die acht übrigen: Schwellensatz, Erweiterung von Hand, Geburten und Latenzzeit in Lean, vier Prüfer, Prüfskripte.
- **Ergebnis:** Der ganze Schwellensatz ist in Lean bewiesen und geprüft, im Grundmodell (`pr-034`), mit Geburten (`pr-037`) und mit Latenzzeit (`pr-037-latenzzeit`).
- **Behauptet bleibt** der Handbeweis `erweiterung/SATZ.md` (`pr-035`). Nur dort steht Modell C (Ansteckung im ersten Stadium), mit Konvergenz unter Bedingung (K).
- **Geprüfte Bausteine:** 3. **Vom Prüfer gefundene Fehler:** keine schweren oder mittleren, 2 leichte (`pr-034`) und 5 kleine (`pr-035`). Zu `pr-037` nur Hinweise.
- **Literatur:** kein eigener Auftrag. Fan u. a. 2018 und Muroya u. a. 2015 bleiben ungelesen und könnten Teile enthalten. Neuheit nicht belegt.
- **Eingriffe von Justus, 3:** Plan Palomar und Weiterentwicklung, Literaturhinweis (Wiley-Link), Rückmeldung von Gemini zur Kurzfassung. Nicht gezählt: „go“ und einmalige Freigabe von `nanoda`, Frage nach dem Stand.
- **Verweigert:** Die Plattform sperrte den Lauf von `nanoda` zweimal („Undermining Oversight“), nach der Freigabe lief er. Lean-Server gesperrt. Kein Merge.
- **Geändert:** Zeitgrenze der zweiten GitHub-Prüfung von 45 auf 120 Minuten, weil sie mit den neuen Modulen 37 Minuten brauchte. Geprüft wird dasselbe.

## 22.12.2026, Runde 5 (größere Ziele vor der Einreichung: Verallgemeinerungen und Vermutung 15)

- **Aufträge:** 29 neue Threads, ab 15:39 Uhr bis zu 8 gleichzeitig (Erlaubnis von Justus), dazu weitergeführt Literatur, Lean mit Stadien, Prüfskripte, Palomar-Fassung, Merge und Logbuch. Etwa 14:52 bis 20 Uhr Berliner Zeit.
- **Modell und Denkstufe:** Opus 5.6, high für die 11 Beweiser und 18 Prüfer. Ausnahme: Prüfung der Prüfskripte mit Sonnet 5.6 high.
- **Ergebnis:** In Lean bewiesen und geprüft sind der gemeinsame Hauptsatz (`pr-071`), zwei Immunstufen (`pr-062`) und zwei ansteckende Stadien (`pr-048`), je mit Gegenbeispiel bei drei, dazu beliebig viele Infektionsstadien mit gleicher Genesungsrate (`pr-054`). Handbeweise bleiben „behauptet“. **Vermutung 15 bleibt unentschieden**, vier gegengelesene Teilsätze; der vierte (`pr-084`) gilt für jedes R0 über 1 bei langer Immunität und nicht zu schneller Impfung. Kein Gegenbeispiel gefunden. Die Palomar-Fassung ist gegengelesen (`pr-036`), nicht eingereicht.
- **Geprüfte Bausteine:** 4 (die Urteile zu Handbeweisen zählen nicht).
- **Vom Prüfer gefundene Fehler:** keiner wirft einen Kernbeweis um. Falsche Aussagen in Text oder Nebensätzen bei Infektionsverläufen, Immunstufen, Sättigung, Geschwindigkeit und dem zweiten Teilsatz zu Vermutung 15. Beim dritten fehlte eine Startbedingung im Satz. Ein Prüfer irrte selbst: Er stützte sich auf einen fremden Satz, dessen Beweis nach unserer Lesart eine Lücke hat (`pr-073`). In den Texten der Palomar-Fassung fehlte eine Voraussetzung, behoben (`pr-036`).
- **Literatur:** Die Grenze zwischen zwei und drei Immunstufen ist für eine Stadt laut Literatur seit 1981 bekannt. Für die Netzaussagen kein früherer Beweis gefunden, Neuheit nicht belegt. Wichtige Arbeiten bleiben im Volltext ungelesen, vor allem Luo u. a. 2021.
- **Eingriffe von Justus, 5:** ehrgeizigere Ziele, zwei fremde Literaturberichte, Vorschlag zu Todesfällen und Geschwindigkeit, Vermutung 15 als nächstes Ziel, Vorschlag zum Bündeln. Zusammen sind es 10. Das Kriterium „Selbstständigkeit gelungen“ (höchstens 5, Protokoll Abschnitt 9) ist damit nicht mehr erfüllt. Nicht gezählt: Freigaben (8 Threads, Sonnet, Webseiten, Pull Request 45, zweiter Anlauf auf Vermutung 15), das Angebot, Volltexte zu besorgen, und vier PDFs auf Bitte.
- **Sicherheitsfilter, 1:** Die erste Prüfung der neuen Prüfskripte brach ab und lief nach Freigabe mit Sonnet neu. **Verweigert:** kein Merge.
- **Geändert:** Neue Prüfskripte (Pull Request 45 und 68), Kernprüfung auf GitHub 4 statt 36 Minuten. Davor warteten viele Läufe über eine Stunde.

## 22.12.2026, Runde 6 (Vorbereitung der Einreichung, daneben fünf größere Fragen)

- **Aufträge:** 12 neue Threads (5 Beweiser, 6 Prüfer, 1 Red Team), dazu weitergeführt Literatur, Palomar-Fassung, Merge und Logbuch. Von etwa 20:09 Uhr bis etwa 1:20 Uhr am 23.12. (Berliner Zeit), danach nur noch Merges. Modell Opus 5.6. Denkstufe high für Beweiser, Prüfer und Red Team; für die Prüfer von 89 und 90 nur nach der Standardregel, nicht einzeln belegt. Mittel für Literatur, Palomar-Fassung, Merge und Logbuch.
- **Ergebnis, alles Handbeweise, Status „behauptet“:** Frage von Tang, Teng und Jiang bei gleichen Sterberaten bejaht (Pull Request 89, `pr-089`), Todesfälle bei Ansteckung nach Anteil (90, `pr-090`), Frage von Li u. a. ohne Todesfälle bejaht und mit Todesfällen durch exakte Beispiele verneint (99, `pr-099`), dazu ausdrückliche Bedingungen an die Todesraten, Satz 5 bis 8 (108, `pr-108`), Hauptsatz ohne Ordnung der Sterberaten, bei R0 > 1 für alle Verläufe nur unter Bedingung (102, `pr-102`), Vermutung 15 für κ ≥ γ ganz und für κ < γ zum Teil (105, `pr-105`).
- **Geprüfte Bausteine:** 0 (Urteile zu Handbeweisen zählen nicht). **Vom Prüfer gefundene Fehler:** keiner wirft einen Beweis um. In `pr-090` fehlten einem Nebenergebnis Voraussetzungen, in `pr-099` ein Widerspruch innerhalb der fremden Arbeit, in `pr-102` war eine Folgerung falsch normiert, in `pr-108` war ein Zahlenhinweis falsch (Wellen angeblich erst ab 25 bis 96 % tödlichen Verläufen, gefunden ab etwa 3 bis 58 %, bei 30 Tagen bis zur Genesung und verschiedenen Gruppen). Alles behoben.
- **Literatur** (`f-und-todesfaelle-anteil`, `volltexte-li-tang`, `gruppengroesse`, `ohne-ordnung`): Für eine Stadt ist vieles bekannt, auch der Hauptsatz zum großen Teil (Tang u. a. 2017). Für die Netzaussagen keinen früheren Beweis gefunden, ältere Arbeiten sind noch ungelesen. Neuheit nicht belegt.
- **Gegenlesen durch GPT 6.2 Sol**, zwei Berichte: die acht Lean-Aussagen mit Begleittexten (Stand `60af42b`) und der Handbeweis des Hauptsatzes (Stand `ae923bb`). Kein Fehler in Sätzen oder Beweis, mehrere Lücken im Text, danach ergänzt. Nicht gelesen: Lean-Beweise, übrige Handbeweise und die Ergänzungen. Lean lief dort nicht.
- **Red Team** (`palomar-red-team`): kein Fehler in Sätzen und Beweisen. Vier Textpunkte, in Pull Request 93 behoben, der letzte mit dessen Merge.
- **Von Justus festgehalten:** Keine Beweisidee stammt von ihm. Der Umfang der Gegenlese genügt ihm für Abschnitt 8 des Protokolls.
- **Eingriffe von Justus, 4:** Vorschlag, neben der Einreichung größere Fragen anzugehen, Frage nach Sprache und Red Team (löste beides aus), Dot und Gemini App als weitere Leser, weitere große Fragen über Nacht. Zusammen sind es 14. Nicht gezählt: Angaben zu Personen und Modellen, Zustimmung zur Gegenlese, Übergabe der Gegenlesungen, zwei Volltexte auf Bitte.
- **Verweigert:** kein Merge. **Sicherheitsfilter:** keiner bemerkt. Ein Lauf auf `main` war rot, weil ein Lean-Server nicht erreichbar war, nach einem Neustart grün.

## 23.12.2026, Runde 7 (Vermutung 15 und Hauptsatz mit beliebigen Sterberaten in Lean, Gegenbeispiel ohne Bedingung, zwei Palomar-Einträge)

- **Aufträge:** 22 neue Threads (7 Beweiser, 14 Prüfer, 1 für die Texte zu Eintrag 2), dazu weitergeführt Hauptsatz ohne Ordnung, Literatur, Palomar-Fassung, Merge und Logbuch. Ab etwa 6 Uhr Berliner Zeit. Bei Abschluss dieses Eintrags läuft noch der Versuch, das Gegenbeispiel in Lean zu beweisen (Pull Requests 140 bis 142), sein Ergebnis gehört zu Runde 8.
- **Modell und Denkstufe:** Opus 5.6. Beweiser und Prüfer high, soweit belegt. Für die Threads ab 10 Uhr Berliner Zeit ist die Stufe hier nicht nachgesehen, für den Thread zu Eintrag 2 und die Folgeaufträge an Palomar, Literatur sowie Merge und Logbuch wurde keine Stufe gesetzt.
- **Ergebnis, in Lean bewiesen und geprüft:** Vermutung 15 für eine Stadt (`pr-125`, zuvor der Teil κ ≥ γ, `pr-113`) und der Hauptsatz mit beliebigen Sterberaten, alle Verläufe nur unter (Z) oder (B) (`pr-126`, zuvor enger, `pr-114`). **Geprüft, nicht in Lean:** Satz G, ein Gegenbeispiel mit 400 Städten: Ganz ohne Bedingung läuft nicht jeder Verlauf ins Gleichgewicht (`pr-135`, numerisch dazu `pr-135-numerik`). **Behauptet:** Handbeweise dazu (`pr-117`, `pr-121`), eine Stadt mit beliebigen Sterberaten ohne Bedingung (`pr-111`), Impfung mit zwei Stadien in mehreren Städten zum Teil (`pr-123`).
- **Geprüfte Bausteine:** 5 (gezählt nach Urteilen, zwei davon sind in den anderen enthalten).
- **Vom Prüfer gefundene Fehler:** keiner wirft einen Satz oder Beweis um. Falsch waren ein angegebener Testumfang (`pr-117`), die Erklärung einer Größe in Worten (`pr-121`), ein Satz über den offenen Rest (`pr-123`), die Beschreibung eines Beweises für Eintrag 1 (`pr-129`) und in der Literaturnotiz zum Gegenbeispiel die Abgrenzung zu verwandten Arbeiten (`pr-137`). Auch ein eigener Prüfbericht ging zu weit, das fiel zuerst Dot auf: Das Gegenbeispiel gegen ein Kriterium aus der Arbeit zu Vermutung 15 traf dessen Wortlaut nicht (Nachtrag in `pr-073`). Sonst kleine Textpunkte. Alles Genannte ist behoben.
- **Literatur:** Zu Vermutung 15 keine Lösung gefunden, eine Arbeit vom 7.12.2026 nennt sie noch offen. Das fremde Projekt atlas-lean überträgt dasselbe Modell nach Lean, die Vermutung selbst beansprucht es nach unserer Kenntnis nicht. Zu den Netzsätzen kein früherer Beweis gefunden. Zum Gegenbeispiel: Das Phänomen ist für eine Bevölkerung bekannt, für viele Städte fanden wir es nicht. Neuheit nicht belegt, wichtige Arbeiten bleiben ungelesen.
- **Gegenlesen durch fremde Modelle:** Zur Grundfassung: Dot (acht Aussagen und Texte) und Gemini 4 Neon (nur Titel und Abstract) fanden keinen Fehler in den Sätzen, aber fehlende Voraussetzungen im Text, danach ergänzt. Danach las Dot auch den Satz mit beliebigen Sterberaten samt Handbeweis (ohne Lean-Lauf) und fand eine kleine Lücke im Handbeweis, in Pull Request 129 geschlossen. Zu Vermutung 15 fand Dot keinen Fehler in Aussage oder nachgerechneten Beweisschritten, aber zwei Fehler in unserer Darstellung fremder Arbeiten, behoben. Gemini las zu beiden Einträgen nur die Metadaten.
- **Eingriffe von Justus, 10:** Vermutung 15 und die großen Fragen in die Einreichung aufnehmen, darauf warten statt schnell einreichen, Frage nach weiteren Aufträgen, Dots Einschätzung zu atlas-lean, Impfmodell auf mehrere Städte, zwei Einträge statt eines (Anmerkung des Begleitchats), Frage nach der Lücke bei beliebigen Sterberaten, Eintrag 1 bis zur Klärung des Gegenbeispiels zurückhalten (Einschätzung des Begleitchats), den Weg zu Lean dafür prüfen, danach die Entscheidung für Lean. Zusammen sind es 24. Kein eigener Beweisschritt. Nicht gezählt: Übergabe der Gegenlesen, vier Volltexte und Auszüge aus zwei Arbeiten.
- **Verweigert:** kein Merge. **Sicherheitsfilter:** Der Probebau einer fremden Lean-Bibliothek (Satz von Schauder) wurde abgelehnt, sie wird nicht gebraucht. Sonst keiner bemerkt.

## 23.12.2026, Runde 8 (Gegenbeispiel mit 400 Städten in Lean, Eintrag 2 einreichfertig)

- **Aufträge:** 4 neue Threads (1 Beweiser für den Zahlenteil, 3 Prüfer), dazu weitergeführt der Lean-Beweis des Gegenbeispiels, beide Palomar-Einträge und ihre zwei Gegenleser, Merge und Logbuch. Etwa 11:30 bis 15:40 Uhr Berliner Zeit, anfangs neben Runde 7.
- **Modell und Denkstufe:** Opus 5.6. Beide Beweiser und alle drei Prüfer high, sonst keine Stufe gesetzt.
- **Ergebnis, in Lean bewiesen und geprüft:** Ohne Bedingung an die Sterberaten kommt nicht jede Infektion zur Ruhe (`counterexample` in `Final.lean`, `pr-146`). Prüfer war dasselbe KI-Modell, eine andere Modellfamilie oder ein Mathematiker hat das noch nicht gelesen. Der Schritt vom vereinfachten zum echten Modell (Pull Request 140) und der Zahlenteil mit 4,4 MB Zahlen (145) sind darin enthalten. **Behauptet** bleibt der Papierbeweis dazu (`pr-140`), er setzt den Zahlenteil voraus.
- **Geprüfte Bausteine:** 1. Der riskanteste Schritt wurde zuerst angegangen, abgebrochen werden musste nichts.
- **Vom Prüfer gefundene Fehler:** keiner in Satz oder Beweis. Drei mittlere Befunde, alle behoben: Im Papierbeweis war eine Zahlenbedingung unvollständig angegeben und hielt nur knapp, und die Bedingungen waren zu Unrecht „endlich viele“ genannt (`pr-140`). Ein Prüfschritt brauchte über 8 GB Speicher, weil Datei und Ordner gleich hießen (`pr-146`). Sonst kleine Textpunkte.
- **Eigener Fehler beim Mergen:** Pull Request 139 brachte drei Lean-Hilfsdateien ohne die Zeile `module` auf `main`. Palomar hätte beide Einträge deshalb abgelehnt. Weder Prüfungen noch Merge-Sitzung bemerkten es, es fiel erst danach auf. Behoben in 147, seitdem wird vor jedem Merge danach gesucht.
- **Eintrag 2:** Einreichungs-Commit ist `8624fd5`. `fd7e012` und `2f89e52` wurden nicht eingereicht, wegen Textkorrekturen (144), der Umbenennung (147) und einer neuen Beschreibung (152). **Eintrag 1** mit dem Gegenbeispiel als zehntem Satz ist gelesen (`palomar-eintrag1-gegenbeispiel`) und wartet auf ein fremdes Modell.
- **Eingriffe von Justus, 3:** sechs Textkorrekturen und später eine neue Beschreibung für Eintrag 2 (beides vom Begleitchat, keine Änderung an Aussagen oder Beweisen), dazwischen die Frage, ob Eintrag 1 zuerst eingereicht werden soll. Zusammen sind es 27. Kein eigener Beweisschritt.
- **Verweigert:** kein Merge. **Sicherheitsfilter:** in dieser Sitzung keiner bemerkt, bei den anderen Threads nicht nachgefragt.

## 23.12.2026, Runde 9 (Vermutung 15 für Städtenetze unter Bedingungen in Lean, Eintrag 2 eingereicht, Eintrag 1 einreichfertig)

- **Aufträge:** 6 neue Threads (3 Beweiser, 3 Prüfer), dazu weitergeführt Literatur, Palomar-Fassung mit ihrem Gegenleser, Merge und Logbuch. Etwa 15:40 bis 20:10 Uhr Berliner Zeit.
- **Modell und Denkstufe:** Opus 5.6, alle Beweiser und Prüfer dieser Runde high.
- **Palomar:** Justus hat Eintrag 2 am 23.12. gegen 16:33 Uhr eingereicht (Commit `8624fd5`). Eintrag 1 ist einreichfertig am Commit `f152cfa` und wartet, bis Eintrag 2 registriert ist. Dot las dessen neuen Satz ohne Lean-Lauf: kein mathematischer Fehler, sechs Textpunkte, eingearbeitet (`gegenlesen-dot-3`).
- **Ergebnis, in Lean bewiesen und geprüft:** Vermutung 15 für beliebig viele Städte bei R0 > 1, **nur unter Bedingung (d) oder (e)** (Pull Request 160, `pr-160`, Aussage und Probelauf `pr-158`). Prüfer war dasselbe KI-Modell, kein Mathematiker hat es gelesen. `Mixed.lean` ist nicht unabhängig gelesen, die Hauptsätze benutzen es nicht. **Behauptet:** der Handbeweis dazu (`pr-153`), der auch ältere Bedingungen zulässt.
- **Nur gerechnet:** eine stabile Welle in 600 Städten (`pr-154`). Danach wäre auch „fast jeder Verlauf läuft ins Gleichgewicht“ ohne Bedingung falsch. Ein strenger Beweis ist nicht begonnen.
- **Geprüfte Bausteine:** 1. **Vom Prüfer gefundene Fehler:** keiner in Satz oder Beweis. Der Bericht zur Welle stellte ihre Stabilität bei 30 % Störung zu günstig dar (2 von 11 Läufen kehrten zurück). Im Bericht zum Lean-Probelauf waren zwei Formeln falsch abgeschrieben. In der neuen Beschreibung für Eintrag 1 war ein Satz sachlich falsch, korrigiert mit Freigabe von Justus. Alles behoben.
- **Literatur** (`vermutung-15-netz-langsame-impfung`): Den Hauptfall mit zwei ansteckenden Stadien fanden wir nirgends, die Autoren des Modells nannten ihn 2023 offen. Ist das erste Stadium nicht ansteckend, könnte ein Teil bekannt sein (Fan u. a. 2018, Thieme 1983, beide nicht im Volltext gelesen). Neuheit nicht belegt.
- **Eingriffe von Justus, 3:** neue Beschreibung für Eintrag 1 (vom Begleitchat), beide Forschungsfragen gleichzeitig angehen, Zustimmung zum Lean-Beweis für Städtenetze. Zusammen sind es 30. Kein eigener Beweisschritt.
- **Verweigert:** kein Merge. **Sicherheitsfilter:** in dieser Sitzung keiner bemerkt, bei den anderen Threads nicht nachgefragt.

## 23./24.12.2026, Runde 10 (Vermutung 15 für Städtenetze ohne Bedingung in Lean, frühere fremde Beweise für eine Stadt gefunden)

- **Aufträge:** 11 neue Threads (3 für Forschung und Beweise, 7 Prüfer, 1 für den Entwurf von Eintrag 3), dazu weitergeführt Literatur, Merge und Logbuch. Ab etwa 22:35 Uhr Berliner Zeit bis nach Mitternacht.
- **Modell und Denkstufe:** Opus 5.6, laut Koordinator alle Beweiser und Prüfer dieser Runde high.
- **Ergebnis, in Lean bewiesen und geprüft:** das ganze Schwellenverhalten für Städtenetze mit Impfung und zwei ansteckenden Stadien, ohne Bedingung an die Raten (`everyNetworkTheorem`, Pull Request 165, `netzsatz-ohne-bedingungen-lean`). Vermutung 15 für eine Stadt ist enthalten. Prüfer war dasselbe KI-Modell, kein Mathematiker hat es gelesen. **Behauptet:** die Handbeweise dazu (166 und 172, `pr-166`, `netz-kappa-gross`) und die Regel zu Impfen und Wellen (163, `pr-163`).
- **Geprüfte Bausteine:** 4, gezählt nach Urteilen. Die ersten drei (Aussterben und Schwelle, einfache Bedingungen, lebenslange Immunität) sind im vierten enthalten.
- **Fremde frühere Lösung** (Abschnitt 7, Fall 1): Für eine Stadt haben drei GitHub-Konten im Projekt `left-to-solve-biology` Vermutung 15 nach eigener Angabe vor uns in Lean bewiesen, laut Commit-Daten am 15. und 16.12. Unsere Suche hatte das übersehen, die Angabe „keine frühere Lösung gefunden“ in `STATUS.md` und im Abstract von Eintrag 2 war damit falsch. `STATUS.md` ist berichtigt, zu Eintrag 2 ist Justus gefragt. Die fremden Beweise haben wir nicht übersetzt. Für Netze fanden wir keinen Satz für alle Raten (Literaturdatei, Abschnitt 8).
- **Vom Prüfer gefundene Fehler:** keiner in Satz oder Beweis. Der Bericht zu Impfen und Wellen bestand zuerst nicht: Er sagte, Impfen löse Dauerwellen aus, aber in den gezeigten Beispielen gab es sie schon ohne Impfung. Justus hatte diese falsche Aussage schon bekommen, sie wurde ihm gegenüber berichtigt. Auch der Text ist berichtigt. Sonst kleine Textpunkte.
- **Palomar:** Das automatische Gutachten zu Eintrag 2 fand nach unserer Kenntnis keine Probleme, registriert war er um 22:24 Uhr laut Justus noch nicht. Eintrag 3 zum Netzsatz ist als Entwurf angelegt (164). Der Gegenleser fand vier mittlere Textfehler, behoben, an den Lean-Aussagen keinen (`pr-164`, Pull Request 175). Er wartet darauf, dass Justus das Abstract liest.
- **Eingriffe von Justus, 3:** Frage nach offenen, möglichst praktisch nützlichen Fragen samt Zustimmung zu Wellen und Impfen, den Netzsatz als Eintrag vorbereiten, ihn stärker und runder machen und die Bedingungen loswerden. Zusammen sind es 33. Kein eigener Beweisschritt.
- **Verweigert:** kein Merge. **Sicherheitsfilter:** in dieser Sitzung keiner bemerkt, bei den anderen Threads nicht nachgefragt.

## 24.12.2026, Nachtrag zu Runde 10 (Eintrag 2 zurückgezogen)

- **Entscheidung von Justus** (über den Begleitchat): Eintrag 2 ist zurückgezogen, laut Statusseite von Palomar um 6:40 Uhr Berliner Zeit, und wird nicht neu eingereicht. Eine Registrierung zeigt die Seite nicht, nur dass sie am 23.12. um 18:55 Uhr angefordert war. An seine Stelle tritt der Netzsatz (164). Dass Eintrag 1 (179) erst danach folgt, hat Justus zehn Minuten später wieder offen gelassen. Der frühere Commit `f152cfa` von Eintrag 1 ist damit überholt.
- **Aufträge daraus:** 164 auf den Stand von `main` bringen und noch einmal prüfen, die drei früheren Beweise für eine Stadt mit Link, Datum und dem Zusatz „nicht nachgeprüft“ nennen, öffentliche Repos auch zu Eintrag 1 nach früheren Lean-Beweisen durchsuchen.
- **Eingriffe von Justus, 1:** diese Entscheidung, samt der Frage, ob die fremden Repos noch anderes vorwegnehmen. Zusammen sind es 34. Kein eigener Beweisschritt.

## 24.12.2026, zweiter Nachtrag zu Runde 10 (Eintrag 1 zuerst, Erkundungen zum Netzsatz)

- **Entscheidung von Justus** (8:03 Uhr Berliner Zeit): Zuerst wird Eintrag 1 eingereicht, nach dessen Registrierung der Netzsatz (164). Bis dahin soll der Netzsatz besser werden, möglichst mit Todesfällen (8:05 Uhr). Die jetzige Fassung bleibt Rückfallebene. Eintrag 1 ist auf `main` (179), letzter Absatz im Abstract von Justus freigegeben. Eine kleine Textänderung zu Luo u. a. 2021 folgt, der Commit steht noch nicht fest.
- **Aufträge:** 13 neue Threads (7 Beweiser und Erkunder, 6 Prüfer), Opus 5.6. Denkstufe laut Koordinator high für die vier zu Beweis und Lean und für vier Prüfer, bei den drei Erkundungen (182, 184, 186) und ihren beiden Prüfern nicht nachgesehen. Noch in Arbeit: der Lean-Beweis mit Todesfällen und der Fall schnellerer Genesung im ersten Stadium.
- **Ergebnis, alles nur behauptet, kein Lean:** Netzsatz mit Todesfällen unter Bedingungen (189), mit geimpften Neugeborenen und Einschleppung (190). Bei Umzug zwischen Städten gilt er im Allgemeinen nicht, Gegenbeispiel mit fünf Städten, zwei Programme. Die Erkundungen zu Tempo (182) und Jahreszeiten (186) werden nicht ausgebaut. **Geprüfte Bausteine:** 0.
- **Vom Prüfer gefundene Fehler:** Beim Tempo (182) und bei den Todesfällen (184) fehlte in der ersten Fassung der langsamste Teil, beide Berichte bestanden erst danach. Bei den Todesfällen hatte Justus die falsche Aussage schon bekommen, sie ist ihm gegenüber berichtigt. Der Bericht zu den Jahreszeiten hatte elf Befunde. In 189 war ein Randfall im Wortlaut falsch, in 190 ein Beweisschritt. Alles behoben.
- **Suche in öffentlichen Lean-Repos** (183): für Netze nichts gefunden, was Eintrag 1 vorwegnimmt, für eine Stadt drei fremde Beweise zu Teilen davon. Der Netzsatz enthält einen Satz aus atlas-lean ganz und überschneidet sich mit einem Malaria-Modell. Nichts davon ist nachgeprüft.
- **Gegenlesen:** Dot las den Netzsatz ohne Lean-Lauf, kein mathematischer Fehler, fünf Punkte zu Text und Abschluss (`pr-164`, Abschnitt 12). Gemini las dessen Abstract, der gemeldete Bedingungsfehler war nach Abgleich keiner.
- **Eingriffe von Justus, 6:** Ja zu zwei Ergänzungen im Netzsatz und drei Erkundungen, Frage nach Todesfällen (löste den Beweisversuch aus), Eintrag 1 zuerst, Netzsatz weiter verbessern, Frage nach verlorenen Strängen (löste 190 aus), zwei Themen für eine mögliche Phase 2 (vom Begleitchat). Zusammen sind es 40. Kein eigener Beweisschritt. Nicht gezählt: Übergabe der Gegenlesen, neue Kurzfassung zum Netzsatz.
- **Prüfläufe:** Mit Erlaubnis von Justus 24 überholte Läufe abgebrochen, fünf weitere hatte der Thread zu Eintrag 1 selbst gestoppt. Nie `main`, nie der neueste Stand eines offenen Pull Requests.
- **Verweigert:** kein Merge. **Sicherheitsfilter:** Bei 182 lehnte die Websuche eine Literatursuche zu einer Formel ab, sie wurde nicht umformuliert.

## 24.12.2026, dritter Nachtrag zu Runde 10 (Netzsatz mit Todesfällen in Lean)

- **Ergebnis, in Lean bewiesen und geprüft:** Netzsatz mit Todesfällen durch die Krankheit und geimpften Neugeborenen, bei Todesfällen unter einer Bedingung je Stadt (`fatalTheorem`, `unconditionalTheorem`, Pull Request 196, `pr-196`). Der bisherige Netzsatz ist enthalten. Prüfer war dasselbe KI-Modell, kein Mathematiker hat es gelesen. Das Urteil nennt c3996b9 und gilt nach Lesen des Unterschieds auch für den gemergten Kopf 31640e8.
- **Behauptet:** Handbeweis für schnellere Genesung im ersten Stadium (195, Bedingung (D)) und der Gesamttext (199), beide von anderen Sitzungen nachgeleitet, keine Lücke (194, 201). **Geprüfte Bausteine:** 1.
- **Vom Prüfer gefundene Fehler:** keiner an Satz oder Beweis. In `BEWEIS.md` stand an zwei Stellen „fällt nie“ statt „steigt nie“, im Gesamttext war ein offener Fall falsch umschrieben. Beides behoben.
- **Literatur** (197, 202): Für mehrere Städte fanden wir die volle Aussage nirgends, für eine Stadt mehr Vorarbeit als gedacht (vor allem Lu und Lu 2018, nur Abstract). Luo u. a. 2021 liegt durch Justus im Volltext vor: Der Hauptsatz ist dort nicht vorweggenommen, ein Teil des Satzes mit zwei Stadien war bekannt.
- **Palomar:** Eintrag 1 grenzt Luo u. a. jetzt ab (203), Justus hat den Satz freigegeben. Die zweite Fassung des Netzsatz-Eintrags ist fünfmal gegengelesen (200), aber noch nicht hochgeladen. Gemini 4 Neon und Dot lasen Titel und Abstract, ihre Textpunkte sind eingearbeitet. Dot verglich dazu Eintrag 1 mit dem Volltext von Luo u. a. und ließ einen Startbereich ergänzen.
- **Eingriffe von Justus, 5:** PDF von Luo u. a. beschafft, Satz dazu für Eintrag 1 freigegeben, Leitfrage zu den Schutzkurven berichtigt (vom Begleitchat), Titel und Abstract des Netzsatzes freigegeben, Phase 2 vorgezogen. Zusammen sind es 45. Kein eigener Beweisschritt. Nicht gezählt: Übergabe der Rückmeldungen von Gemini und Dot.
- **Prüfläufe:** 2 weitere überholte Läufe abgebrochen, zusammen 26 durch diesen Thread. **Verweigert:** kein Merge.
- **Phase 2** (Erkundung, von Justus vorgezogen): läuft seit 12:55 Uhr Berliner Zeit mit zwei Aufträgen, Denkstufe high. **Sicherheitsfilter:** Beim Auftrag zu zwei Varianten im Städtenetz stoppte er zwischen 12:58 und 12:59 Uhr eine Websuche nach Dauerschwingungen bei zwei konkurrierenden Varianten. Sie wurde weder wiederholt noch umformuliert. Ob der Effekt bekannt ist, bleibt deshalb offen.

## 24.12.2026, vierter Nachtrag zu Runde 10 (Phase 2 abgeschlossen, Eintrag 1 eingereicht)

- **Aufträge:** zwei Erkundungen (Schutzkurven im Netz, 207, und zwei Varianten im Städtenetz, 206) und ein Prüfer (208). Opus 5.6, die Erkundungen high, beim Prüfer nicht nachgesehen.
- **Ergebnis, geprüft, kein Lean:** Mit zwei Varianten überträgt sich der Hauptsatz nicht, Beispiele mit drei und mit zwei Städten (`pr-206`). Instabilität, Eindeutigkeit und Eindringen sind exakt gerechnet, der Dauerwechsel nur simuliert. **Geprüfte Bausteine:** 1. Verfasser und Prüfer sind dasselbe KI-Modell, kein Mathematiker hat es gelesen.
- **Nur gerechnet, ungeprüft:** Das für eine Stadt bekannte Kriterium an die Schutzkurve reicht im Netz nicht, Beispiel mit zwei Städten (207).
- **Gescheitert:** der erhoffte Beweis, dass bei zwei Städten mit gleichmäßigem Immunitätsverlust nichts schwingt. Die Aussage ist falsch (`versuche/zwei-varianten-zwei-staedte.md`). Ebenso der Beweisweg zu den Schutzkurven (`versuche/schutzkurven-netz.md`).
- **Gefundene Fehler:** an den Beispielen keiner. In 206 ging der Text an zwei Stellen zu weit. In 207 war eine Nebenaussage zum Abstand vom Rand falsch, das fiel dem Verfasser selbst auf, und die Begründung, warum Eintrag 1 nicht betroffen ist, das fiel beim Lesen vor dem Merge auf. Alles behoben.
- **Sicherheitsfilter:** Die gestoppte Suche zu 206 (dritter Nachtrag) blieb gestoppt, die Lücke steht im Bericht. **Verweigert:** kein Merge.
- **Palomar:** Justus hat Eintrag 1 (Commit `16afc5e`) um 14:28 Uhr Berliner Zeit eingereicht. Palomars Prüflauf war erfolgreich, um 15:14 Uhr hat er die Registrierung beantragt. Registriert ist der Eintrag noch nicht, die Nummer steht aus. Die zweite Fassung des Netzsatz-Eintrags ist in 164 hochgeladen und wartet auf die Registrierung von Eintrag 1.
- **Eingriffe von Justus, 3:** Thema B klein weiterführen und A beenden (mit einem Beispiel der Begleitsitzung, das den Anstoß zu den neuen Beispielen gab), PDF von Li u. a. 2022 beschafft, Kürzung der GitHub-Läufe nach der Einreichung von Eintrag 1 zugestimmt. Zusammen sind es 48. Kein eigener Beweisschritt.
- **Prüfläufe:** 4 weitere überholte Läufe abgebrochen, zusammen 30 durch diesen Thread.

## 24.12.2026, fünfter Nachtrag zu Runde 10 (Netzsatz-Eintrag bereit, Drei-Städte-Beispiel in Lean)

- **Ergebnis, in Lean bewiesen und geprüft:** das Beispiel mit zwei Varianten und drei Städten (`threeCityTheorem`, Pull Request 213, `pr-213`). Das gemeinsame Gleichgewicht ist das einzige und nicht stabil, jede Variante allein pendelt sich ein, jede kann bei der anderen eindringen. Der dauerhafte Wechsel bleibt Simulation. **Geprüfte Bausteine:** 1. Prüfer war dasselbe KI-Modell, kein Mathematiker hat es gelesen.
- **Aufträge:** ein Beweiser (213), derselbe Prüfer wie bei 206, vor dem Beweis für die Aussage und danach für den Beweis, ein Auftrag zur Kürzung der GitHub-Läufe. Opus 5.6, Prüfer high, bei den beiden anderen Denkstufe nicht nachgesehen. Nachtrag: Auch die Prüfung von 206 lief auf high.
- **Vom Prüfer gefundene Fehler:** keiner am Beweis. Im Klartext gingen einige Sätze zu weit, vor allem: Die einfache Zahl der Infizierten kann beim Eindringen zuerst fallen, sicher wächst nur die gewichtete. Behoben.
- **Palomar:** Der Netzsatz-Eintrag ist auf `main` (164, Commit `5370575`), beide Prüfungen dort grün, Commit und Formularangaben liegen bei Justus. Eingereicht wird er nach der Registrierung von Eintrag 1, die laut Justus ein paar Tage dauern kann. Eine letzte Suche (210) fand zwei weitere fremde Beweise zum Malaria-Modell, deshalb wurden vier Stellen im Abstract geändert.
- **Kürzung der GitHub-Läufe** (215): Eintrag 2 wird nicht mehr eigens verglichen, reine Textänderungen laufen ohne Lean. Beim Gegenlesen fiel eine Lücke auf (Lean-Dateien hätten Texte außerhalb von `lean/` einlesen können), sie ist dort geschlossen. Mergen muss Justus selbst.
- **Eingriffe von Justus, 3:** vier Stellen im Abstract des Netzsatzes freigegeben, Ja zu Lean für das Drei-Städte-Beispiel (ohne Einreichung, solange zwei Arbeiten ungelesen sind), Netzsatz nach `main` ohne auf Eintrag 1 zu warten und danach keine neuen Themen ohne ihn (die letzten beiden Entscheidungen über den Begleitchat). Zusammen sind es 51. Kein eigener Beweisschritt.
- **Prüfläufe:** 1 weiterer überholter Lauf abgebrochen, zusammen 31 durch diesen Thread, dazu einer durch den Thread zu 215. **Verweigert:** kein Merge. **Sicherheitsfilter:** in diesem Thread keiner bemerkt, bei den anderen nicht nachgefragt.

## 24.12.2026, sechster Nachtrag zu Runde 10 (Phase 3: vier Erkundungen)

- **Aufträge:** vier Erkundungen (Schutzkurven 222, Umzug 217, zwei Varianten auf Dauer 218, Todesfälle 219) und vier Prüfer (224, 220, 221, 223), je eine Runde ohne Lean. Opus 5.6, laut Koordinator Erkundungen high, ebenso der Prüfer zu 217, bei den drei anderen Prüfern nicht nachgesehen. Nachtrag zum fünften: Beweiser von 213 high, der Thread zu 215 Standard.
- **Ergebnis, alles nur behauptet, kein Lean:** Beide Varianten bleiben auf Dauer (218). Umzug: Gegenbeispiele schon mit zwei und drei Städten, dazu Fälle, in denen es sich einpendelt (217). Todesfälle: Unter Zusatzbedingungen gilt der Netzsatz auch in den offenen Fällen, ohne sie ist er im Allgemeinen falsch (219). Schutzkurven: Handbeweis für einen Teil der Kurven, der Rest ist offen (222). **Geprüfte Bausteine:** 0.
- **Vom Prüfer gefundene Fehler:** keiner in einem Beweisschritt, aber alle vier Kurzfassungen sagten mehr als belegt. Bei 217 war eine Stelle durch das eigene Beispiel widerlegt. Alle Befunde sind behoben, bis auf eine Formulierung in 217, die stehen blieb. Auch der Prüfer von 219 musste sich einmal berichtigen: Die drei Fälle überschneiden sich.
- **Nicht unabhängig geprüft:** Die Umkehrung in 218 („bis auf den Grenzfall genau richtig“) geht vom Gedanken her auf den Prüfbericht zurück.
- **Palomar:** Durch 219 stimmt ein Satz im Begleittext des Netzsatz-Eintrags nicht mehr (kein Gegenbeispiel bekannt). Justus soll `5370575` deshalb nicht einreichen. Der neue Wortlaut liegt ihm vor. Der bewiesene Satz ist nicht betroffen, Eintrag 1 auch nicht.
- **Kürzung der GitHub-Läufe:** Justus hat 215 um 20:37 Uhr Berliner Zeit gemergt. Reine Text-Pull-Requests sind seither nach wenigen Minuten grün. „Grün“ heißt dort nur, dass die Lean-Dateien dieselben sind wie auf `main`.
- **Eingriffe von Justus, 3:** Schutzkurven-Vermutung als Thema samt Vorgehen (vom Begleitchat), Forschung schon vor der Einreichung des Netzsatzes, mehrere Themen parallel und externe Anfragen frühestens im Januar. Zusammen sind es 54. Kein eigener Beweisschritt.
- **Verweigert:** kein Merge.

## 24.12.2026, siebter Nachtrag zu Runde 10 (zwei weitere Sätze in Lean)

- **Ergebnis, in Lean bewiesen und geprüft:** Ohne (A), (B) und (C) gilt der Netzsatz mit Todesfällen nicht immer, Gegenbeispiel mit 400 Städten und medizinisch sinnlosen Raten (`counterexample`, 232, `pr-232`). Kann jede von zwei Varianten in das Gleichgewicht der anderen eindringen, bleiben beide auf Dauer in jeder Stadt (`persistenceTheorem`, 230, `pr-230`). **Geprüfte Bausteine:** 2. Prüfer war dasselbe KI-Modell, kein Mathematiker hat es gelesen.
- **Behauptet, kein Lean:** Schutzkurven, bei denen das Risiko des Schutzverlusts nie steigt (233, `pr-233`). Weg und Fundstelle schlug Dot vor, von Justus übermittelt. Zwei Immunstufen mit Geburten pendeln sich in jedem Netz ein (236, `pr-236`), für eine Stadt seit 1999 bekannt. Zum Umzug (227, `pr-227`): Liu und Tian 2020, von Justus als PDF beschafft, widerspricht unseren Gegenbeispielen nicht, nimmt aber den Satz für gleiche Städte im Kern vorweg.
- **Vom Prüfer gefundene Fehler:** keiner an einem Beweis der fünf Pull Requests. Vor dem Lean-Beweis zu 230 fand der Leser der Aussage eine Lücke im Handbeweis (Restimmunität), sie ist in Lean geschlossen. Bei 233 fehlte in der Kurzfassung, dass die Städte verbunden sein müssen. Bei 227 waren zwei statt drei verletzte Voraussetzungen genannt, das hatte zuvor auch der Prüfer übersehen. Bei 236 fehlte in der Kurzfassung ebenfalls, dass die Infektion von jeder Stadt in jede gelangen muss, und eine bekannte Quelle für das Kriterium bei einer Stadt. Alles behoben.
- **Aufträge:** Opus 5.6, alle Denkstufe high (vom Koordinator nachgesehen): die Verfasser von 227, 230, 232, 233 und 236, zwei Leser der Aussagen vor dem Beweis und die fünf Prüfer (229, 231, 234, 235, 238). Nachtrag zum sechsten: Auch die drei Prüfer, bei denen die Stufe fehlte, liefen auf high.
- **Palomar:** Der Netzsatz-Eintrag nennt das Gegenbeispiel jetzt (226, von Justus freigegeben, vom Leser bestätigt in 228). Weil es inzwischen in Lean steht, kommt es als vierter Satz in den Eintrag (`not_every_solution_converges`), die drei bisherigen Sätze und ihre Beweise bleiben gleich. Den Wortlaut hat Justus um 23:56 Uhr Berliner Zeit freigegeben, der Pull Request ist in Arbeit. Bis dahin gibt es keinen Commit zum Einreichen.
- **Eingriffe von Justus, 8:** Frage nach der Bedeutung unrealistischer Annahmen mit dem Wunsch nach dem Gegenbeispiel in Lean (löste 232 aus), Wortlaut des Netzsatz-Eintrags freigegeben, Ja zu Lean für „beide Varianten bleiben“, PDF von Liu und Tian beschafft, Netzsatz-Text nach dem Lean-Beweis noch einmal ändern, dessen neuen Wortlaut freigegeben. Dazu am 25.12. nach Mitternacht: alle drei vom Koordinator vorgeschlagenen Restthemen starten (zwei Immunstufen mit Geburten, später nachlassender Schutz, Grenze bei den Sterberaten; die letzten zwei sind noch in Prüfung) und als neue Leitfrage das Auffrischungs-Dilemma, also ob gleichmäßige Impfabstände zwar Infektionen senken, aber Wellen auslösen können (Text vom Begleitchat). Zusammen sind es 62. Kein eigener Beweisschritt. Nicht gezählt: Übergabe von Dots Vorschlag.
- **Prüfläufe:** 5 weitere überholte Läufe abgebrochen, zusammen 36 durch diesen Thread. **Verweigert:** kein Merge.

## 25.12.2026, achter Nachtrag zu Runde 10 (Eintrag 1 registriert, drei Erkundungen)

- **Palomar:** Eintrag 1 ist registriert als PALOMAR-2026-12-24-000328, Version 1, Commit `16afc5e782302bdff072b0251a867faf3c310206` (laut Bildschirmfoto von Justus). Der Netzsatz-Eintrag mit dem Gegenbeispiel als viertem Satz ist auf `main` (241, Leser 242). Eingereicht ist er noch nicht. Geprüfte Bausteine: 0 neue, der Satz selbst zählt schon seit 232.
- **Ergebnis, behauptet, kein Lean, Neuheit offen:** Später nachlassender Schutz (237, `pr-237`), Grenze bei den Sterberaten (239, `pr-239`, die Wellen sind nur Gleitkomma), Auffrischungs-Dilemma (245, `pr-245`). Einzelheiten in `STATUS.md`.
- **Vom Prüfer gefundene Fehler:** Bei 237 eine Lücke im Beweis für eine Stadt (Folgerung 2a und 2c), geschlossen. Den Weg schlug der Prüfer vor und ist dort nicht ganz unabhängig. Bei 245 war Satz 2 im Klartext falsch, weil eine Voraussetzung fehlte, und eine Wellenhöhe war falsch gerechnet. Auch dort stammen zwei Beweisschritte vom Prüfer. Bei 239 ging die Zusammenfassung an drei Stellen zu weit, der Beweis hielt. Alles behoben. Eine Zahl des Prüfers zu 245 war falsch (12 statt 13 von 40), hier berichtigt.
- **Gestoppt:** Der Sicherheitsfilter hielt am 24.12. gegen 23:08 UTC eine Websuche zum Auffrischungs-Dilemma an. Sie wurde nicht umformuliert, die Lücke steht im Bericht.
- **Aufträge:** Opus 5.6, Verfasser und Prüfer aller drei Erkundungen auf high. Neu gestartet, beide auf medium: Lean für zwei Immunstufen mit Geburten (Satz aus 236) und für später nachlassenden Schutz (nur Satz 1 aus 237). Ihre Lean-Dateien kommen erst nach dem Formularblock zum Netzsatz auf `main`.
- **Eingriffe von Justus, 1:** Ja zu Lean für diese beiden Sätze. Zusammen sind es 63. Kein eigener Beweisschritt.
- **Verzögerung:** 241 war um 1:58 Uhr Berliner Zeit grün, gemergt wurde erst um 8:42 Uhr, weil dieser Thread keine Erinnerung gesetzt hatte. **Verweigert:** kein Merge.

## 25.12.2026, neunter Nachtrag zu Runde 10 (drei neue Sätze in Lean, Rückfall für den Netzsatz)

- **Ergebnis, in Lean bewiesen und geprüft:** Netzsatz unter schwächerer Bedingung bei Todesfällen (252, `pr-252`), zwei Immunstufen mit Geburten (248, `pr-248`), zwei Schutzzustände mit steigendem oder fallendem Risiko (249, `pr-249`). **Geprüfte Bausteine:** 3. Verfasser und Prüfer sind dasselbe KI-Modell, kein Mathematiker hat es gelesen, Neuheit offen.
- **Geprüfter und gemergter Stand:** 252 geprüft an b38046a, gemergt 40f4818, nur drei Textdateien anders (Nachtrag im Prüfbericht). 249 geprüft an a80aad6, gemergt ed73792, dazwischen kam nur `main` hinein, der Unterschied zu `main` ist derselbe. 248 unverändert.
- **Gegenlese von außen:** Antigravity (laut Justus mit Gemini 4 Helium) las die Umrechnung auf „Immune sterben nicht zusätzlich“, Urteil „stimmt mit Lücken“ (250). Die Lücken betrafen den Text von `SATZ.md` und sind geschlossen. Den Merge von 250 hat Justus einzeln freigegeben, weil er nicht aus einem Thread dieses Projekts stammt.
- **Gefundene Fehler:** an den drei Beweisen keiner. In `todesfaelle-netz-luecken/SATZ.md` galt eine Umformung nicht für γ = 0 (Antigravity) und nicht für δ = 0 (Prüfer von 252), ohne Folgen für den Satz. Der Prüfer von 249 nannte einen ungenauen Kommentar in `City.lean` (`singleLoss`), er steht noch so da.
- **Palomar:** Die bessere Fassung des Netzsatz-Eintrags ist auf `main` (254, `81665b34e52db6ba616f50766178613334372e35`, Lesebericht 256), beide Prüfungen dort auf `main` grün. Eingereicht ist noch nichts, Justus hat bisher nur den Wortlaut freigegeben. Rückfall ist `dbb9965f5b7483209641164a006abd67e556f189`, voller Lauf auf `main` grün. Die Suche in fremden Lean-Repos vom 25.12., 08:53 UTC, fand keinen weiteren Beweis, sie hat Lücken. Dot las die neuen Aussagen und Texte ohne Lean-Lauf und verlangte nur Änderungen am Text.
- **Aufträge:** Opus 5.6. Verfasser von 248 und 249 medium, von 252 high, alle Leser der Aussagen und Prüfer high.
- **Eingriffe von Justus, 3:** Auftrag, die Bedingung bei Todesfällen zu lockern und den Abstract zu kürzen (Begleitchat), Gegenlese durch Antigravity, Wortlaut von 254 in drei Schritten mit eigenen Änderungen freigegeben. Zusammen sind es 66. Kein eigener Beweisschritt.
- **Prüfläufe:** 4 weitere überholte Läufe abgebrochen, zusammen 40 durch diesen Thread. **Verweigert:** ein Merge von 249 (HTTP 405, angeblicher Konflikt wegen zweier Merge-Basen, eine Folge meiner Bitte, 248 hineinzumergen). Behoben durch Hineinmergen von `main`, Kosten: ein neuer Prüflauf. Das Eintragen von 250 in die Merge-Liste stoppte der Auto-Modus zuerst, deshalb die Rückfrage an Justus.

## 25.12.2026, Runde 11 (Altersstruktur, Neuheit der Immunitätssätze)

- **Ergebnis:** Mit altersabhängigen Raten kann es bei R0 > 1 mindestens drei Gleichgewichte mit Infektion geben, ohne und mit Mücken (262, `pr-262`). Bei g ≤ 2w in jedem Alter gibt es genau eines, und es pendelt sich ein (261, `pr-261`, Handbeweis, behauptet). Das mildeste gefundene Beispiel hat rund 40-fache Altersunterschiede, mit veröffentlichten Malariaraten fand sich nur ein Niveau (266, `pr-266`, nur gerechnet). **Geprüfte Bausteine:** 1, das Gegenbeispiel (exakte Parameter, zwei Programme mit Fehlerschranken), kein Lean. Neuheit offen (260, `pr-260`): kein Vorläufer gefunden, aber Khan und Zaman 2018 melden laut Referat Eindeutigkeit bei R0 > 1. Vor einer Einreichung muss der Volltext gelesen sein.
- **Herkunft:** Das Beispiel mit fünf Altersstufen und die Idee dahinter kamen vom Begleitchat (Opus 5.6). Das einfachere Beispiel mit Handbeweis stammt vom Verfasser von 262, das vollständige Zahlenbeispiel mit Mücken vom Prüfer.
- **Neuheit der Immunitätssätze** (263, `pr-263`): Unter dem Namen SIQRS gibt es Vorarbeiten für eine besondere Art Netz. Unser „Netz: nichts gefunden“ vom 22.12. war zu weit und ist berichtigt. Jetzt kein eigener Eintrag.
- **Chen und Wu 2026** (257, `pr-257`): gelesen, enthält unsere Lean-Sätze zu zwei Varianten nicht. Drei Sätze dort gelten nach unserer Lesart nicht wörtlich. Das ist nur behauptet und geht nicht nach außen.
- **Vom Prüfer gefundene Fehler:** in den Beweisen von 261 und 262 keiner. 257 nannte einen fremden Satz zu Unrecht unbetroffen. In 261 sagte die Kurzfassung mehr als der Beweis. In 266 fehlte dem Hilfssatz eine Bedingung (min g ≥ max w). 263 hatte eine Arbeit übersehen und eine falsch wiedergegeben. 260 fehlten Arbeiten zu Wellen und eine Voraussetzung. Die Prüfer von 257 und 260 mussten sich je einmal selbst berichtigen.
- **Palomar:** Justus hat den Netzsatz am 25.12. um 16:10 Uhr Berliner Zeit eingereicht. Technische Prüfung bestanden, automatisches Gutachten ohne Befund, Registrierung um 17:33 Uhr angefordert.
- **Aufträge:** Opus 5.6. Verfasser von 257, 261 und 262 high, von 260, 263 und 266 medium. Prüfer der fünf Arbeiten dieser Runde high, beim Prüfer von 257 liegt keine Angabe vor.
- **Eingriffe von Justus, 3:** PDF von Chen und Wu beschafft, Netzsatz eingereicht, Auftrag zur Altersstruktur (über den Begleitchat). Zusammen sind es 69. Kein eigener Beweisschritt von ihm.
- **Prüfläufe:** keine weiteren abgebrochen, es bleibt bei 40. **Verweigert:** kein Merge. **Sicherheitsfilter:** Eine Websuche des Prüfers von 260 wurde gestoppt und nicht umformuliert.

## 25.12.2026, Nachtrag zu Runde 11 (Altersstruktur in Lean)

- **Ergebnis, in Lean bewiesen und geprüft:** Gegenbeispiel mit mindestens drei Gleichgewichten mit Infektion, ohne Mücken (271, `pr-271`). Bei γ ≤ 2δ in fast jedem Alter genau ein Gleichgewicht bei R0 > 1, und jeder Verlauf mit Infizierten läuft dorthin (273, `pr-273`). **Geprüfte Bausteine:** 2. Verfasser und Prüfer sind dasselbe KI-Modell, kein Mathematiker hat es gelesen, Neuheit offen.
- **Vorbehalt:** Dass es zu jedem Anfang einen Verlauf gibt, ist nicht mitbewiesen (Proposition 2.2 der Arbeit von 2019). Stabilität und genaue Zahl der Gleichgewichte im Gegenbeispiel auch nicht.
- **Gefundene Fehler:** an den Beweisen keiner. Die erste Fassung der Aussage zum Einpendeln ließ übliche Anfangszustände aus, der Leser beanstandete es, die zweite Fassung bestand. Beim Formalisieren fiel in den Handbeweisen kein Fehler auf.
- **Khan und Zaman 2018:** bleiben offen. Der Abstract behauptet genau ein Gleichgewicht bei R0 > 1. Einen freien Volltext gibt es laut Dot nicht, nur einen kostenpflichtigen und die Anfrage bei den Autoren. Vor einer Einreichung muss er gelesen sein.
- **Palomar:** Der Netzsatz ist registriert, PALOMAR-2026-12-25-000226, Version 1, am 25.12. um 20:07 Uhr Berliner Zeit, Commit `81665b34e52db6ba616f50766178613334372e35` (Bildschirmfoto von Justus). Die Sperre für die Dateien des Eintrags endet damit. „No source found“ zu zwei Immunstufen in `lean/formalization.yaml` ist zu weit, bleibt aber wie registriert und ist für eine spätere Version von Eintrag 1 vorgemerkt.
- **Aufträge:** Opus 5.6. Verfasser von 271 und 273 medium, alle Leser der Aussagen und Prüfer high.
- **Eingriffe von Justus, 1:** Ja zu Lean, zugleich Dots Fund zu Khan und Zaman weitergegeben. Zusammen sind es 70. Kein eigener Beweisschritt.
- **Prüfläufe:** 3 überholte Läufe abgebrochen (273 zwei, 274 einer), zusammen 43. **Verweigert:** kein Merge.

## 25.12.2026, Runde 12 (Altersstruktur: zwei Niveaus, Städte, lange Immunität)

- **Ergebnis:** Zwei stabile Niveaus im selben Modell (275, `pr-275`, Handbeweis, behauptet). Der Alterssatz gilt auch für viele Städte und Kontakte nach Alter (277, `pr-277`, Handbeweis, behauptet). Bei langer Immunität gibt es Bedingungen fürs Einpendeln und drei instabile Beispiele (278, `pr-278`, Sätze behauptet). Kein Lean, Raten künstlich, Neuheit offen.
- **Geprüfte Bausteine:** 1, zwei gleiche Städte mit genau drei Gleichgewichten, zwei davon linear stabil (Beispiel 5 in 277, zwei Programme mit Fehlerschranken). Die Instabilität der drei Beispiele in 278 ist ebenso bestätigt, die Eindeutigkeit dort hängt an einem Hilfssatz mit Status „behauptet“.
- **Vom Prüfer gefundene Fehler:** an den Beweisschritten von 275 und 277 keiner, beide Kurzfassungen sagten aber an zwei Stellen mehr als bewiesen. **In 278 war die erste Kurzfassung an zwei Stellen falsch**, weil Voraussetzungen fehlten (glatte Kurven und genügend kurze Infektion, Bedingung an die Genesungsrate). Der Prüfer fand dazu Gegenbeispiele mit Fehlerschranken. Dazu zwei kleine Lücken im Beweis und unbelegte Kontaktzahlen, sie sind gestrichen. Alle Befunde sind berichtigt und nachgelesen.
- **Zum Status:** Die Köpfe von `altersstruktur-lange-immunitaet/` sagten noch „nicht nachgelesen“, das ist mit diesem Nachtrag berichtigt.
- **Aufträge:** Opus 5.6, drei Verfasser und drei Prüfer, alle high.
- **Eingriffe von Justus, 1:** die drei Ziele freigegeben, auch parallel. Zusammen sind es 71. Kein eigener Beweisschritt.
- **Verweigert:** kein Merge.

## 26.12.2026, Runde 13 (Altersstruktur in Lean, Tudor, Vorprüfungen und Erkundungen)

- **Ergebnis, in Lean bewiesen und geprüft:** zwei stabile Niveaus (289, `pr-289`), zu jedem Anfang genau ein Verlauf (290, `pr-290`, bekannt aus der Arbeit von 2019) und beides zusammen (300, `pr-300`). Der Vorbehalt aus Runde 11 zur Existenz ist damit erledigt. **Dazu geprüft, ohne Lean:** Tudors Vermutung von 1985 ist in beiden Hälften widerlegt, die Stabilität mit drei Gruppen (293, `pr-293`), die Eindeutigkeit mit vier (303, `pr-303`). Dass es bis drei Gruppen höchstens ein Gleichgewicht gibt, ist behauptet. In beiden instabilen Beispielen gibt es eine stabile Dauerwelle (302, `pr-302`, zwei Programme). Startbereich (nur ein Programm) und „fast jeder Start schwankt“ (Beispiel 1) sind behauptet. Neuheit nicht belegt. **Geprüfte Bausteine:** 6.
- **Vorprüfungen, behauptet:** nicht zusammenhängende Netze (296, `pr-296`, Neuheit gering) und Immunitätsdauer aus Fallzahlen (295, `pr-295`, kaum brauchbar für echte Daten). Kein eigener Eintrag. **Erkundung Jahreszeiten** (304, `pr-304`): genau eine Jahreswelle, wenn die Immunität höchstens doppelt so lange hält wie die Infektion, Handbeweis, behauptet. Die Regel „unter 2,9“ ist nur gerechnet, gilt erst ab etwa ±2 % Schwankung und wird nicht weiter verfolgt. **Erkundung Kreuzschutz** (305, `pr-305`): zwei Sätze zu zwei Varianten mit teilweisem Schutz, Handbeweise, behauptet. Offen: Zwei Randfälle muss eine dritte Sitzung lesen, Gavish 2026 (SIAM) ist ungelesen, Neuheit offen.
- **Wellen mit gemessenen Kontakten** (298, `pr-298`, nur gerechnet, vermutet, nur Modelle): bei RSV und Keuchhusten in 1.200 Zufallsfällen keine Instabilität, solange Infektion und Schutz mit fester Rate enden und keine Auffrischung stattfindet. Robust ist das nicht.
- **Neuheit** (282, `pr-282`): El-Doma 2006 und Tudor 1985 ganz gelesen, Khan und Zaman neu eingeordnet. Ihr Volltext ist für das Gegenbeispiel keine Bedingung mehr, fehlt er, steht das offen im Eintrag. Ein Sonderfall unseres dritten Alterssatzes steht schon bei El-Doma.
- **Fremde Gegenlese:** Antigravity (Gemini, Modellversion nicht ausgewiesen) las zwei Handbeweise und die drei Lean-Aussagen aus Runde 11 (286). Kein Fehler, der eine Hauptaussage umwirft, kleine Lücken sind geschlossen (287, `pr-287`). Die Arbeit von 2019 lag dort nur bis Seite 19 vor.
- **Vom Prüfer gefundene Fehler:** an den Lean-Beweisen keiner. In 282 war „Keiner unserer Sätze steht dort“ falsch. In 296 war ein Satz zur lebenslangen Immunität falsch, der Prüfer fand ein Gegenbeispiel. In 293 und 295 sagte der Text an je mehreren Stellen mehr als gezeigt. In 302 fehlte im Beweis zum Startbereich ein Schritt, er ist ergänzt. In 303 fehlten eine Quelle und die Trennung von geprüft und behauptet. **In 298 gingen drei Schlussfolgerungen zu weit**, der Prüfer fand instabile Fälle, die die Suche übersehen hatte. **In 304 war die Regel zu weit gefasst**, der Prüfer fand bei schwacher Jahreszeit zwei stabile Jahreswellen. In 305 sagte die Zusammenfassung mehr als bewiesen. In 300 war die erste Fassung der Aussage zu schwach. Alles berichtigt und nachgelesen.
- **Aufträge:** Opus 5.6. Medium: Verfasser von 289, 290, 295, 296, 298, 304 und 305. High: alle Leser und Prüfer sowie die drei Aufträge zu Tudor (293, 302, 303). Für 282 ist keine Stufe neu gesetzt, für 287 liegt keine Angabe vor.
- **Eingriffe von Justus, 6:** zwei weitere Runden mit vier Aufträgen freigegeben und zwei Arbeiten beschafft (El-Doma, Tudor); Gegenlese durch Antigravity; Ja zu deren Bericht auf `main` und zur Nachprüfung von Tudor; zwei Vorprüfungen mit Hinweisen von Gemini; Auftrag zur Dauerwelle; Ja zur Eindeutigkeit bei Tudor und zu zwei Erkundungen (Jahreszeiten, Kreuzschutz). Zusammen sind es 77. Kein eigener Beweisschritt von ihm.
- **Prüfläufe:** keine weiteren abgebrochen, es bleibt bei 43. **Verweigert:** Die Plattform hielt den Merge-Schritt für 305 und 310 einmal an. Danach legte der Koordinator fünf Nachrichten von Justus mit seinen Aufträgen vor, und derselbe Schritt ging durch.

## 26.12.2026, Runde 14 (Grenze 2 und Tudor in Lean, Alltagstext, Vorprüfung Impfschema)

- **Ergebnis, in Lean bewiesen und geprüft:** Die 2 ist scharf, zu jedem c > 2 gibt es Raten mit mindestens drei Gleichgewichten mit Infektion (316, `pr-316`). Tudors Vermutung von 1985 ist in beiden Hälften falsch, und bis drei Gruppen gibt es höchstens ein Gleichgewicht mit Infektion in jeder Gruppe (317, `pr-317`, `tudor-lean-cplus`). **Geprüfte Bausteine:** 2. Raten künstlich, kein Mathematiker hat es gelesen, Neuheit nicht belegt.
- **Entscheidung des Koordinators:** Der Zusatz (c+) kam in 317 dazu. Im Beispiel mit drei Gruppen gibt es nahe an jedem Zustand Starts mit Infektion, die nicht ins Gleichgewicht laufen.
- **Bild und Erklärung in Alltagssprache** zur Altersstruktur (312, `pr-312`), nach dem Lean-Beweis angepasst (322, `pr-322`). „Bei fester Lebensspanne kann die Grenze höher liegen“ (Wortlaut im Auftrag) stimmt so nicht: Es zählt, wie oft die Dauer des Schutzes in ein Leben passt. Der Text sagt es jetzt richtig.
- **Vorprüfung Impfschema ohne Wellen** (319, `pr-319`, Handbeweise, behauptet): Feste Termine beseitigen einen wichtigen Auslöser für Wellen, garantieren aber keine Ruhe. Kein Lean, keine Empfehlung für echte Impfprogramme.
- **Entwurf für Eintrag 3** (324, `pr-324`): sieben Sätze zur Altersstruktur, nicht eingereicht. Die Prüfskripte vergleichen jetzt auch dieses Paar, vorhandene Prüfungen sind unverändert. Eine begrenzte Suche fand zu diesen Sätzen keinen fremden Lean-Beweis (326, `pr-326`).
- **Vom Prüfer gefundene Fehler:** an den Lean-Beweisen keiner. Bei Tudor war die zweite Hälfte der Zusammenfassung zuerst fast geschenkt, weil Kontakte null sein durften, jetzt sind alle positiv. In 317 ließ die README die Stabilität weg. In 312 waren fünf Stellen im Text zu ändern. **In 319 war eine Vermutung falsch**, der Prüfer fand ein Gegenbeispiel, dazu zehn kleinere Punkte. In 324 waren drei Textstellen zu ändern, eine im Abstract: „im Mittel höchstens doppelt so lange“ gilt nur, wenn die Raten eines Alters gleich bleiben. Die Suche in 326 zeigte, dass ein Satz im Entwurf falsch war: Fremde Lean-Beweise zu Epidemien mit Lebensalter gibt es, nur zu anderen Modellen. Alles berichtigt und nachgelesen.
- **Aufträge:** Opus 5.6. Medium: Verfasser von 312, 316 und 317. High: die Vorprüfung 319, alle Leser und Prüfer. Für die Verfasser von 324 und 326 ist keine Stufe belegt.
- **Eingriffe von Justus, 2:** Ja zu Runde 14 mit vier weiteren Runden, zwei getrennten Einträgen und dem Ende der Frage nach der Immunitätsdauer aus Fallzahlen; Ja zum Mergen von 314, 313 und 312. Zusammen sind es 79. Kein eigener Beweisschritt von ihm.
- **Prüfläufe:** drei überholte Läufe abgebrochen (317 einer, 324 zwei), zusammen 46. **Verweigert:** Die Plattform hielt den Merge-Schritt für 314, 313 und 312 zweimal an, das zweite Mal, obwohl der Koordinator Nachrichten von Justus vorgelegt hatte. Danach fragte der Merge-Thread Justus mit einer Karte, er stimmte zu, und der Schritt ging durch.

## 26.12.2026, Runde 15 (Vermutung von Forien, Pang, Pardoux und Zotsa-Ngoufack, kein Lean)

- **Ergebnis, behauptet (Handbeweise, gegengelesen):** Wörtlich ist die Vermutung leer, ihre Voraussetzungen gehen zusammen nur bei R0 = 0 (329, `pr-329`). Auch mit zwei korrigierten Fassungen ist sie falsch, es gibt drei Gegenbeispiele mit erlaubten Starts (333, `pr-333`, `pr-333-schritt-1d`). **Geprüfte Bausteine:** 0 in Lean. Instabilität in vier Beispielen und eine Dauerwelle in Beispiel A sind mit je zwei unabhängig geschriebenen Programmen mit Fehlerschranken bestätigt.
- **Positiver Satz, behauptet** (332, `pr-332`): Einpendeln in jedem zusammenhängenden Netz, wenn der Schutz auf einen Schlag endet und das Risiko dafür ab der Ansteckung nie steigt. Die Klasse ist eng. Dazu eine genaue Vermutung zur Grenze, für kleine Störungen von Hand bewiesen.
- **Offen:** Gripenberg 1981 ist ungelesen, daher keine Aussage zur Neuheit. Ungleichung (∗). Erlaubte Starts in Beispiel A und der übliche Start in Beispiel D, beide nur simuliert.
- **Vom Prüfer gefundene Fehler:** in keinem Satz ein falsches Ergebnis. In 329 fehlten im Bericht zwei Zusätze. In 332 sagte der Bericht an vier Stellen mehr als der Beweis, und zwei Beweise hatten Lücken, die der Prüfer schloss. In 333 fehlte der Hinweis, dass das SIRS-Modell mit gleich ansteckenden Menschen offen war. Den fehlenden Schritt 1D fand der Prüfer selbst, deshalb las ihn eine dritte Sitzung (337). Alles eingearbeitet und nachgelesen, Gescheitertes in `versuche/`.
- **Aufträge:** Opus 5.6, Verfasser und Prüfer high. Die dritte Sitzung (337) lief auch auf high, sie ist dieselbe wie der Prüfer von 329.
- **Eingriffe von Justus, 2:** Ja zum Mergen von 324 und 327; Auftrag zu Runde 15. Darin standen ein Hinweis des Begleitchats (KI) auf die widersprüchlichen Voraussetzungen und Beispiel A mit einer Gleitkommarechnung, beides hat sich bestätigt. Zusammen sind es 81.
- **Prüfläufe:** keine weiteren abgebrochen, es bleibt bei 46. **Verweigert:** Die Plattform hielt den Merge-Schritt für 324 und 327 (Runde 14) zweimal an, das zweite Mal, obwohl der Koordinator Nachrichten von Justus vorgelegt hatte. Der Merge-Thread fragte Justus mit einer Karte, er stimmte zu, und der Schritt ging durch.

## 26.12.2026, Nachtrag zu Runde 15 (Gripenberg 1981, Texte zu Eintrag 3)

- **Gripenberg 1981 gelesen** (339, `pr-339` aus 341, `pr-339-folgerungen` aus 342). Damit ist „ungelesen“ im Eintrag zu Runde 15 überholt. Unser Satz 1 steht dort nicht. Für eine Bevölkerung überschneiden sich die Arbeiten bei Satz 1, 2 und 5. Neuheit weiter unbelegt, Gripenberg 1980 ist ungelesen und betrifft die Dauerwelle in Beispiel A.
- **Vom Prüfer gefundene Fehler:** In 339 war ein Satz im Medizinteil wörtlich genommen falsch, es fehlte „gleichbleibend ansteckend“. Eine einfachere und stärkere Folgerung schlug der Prüfer selbst vor, deshalb las sie eine dritte Sitzung (342). In 328 stand zu viel über den Umfang der fremden Gegenlese. Alles berichtigt und nachgelesen.
- **Eintrag 3** (328, `pr-328` aus 340): Fremde Gegenlese durch Gemini 4 Helium (high) über Antigravity, ohne Lean-Lauf, Beweise nur in Teilen (`gegenlesen-antigravity-eintrag-alter`). Kein Fehler in den sieben Sätzen, kleine Textpunkte eingearbeitet, am Abstract eine Stelle geändert. Kein Lean geändert, nicht eingereicht. Kandidat ist der Commit 98e6970.
- **Aufträge:** Opus 5.6. Verfasser von 339 und alle Prüfer (340, 341, 342) high, die dritte Sitzung (342) ist dieselbe wie der Prüfer von 333. Für den Verfasser von 328 ist die Stufe nicht belegt.
- **Eingriffe von Justus, 2:** Gegenlese durch Antigravity veranlasst und Titel und Abstract mit einer Änderung freigegeben, nicht die Einreichung; PDF von Gripenberg 1981 beschafft. Zusammen sind es 83. Kein eigener Beweisschritt von ihm.
- **Prüfläufe:** keine weiteren abgebrochen, es bleibt bei 46. **Verweigert:** nichts.

## 27.12.2026, Runde 16 (Ungleichung (∗), gewöhnliches SIRS, kurze Infektionen)

- **Geprüfte Bausteine, 1:** Altersstruktur bei kurzer Infektion und langem Schutz, höchstens ein niedriges Niveau (350, `pr-350` aus 357, Aussage vorab 344 und 351).
- **Behauptet, widerlegend:** (∗) aus Runde 15 ist im Allgemeinen falsch (346, `pr-346` aus 349; 348, `pr-348` aus 352). Vermutung A fällt damit nur für beliebige Anfangszustände, für die dort gemeinten Starts bleibt sie offen.
- **Behauptet, bejahend:** (∗) gilt unter Bedingung (C), darum pendelt sich das gewöhnliche SIRS in jedem Netz ein (355, `pr-355` aus 356), auch mit Geburten und Todesfällen (362, `pr-362` aus 363). Die Idee dazu kam vom Prüfer von 358, eine dritte Sitzung las sie (`pr-360` aus 361).
- **Literatur:** kurze Infektionen (345, `pr-345` aus 347; 353, 354) und SIRS-Satz (358, `pr-358` aus 360; 364, `pr-364` aus 365). Beides so nicht gefunden, Neuheit nicht belegt, mehrere Arbeiten ungelesen.
- **Eintrag 3:** Der Satz zu kurzen Infektionen kommt dazu, Texte gegengelesen (359), Aufnahme in 366. 98e6970 ist nur noch Rückfallfassung, Fassung A des Abstracts ist von Justus gewählt. Nicht eingereicht.
- **Vom Prüfer gefundene Fehler:** im Lean-Beweis keiner. 344: Eine Zahlenfassung war bei Infektionen unter 9,4 Tagen leer. 346, 348 und 358 sagten an einzelnen Stellen mehr als belegt. 345 schrieb Okuwa u. a. zu viel zu und zählte zu wenige ungelesene Arbeiten. 350: Beispiel zu schwach formuliert. 362: Startbedingung zu schwach. Eintrag 3: eine Zahl falsch. In 355 und 364 kleinere Textfehler. Berichtigt und nachgelesen.
- **Aufträge:** Opus 5.6, Prüfer high. Die Stufen der Verfasser sind hier nicht belegt.
- **Eingriffe von Justus, 5:** Auftrag zu (∗); Ja zum Zusatz in Eintrag 3; PDF von Banasiak und M'pika Massoukou 2014 beschafft; Hochladen von 364 freigegeben; Fassung A gewählt. Zusammen sind es 88.
- **Prüfläufe:** keine weiteren abgebrochen, es bleibt bei 46. **Verweigert:** das Hochladen von 364, automatisch blockiert, nach einer Karte an Justus erledigt. Bei Merges nichts.

## 27.12.2026, Zwischenstand zu Runde 17 (SIRS-Satz in Lean, Eintrag 3 eingereicht)

- **Eintrag 3:** Justus hat ihn gegen 10 Uhr Berliner Zeit bei Palomar eingereicht, laut ihm mit dem Commit `dcd99fe8c4ce425f7c98b6308a7e54262e7a1cd1`. Noch nicht registriert. Die Dateien des Eintrags bleiben bis dahin gesperrt, auch `CHECKLISTE.md`.
- **Davor:** Aufnahme der drei Sätze zu kurzen Infektionen (366). Fremde Gegenlese durch Gemini 4 Helium (high, laut Justus) über Antigravity. Sie fand, dass die Umschreibung von „schwach“ weniger verlangte als Lean. Unsere eigene Gegenlese hatte das übersehen. Justus öffnete die Texte dafür noch einmal, berichtigt in 369 (`pr-369` aus 370) und 372.
- **Hauptziel ist jetzt der SIRS-Satz in Lean**, zuerst für eine Bevölkerung: Aussage vorab geprüft (368), Beweis in Prüfung (371, noch nicht gemergt). Netz: Aussage vorab geprüft (375), Beweis begonnen. Tudor ruht.
- **Neuheit des SIRS-Satzes ungeklärt** (373), für Netze und eine Bevölkerung, wegen Huo, Yang und Xiang 2019, nur aus dem Abstract und Auszügen bekannt. Eintrag 4 (SIRS-Satz) wird erst formuliert, wenn der Volltext gelesen ist oder Justus anders entscheidet.
- **Aufträge:** Opus 5.6, Verfasser und Prüfer zum SIRS-Satz in Lean high. Eingriffe und Prüfläufe werden am Ende der Runde gezählt.

## 27.12.2026, Runde 17, Fortsetzung (SIRS-Satz und Verstärkungen in Lean)

- **Geprüfte Bausteine, 6, alle in Lean:** SIRS-Satz für eine Bevölkerung (371, `pr-371` aus 381) und für Netze (392, Prüfung 382), Vorsicht oder Sättigung im Netz (Prüfung 401), Gammaverteilung mit genauer Grenze (Prüfung 403), Dauerwellen bei wenig schwankender Schutzdauer (395, `pr-395` aus 397) und bei fester (393, `pr-393` aus 394). Die letzten vier kamen mit 410 auf `main`, weil 393 und 395 nach dem Merge von 392 bei GitHub als Konflikt galten.
- **Behauptet:** Handbeweise zu den Verstärkungen (383) und zu gemischten Schutzdauern bis R0 = 3 (396, 400). Lean-Beweis zu einer offenen Frage von Enatsu, Nakata und Muroya 2012, geprüft und bestanden (414), noch nicht auf `main`.
- **Eintrag 4:** Entwurf mehrmals gegengelesen (405, 406, 413), Lean-Sätze ohne Befund. Die verlangten Änderungen am Abstract sind laut Koordinator eingearbeitet (`c731f41`, noch nicht auf `main`), es fehlt die Freigabe von Justus. Nicht eingereicht. **Eintrag 3:** weiter nicht registriert.
- **Gefundene Fehler:** in den Lean-Beweisen keiner. Vermutung 8 war in der ersten Fassung falsch, in Satz 7 von 383 fehlte ein Schritt, den der Prüfer ergänzte und eine dritte Sitzung las (387). Antigravity fand im Handbeweis zum SIRS-Satz Lücken, aber keinen Fehler (374, geschlossen in 378). Falsches Zahlenbeispiel im Literaturbericht (berichtigt in 409), falscher Satz zu einer Simulation in 393. Dazu Textbefunde.
- **Aufträge:** Opus 5.6, Verfasser und Prüfer zum SIRS-Satz in Lean high, die übrigen Stufen sind hier nicht belegt.
- **Eingriffe von Justus, bisher 9:** Hauptziel gesetzt; fremde Gegenlese; Karte „Korrigieren, dann einreichen“; Eintrag 3 eingereicht; Angaben zu drei Arbeiten beschafft; „Ja zu 374“; Eintrag 4 trotz ungelesenem Huo; Verstärkungen ausgewählt; Ja zur Folgerung zu Enatsu u. a. Zusammen sind es 97.
- **Prüfläufe:** 2 überholte abgebrochen, zusammen 48. **Verweigert:** der Merge von 408, einmal automatisch blockiert. Mit der angehängten Merge-Freigabe von Justus ging der zweite Versuch durch. **Sicherheitsfilter:** eine Suche zur Schwankung der Immunitätsdauer gestoppt, nicht umformuliert.

## 1.1.2027, Runde 17, Vorprüfungen zu Eintrag 4

- **Pause:** Justus ließ die Arbeit am 27.12. nach den laufenden Threads ruhen. Am 1.1. um 18:10 Uhr Berliner Zeit gab er drei Vorprüfungen parallel frei, nur dafür. Kein Lean.
- **Schwankung der Schutzdauer bei realistischer Ansteckung** (419, `pr-419` aus 421): Für kleine Störungen im Kern seit 2011 bekannt, als Faustregel für Epidemien untauglich. Satz A, ein Kriterium für kleine Störungen, ist **behauptet**. Abschnitt 4 des Prüfberichts ist ein eigener Vorschlag des Prüfers, ungelesen und vorerst nicht verwendet.
- **Gemischte Schutzdauern** (422, von anderer Sitzung gelesen, ohne eigenen Prüfbericht): Über R0 = 3 hinaus nur gerechnet. Die Bemerkung „R0 bis 4 scheint noch zu gehen“ war falsch und ist berichtigt, Satz 1 ist nicht betroffen.
- **Allmählich nachlassender Schutz** (420, `pr-420` aus 423 und 424): Zwei Stufen sind für kleine Störungen stabil, für jeden Start ist es offen. Vermutung B scheitert schon an kleinen Störungen, **behauptet**.
- **Gefundene Fehler:** in den Beweisen keiner. In 419 war eine Ergebnisdatei unvollständig, und der Text sagte an drei Stellen mehr als belegt. In 420 fehlten Voraussetzungen, und ein Gitter war zu grob. Berichtigt und nachgelesen.
- **Eintrag 3:** Gutachten ohne Beanstandung, Registrierung von Justus am 1.1. um 18:06 Uhr angestoßen (beides laut seinen Bildschirmfotos), Nummer steht noch aus. Dateien weiter gesperrt. **Eintrag 4:** 416 und 417 sind vollständig grün und bleiben offen, bis Justus über den Inhalt entschieden hat.
- **Aufträge:** Opus 5.6, Schwankung und allmählicher Verlust auf high, die übrigen Stufen sind hier nicht belegt.
- **Eingriffe von Justus, 3:** Pause; Registrierung von Eintrag 3 angestoßen; Vorprüfungen ausgewählt. Zusammen sind es 100.
- **Prüfläufe:** keine weiteren abgebrochen, es bleibt bei 48. **Verweigert:** nichts. **Sicherheitsfilter:** am 1.1. eine Websuche des Koordinators zu gemessenen Verteilungen der Schutzdauer gestoppt, nicht umformuliert, bleibt als Lücke.

## 1.1.2027, Runde 17, Erweiterungen zu Eintrag 4

- **Auftrag:** Justus stimmte um 18:45 Uhr Berliner Zeit dem Vorschlag zu: gemischte Schutzdauern bis R0 = 10 von Hand, dann Lean; eine Runde zum Schutz in zwei Schritten; zur Schwankung der Schutzdauer nur ein Absatz.
- **Gemischte Schutzdauern bis R0 = 10** (427, `pr-427` aus 428): Handbeweis, **behauptet**. Lean-Aussage vorab gelesen (430, Nachtrag 432), der Lean-Beweis läuft noch.
- **Schutz in zwei Schritten, jeder Start** (429, `pr-429` aus 431): Handbeweis, auch für Netze, **behauptet**, kein Lean. Gescheiterte Ansätze in `versuche/schutzverlauf-zwei-schritte.md`. Die Vorprüfung sagte zu Unrecht, das gewöhnliche SIRS sei enthalten, berichtigt in 433.
- **Gefundene Fehler:** keiner, der einen Satz umwirft. In 429 war eine nicht gebrauchte Zwischenaussage falsch und eine Definition für Netze zu eng. In 427 vier geringe Textbefunde. In der Lean-Aussage war ein Kommentar falsch, und zwei Aussagen waren schwächer als nötig. Berichtigt und nachgelesen.
- **Literatur:** Im Bericht zur Schwankung der Schutzdauer zwei Aufsätze von Carr ergänzt (426). Der von 2017 ist nur als Abstract gelesen, der andere gar nicht.
- **Eintrag 3:** Nummer steht weiter aus, Dateien gesperrt. **Eintrag 4:** 416 und 417 bleiben offen.
- **Aufträge:** Opus 5.6, die Stufen sind hier nicht belegt.
- **Eingriffe von Justus, 1:** die Zustimmung oben. Zusammen sind es 101. Kein eigener Beweisschritt von ihm.
- **Prüfläufe:** keine weiteren abgebrochen, es bleibt bei 48. **Verweigert:** nichts.

## 1.1.2027, Runde 17, gemischter Schutz und Schutz in zwei Schritten in Lean

- **Auftrag:** Justus stimmte um 19:27 Uhr Berliner Zeit zu, auch den Schutz in zwei Schritten in Lean zu beweisen. Die Bedingungen beim gemischten Schutz zu streichen war eine Runde des Koordinators.
- **Gemischter Schutz bis R0 = 10** (435, `pr-435` aus 439): in Lean bewiesen, **geprüft**.
- **Gemischter Schutz ohne Bedingung, jedes R0 > 1** (452): in Lean bewiesen, **geprüft** (448, Aussage vorab 447). Der Handbeweis reicht weiter und bleibt **behauptet** (442, 443, Nachtrag 449). Gemergt ist seine vierte Fassung (sha256 `7a8ada72…`), gegenüber der dritten, gelesenen ist nur der Kopf geändert, der Prüfer hat das verglichen.
- **Schutz in zwei Schritten, eine Bevölkerung** (436, mit 452 auf `main`): in Lean bewiesen, **geprüft** (445, Nachtrag 446, Beweisweg 437, Aussage 438). Für Netze hat der Lean-Beweis die Prüfung am Patch bestanden (444, Aussage 441), der Pull Request steht noch aus.
- **Warum 436 nicht einzeln kam:** GitHub meldete nach dem Merge von 435 einen Konflikt. 452 enthält 436 unverändert. 436 war für sich ebenfalls vollständig grün.
- **Literatur** (440, 450, `pr-450` aus 451): bei konstanten Raten mit Geburten und Todesfällen ist der gemischte Schutz seit Thieme und van den Driessche 1999 bekannt. Kein fremder Lean-Beweis dieser Sätze gefunden. Neuheit wird nicht behauptet.
- **Gefundene Fehler:** keiner in einem Beweis. In 450 eine falsche Quellenangabe und ein übersehener früherer Fund, berichtigt. Sonst nur Wortlaut.
- **Eintrag 3** ist registriert als PALOMAR-2027-01-01-000229 (1.1., 19:20 Uhr Berliner Zeit, Commit `dcd99fe8c4ce425f7c98b6308a7e54262e7a1cd1`). Sperre beendet. **Eintrag 4:** nimmt die starke Fassung des gemischten Schutzes, 416 und 417 bleiben offen.
- **Ein Lauf auf `main` war rot** (`34fca24`, Merge von 420): GitHub konnte beim Laden von Mathlib github.com nicht auflösen. Kein Beweisfehler, spätere Commits sind grün. Nicht wiederholt.
- **Aufträge:** Opus 5.6. Nachtrag zum Abschnitt davor: Schutz in zwei Schritten (429) lief laut Koordinator auf high. Die übrigen Stufen sind hier nicht belegt.
- **Eingriffe von Justus, 2:** Lean für zwei Schritte; erst nur Eintrag 4, der Rest auf die Ideenliste in `STATUS.md`. Zusammen sind es 103. Kein eigener Beweisschritt von ihm.
- **Prüfläufe:** zwei überholte Läufe zu 436 abgebrochen, zusammen 50. **Verweigert:** nichts.

## 2.1.2027, Runde 17, Schutz in zwei Schritten für Netze in Lean

- **Schutz in zwei Schritten, zusammenhängende Städtenetze** (454): in Lean bewiesen, **geprüft** (444, Aussage vorab 441). Die sechs Lean-Dateien stimmen mit den geprüften überein (sha256), der Prüfer hat den gemergten Kopf `301055b` freigegeben, der volle Lauf war grün. Nicht enthalten sind unter anderem Geburten und Todesfälle und lokale Stabilität. Neuheit wird nicht behauptet.
- **Gefundene Fehler:** keiner im Beweis, nur Wortlaut.
- **Noch nachzuziehen:** In `AUSSAGE.md` und `BEWEIS.md` des Ordners `schutzverlauf-zwei-schritte-netz-lean` steht noch „behauptet, bis der Lauf grün und gemergt ist“.
- **Eintrag 4:** Titel und Abstract hat der Koordinator am 1.1. um 21:09 Uhr Berliner Zeit neu vorgelegt, die Antwort von Justus steht aus. 416 und 417 bleiben offen.
- **Aufträge:** Opus 5.6, die Stufen sind hier nicht belegt.
- **Eingriffe von Justus:** keine, es bleibt bei 103. **Prüfläufe:** keine weiteren abgebrochen, es bleibt bei 50. **Verweigert:** nichts.
