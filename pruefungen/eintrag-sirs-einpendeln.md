# Gegenlese des Eintrags „When does an infection with waning immunity settle?“

27.12.2026, Prüfer: Claude Opus 5.6 (KI), dieselbe Sitzung wie bei der Gegenlese von Eintrag 3 (`eintrag-alter-punkt-4.md`). An Aussagen, Beweisen und Texten dieses Eintrags nicht beteiligt.
**Geprüfter Stand:** Commit `c0108e9f7c94ce17c4b85352dd71867203a90354` (Zweig `claude/project-thread-wk6k3o`). Zuerst nur `lean/ChallengeWaningSIRS.lean` gelesen, danach die Texte, die Bilder, die Metadaten, die Prüfberichte und die Literaturberichte. Am Eintrag habe ich nichts geändert.
**Nicht geprüft:** die Beweise in der Bibliothek (dafür die Berichte in Abschnitt 3), die Originalarbeiten und der Lauf auf GitHub mit `lake comparator`.

## 1. Urteil

**Die Lean-Dateien sind ohne Befund. Die Texte sind im Ganzen richtig und vorsichtig, aber vier Stellen sollten vor der Freigabe des Abstracts geändert werden (Befunde 1 bis 4).** Zwei davon stehen im Abstract. Kein Befund betrifft einen Satz oder Beweis. Neuheit wird nirgends behauptet.

| Frage | Ergebnis |
|---|---|
| 21 Sätze für sich verständlich und vollständig | **ja**, Abschnitt 2 |
| Gleich den geprüften Aussagen | **ja**, Abschnitt 3 |
| Versprechen die Texte zu viel | **an vier Stellen**, Befunde 1 bis 3 und 5 |
| „Nur R0 knapp über 1“, „passend gebauter Verlauf“, „nur Gammaverteilungen“ | **stehen überall**, wo sie hingehören, nur im Bild fehlt ein Zusatz (Befund 7) |
| Literatur und Lesestand | **stimmen** mit den Berichten überein, eine empfohlene Arbeit fehlt (Befund 8) |
| Verständlich, Abstract kurz genug | **ja**, mit zwei Vorschlägen (Befund 9). 2906 Zeichen, 491 Wörter, kürzer als bei Eintrag 3 (3248 Zeichen) |
| Metadaten | **wie bei den bisherigen Einträgen**, Angaben zu den Prüfungen an zwei Stellen ungenau (Befund 4) |

## 2. Was die 21 Sätze sagen, in eigenen Worten

Nur aus der Challenge-Datei, vor dem Lesen der Texte.

**Gewöhnlicher Schutz, eine Bevölkerung.** Nach der Ansteckung zwei Phasen, die mit den Raten c, d > 0 enden. Alle sterben mit derselben Rate m ≥ 0 und werden durch Empfängliche ersetzt. Die Ansteckungsfähigkeit darf beliebig von der Zeit seit der Ansteckung abhängen, sie ist messbar und höchstens ein festes Vielfaches der Wahrscheinlichkeit, noch geschützt zu sein.

1. `exactly_one_course`: Jeder zulässige Start hat genau einen Verlauf, nichts darin ist negativ. R0 beliebig.
2. `exactly_one_level`: Bei R0 > 1 gibt es genau ein Gleichgewicht mit Infektion, mit ausdrücklicher Formel. Empfänglich ist dort der Anteil 1/R0.
3. `always_settles`: Bei R0 > 1 läuft jeder Verlauf dorthin, wenn die anfangs Infizierten noch jemanden anstecken können.

**Dasselbe in Netzen** aus endlich vielen Städten mit eigenen Raten und eigenem Ansteckungsverlauf je Städtepaar.

4. `network_exactly_one_course`: Genau ein Verlauf zu jedem Start, ohne Bedingung an das Netz.
5. `network_exactly_one_level`: Kann die Infektion **von jeder Stadt in jede** gelangen und ist R0 > 1, gibt es genau ein Gleichgewicht mit Infektion, und in jeder Stadt ist sie vorhanden.
6. `network_always_settles`: Unter denselben Bedingungen läuft jeder Verlauf in jeder Stadt dorthin, wenn am Start in mindestens einer Stadt Ansteckung wirkt.

**Vorsicht.** Statt mit der Ansteckungskraft F steckt man sich mit der Rate g(F) an. g(0) = 0, g fällt nie, g(x)/x wächst nie, die Steigung bei 0 ist endlich und positiv. R0 zählt bei wenigen Fällen.

7. bis 9. `caution_exactly_one_course`, `caution_exactly_one_level`, `caution_always_settles`: die Sätze 4 bis 6 mit Vorsicht.
10. `caution_one_population`: Für eine Bevölkerung ist die Ansteckungskraft im Gleichgewicht die einzige positive Lösung einer ausdrücklichen Gleichung, **und** jeder Verlauf mit Infektion läuft dorthin.
11. `caution_examples`: Keine Vorsicht, eine Obergrenze und zwei Arten allmählicher Sättigung erfüllen die Bedingungen.

**Schutz von genau gleicher Dauer.** Eine geschlossene Bevölkerung, alle genau eine Zeiteinheit gleich stark ansteckend, alle genau die Zeit r geschützt.

12. `waves_exist`: Zu jedem n ≥ 1 und jedem q gibt es ein r > 2n − 1, ein R0 > 1 und eine Welle, die nie endet, mit Periode (r + 1)/n und Ausschlägen mindestens um den Faktor q. Ob das die kleinste Periode ist, bleibt offen.
13. `wave_in_numbers`: Eine davon hat r zwischen 2,2 und 2,4, R0 zwischen 3,2 und 3,6 und Ausschläge mindestens um den Faktor 1,5.
14. `past_determines_course`: Die Vergangenheit legt den Verlauf fest.
15. `ordinary_case`: Das Modell mit zwei Phasen ist ohne Geburten und Todesfälle ein Sonderfall der allgemeinen Gleichungen, wenn sein Start aus einer Vergangenheit kommt.
16. `settles_with_ordinary_protection`: Ersetzt man in einer solchen Welle den festen Schutz durch zwei gleich lange Phasen mit demselben Mittel und behält R0, mittleren Ansteckungsverlauf und frühere Ansteckungen, läuft alles ins Gleichgewicht.

**Beliebig verteilte Schutzdauer**, eine geschlossene Bevölkerung. Schwankung heißt Standardabweichung durch Mittel.

17. `little_variation_gives_waves`: Ist sie höchstens 48,34 %, gibt es zu jedem R0 zwischen 1 und einer Schranke R₁ > 1 **einen** zulässigen Ansteckungsverlauf mit einer Welle, die nie endet. R₁ hängt von der Verteilung ab.
18. `gamma_waves`: Dasselbe für jede Gammaverteilung mit Form über 2.
19. `gamma_exactly_one_course`: Bei jeder Form hat jede zulässige Vergangenheit genau einen Verlauf.
20. `gamma_settles`: Bei Form höchstens 2 läuft für **jeden** zulässigen Ansteckungsverlauf und **jedes** R0 > 1 jeder Verlauf mit Infektion ins Gleichgewicht.
21. `gamma_exact_limit`: Gleichbedeutend sind Form höchstens 2, Schwankung mindestens 1/√2, „alles pendelt sich ein“ und „es gibt keine Dauerwelle“, die beiden letzten über alle Ansteckungsverläufe hinweg.

Die Erklärungen in der Datei nennen dieselben Voraussetzungen und Grenzen. Sie versprechen nicht mehr, als die Sätze sagen. Eine Kleinigkeit: Im Kopf steht `gamma_exactly_one_course` in einem Punkt „of shape at most 2“, der Satz gilt aber für jede Form.

## 3. Lean-Dateien

| Prüfung | Ergebnis |
|---|---|
| `lake build ChallengeWaningSIRS SolutionWaningSIRS` | ohne Fehler |
| Jede Deklaration der Challenge gegen die gleichnamige der Solution | 101 verglichen, **kein Unterschied** (`results/compare.txt`) |
| Axiome der Lösungsdatei | nur `propext`, `Classical.choice`, `Quot.sound` |
| Lücken in der Challenge | genau 21, eine je Satz |
| `leanchecker SolutionWaningSIRS`, `source_check.py` | ohne Beanstandung |
| Kopfzeile `module` | in allen `.lean`-Dateien |
| Namen in Vergleichsdatei, Challenge, `alignment` und den Tabellen im EXPLAINER | überall dieselben 21 |

**Vergleich mit den geprüften Aussagen.** `statements.py` stellt die Definitionen nebeneinander, ohne Kommentare. Wo der Text nicht gleich ist, habe ich ihn Zeile für Zeile gelesen. Es sind nur andere Namen (`protectedBy` statt `stillProtected`, `IsPeriodicWave` statt `IsWave`, `basicNumber` statt `R0`) und eine andere Schreibweise der Voraussetzungen. **Einzige inhaltliche Abweichung:** Bei `little_variation_gives_waves` und `gamma_waves` steht „es gibt eine Periode p > 0“, in der Bibliothek p = 2π/ω für ein ω > 0. Das sagt dasselbe.

**Die geprüften Stände sind die eingebauten:** `Statement.lean` für eine Bevölkerung (`989d6fd5`), alle sieben Dateien zum Netz und `Statement.lean` zur Vorsicht (`2979254a`) haben die Prüfsummen aus den Prüfberichten. Die Ordner `FixedProtection` (`011d28ff`), `ProtectionSpread` (`89eab765`) und `GammaProtection` (`62548d95`) haben die dort genannten Git-Bäume.

**Prüfskripte** (`check.sh`, `compare.sh`, `source_check.py`): Der fünfte Eintrag kommt mit eigenen Gegenproben dazu, keine alte Prüfung ist abgeschwächt.

## 4. Befunde, nach Wichtigkeit

### Vor der Freigabe ändern

**1. Netze: Es fehlt die Bedingung, dass die Städte verbunden sind.** Betrifft Abstract (Punkt 1), EXPLAINER („The answer“) und Kurzfassung (Punkt 1). „This also holds … in networks of cities“ gilt so nicht: Bei zwei Städten ohne Verbindung gibt es mehrere Gleichgewichte mit Infektion, und in einer Stadt ohne Infizierte passiert nichts. Lean verlangt, dass die Infektion von jeder Stadt in jede gelangen kann. Das steht im EXPLAINER erst im technischen Teil. Der Abstract des Netzsatzes nennt es.

- Abstract: „This also holds with births and deaths, and in networks of cities **if the infection can get from every city to every city, perhaps through others**.“
- Deutsch: „Das gilt auch mit Geburten und Todesfällen und in Netzen von Städten, **wenn die Infektion von jeder Stadt in jede gelangen kann, auch über andere**.“
- EXPLAINER: „It also holds in a network of cities with different rates, **if the infection can get from every city to every city, perhaps through others**.“
- Kurzfassung: „Es gilt auch mit Geburten und Todesfällen und in Netzen aus Städten, wenn die Infektion von jeder Stadt in jede gelangen kann.“

**2. Vorsicht: Der Satz handelt vom Ansteckungsdruck, nicht von Fallzahlen.** Betrifft dieselben drei Texte. In Lean hängt die Ansteckungsrate einer Stadt nur davon ab, wie stark der Ansteckungsdruck dort gerade ist (die Ansteckungskraft F). „If people become more careful when there are many cases“ lesen viele als Reaktion auf gemeldete neue Fälle oder auf die Zahl der Infizierten. Das sind hier andere Größen: Neue Fälle hängen auch davon ab, wie viele empfänglich sind, und Infizierte sind je nach Zeit seit der Ansteckung verschieden ansteckend. Dafür ist nichts bewiesen, auch nicht ohne Verzögerung.

- Abstract: „It remains true if people become more careful **as the risk of infection around them grows**, provided that they react **to the present risk** without delay and that more infectious people never infect fewer.“
- Deutsch: „Es gilt weiter, wenn Menschen vorsichtiger werden, **je größer die Ansteckungsgefahr um sie herum ist**, sofern sie **auf die augenblickliche Gefahr** ohne Verzögerung reagieren und mehr Ansteckende nie weniger Menschen anstecken.“
- EXPLAINER, „What is not covered“, im Punkt zur Vorsicht ergänzen: „Caution that follows **reported cases, the number of new infections or** the number of deaths **instead of the present force of infection**“.
- Kurzfassung: „Es gilt auch, wenn Menschen vorsichtiger werden, je größer die Ansteckungsgefahr gerade ist.“ Die Überschriften „Caution at high case numbers“ können bleiben, wenn der Text darunter es genau sagt.

**3. EXPLAINER, fett: „What counts is how much the time of protection varies from person to person“ ist zu stark.** Die Schwankung allein entscheidet nur innerhalb der Gammaverteilungen. Gegenbeispiel: Neun von zehn Menschen sind eine Zeiteinheit geschützt, der zehnte neun. Die Schwankung ist 133 %, trotzdem ist das Sinusmittel bei ω = 3π/2 negativ (−1), und nach `ProtectionSpread.wavesExist` gibt es Dauerwellen. Der EXPLAINER sagt das drei Absätze später selbst, der Abstract schreibt richtig „much depends on“.

- Vorschlag: „**Much depends on how much the time of protection varies from person to person,** measured as standard deviation divided by mean.“
- Beim Satz „The limit does not carry over to other distributions with the same variation“ kann das Beispiel als Beleg stehen: „For example, if nine in ten people are protected for one unit of time and the tenth for nine, the variation is 133%, and there are such waves for some course of infectivity (from a theorem in the library and a short calculation by hand).“

**4. Angaben dazu, wer was geprüft hat.** `formalization.yaml` (`review`) und EXPLAINER („Who did what“).

- *Aussagen vor dem Beweis gelesen* stimmt nicht ganz. Die Aussage hinter `gamma_exact_limit` (`ExactBorder`) hatte laut `schutzverlauf-gamma-lean-beweis/BERICHT.md`, Abschnitt 2, vorher niemand gelesen, der Prüfer hat sie zusammen mit dem Beweis gelesen. In der Aussage zur festen Schutzdauer kam nach dem Lesen eine Zeile dazu (`past_fits`), die ebenfalls erst der Prüfer des Beweises gelesen hat (`pr-393.md`, Abschnitt 1). Vorschlag: „The statement on the exact limit for gamma distributions and one line in the definition of a wave of fixed length were read only together with the proofs.“
- *Antigravity fehlt im EXPLAINER.* In den Metadaten steht die Gegenlese des älteren Handbeweises, im EXPLAINER nicht. Vorschlag für „Who did what“: „A model run by **Antigravity** (Google; Gemini 4 Helium, high, according to Justus Jeserigk) read an earlier written proof of convergence, which differs from the one in Lean. It found gaps, which were closed.“
- *Nach dieser Gegenlese zu ändern:* „No session has reviewed this entry yet“ (EXPLAINER), „not this entry“ und „This entry itself has not been reviewed yet“ (Metadaten).

### Kleiner

**5. „With other courses of infectivity the infection can settle below 71% as well“** (EXPLAINER, ebenso in der Kurzfassung unter Punkt 3) ist gerechnet, nicht in Lean bewiesen, und steht zwischen bewiesenen Sätzen. Eigene Rechnung: Bei Form 3 (58 %) und R0 = 3 pendelt es sich mit zwei verschiedenen Verläufen ein (`results/calc.txt`). Vorschlag: „**In our simulations** the infection also settles below 71% with other courses of infectivity.“ Deutsch: „Bei anderen Verläufen pendelt sich die Infektion **in Rechnungen** auch dort ein.“

**6. Abstract, Punkt 2: Was bleibt gleich?** „Replace only the kind of protection … with the same mean“ lässt offen, was mit R0 ist, und dass es um eine geschlossene Bevölkerung geht. Vorschlag: „There are examples, **in one closed population**, in which the same wave repeats itself forever. Replace only the kind of protection by that of 1, **keep R0, the past infections and the mean time of protection**, and the infection settles.“

**7. Bilder.** Die Zahlen stimmen, beide Skripte liefern sie. (a) Bild 2, rechts: „waves possible, R₀ near 1“ sagt nicht, dass der Ansteckungsverlauf gebaut ist. Das steht nur in der Bildunterschrift, und Bilder werden einzeln weitergegeben. Vorschlag für die Beschriftung: „waves for a constructed course, R₀ near 1“. (b) Bild 1, Unterschrift: „the infection phase lasts 10 days on average“ passt schlecht zu einer Kurve, die von Tag 14 bis 28 ansteckend ist. Besser „the first phase of protection lasts 10 days on average and the second one year“.

**8. Literatur.** Alle Aussagen und Lesestände stimmen mit den vier Berichten vom 27.12.2026 überein, auch die Vorbehalte zu Huo, Yang und Xiang, zu Peng und Yang, zu Muroya, Kuniya und Enatsu und zu Anderson. Autoren, Band, Heft und Seiten zu 17 der 18 DOIs stimmen mit Crossref überein, soweit es sie dort gibt (bei Thieme und van den Driessche fehlt der Band, und als Jahr steht 1998 statt 1999). Peng und Yang führt Crossref nicht.
- Der Literaturbericht zur Sättigung empfiehlt **beide** Arbeiten von Enatsu, Nakata und Muroya aus 2012. Die zweite fehlt: „Global stability of SIRS epidemic models with a class of nonlinear incidence rates and distributed delays“, Acta Math. Sci. 32(3) (2012), 851–865, 10.1016/S0252-9602(12)60066-6 (Angaben nach Crossref, Autorenfassung laut Literaturbericht gelesen). Vorschlag für „Saturation“: „In a second paper of 2012 the same authors treat slow loss of protection under a further condition.“ Nicht dazuschreiben, dass wir ihre offene Frage beantworten.
- Bei Peng und Yang steht im Text „The abstract states“, in der Literaturliste „Summary in zbMATH only“. Besser an beiden Stellen „summary in zbMATH“.

**9. Verständlichkeit.** Der Text ist für Leser ohne Mathematikstudium gut lesbar, der technische Teil ist klar abgetrennt. Zwei Stellen im Abstract tragen für sie wenig: „each ending at a constant rate“ (Vorschlag: „each ending at a constant rate, **so that its length is random**“) und „71%“. Dafür im EXPLAINER und in der Kurzfassung ein Beispiel: „If protection lasts 12 months on average, 71% means a standard deviation of about 8.5 months, and 48% one of about 5.8 months.“ Die Länge des Abstracts ist in Ordnung.

**10. Einzelnes**
- Tabelle im EXPLAINER, `caution_one_population`: Es fehlt, dass auch jeder Verlauf mit Infektion dorthin läuft. Ergänzen: „and every solution with infection at the start tends to it“.
- `formalization.yaml`, `automation`: „the figure“, es sind zwei. Im EXPLAINER ebenso.
- EXPLAINER, „What others have proved“: Eine Leerzeile teilt die Liste in zwei.

## 5. Metadaten

- Personen, ORCID, Lizenz und Rolle von Justus Jeserigk („started the project, decided on goals and decides on publication. No idea for a proof came from the maintainer“) wie bei den bisherigen Einträgen. KI-Modelle stehen nur in `automation` und `review`, nicht als Autor.
- Modelle: Claude Opus 5.6, ChatGPT (Dot) ohne Versionsangabe, Antigravity mit „according to Justus Jeserigk“, alles wie bisher.
- `description` ist Zeichen für Zeichen der englische Abstract der Kurzfassung, der deutsche sagt dasselbe. Der Titel ist überall gleich.
- `status.scope` nennt die Grenzen vollständig. Dort fehlt nur, was Befund 2 sagt: „caution … that follows reported cases“.
- Alle Verweise auf Dateien im Repo haben ein Ziel.
- Die Lesefassung in der Projektablage unterscheidet sich von `KURZFASSUNG.md` nur in einem Link.

## 6. Offen vor dem Einreichen

So steht es auch in `CHECKLISTE.md`: der volle Lauf auf GitHub samt Comparator, die Zeilen „OFFEN“ und „OPEN“, die Suche in fremden Lean-Repos zu diesen Sätzen, die Freigabe von Titel und Abstract durch Justus. Kein Mathematiker hat Beweise oder Texte gelesen. Verfasser und Prüfer sind dasselbe KI-Modell.

## 7. Nachrechnen

`code/eintrag-sirs-einpendeln/`: `statements.py LEAN_ORDNER` (Vergleich der Definitionen), `calc.py` (Zahlen, zwei Werte 1 und 9, Simulation, braucht numpy und scipy). Vergleich beider Lean-Dateien: `code/pr-324/Compare.lean.txt` als `.lean`, Aufruf `lake env lean --run Compare.lean ChallengeWaningSIRS SolutionWaningSIRS NAMEN`.

## 8. Nachlese der Änderungen, Stand `96e6578`

27.12.2026, dieselbe Sitzung. Gelesen ist jede Änderung gegenüber `c0108e9` im Ordner des Eintrags und in den beiden Lean-Dateien, englisch und deutsch.

**Alle zehn Befunde sind eingearbeitet. Titel und Abstract können Justus vorgelegt werden, am besten nach der ersten Änderung unten.** Beide Punkte sind reine Wortwahl.

| Geprüft | Ergebnis |
|---|---|
| Lean-Dateien | nur Kommentare geändert, der Code ist gleich. Neu gebaut ohne Fehler, 101 Deklarationen ohne Unterschied, nur die drei üblichen Axiome |
| Abstract, Punkt 1 und 2 | **richtig**, keine Bedingung fehlt mehr |
| `description` in den Metadaten | gleich dem englischen Abstract, 3147 Zeichen |
| Deutsche Fassung und Lesefassung | sagen dasselbe wie die englische. Die Lesefassung in der Ablage weicht nur in einem Link ab |
| Neue Angaben zu den Prüfungen, auch zu dieser Gegenlese | **stimmen** |
| Beispiel mit 133 %, 8,5 und 5,8 Monaten, Bild 2 | **richtig** |

**Zwei Vorschläge:**

1. **Abstract, Punkt 2, englisch:** „keep … the mean infectiousness“ klingt nach einer einzigen Zahl. Gemeint ist der Verlauf, so steht es auch auf Deutsch. Besser: „keep R0, **the mean infectiousness at every time after the infection**, the past infections and the mean time of protection“.
2. **Unter 71 %, EXPLAINER und Kurzfassung:** „with other courses of infectivity“ und „Bei anderen Verläufen“ lesen sich, als pendle es sich dann immer ein. Das geht auf meinen Vorschlag in Befund 5 zurück und war dort ungenau: In `results/calc.txt` gibt es bei Form 30 und einem einfachen, nicht eigens gebauten Verlauf anhaltende Schwingungen. Besser: „with **some** other courses of infectivity“ und „Bei **manchen** anderen Verläufen“.

Offen bleibt, was in Abschnitt 6 steht.

## 9. Nachlese zur festen Verzögerung und zu den neuen Literaturangaben, Stand `9f0454e`

27.12.2026, dieselbe Sitzung. Gelesen ist jede Änderung gegenüber `96e6578` im Ordner des Eintrags, in den beiden Lean-Dateien und im Comparator. Verglichen mit `Statement.lean` und `AnySize.lean` (`lean/SIRS/InfectionDelay/`), beiden Prüfberichten zur Aussage und den beiden Literaturberichten vom 27.12.
**Nicht geprüft:** der Beweis zu `delay_*` (dafür läuft eine eigene Prüfung) und das Original von Enatsu, Nakata und Muroya, das kenne ich nur aus den Berichten.

**Der Titel ist vorlagereif. Der Abstract ist es nach drei Änderungen (A1 bis A3).** Die fünf Lean-Sätze sind ohne Befund. Keine Aussage im Text geht über Lean hinaus.

### Lean

| Geprüft | Ergebnis |
|---|---|
| Sagen die fünf Sätze dasselbe wie die Bibliothek? | **ja, in beide Richtungen in Lean bewiesen.** Von der Bibliothek zum Eintrag: `SolutionWaningSIRS.lean`. Zurück: `code/eintrag-sirs-einpendeln/DelayEquiv.lean.txt`, dabei folgt jede Aussage der Bibliothek allein aus der des Eintrags |
| Unterschied bei `delay_both_fail_example` | Die Bibliothek nennt zusätzlich einen Start mit S, I, R > 0. Den gibt es immer, es fehlt also nichts |
| `delay_both_conditions_fail` steckt in `delay_globally_stable`, δ > 0 folgt | **stimmt**, in Lean bewiesen (`four_of_three`) |
| Kommentare, Kopftext, „What is not said“ | **stimmen** |
| Bau, Vergleich, Axiome | gebaut ohne Fehler, 140 Deklarationen ohne Unterschied, nur die drei üblichen Axiome, `leanchecker` und `source_check` ohne Meldung |
| Namen | dieselben 26 in Challenge, Comparator, Metadaten und EXPLAINER |

### Vor der Vorlage im Abstract zu ändern

**A1. „says nothing about distributed delays“ passt nicht zum Rest von Punkt 1.** Dort steht, dass der Zeitpunkt der Ansteckungsfähigkeit keine Rolle spielt. Für Leser vom Fach ist das eine verteilte Verzögerung. Auch „other laws of infection“ ist zu weit: Der Satz zur Vorsicht umfasst schon andere G bei fester Verzögerung, solange die Bevölkerung die Größe B/μ hat (von Hand umgerechnet, dazu `delay_renewal.py`). Gemeint ist: **Dieser Satz** deckt das allgemeine Modell **der Arbeit** nicht ab.

**A2. Die Arbeit ist nicht eindeutig, und der Satz ist für sich kaum verständlich.** Dieselben drei Autoren haben 2012 zwei Arbeiten dazu, beide stehen in den Quellen. Außerdem sind „saturation“ und „globally asymptotically stable“ nirgends erklärt, anders als alles andere im Abstract. Vorschlag für A1 und A2 zusammen, statt des Satzes „The equilibrium with infection is also …“:

> We also treat a known model with a fixed delay and saturation (many infectious people have less than a proportional effect), system (6.1) of Enatsu, Nakata and Muroya (Acta Math. Sci. 2012). For every delay and every positive rate of losing protection its equilibrium with infection is globally asymptotically stable: every start with infection leads to it, and courses that start near it stay near it. This includes the case left open there for this system, but not the paper's general model with distributed delays and other laws of infection.

> Wir behandeln auch ein bekanntes Modell mit fester Verzögerung und Sättigung (viele Ansteckende wirken weniger als proportional), System (6.1) von Enatsu, Nakata und Muroya (Acta Math. Sci. 2012). Für jede Verzögerung und jede positive Rate des Schutzverlusts ist sein Gleichgewicht mit Infektion global asymptotisch stabil: Jeder Start mit Infektion führt dorthin, und Verläufe, die nahe daran starten, bleiben nahe. Das schließt den dort für dieses System offengelassenen Fall ein, nicht aber das allgemeine Modell der Arbeit mit verteilten Verzögerungen und anderen Ansteckungsgesetzen.

**A3. „Known before“ ist unvollständig.** Zwei Ergänzungen:

- Scarabel, Coldwell und Cassidy (2026) kommen unserer Hauptaussage nahe. Ihr Abstract sagt, dass die Form der Verteilung stark über die Stabilität entscheidet, auch bei gleichem R0 und gleicher mittlerer Dauer (arXiv-Fassung, von mir nachgelesen). Also: „numerical results for gamma distributions (Gonçalves, Abramson and Gomes 2011**; Scarabel, Coldwell and Cassidy 2026**)“, deutsch entsprechend.
- „Three related papers …“ zählt die ungelesenen Arbeiten zur festen Verzögerung nicht mit, die im EXPLAINER und in der Kurzfassung stehen. Danach einfügen: „**Some papers that may be relevant to the model with a fixed delay we have not read in full.**“ / „**Einige Arbeiten, die für das Modell mit fester Verzögerung wichtig sein könnten, haben wir nicht im Volltext gelesen.**“

### In den übrigen Texten zu ändern

1. **EXPLAINER, „Nothing follows for distributed delays or for other laws of infection.“** Wie A1: „This theorem does not cover the paper's general model with distributed delays and other laws of infection.“ **Kurzfassung**, Punkt unter „nicht schließen“, „… ist nichts bewiesen“: „Der Satz zur festen Verzögerung gilt nicht für das allgemeine Modell von Enatsu, Nakata und Muroya mit verteilten Verzögerungen (von Mensch zu Mensch verschieden) und anderen Ansteckungsgesetzen.“
2. **EXPLAINER und `formalization.yaml`, Enatsu und Nakata 2014, „local stability for all rates“.** Laut Literaturbericht gilt das nur, solange mehr Ansteckende nie weniger anstecken. Die Arbeit behandelt auch den anderen Fall, das sagt schon ihr Titel. Ergänzen: „as long as more infectious people never infect fewer“.
3. **EXPLAINER, Scarabel u. a.:** Auch hier die Aussage zur Form der Verteilung nennen, nicht nur das Nebeneinander von Gleichgewicht und Welle. In `formalization.yaml` steht sie schon.
4. **EXPLAINER, Überschrift „settles, for all rates“:** besser „for every positive rate of losing protection“. δ = 0 ist nicht enthalten (Kleinigkeit).

### Ohne Befund

| Geprüft | Ergebnis |
|---|---|
| Enatsu, Nakata und Muroya gegen Abschnitt 5 des zweiten Prüfberichts | **alles Erlaubte eingehalten.** R0 > 1, δ > 0, jeder Start mit Infektion und „für dieses System“ stehen da. Nichts von erster Antwort, nichts vom Zahlenbeispiel des Originals als offenem Fall, nichts zu den beiden allgemeineren Arbeiten |
| Zahlen im EXPLAINER | **richtig nachgerechnet:** R0 = 257,7, Grenzen 0,0445 und 0,0044, δ = 0,03 dazwischen |
| „With one fixed delay the two places coincide“ | **richtig** |
| „In Lean“, `related_formalizations` | gleich dem Vorschlag im Literaturbericht, die Lücken sind genannt |
| Scarabel u. a.: stabiles Gleichgewicht neben stabiler Welle, numerisch | **richtig** |
| Neue Quellen | Titel, Autoren, Band und Seiten der acht DOIs stimmen mit Crossref überein |
| `description` | gleich dem englischen Abstract, 3550 Zeichen |
| Übersetzung | sagt dasselbe wie die englische Fassung |
| Kurzfassung für einen Arzt ohne Mathematik | **verständlich**, Sättigung und „global asymptotisch stabil“ sind dort erklärt. Der deutsche Abstract wird es an dieser Stelle erst mit A2 |

### Offen vor dem Einreichen

Die Prüfung des Beweises zu `delay_*`. Bis dahin bleiben die Stellen „OFFEN“ und „OPEN“ stehen, und die Sätze gelten als behauptet. Dazu der volle Lauf auf GitHub samt Comparator und die Wiederholung der Suche in fremden Lean-Repos.

**Nachrechnen:** `DelayEquiv.lean.txt` als `.lean` in `lean/` mit `lake env lean`, Ausgabe `results/delay_equiv.txt`. `delay_bounds.py` und `delay_renewal.py` ohne Argumente, Ausgabe `results/delay.txt`. `delay_renewal.py` rechnet mit Gleitkommazahlen und ist nur ein Hinweis.

## 10. Nachlese der Änderungen, Stand `eff5058` (PR 417)

27.12.2026, dieselbe Sitzung. Gelesen ist jede Änderung gegenüber `9f0454e` im Ordner des Eintrags, dazu der Vergleich des PRs mit `main`.

**Titel und Abstract sind vorlagereif. Alle Befunde aus Abschnitt 9 sind richtig umgesetzt.** Es bleiben zwei Kleinigkeiten außerhalb des Abstracts:

1. **`formalization.yaml`, Kommentar in Zeile 2:** „and no session has reviewed this entry“ stimmt nicht mehr und widerspricht dem Teil `review`. Den Halbsatz streichen.
2. **EXPLAINER, Scarabel u. a.:** „the same mean durations“ muss „the same mean **duration**“ heißen, es geht um eine einzige Dauer.

| Geprüft | Ergebnis |
|---|---|
| A1 bis A3 im Abstract, englisch und deutsch | **wörtlich übernommen** |
| Neue Sätze zu Scarabel, Coldwell und Cassidy, EXPLAINER und Kurzfassung | **richtig** gegen die arXiv-Fassung, bis auf Punkt 2 |
| Abstract in `formalization.yaml`, `KURZFASSUNG.md` und Lesefassung | **wortgleich**, 3855 Zeichen. Die Lesefassung weicht nur in einem Link ab |
| `review`: Prüfberichte zur festen Verzögerung | **stimmen.** Der Beweis ist laut `schutzverlauf-verzoegerung-lean/BERICHT.md` bestanden, von einer Sitzung, die weder Verfasser noch Leser der Aussage war |
| CHECKLISTE | **stimmt.** Alle genannten Berichte gibt es, die Prüfsummen der acht Lean-Dateien passen zum Prüfbericht, soweit sie dort stehen |
| Lean-Dateien des Eintrags, `lean/SIRS/`, Prüfskripte | gleich dem Stand `9f0454e`, Abschnitt 9 gilt also weiter |
| Eintrag zur Altersstruktur | **unberührt**, gleich dem eingereichten Commit `dcd99fe` und `main`: Texte, Lean-Dateien, Comparator, `lean/SIRS/AgeStructure/`, Lean- und Mathlib-Version. In den gemeinsamen Dateien (`lakefile.toml`, `SIRS.lean`, Skripte, `lean/README.md`) kommt nur das fünfte Paar dazu, keine Prüfung fällt weg |

Offen: der volle Lauf samt Comparator lief beim Lesen noch.

## 11. Nachlese zu gemischtem Schutz, Krankheitstoten und Schutz in zwei Schritten, Stand `74a50b6` (PR 417)

2.1.2027, Claude Opus 5.6 (KI), dieselbe Sitzung, an Aussagen, Beweisen und Texten nicht beteiligt. Gelesen ist jede Änderung gegenüber `7c3dc32` im Ordner des Eintrags, in `ChallengeWaningSIRS.lean`, `SolutionWaningSIRS.lean`, `comparator-waning-sirs.json` und `lean/README.md`. Dazu der noch nicht gepushte Nachtrag `gesammelt-nach-74a50b6.patch` (sha256 `16c508bc2576bc53ed6a4ed3a1c0aedf9f7403df8f868717ac252d4d05fbe2dc`, drei Textstellen). Entwürfe hatte ich vorab dreimal gelesen, diese Befunde sind eingearbeitet.

### Urteil

**Die Lean-Dateien sind ohne Befund. Titel und Abstract sind vorlagereif.** Drei Kleinigkeiten betreffen andere Texte und ändern an keiner Aussage etwas.

1. **EXPLAINER, Abschnitt zu den KI-Modellen:** Bei den Lesungen der Aussagen vor dem Beweis fehlt die zum Schutz in zwei Schritten (`schutzverlauf-zwei-schritte-lean-aussage/BERICHT.md`). In `formalization.yaml` steht sie.
2. **`verallgemeinerung/schutzverlauf-mischungen-alle-lean/BEWEIS.md`:** Dort steht noch „behauptet, bis auch der volle GitHub-Lauf grün ist“. Der Lauf zu PR 452 ist grün, gemergt als `0de250c`. Der EXPLAINER verlinkt die Datei.
3. **Die drei Stellen im Nachtrag** sind richtig und sollten hinein. Ohne ihn zeigt „follows that one“ bei der festen Verzögerung auf den falschen Beweis.

### Was die sechs neuen Sätze sagen

Alle für R0 > 1, soweit nichts anderes dasteht.

- **`mixed_exactly_one_course`, `mixed_exactly_one_level`, `mixed_settles`:** eine Bevölkerung. Nach einer ersten Phase mit Rate c wird bei jeder Ansteckung neu gezogen, welche von endlich vielen Schutzarten folgt. Jede endet mit konstanter Rate γ_i ≥ 0. Zu jeder zulässigen Vergangenheit gibt es genau einen Verlauf (ohne Bedingung an R0), es gibt genau ein Gleichgewicht mit Infektion, und jeder Verlauf mit Infektion in der Vergangenheit läuft dorthin. Keine Schranke an R0 und keine Bedingung an Zahl, Länge oder Häufigkeit der Arten.
- **Lebenslanger Schutz und Krankheitstote** sind Arten mit γ_i = 0 und verlangen natürliche Todesfälle, m > 0. Die Zahl der Geburten ist konstant, angesteckt wird nach Anzahl.
- **`mixed_ordinary_equations`:** Der Verlauf erfüllt die üblichen Differentialgleichungen, für jedes R0.
- **`mixed_example`:** Ein Zahlenbeispiel ist zulässig, und zu jedem R0 > 1 gibt es dort einen Ansteckungsverlauf und eine Vergangenheit, die alle Voraussetzungen erfüllen. Der Hauptsatz ist also nicht leer.
- **`partial_protection_settles`:** eine geschlossene Bevölkerung, erst voller, dann teilweiser Schutz mit fester Empfänglichkeit 0 < σ < 1, ansteckend nur bei vollem Schutz. Genau ein Gleichgewicht, genau ein Verlauf, jeder Verlauf mit Infektion läuft ins Gleichgewicht.

### Lean, am Commit `74a50b6` gebaut

| Geprüft | Ergebnis |
|---|---|
| Bau von Challenge und Solution | **ohne Fehler**, Lücken nur in Challenge, wie vorgesehen |
| Eigener Vergleich (`Compare.lean`, Abschnitt 7) | 32 Sätze, **164 Deklarationen, kein Unterschied**. Die CHECKLISTE nennt 496, das ist eine andere Zählweise der Verfasser |
| Axiome | nur propext, Classical.choice, Quot.sound |
| `leanchecker SolutionWaningSIRS`, `source_check.py`, Kopfzeile `module` in jeder Lean-Datei | **in Ordnung** |
| **Gegenrichtung**, `code/eintrag-sirs-einpendeln/NewEquiv.lean.txt` und `OdeEquiv.lean.txt` | In Lean bewiesen: Aus den Sätzen des Eintrags folgen die Bibliotheksaussagen `ExactlyOneCourse`, `OneEquilibrium`, `SettlingAlways` und `OrdinaryEquations` zum gemischten Schutz und die drei zum Schutz in zwei Schritten, der Verlauf dort nur für R0 > 1. Der Eintrag ist also nicht schwächer als das Geprüfte, mit dieser einen Ausnahme |
| Beweise in der Bibliothek | **nicht erneut geprüft**, siehe `pr-435.md`, `schutzverlauf-mischungen-alle-lean.md`, `schutzverlauf-zwei-schritte-lean-beweis/BERICHT.md`. Die fünf Dateien zu `settlingAlways` haben die dort genannten Prüfsummen |
| Namen in Comparator, Challenge, `alignment`, EXPLAINER, CHECKLISTE | **gleich**, je 32 |

sha256: Challenge `575d1403c2e5c0e58bab5341f759c9f0ecd345c6191baa19e19fae456faf179e` (993 Zeilen), Solution `99721a910479a443a869e0a02b9282fd6b009d42e5ed445c4770cbbfe90c90a5`.

### Texte

| Geprüft | Ergebnis |
|---|---|
| Abstract gegen die Sätze, englisch und deutsch | **stimmt.** Alle Grenzen stehen da: feste Raten, eine Bevölkerung, jedes Mal neu gezogen, Geburten und Todesfälle für lebenslangen Schutz und Krankheitstote, bei zwei Schritten geschlossen und ansteckend nur bei vollem Schutz |
| Abstract in `formalization.yaml` und `KURZFASSUNG.md` | **wortgleich**, 5689 Zeichen |
| Neuheit | **wird nirgends behauptet.** Bei konstanter Ansteckungsfähigkeit nennt der Text den Satz zum gemischten Schutz ausdrücklich bekannt (Thieme und van den Driessche 1999, Theorem 3.1 und Corollary 3.2, an der Autorenfassung verglichen). Zum Schutz in zwei Schritten steht da, dass Thieme und Yang 2002 den Fall enthalten könnten und nur das Abstract gelesen ist |
| Wirklichkeitsnähere Ansteckungsverläufe | als **gerechnet, nicht bewiesen** gekennzeichnet, nicht im Abstract. Die Zahlen stimmen mit dem Bericht überein |
| Beweisidee zum gemischten Schutz, mit Nachtrag | **richtig beschrieben.** Die erste der drei Ungleichungen ist `pointwise`, die zweite `later_bound`, die dritte `div_mean_le` mit der Energie. Dass die letzten beiden „nur begrenzt viel ausgeben lassen“, ist für Laien vereinfacht, aber zutreffend. Die festen Raten braucht man dort |
| Kemppainen und Zacher, Feng und Li | Abschnitt 2.2 und Lemma 2.1, 2.2 **nachgelesen**, richtig wiedergegeben. Die Herleitung selbst steht in `pr-450.md` |
| Netze, unendlich viele Arten, zwei Schritte im Netz | überall als **nicht Teil des Eintrags** gekennzeichnet |
| Stand der Suche vom 1.1.2027 und das Malaria-Modell | stimmt mit dem Literaturbericht, `pr-450.md` und `palomar-netzsatz/formalization.yaml` überein. Den fremden Pull Request habe ich nicht geöffnet |
| Links und genannte Dateien | **alle vorhanden** im Stand `74a50b6`, keine offene Markierung |
| `lean/README.md`, `SIRS.lean`, Prüfskripte | In den gemeinsamen Dateien kommt nur der Eintrag dazu, `main` ist enthalten, keine Prüfung fällt weg |

### Offen

- Der volle GitHub-Lauf mit `lake comparator` lief beim Lesen noch. Im Container läuft der Comparator nicht.
- Titel und Abstract brauchen Justus' Freigabe. Ein Modell einer anderen Familie und ein Mathematiker haben den neuen Teil nicht gelesen.
- Dieser Abschnitt gilt für `74a50b6` mit dem genannten Nachtrag. Ändert sich mehr, ist der Unterschied noch einmal zu lesen.

### Nachtrag: Stand `d50d6ce` (PR 417)

2.1.2027, dieselbe Sitzung. Gelesen ist jede Änderung gegenüber `74a50b6`. **Das Urteil gilt auch für `d50d6ce3ce337ef1557a0243dd1dc5077b83b8de`, kein Befund ist offen.**

- Außer diesem Bericht und seinen Gegenproben sind nur drei Dateien geändert: `EXPLAINER.md`, `lean/README.md` und `verallgemeinerung/schutzverlauf-mischungen-alle-lean/BEWEIS.md`.
- Die Befunde 1 bis 3 sind richtig umgesetzt. Der Link auf die Lesung der Aussage zum Schutz in zwei Schritten führt zum richtigen Bericht, die Statuszeile nennt PR 452 und `0de250c`.
- Lean-Dateien, `formalization.yaml`, `KURZFASSUNG.md`, Titel und Abstract sind unverändert. Neu gebaut habe ich deshalb nicht.
- `gesammelt-nach-74a50b6.patch` enthält inzwischen auch Befund 1 und hat eine andere Prüfsumme als oben. Maßgeblich ist der Commit.

Offen bleiben der volle GitHub-Lauf zu diesem Commit und die Freigabe durch Justus.
