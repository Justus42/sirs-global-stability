# Prüfung des Palomar-Eintrags zum Netzsatz mit Todesfällen (zweite Fassung)

24. und 25.12.2026, Prüfer: Claude Opus 5.6 (KI), eigene Sitzung, am Entwurf und am Beweis nicht beteiligt. Gelesen in zwölf Runden, zuletzt **Commit d1e5089897b3d0de6fb53a4c8ed20327df129629** (Pull Request 254). Die Teile 1 bis 11 betreffen frühere Fassungen mit der strengeren Bedingung an die Todesfälle der Immunen, die Teile 1 bis 10 außerdem nur die ersten drei Sätze. Für den jetzigen Stand gilt Teil 12.

sha256 dieses Stands: `ChallengeNetworkSAIRS.lean` `80fccb4ec9bfa6b64ce4cac1c0b845920351134e058d5069016b4833421318a0`, `SolutionNetworkSAIRS.lean` `7b2212f1aaf2b3ca649725af698c90b6e415f3a567c9adcaae85b947386d3fd0`, `EXPLAINER.md` `1d0b8e5e65e3b3076bb390949023af7dc9f0b30c1b5022d1985f36ae9d59b35f`, `formalization.yaml` `0b9f85ea812a9fc14c376914d2a0b3b2903acfcbf164231711d8b00537a3bc20`, `Muroya.lean.txt` `081ed6aa55ae63162b8739b847db309ee80c9b34669172ee00214b13cf92c63f`, `KURZFASSUNG.md` `1966149fd0dce670f4ca1bd86c4bb623ac32484676db33f6ba5efbfc820f1427`.

## Ergebnis

- **Aussage in Lean, Übersetzung auf die Bibliothek und die vier Vergleichsdateien: bestanden, kein Fehler gefunden.** Der Comparator lief zuletzt mit allen vier Sätzen an genau den Lean-Dateien, die der Eintrag an d1e5089 benutzt (Teil 12).
- **Texte: Alle Punkte, die vor der Einreichung zu ändern waren (F1 bis F4, N1 bis N3, A1, B1 bis B4, C1 bis C4, D1 bis D14, E1), sind behoben, auch die kleinen aus Teil 6 und 7.** Platzhalter gibt es keine mehr. Offen ist, was in `palomar-netzsatz/CHECKLISTE.md` steht.
- **Nicht geprüft:** der Hauptbeweis in der Bibliothek (dazu `pr-196.md`, Pull Request 198), der Beweis der schwächeren Bedingung (dazu `pr-252.md`), der Beweis des Gegenbeispiels in der Bibliothek (dazu `pr-232.md`), die fremden Beweise, die Simulationen, die meisten Volltexte.
- **Nach Protokoll, Abschnitt 4, fehlt noch** der grüne Lauf auf GitHub für den endgültigen Commit des Eintrags. Alles hier lief auf dem Rechner der Prüfsitzung.

Prüfer und Verfasser sind dasselbe KI-Modell und können denselben Fehler übersehen. Kein Mathematiker hat das gelesen.

Eigene Lean-Dateien der Prüfung (`Randfaelle.lean.txt`, `FremdeAussagen.lean.txt` und die erste Fassung von `Muroya.lean.txt`) und `comparator.log` liegen nicht im Repo, sondern im Projektordner unter `palomar-eintrag3/fassung-2-lesung/`. Dazu kommt `Bakeas.lean.txt` aus Teil 9 unter `palomar-eintrag3/fassung-2h-lesung/`. Die Lean-Datei zu Teil 11, `Fourth.lean.txt`, liegt unter `palomar-eintrag3/fassung-3-lesung/`. `FremdeAussagen.lean.txt` und `Bakeas.lean.txt` enthalten abgeschriebenen fremden Code und sollen dort bleiben.

## Teil 1: erste Lesung (Lean a6b56e8, Texte a095440)

### Urteil

| Punkt | Urteil |
|---|---|
| 1. Aussage in Lean gegen die Texte | **bestanden**, kein Fehler in den Definitionen oder Sätzen. Die Texte sagen an einer Stelle zu wenig (F1) |
| 2. Übersetzung auf den Hauptbeweis | **bestanden**, selbst gebaut, `lake comparator` mit drei Prüfkernen angenommen |
| 3. Drei Vergleichsdateien | **bestanden**. Beide fremden Netzaussagen habe ich aus dem Original neu abgeschrieben und in Lean hergeleitet |
| 4. Texte | **noch nicht einreichfertig**: vier Textfehler (F1 bis F4), keiner berührt den Beweis |

Das Urteil gilt für die Aussage und ihre Übersetzung. Den Hauptbeweis (`fatalTheorem`, `unconditionalTheorem`) habe ich nicht nachgeprüft. Lean hat ihn bei mir angenommen.

### Vor der Einreichung zu beheben (inzwischen behoben, siehe Teil 2 und 3)

**F1. Der offene Fall bei R0 ≤ 1 steht nicht als offen da.** Nicht bewiesen ist das Aussterben, wenn in einer Stadt ν > 0, mR > 0 und γ > 0 zusammentreffen. Der EXPLAINER sagt das im Abschnitt „The answer“ richtig. An den übrigen Stellen fehlt es:
- `ChallengeNetworkSAIRS.lean`, Absatz „Open“: nennt nur 1 < R0. Vorschlag, anzuhängen: „Also open: whether the infection always dies out for `R0 ≤ 1` if in some city the susceptible are vaccinated, the immune die from additional causes and immunity fades.“
- Abstract: „every solution converges to that state, and it is stable, unless in some city …“ liest sich, als wäre dort das Gegenteil bekannt. Vorschlag: „If R0 <= 1, there is no such equilibrium. Every solution converges to the state without infection, and it is stable; this is not proved if in some city the susceptible are vaccinated, the immune die from the disease and immunity fades.“ Dasselbe „unless“ steht im Challenge-Kommentar bei `extinction`.
- `formalization.yaml`, `status.scope`: nennt die Bedingung für R0 > 1, aber nicht die für R0 ≤ 1.
- EXPLAINER, „Where the theorem stops“: „the three cases named above“ lässt ihn ebenfalls aus.

**F2. Die Literaturtabelle zu Todesfällen in mehreren Gruppen ist unvollständig und dadurch irreführend.** Im EXPLAINER steht „With deaths from the disease we know these results“, und für mehrere Gruppen nur Li u. a. 2026, „R0 > 1 only without deaths“. Bekannt sind uns aber Muroya, Enatsu, Kuniya 2013 (10.1016/j.nonrwa.2012.11.005) und Muroya, Kuniya 2014 (10.1016/j.aml.2014.07.005): SIRS in Gruppen mit Todesfällen und nachlassender Immunität, global stabil für R0 > 1 unter Zusatzbedingungen. Beide stehen im Literaturbericht, Abschnitt 3, und in den Metadaten von Eintrag 1. Im EXPLAINER und in `formalization.yaml` dieses Eintrags fehlen sie ganz. Ergänzen, und die Einleitung der Tabelle auf „among others“ ändern. Ob unser Satz diese Arbeiten enthält (ein Stadium, ν = 0, also Bedingung (B)), ist naheliegend, aber von mir nicht nachgerechnet. Danach entscheiden, ob sie auch in den Abstract-Satz „Some older papers … may overlap with it in part“ gehören.

**F3. Doppelter Satz in `formalization.yaml`**, Eintrag sntntHb: „For one city with deaths only in the second stage …“ steht zweimal fast gleich hintereinander.

**F4. `KURZFASSUNG.md` behauptet zu viel.** Zu (A) heißt es „der bisherige Netzsatz, weiter ohne Bedingung an die Raten“. Die Grundannahmen kommen im ganzen Text nicht vor. Außerdem ist (A) nicht mehr nur der bisherige Satz, denn geimpfte Neugeborene sind neu dabei. Vorschlag: „ohne weitere Bedingung an die Raten“, und dazu ein Satz: „Vorausgesetzt ist immer: feste Raten; jeder kann vom ersten ins zweite Stadium kommen und es verlassen; in jeder Stadt werden Menschen wieder oder neu empfänglich; eine Stadt ohne Geburten hat keine Todesfälle; die Infektion kann von jeder Stadt in jede gelangen, auch über andere.“

**Bekannt, der Vollständigkeit halber.** Platzhalter bei `review` und bei Gemini/Dot. Pull Requests 196 und 197 müssen vorher auf `main` sein, sonst führen zwei Verweise ins Leere (`BEWEIS.md`, `2026-12-24_netz-todesfaelle.md`). Beim Zusammenführen mit dem heutigen `main` gibt es einen Konflikt, nur in `lean/README.md`.

### Vorschläge zu a095440

- **V1.** Abstract: „the formula printed there“ hat keinen Bezug, weil die Arbeit mehrere Absätze vorher genannt ist. Besser: „the result contains the theorems of the source (arXiv:2202.02993) …; its printed formula for R0 differs from ours in one index“.
- **V2.** Abstract: Die Todesrate der Immunen gilt auch für Geimpfte, die nie krank waren. „die from the disease“ passt für sie nicht. Vorschlag beim ersten Vorkommen: „and among the immune (recovered and vaccinated alike)“.
- **V3.** Challenge-Kommentar: „New here are …“ meint „gegenüber der Quelle“, kann aber als Neuheitsanspruch gelesen werden. Besser „Added here are …“.
- **V4.** `literatur/2026-12-24_lean-repos.md`, vom EXPLAINER verlinkt, sagt zu Ross-Macdonald „Als ganzer Satz ist er also kein Sonderfall“. Das stimmte für die alte Fassung. Dort einen datierten Nachtrag setzen.
- **V5.** Die „120 networks“ im EXPLAINER stehen im Prüfbericht `netzsatz-todesfaelle/gesamt-pruefung/BERICHT.md`, Abschnitt 6. Auf `main` und in den offenen Pull Requests 189, 191, 192, 195, 196 und 197 habe ich sie nicht gefunden. Bericht ins Repo aufnehmen und verlinken.
- **V6.** Lu und Lu 2018 hat einen Titel: „Global asymptotic stability for the SEIRS models with varying total population size“, Autoren Guichen Lu und Zheng-Yi Lu. Im Entwurf steht nur „a second paper“.
- **V7.** Aus dem Literaturbericht noch nicht übernommen: MSIRS in Gruppen 2014 (10.1186/1687-1847-2014-270, stabil unter „some conditions“), Nakata u. a. 2014 (SEIRS, eine Stadt) und die Quelle der Ross-Macdonald-Aufgabe (arXiv 2603.15201). Die übrigen Angaben zu Lu und Lu, Avram u. a., Essak/Boukanjime und sntntHb stimmen mit dem Bericht überein.
- **V8.** Abstract sagt nicht, in welcher Einheit gezählt wird. Ein Halbsatz genügt: „numbers are in units of the size without deaths from the disease“.
- **V9.** EXPLAINER, „Not contained“: Es fehlen Städte, in denen niemand das zweite Stadium verlässt (δ_I = μ = 0).
- **V10.** `formalization.yaml` gegen das verlinkte Schema: zwei Meldungen, `authors` und `responsible_maintainers` seien Text statt Name mit Feldern. Laut Projektnotiz hat Palomar diese Form bei der ersten Einreichung angenommen. Nur zur Kenntnis.
- **V11.** *(Zurückgezogen, siehe Teil 2, N2.)* `FremdeAussagen.lean.txt` aus dem Projektordner könnte neben die drei Vergleichsdateien gelegt werden, dann steht die Abschrift dem Original näher.

### Zu 1: Voraussetzungen und Randfälle einzeln

„Lean“ heißt: von mir in `Randfaelle.lean.txt` bewiesen, nur mit den drei üblichen Axiomen.

| Frage | Befund | Wie |
|---|---|---|
| Gleichungen gegen Kommentar, EXPLAINER und Quelle | stimmen. Mit p = 0 und ohne Todesfälle System (1) aus arXiv 2202.02993 | gelesen |
| Zustand ohne Infektion (`S₀`, `R₀`), auch bei μ = 0 | löst alle vier Gleichungen | Lean, `free` |
| Raten null | erlaubt für β_A oder β_I (nicht beide überall), δ_A, δ_I, γ, ν, μ, p und alle Todesraten. Nicht erlaubt: α = 0, δ_I = μ = 0, γ + μ(1 − p) = 0. So steht es im Abstract und im EXPLAINER, bis auf V9 | gelesen |
| Stadt ohne Geburten | Größe 1, keine Todesfälle, p ohne Wirkung, γ > 0 nötig. Erfüllbar | Lean, `ex_closed_R0_one` |
| R0 = 1 | gehört zu `extinction`, dort `≤`. Kommt vor | Lean, dasselbe Beispiel |
| Start ohne Ansteckende | `Fades`: läuft zum Zustand ohne Infektion. Das ist genau das Gegenstück zu `Attracts`. Auch I > 0 ohne ansteckendes zweites Stadium ist richtig eingeordnet | gelesen |
| R0 | Spektralradius von S₀·(β_A/a + β_I·α/(a·b)) mit den Verweildauern der ansteckenden Stadt j, Todesfälle eingerechnet. Die Einheiten der Städte ändern ihn nicht | nachgerechnet |
| Index gegen die Quelle | gedruckt ist dort μ_i der angesteckten Stadt, (6). Die Bemerkung im Entwurf stimmt | an arXiv v2 gelesen |
| (A), (B), (C) | `Covered` ist (A) oder (C) oder (B). Der Abstract nennt für (B) eine stärkere, einfachere Form. Sie folgt richtig aus den Verweildauern | Lean, `abstract_B` |
| Absatz „Open“ zu 1 < R0 | die drei Fälle sind genau das Gegenteil von `Covered`. Auch die Aussage zur Dauer stimmt | Lean, `not_covered`, `last_case` |
| „every solution converges to an equilibrium“ | folgt aus den drei Sätzen, wenn alle Städte `Covered` sind | Lean, `every_solution` |
| Erfüllbar mit R0 > 1? | ja: (B) mit Todesfällen in allen drei Klassen und geimpften Neugeborenen, (B) nur über die zweite Ungleichung, (C) mit allem. (B) und (C) gemischt: Ross-Macdonald | Lean, `ex_B`, `ex_B2`, `ex_C` |
| Ist die Bedingung eine echte Einschränkung? | ja, es gibt zulässige Raten mit R0 > 1 außerhalb | Lean, `ex_open` |
| Leer oder trivial wahr? | nein. Für n = 0 ist `Valid` erfüllt und R0 = 0, dann sagt nur `extinction` etwas, und das ist trivial. `convergence` erzwingt mindestens eine Stadt | Lean, `valid_zero`, `has_city` |
| Existenz | `solutions` sichert Lösungen für jeden zulässigen Start, Stabilität und Konvergenz sprechen also nicht über nichts | gelesen |

Aus der Quelle habe ich die Theoreme 4, 5, 6, 9, 10, 14, 15 und die offene Frage in arXiv v2 mit den Texten verglichen. Theorem 6 (R0 = 1) steht dort im Abschnitt ohne Impfung, wie der EXPLAINER sagt.

### Zu 2: Übersetzung

- `lake comparator` mit der Vergleichsdatei des Eintrags: „Your solution is okay!“. Prüfkerne Lean, nanoda und con-ron nehmen an. Gebaut in der Sandbox auf einem Stand ohne vorher gebaute eigene Dateien, Lean 4.37.1, rund 10 Minuten (`comparator.log`).
- Der Text der Definitionen und der drei Sätze ist in Challenge und Solution zeichengleich.
- Axiom-Prüfung des Repos über alle 140 hier gebauten Module: nur `propext`, `Classical.choice`, `Quot.sound`. In der Challenge gibt es Lücken nur in den drei Sätzen. `source_check` bestanden.
- Gelesen: Die Raten werden eins zu eins übergeben. Feld, zulässige Zustände, Ansteckende, Gleichgewicht, Stabilität und Konvergenz sind jeweils als gleichwertig bewiesen. `convergence` verbindet beide Hauptsätze über die Eindeutigkeit des Gleichgewichts. Keine Lücke gefunden.

**Nicht gelaufen:** das ganze `check.sh` mit den Negativkontrollen und den beiden anderen Einträgen.

### Zu 3: fremde Aussagen

| Datei | Original | Befund |
|---|---|---|
| `RossMacdonald.lean.txt` | Aussage: lefttosolve-bio, Pull Request 38 (7ba6c07). Beweisdatei: bigdog69-lab a679fb5 | Gleichungen, Raten, R0 und Starts stimmen. Unsere Fassung ist allgemeiner, auch Starts am Rand. **Die Originalaussage wörtlich in Lean hergeleitet** |
| `GuoLiShuai.lean.txt` | atlas-lean 93cf593, `exists_endemic_globallyStable` | stimmt mit b = (1 − p)Λ, d = dS + θ, c = dI + ε + γ. **Die Originalaussage in Lean hergeleitet**, mit R0 wie dort definiert. Einziger Unterschied: dort eine beliebige endliche nichtleere Indexmenge, hier `Fin n`, das ist nur Umbenennen |
| `EineStadt.lean.txt` | arXiv 2109.05122, System (1), Lemma 2, Vermutung 15 | stimmt, R0 ist die gedruckte Zahl. Die Starts reichen weiter als in der Vermutung |

Alle drei Dateien bauen, nur mit den drei üblichen Axiomen. Sie bauen auch, wenn man statt der Lösung nur die Challenge einbindet. Die Herleitung nutzt also wirklich nur die Aussagen des Eintrags.

Die Angaben zu den drei Beweisen für eine Stadt (Voraussetzungen, Starts, Commit-Daten in UTC, Bezug auf CaseyRDolan) stimmen mit den Originalen überein, ebenso die zu sntntHb (`SAIRSFAModel`) und zu Avram u. a. (Gleichung (2.15), Lemma 1, Bemerkung 8).

### Zu 4: Verständlichkeit

Der EXPLAINER ist für Laien gut lesbar. Fachwörter werden meist erklärt, und die Grenzen stehen deutlich da: gedämpfte Wellen, Dauer, Jahreszeiten, kein Rat zu Maßnahmen. Kein Text behauptet mehr, als bewiesen ist, außer F4. Der Abstract ist mit 689 Wörtern lang und dicht, aber genau. Der Absatz zu fremden Beweisen ist für Laien der schwerste.

### Was ich ausgeführt und was ich nur gelesen habe

**Ausgeführt:** Comparator, Axiom-Prüfung, `source_check`, Bau der drei Vergleichsdateien gegen Lösung und gegen Challenge, zwei eigene Lean-Dateien, Schemaprüfung der Metadaten, Abgleich der Commit-Daten über Git, Probe-Zusammenführung mit `main`.

**Nur gelesen:** Challenge, Solution, `Statement.lean` und `Main.lean` der Bibliothek, alle Texte beider Stände, den Literaturbericht, die genannten Stellen der beiden Arbeiten von Ottaviano u. a. und von Avram u. a., die fremden Aussagen.

**Nicht geprüft:** der Hauptbeweis; die fremden Lean-Beweise; die Zeitschriftenfassung von Ottaviano u. a.; die Volltexte von Essak/Boukanjime, Lu/Lu, Fan, Thieme, Muroya u. a.; eine eigene Literatursuche; die Simulationen.

**Grenze:** Verfasser und Prüfer sind dasselbe KI-Modell und können denselben Fehler übersehen.

## Teil 2: zweite Lesung (9de03f9 und Abschnitt „review“ aus c30c504)

### Urteil

- **F1 bis F4 aus Teil 1 sind behoben**, an allen genannten Stellen. V1, V2, V3, V6, V8 und V9 sind richtig umgesetzt. V7 bis auf zwei Kleinigkeiten (unten). V5 ist durch Streichen gelöst.
- **Lean:** In der Challenge ist nur der Kopfkommentar geändert, der Code ist gleich. Challenge und Solution bauen. Das Comparator-Ergebnis gilt weiter, neu ausgeführt habe ich ihn nicht.
- **Abstract, ganz gelesen:** Die mathematischen Aussagen stimmen mit Lean überein, auch der neue Satz zu R0 ≤ 1. Ein Halbsatz zur Literatur ist falsch (N1).
- **Beschreibung der beiden Prüfungen:** Die erste stimmt mit `pruefungen/pr-196.md` (Pull Request 198) überein. Bei der zweiten, meiner, fehlt eine Grenze (N3).

### Vor der Einreichung zu ändern (inzwischen geändert, siehe Teil 3)

**N1. Abstract, Muroya.** „… Muroya et al. (2013, 2014) …; and, not read by us in full, Fan et al. …“ besagt, Muroya hätten wir ganz gelesen. Die Arbeit von 2013 ist laut Metadaten und Literaturbericht nur in Teilen gelesen. Vorschlag: „Some older papers, most of which we have not read in full, may overlap with it in part: Muroya et al. (2013, 2014), with deaths and one stage, under extra conditions; Fan et al. (2018) and Thieme (1983) if the first stage is not infectious; and Essak and Boukanjime (2023) and Lu and Lu (2017, 2018) for one city.“

**N2. `FremdeAussagen.lean.txt` nicht ins Repo legen. Mein Vorschlag V11 war falsch.** Ich hatte die Lizenz nicht geprüft. Die Datei enthält wörtlich fremden Code. In lefttosolve-bio, woher die Ross-Macdonald-Aussage kommt, habe ich keine Lizenzdatei gefunden, auch keinen Hinweis im README. atlas-lean steht unter Apache 2.0 und verlangt Herkunfts- und Lizenzangaben, die in meiner Datei fehlen. Einfachste Lösung: Datei weglassen und im EXPLAINER ohne Link schreiben: „A further session of the AI model copied both statements anew from the originals and derived them from these files in Lean; that file is not included, because it contains code of others.“ Danach „Lean accepts these files“. Die drei eigenen Vergleichsdateien sind davon nicht betroffen, sie haben eigene Definitionen.

**N3. Metadaten, „Second review“.** Ergänzen: „It did not review the main proof in the library, the proofs of others or the simulations.“ Mein Bericht ist nirgends verlinkt. Er gehört wie der erste nach `pruefungen/`, sonst kann niemand die Angaben nachlesen. Der Link auf `pr-196.md` gilt erst, wenn Pull Request 198 auf `main` ist.

### Besser als jetzt möglich: Muroya u. a. sind enthalten

Der Entwurf sagt, das sei nicht geklärt. Ich habe es geklärt, in `Muroya.lean.txt`: eure Datei `RossMacdonald.lean.txt` mit einer zusätzlichen Todesrate der Immunen.

- **Modell:** S′ = b − μ₁S − S·Σβ I + δR, I′ = S·Σβ I − (μ₂ + γ)I, R′ = γI − (μ₃ + δ)R, mit μ₁ ≤ min(μ₂, μ₃).
- **In Lean bewiesen:** Unter den Grundannahmen beider Arbeiten folgt für R0 > 1 aus `NetworkSAIRS.convergence`: genau ein Gleichgewicht mit Infektion, stabil, und jeder Verlauf mit I > 0 in einer Gruppe läuft dorthin. **Die Zusatzbedingungen der Arbeiten braucht man nicht.** Nur die drei üblichen Axiome.
- **Nur von Hand:** Das R0 dort und unseres sind gleich (gleicher Spektralradius, die Faktoren stehen in anderer Reihenfolge).
- **Grenze:** Modell und Annahmen habe ich aus unseren Notizen übernommen (`literatur/2026-12-22_schneller-immunitaetsverlust.md` und `2026-12-23_netz-doppelt-und-impfung.md`), nicht aus den Arbeiten selbst. Vor einer Behauptung im Text sollte das jemand am Volltext abgleichen.

Danach könnte im EXPLAINER und in den Metadaten statt „We have not worked out …“ stehen: „For the model as we transcribed it, the theorem contains this case without the extra conditions.“ Der Abstract kann bleiben, wie er mit N1 ist.

### Vorschläge zu 9de03f9

- **Luo, Zhang, Teng, Zheng 2021** (10.1016/j.matcom.2020.11.002) fehlt in den Texten dieses Eintrags. Das hatte ich im ersten Bericht übersehen. Es ist ein Gruppenmodell mit Latenzzeit, Diffusion und nachlassender Immunität, und der Abstract nennt für R0 > 1 keine Bedingung. ChatGPT (Dot) berichtet aus dem Volltext, dass Satz 7 nur für dauerhafte Immunität gilt. Von uns nicht nachgelesen. In die obere Tabelle des EXPLAINER und in die Metadaten aufnehmen, im selben Wortlaut wie bei Eintrag 1. Ob es in den Abstract muss, hängt von der laufenden Klärung ab. Bestätigt sich Dots Angabe, dann nicht.
- **Tang, Teng, Jiang 2015** (10.11650/tjm.19.2015.4205) gehört in dieselbe Zeile wie Muroya: Gruppen, ein Stadium, drei Sterberaten, Zusatzbedingung.
- **Nakata u. a. 2014** steht in der Tabelle „With deaths from the disease“, die Zeile nennt aber keine Todesfälle, und unser Bericht belegt keine. In die obere Tabelle setzen. Titel laut Semantic Scholar: „Stability of epidemic models with waning immunity“.
- **MSIRS 2014:** Autoren Zhi-Gang Wang, Xiao-Ming Fan, Fu-Quan Jiang, Qiang Li. Titel: „Dynamics of deterministic and stochastic multi-group MSIRS epidemic models with varying total population size“.
- **Abstract, Einheit:** „in units of its size without such deaths“ ist richtig. „such“ steht aber weit weg von „deaths from the disease“. Klarer: „in units of its size without deaths from the disease“.
- **Abstract, fremde Beweise:** „Our result also contains … those on“ bezieht sich auf Beweise, gemeint sind Aussagen. Besser: „Our result also contains, after a change of variables, the statements on …“.

### Ausgeführt und gelesen

**Ausgeführt:** Vergleich aller Dateien des Ordners mit Bündel und Patch, Bau von Challenge und Solution, `Muroya.lean.txt`, Abgleich von sechs Literaturangaben über Semantic Scholar, Suche nach Lizenzdateien in den geholten Ständen der fremden Repos.

**Nur gelesen:** alle Änderungen, der ganze Abstract, `pruefungen/pr-196.md`.

**Nicht geprüft:** der Hauptbeweis und die Volltexte der Arbeiten.

## Teil 3: dritte Lesung (14b9a15)

Gelesen habe ich alle Änderungen gegenüber c30c504 und den Abstract noch einmal ganz.

- **N1 behoben:** „Some older papers, most not read by us in full“. Von den dort genannten Arbeiten ist nur Muroya und Kuniya 2014 ganz gelesen, das passt. Der Lesestand steht je Arbeit in den Metadaten und stimmt mit unseren Literaturnotizen überein.
- **N2 behoben:** Die Datei mit fremdem Code ist weg und kommt auch in der Commit-Geschichte dieses Stands nicht vor. Der EXPLAINER sagt, warum sie fehlt.
- **N3 behoben:** Die Grenze der zweiten Prüfung steht in den Metadaten. Der Link auf diesen Bericht folgt.
- **Muroya u. a.:** „seems to contain“ mit dem Zusatz, dass der Abgleich mit dem Volltext fehlt. Das ist nicht mehr, als belegt ist.
- **Luo u. a. 2021, Tang u. a. 2015, Nakata u. a. 2014, MSIRS 2014, Einheit im Abstract:** richtig übernommen. Die Angaben zu Luo stammen aus dem Bericht von ChatGPT (Dot) und sind so gekennzeichnet.
- Der Abstract (686 Wörter) ist in `formalization.yaml` und in der Vorlage zum Kopieren wortgleich. `lean/` ist gegenüber 9de03f9 unverändert.

Keine neuen Befunde.

## Teil 4: vierte Lesung, nur Muroya u. a. (cdd3e2e)

**Bestätigt, keine neuen Befunde.** Challenge und Solution sind unverändert.

- **`Muroya.both_papers` sagt, was im Text steht.** Die drei Gleichungen stehen dort mit den Buchstaben der Arbeiten. Angenommen wird nur: b, μ₁, γ > 0, δ ≥ 0, μ₁ ≤ μ₂, μ₁ ≤ μ₃, Netz unzerlegbar. Die Schwelle ist der Spektralradius von (S⁰_i β_ij / (μ₂_j + γ_j)) mit S⁰ = b/μ₁.
  - R0 ≤ 1: kein Gleichgewicht mit Infektion, der Zustand ohne Infektion ist stabil, jeder Verlauf ab Starts ≥ 0 läuft dorthin.
  - R0 > 1: genau ein Gleichgewicht mit Infektion, überall positiv, stabil, und jeder Verlauf mit I > 0 in einer Gruppe läuft dorthin. Die Zusatzbedingungen der Arbeiten kommen nicht vor.
- **Die Gleichheit der beiden R0 ist jetzt in Lean bewiesen** (`rates_R0`). In Teil 2 stand sie nur von Hand da.
- **Die Datei läuft bei mir durch**, ohne Fehler, Warnung oder `sorry`, nur mit den drei üblichen Axiomen. Benutzt werden vom Eintrag nur die Definitionen und die Sätze `extinction` und `convergence`.
- **Abstract:** „Our result contains those of Muroya et al. (2013, 2014) for one stage with deaths, without their extra conditions“ ist damit gedeckt. Metadaten und EXPLAINER sagen dasselbe und nennen die Einschränkung auf positive Genesungsraten und dass die automatischen Prüfungen die Datei nicht abdecken.

**Grenze:** Dass Modell, Annahmen und Schwelle so in den beiden Arbeiten stehen, hat eine andere Sitzung an den Volltexten abgeglichen. Ich habe ihren Abgleich gelesen, die Arbeiten selbst nicht. Der Abruf der freien Fassung von 2013 ist bei mir gescheitert.

## Teil 5: fünfte Lesung, neuer Titel und Abstract (dc3ca33)

Gelesen: Titel und Abstract ganz, dazu alle Änderungen seit cdd3e2e, die Rückmeldung von Gemini und der Bericht zum Volltext von Luo u. a. `lean/` ist unverändert.

**Mathematisch stimmt der Abstract mit `ChallengeNetworkSAIRS.lean` überein. Ein Satz ist missverständlich und sollte geändert werden.**

**A1, vor der Einreichung ändern (inzwischen geändert, siehe Teil 6).** „additional deaths: … among the immune (recovered or vaccinated), e.g. from late effects“ kann man so lesen, als stürben Geimpfte an Spätfolgen der Impfung. Gemeint sind Spätfolgen der Infektion. Der EXPLAINER sagt es richtig. Vorschlag: „from the disease in both stages, and among the immune, e.g. from late effects of the infection (the model has one rate for recovered and vaccinated)“. Wird der Satz so ersetzt, ist dafür keine weitere Lesung nötig.

| Stelle | Befund |
|---|---|
| Einheiten, Stadt ohne Geburten | stimmt. Geburten und natürliche Todesfälle haben dieselbe Rate μ, ohne zusätzliche Todesfälle läuft die Größe gegen 1. `closed` und `Admissible` geben für μ = 0 keine Todesfälle und Größe 1 |
| „immunity fades or some newborn are not vaccinated“ | genau γ + μ(1 − p) > 0. Ohne Geburten gibt es keine Neugeborenen, dann bleibt γ > 0 |
| R0 ≤ 1, „both are unproved if …“ | bezieht sich auf Stabilität und Konvergenz. Dass es kein Gleichgewicht mit Infektion gibt, steht in einem eigenen Satz davor, wie in `extinction` |
| „additional deaths“ in (A), (B) und beim offenen Fall | stimmt mit `Covered` und `extinction` überein. „weaker inequalities suffice“ passt zu den zwei Ungleichungen |
| „We derived all these results from ours in Lean“ | stimmt für Vermutung 15 bei den genannten Raten, Ross-Macdonald, Guo/Li/Shuai und Muroya u. a. Die Aussagen von 0thomas und bigdog69-lab sind Sonderfälle der hergeleiteten Vermutung 15, nicht einzeln abgeschrieben |
| „without sorry and with standard axioms only“, letzter Satz | stimmt für die Beweise. Die drei absichtlichen Lücken der Challenge stehen in den Metadaten |
| „interior starts under somewhat stronger conditions“ | stimmt mit der Tabelle im EXPLAINER überein: μ > 0 bei bigdog69-lab, δ_A + δ_I + ν > 0 bei 0thomas |
| Formelnummern (6), (9), (10), Lemma 2 | stimmen mit arXiv v2 überein |
| Luo u. a. in Metadaten und EXPLAINER | stimmt mit dem Bericht zum Volltext überein. Die Übertragung in unser Modell (d1 = μ, übrige Raten als zusätzliche Todesfälle, keine Impfung, γ > 0, also Bedingung (B)) habe ich von Hand nachvollzogen. Die Arbeit selbst habe ich nicht gelesen |
| Gemini unter `review` | stimmt mit der Rückmeldung überein: nur Titel und Abstract, geänderter Wortlaut nicht gelesen |

**Vorschlag:** Im EXPLAINER steht Luo u. a. in der Tabelle ohne Todesfälle. Das Modell dort hat vier Sterberaten, also gehört die Zeile eher in die Tabelle „With deaths from the disease“, oder „different death rates“ wird ergänzt.

## Teil 6: sechste Lesung (be1a39e)

Gelesen: alle Änderungen seit dc3ca33. `lean/` ist unverändert, der Abstract (684 Wörter) in Metadaten und Vorlage wortgleich.

- **A1 behoben**, in kürzerer Form: „e.g. from late effects of the infection (one rate for recovered and vaccinated)“.
- Die übrigen Kürzungen ändern den Inhalt nicht. Luo u. a. hat im EXPLAINER jetzt „different death rates“.
- **Klein:** „CaseyRDolan to the same extent“ hat ohne „as here“ keinen Bezug. „as here“ wieder einsetzen.

## Teil 7: siebte Lesung, nach der Rückmeldung von ChatGPT (Dot) (2ad28e4)

Gelesen: alle Änderungen seit be1a39e, der Abstract (690 Wörter) noch einmal ganz, die Rückmeldung von Dot. In `lean/` ist nur ein Satz im Kopfkommentar der Challenge geändert, der Code ist gleich. Challenge und Solution bauen.

- „as here“ aus Teil 6 ist wieder eingesetzt.
- **Starts ohne jemanden, der noch anstecken kann:** stimmt mit `Fades` in `convergence` überein, ohne Bedingung an die Städte.
- **Verlassen des zweiten Stadiums „by recovery or natural death“:** genau δI + μ > 0. „reach“ ist α > 0.
- **EXPLAINER, KURZFASSUNG, Challenge-Kommentar:** sagen dasselbe.
- **Luo u. a., Theorem 5:** Der Zusatz zu den Starts entspricht S ≤ S0 im Bericht zum Volltext.
- **`review`, Dot:** stimmt mit der Rückmeldung überein. Titel und Abstract, verglichen mit `FatalNetwork/Statement.lean`, kein Lean-Lauf.
- **Klein:** Im Satz zu Muroya u. a. „under extra conditions not needed here“ schreiben. Ohne „extra“ klingt es, als brauchten wir auch deren Grundannahmen nicht.

## Teil 8: achte Lesung (Pull Request 164, f828a82)

**Bestätigt, keine neuen Befunde.** Verglichen habe ich den hochgeladenen Stand mit dem gelesenen Stand 2ad28e4.

- **Lean:** Challenge, Solution, Comparator-Datei, der Ordner `lean/SIRS` und die Versionen von Lean und Mathlib sind gleich. Challenge und Solution bauen, `source_check` ist bestanden, jede `.lean`-Datei hat die Kopfzeile `module`.
- **Abstract:** geändert sind nur zwei Stellen. „extra“ ist wieder eingesetzt. (C) heißt jetzt „lifelong immunity“, das ist dasselbe wie vorher, nämlich γ = 0.
- **Verweise:** Alle Links aus dem EXPLAINER auf Dateien im Repo führen zu vorhandenen Dateien.
- **Zusammenführung mit `main`:** Die Dateien von Eintrag 1 sind gegenüber `main` nicht verändert.
- **Prüfskripte:** Die Änderungen nehmen den dritten Eintrag in alle Schritte auf, mit eigenen Negativkontrollen. Eine Abschwächung habe ich nicht gefunden. Im Ablauf auf GitHub ist nur die Zeitgrenze von 45 auf 75 Minuten erhöht.

**Nicht gelaufen:** der Comparator an genau diesem Commit (zuletzt an a6b56e8 mit demselben Code) und das ganze `check.sh`. Beides macht der Lauf auf GitHub, er war bei Abgabe noch nicht fertig.

## Teil 9: neunte Lesung (Pull Request 164, 7b69706)

**Bestätigt, keine offenen Befunde.** Anlass waren zwei weitere fremde Lean-Beweise zum Malaria-Modell Ross-Macdonald (`literatur/2026-12-24_lean-repos.md`, Abschnitt 6, Pull Request 210). Gelesen: alle Änderungen seit f828a82. Der fremde Code wurde gelesen, nicht übersetzt, seine Beweise sind nicht geprüft.

- **B1 (behoben).** Abstract, EXPLAINER, KURZFASSUNG und Kopfkommentar der Challenge nannten Städte ohne (A), (B) und (C) „open“, zum Teil mit „neither a proof nor a counterexample“. Bakeas gibt aber für einen solchen Fall einen Lean-Beweis an: niemand genest, die Immunität lässt nach, Menschen sterben an der Krankheit. Jetzt steht überall „nicht bewiesen“ statt „offen“, und der fremde Sonderfall ist als ungeprüft genannt. Das Abstract verweist auf ihn nur durch den Zusatz „if people recover and immunity fades“.
- **Konten und Daten:** mit den Commits verglichen. wzwzwz9394 `d8d4c93` 11.12.2026, 22:17 Uhr UTC; bigdog69-lab `a679fb5` 16.12., 05:38 Uhr UTC; Bakeas `c357a80` 17.12., 23:41 Uhr UTC. Die Daten setzen die Autoren selbst.
- **wzwzwz9394:** dieselbe Aussage wie bei bigdog69-lab. Beide Dateien beziehen sich auf Pull Request 38 und verwenden dieselben Definitionen. Der Wortlaut der Aussage liegt nicht im Zweig, die Datei importiert ihn.
- **Bakeas, Genesung und Immunitätsverlust positiv:** Der Satz `statement_T2` ist für diesen Fall mit abgeschriebenen Definitionen in Lean aus `RossMacdonald.lean.txt` hergeleitet, mit den drei üblichen Axiomen.
- **Bakeas, nicht erfasster Fall:** In Lean bewiesen ist, dass `Rates.Covered` falsch ist, wenn δI = 0, γ > 0 und mI > 0 gilt.
- **„We read the statements“** stimmt auch für die zwei neuen Beweise.
- **Lean:** Der Code der Challenge ist ohne Kommentare gleich dem von f828a82, die Solution ist unverändert. Beide bauen, `source_check` ist bestanden (gelaufen an e6ac501, seitdem ist nur eine Zeile in `CHECKLISTE.md` geändert).
- **Abstract:** in Metadaten und Vorlage wortgleich.

**Nicht gelaufen:** der Comparator an diesem Commit und das ganze `check.sh`. Beides macht der Lauf auf GitHub, er war bei Abgabe noch nicht fertig.

## Teil 10: Stand mit drei Sätzen (Pull Request 226, d0b0017)

**Bestätigt, keine offenen Befunde.** Anlass war das Gegenbeispiel in `verallgemeinerung/todesfaelle-netz-luecken/SATZ.md`, 7b und 7c (Pull Request 219). „We know of no counterexample“ stimmte damit nicht mehr. Gelesen: alle Änderungen seit 7b69706 in `palomar-netzsatz/` und an der Challenge, in mehreren Zwischenständen. **Den Beweis in 7c und die Rechnung in 7b habe ich nicht geprüft**, das steht in `pr-219.md`.

- **Wiedergabe:** Betroffener Fall, 400 und 600 Städte, Existenz ohne genannte Raten, Beweis von Hand durch eine KI, Zahlenbeispiel nur Gleitkomma, unrealistische Raten, instabile Welle: Das stimmt mit `SATZ.md` und `pr-219.md` überein. Der Status dort bleibt „behauptet“, die Texte sagen „informal proof“ und „not in Lean“.
- **Kein Widerspruch zu Lean:** Sind γ, ν und mR in einer Stadt positiv, dann ist `Rates.Covered` falsch (in Lean bewiesen). Das trifft die 200 Städte M. Die Raten aus 7b und 7c erfüllen `Rates.Valid` (von Hand).
- **B2 (behoben).** Abstract: „Lean accepts the proofs without sorry“ galt nicht für den Handbeweis. Jetzt steht dort „except the informal one“.
- **B3 (behoben).** EXPLAINER: „we know one proof in a special case“ widersprach dem Handbeweis in Abschnitt 4 von `SATZ.md`. Jetzt „one formal proof by others“.
- **B4 (behoben).** EXPLAINER: Dauerwellen brauchen etwas außerhalb des Modells, der Annahmen „or“ der Bedingung, nicht „and“.
- **Eigener Fehler:** „For the other two cases we know no counterexample“ hatte ich zuerst als richtig bestätigt. Das war falsch, denn die drei nicht bewiesenen Fälle überschneiden sich. Gefunden hat es die Prüfsitzung zu Pull Request 219. Jetzt ist genau der Fall ausgenommen, in dem Impfung der Empfänglichen und zusätzliche Todesfälle unter Immunen in einer solchen Stadt zusammenkommen.
- **Lean:** Der Code der Challenge ist ohne Kommentare gleich dem von f828a82, die Solution ist unverändert. Beide bauen an d0b0017, `source_check` ist bestanden, jede `.lean`-Datei hat die Kopfzeile `module`.
- **Verweise:** Alle Links aus dem EXPLAINER auf Dateien im Repo führen zu vorhandenen Dateien.

**Nicht gelaufen:** der Comparator an diesem Commit und das ganze `check.sh`. Beides macht der Lauf auf GitHub, er war bei Abgabe noch nicht fertig.
**Nicht gelesen:** was seit 7b69706 außerhalb des Eintrags auf `main` dazukam, auch die Änderungen an den Prüfskripten.

## Teil 11: das Gegenbeispiel als vierter Satz (Pull Request 241, c6455ef)

**Bestätigt, keine offenen Befunde.** Neu ist `NetworkSAIRS.not_every_solution_converges`: Es gibt ein Netz mit R0 > 1 und einen Verlauf mit Ansteckungsfähigen, der gegen keinen Zustand läuft. Der Satz ersetzt in den Texten den Hinweis auf den Handbeweis aus Teil 10. Gelesen und gebaut habe ich den Entwurf 7777df0, danach alle Änderungen bis c6455ef.

**Lean**
- **Alter Teil unverändert:** Ohne Kommentare ist der Code der Challenge aus d0b0017 der Anfang der neuen. Dazu kommt nur der vierte Satz.
- **Nicht leer:** Der Verlauf erfüllt die Gleichungen für alle t ≥ 0 und startet zulässig. Aus den Sätzen des Eintrags habe ich in Lean hergeleitet (`Fourth.lean.txt`): Mindestens eine Stadt des Netzes ist nicht `Covered`, und `convergence` wäre ohne diese Bedingung falsch.
- **Form:** „Jede Stadt ist `Covered` oder hat γ, ν, mR > 0“ reicht. Die Dreiergruppe schließt `Covered` aus (in Lean gezeigt, siehe Teil 10).
- **Übersetzung** aus `SIRS.FatalNetwork.Counterexample.counterexample`: Feld für Feld gelesen, richtig.
- **Bau an 7777df0:** Beide Dateien bauen, die Challenge hat genau vier `sorry`, einen je Satz. Der neue Satz braucht nur `propext`, `Classical.choice`, `Quot.sound`.
- **`lake comparator` an 7777df0** mit allen vier Namen: angenommen von con-ron, nanoda und dem Lean-Kern (15,5 Minuten auf dem Rechner der Prüfsitzung).
- **c6455ef gegen 7777df0:** In `lean/` sind nur fünf Dateien in `SIRS/TwoVariants/`, eine Zeile in `SIRS.lean` und eine in `lean/README.md` anders. Der Eintrag benutzt davon nichts, deshalb habe ich nicht neu gebaut. `source_check` ist an c6455ef bestanden, jede `.lean`-Datei hat die Kopfzeile `module`.

**Texte, alle vier Stellen behoben**
- **C1.** Abstract: „a network, with unrealistic rates, in which …“ klang, als stünden die Raten im Lean-Satz. Sie gehören nur zur Konstruktion dahinter. Jetzt steht dort „(the rates in our example are unrealistic)“.
- **C2.** EXPLAINER: Die Welle im Grenzmodell sei in Lean bewiesen. Dort steht aber nur eine Näherungswelle mit Fehlerschranken (`Certificate`). Jetzt so beschrieben, auch unter `alignment`.
- **C3.** EXPLAINER und `review`: Es klang, als hätten ChatGPT (Dot) und Gemini diese Fassung gelesen. Jetzt steht dabei, dass das vor dem vierten Satz war.
- **C4.** `review`: „Four errors in the texts“ stimmte nicht mehr. Jetzt ohne Zahl.

„Lean accepts the proofs without sorry“ gilt wieder ohne Ausnahme. 400 Städte und die Raten stehen nicht im Lean-Satz, so sagen es auch EXPLAINER und Kommentar. Das Abstract in `formalization.yaml` ist gleich dem Text in der Projektablage (`TITEL-UND-ABSTRACT.txt`). Alle Links aus dem EXPLAINER auf Dateien im Repo führen zu vorhandenen Dateien.

**Nicht geprüft:** der Beweis des Gegenbeispiels in der Bibliothek. Davon habe ich nur den Aufbau gelesen, die Prüfung steht in `pr-232.md`. **Nicht gelaufen:** das ganze `check.sh`, das macht der Lauf auf GitHub. Er war bei Abgabe noch nicht fertig.

## Teil 12: schwächere Bedingung an die Todesfälle der Immunen (Pull Request 254, d1e5089)

**Bestätigt, keine offenen Befunde.** In (B) und bei R0 ≤ 1 reicht jetzt (D): mR ≤ mA und mR ≤ mI. Bisher musste dort mR = 0 sein. Die zweite Ungleichung in (B) heißt jetzt δA(γ + mR) ≤ δA(δI + mI) + αδI. Der Abstract ist von 755 auf 454 Wörter gekürzt. Gelesen habe ich mehrere Entwürfe, dann eb08e5d und 80e2a42, zuletzt d1e5089. Der letzte Schritt ändert nur einen Satz in `formalization.yaml` und einen Haken in `CHECKLISTE.md`, keine Lean-Datei.

**Lean**
- **Übereinstimmung:** Jede Definition und Aussage der Challenge steht wörtlich in der Solution (ohne Kommentare verglichen). Geändert sind gegenüber Teil 11 nur `Covered`, die Voraussetzung in `extinction` und der vierte Satz.
- **Herleitung:** `extinction` und `convergence` folgen aus `unconditionalTheorem`, `widerExtinctionTheorem` und `widerFatalTheorem`. Die Zuordnung der Buchstaben ist die alte.
- **Bau:** `source_check` bestanden, beide Dateien bauen, die Challenge hat genau vier `sorry`. Alle vier Sätze brauchen nur `propext`, `Classical.choice`, `Quot.sound`.
- **`lake comparator`** mit allen vier Namen: angenommen von con-ron, nanoda und dem Lean-Kern. Er lief in der Prüfsitzung, bevor 80e2a42 hochgeladen war, mit denselben Dateien: Challenge, Solution, alle Bibliotheksdateien, von denen sie abhängen (zusammen 247), Toolchain, `lakefile.toml` und `lake-manifest.json` sind an 80e2a42 Byte für Byte gleich.
- **eb08e5d gegen 80e2a42:** In Challenge und Solution sind nur Kommentare anders. Die vier Vergleichsdateien habe ich an der Fassung von eb08e5d übersetzt, seitdem sind sie unverändert.
- **Alte Fälle enthalten:** Für mR = 0 gilt (D) immer, und die zweite Ungleichung ist dann die alte. Jede `Covered`-Stadt erfüllt auch die Voraussetzung von `extinction`.
- **Kommentar an `Covered`:** Die genannten hinreichenden Vergleiche stimmen. Die vier mit einer Rechnung dahinter habe ich in Lean nachgerechnet, δA = 0 ist unmittelbar klar.

**Befunde im Entwurf, alle behoben**
- **D1.** Abstract: „(D) cannot simply be dropped“ folgte nicht aus dem vierten Satz. Er ließ offen, ob in den Städten δI > 0 ist und eine Ungleichung gilt. Jetzt sagt er zusätzlich 0 < δI und δA = δI in jeder Stadt, damit gilt die erste Ungleichung überall. In `code/netzsatz-eintrag/OhneD.lean.txt` leite ich aus dem Satz her: Streicht man in `Covered` nur die beiden Vergleiche mR ≤ mA und mR ≤ mI, ist die Konvergenz falsch.
- **D2.** „Other cases are not proved here“ war falsch, solange „(weaker inequalities suffice)“ bei (B) fehlte. Der Zusatz steht wieder da.
- **D3.** Am Anfang klang der Vergleich der Sterberaten wie eine Zusatzbedingung für jede Stadt, und das Scheitern wie bei jedem Überschuss möglich. Bewiesen ist das Scheitern nur für mA = mI = 0. Neu gefasst.
- **D4.** „Contains their statements wholly or partly“ galt nicht für alle: Die Aussage von sntntHb über Eigenwerte folgt nicht aus unserer. Jetzt „most of their statements, some fully and others only in part“: sechs von acht ganz, Bakeas zum Teil, sntntHb nicht.
- **D5.** „There is none“ bei R0 ≤ 1 hatte keinen klaren Bezug. Ausgeschrieben.
- **D6.** Kommentar bei `Covered`: Das Beispiel zur zweiten Ungleichung stimmte nur, wenn beide Dauern ohne Todesfälle gezählt werden. Nach dem Gegenlesen durch ChatGPT (Dot) zählen Kommentar, Abstract, EXPLAINER und KURZFASSUNG einheitlich mit Todesfällen.
- **D7.** EXPLAINER: Die Umrechnung gibt Gleichungen derselben Form mit anderen Raten, nicht dieselben Gleichungen.
- **D8, D9.** Angaben zu den Prüfungen: Der Bericht zur Aussage war nicht genannt, und die Lücken aus dem Bericht von Antigravity waren zu milde wiedergegeben.
- **D10.** `lean/README.md` nannte noch `fatalTheorem` als Grundlage. Das hatte ich zuerst selbst übersehen.
- **D11.** „Published … earlier“ sagte nicht, dass die fremden Beweise vor unserem lagen. Jetzt wieder „before us“.
- **D12.** „From every other“ im Entwurf hätte bei einer einzigen Stadt nichts verlangt. Lean verlangt dort βA + βI > 0. Jetzt „every city from every city“.
- **D13.** Metadaten zu ChatGPT (Dot): „no counterexample“ für alle nicht bewiesenen Fälle war zu weit. Dot meinte Netze, in denen (D) in jeder Stadt gilt.
- **D14.** Zusammenfassung von Dots Bericht: zwei Schweregrade standen nicht bei Dot, und die Grenze zu den 400 Städten fehlte.

**Befund an 80e2a42, behoben in d1e5089**
- **E1.** `formalization.yaml`, Abschnitt `review`: Dort stand, Gemini 4 Neon habe zuletzt „four small changes of wording“ vorgeschlagen. Es waren vier Punkte. Drei betrafen den Wortlaut, einer war die Bitte, beim Gegenbeispiel „every city satisfies the rest of (B)“ am Lean-Satz zu prüfen. Das ist geschehen und stimmt (D1). Jetzt steht beides richtig da.

**Abstract:** in `formalization.yaml` wortgleich mit der Fassung, die laut Projektablage freigegeben ist (`TITEL-UND-ABSTRACT-FREIGEGEBEN.txt`). Die Zusammenfassungen von Dots Bericht und von `pr-252.md` stimmen mit den Originalen überein.

**Was der kurze Abstract weglässt**, steht in `formalization.yaml` oder im EXPLAINER: Namen und Links der fremden Beweise, einzelne ältere Arbeiten, Einheiten, Starts ohne Ansteckungsfähige, gedämpfte Wellen.

**Nicht geprüft:** der neue Beweis in der Bibliothek (`Shift.lean`, `WiderMain.lean`), dazu `pr-252.md`. Ich habe `WiderMain.lean` gelesen und keinen Fehler bemerkt, das ist aber keine Prüfung. Die Umrechnung habe ich von Hand und mit 200 000 Zufallsraten in Gleitkomma nachgerechnet, auch für δI = 0 und mR = mA oder mR = mI: Alle neuen Raten sind ≥ 0. Die letzte Suche in fremden Lean-Repos habe ich nicht wiederholt. **Nicht gelaufen:** das ganze `check.sh`, das macht GitHub. Der Lauf an d1e5089 war bei Abgabe noch nicht fertig.
