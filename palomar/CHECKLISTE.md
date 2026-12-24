# Checkliste für Palomar

Stand 23.12.2026, Claude Opus 5.6, fünfte Fassung: die acht bisherigen Sätze, im Lean-Code unverändert, dazu `threshold_any_deaths` (Hauptmodell mit beliebigen positiven Sterberaten).
Dazu kommt als zehnter Satz `not_every_solution_settles` (Gegenbeispiel ohne Bedingung an die Sterberaten).

**Noch nicht einreichen.** Alle zehn Sätze sind in Lean bewiesen und von anderen Sitzungen desselben Modells geprüft. Den neuen Satz hat auch ChatGPT (Dot) geprüft, ohne Lean-Lauf. Was fehlt, steht unter „Offen“.
Eine Ersatzfassung mit neun Sätzen und einem bloßen Hinweis auf das Gegenbeispiel ist der Commit `913ab45` in der Geschichte dieses Zweigs.

**Stand 24.12.2026 (Entscheidung von Justus):** Der Eintrag zu Vermutung 15 für eine Stadt ist zurückgezogen und wird nicht neu eingereicht. Dieser Eintrag wird zuerst eingereicht. Er steht für sich und setzt keinen anderen voraus. Der spätere Netzsatz mit zwei Infektionsstadien und Impfung liegt in der Bibliothek und gehört nicht dazu. Der früher eingefrorene Commit `f152cfa` gilt nicht mehr.
48, 54, 62 und 71 sind auf `main`. Prüfberichte: `pr-034`, `pr-037`, `pr-048`, `pr-054`, `pr-062`, `pr-071` und für diese Fassung `pr-036`.

Gelesen an der Quelle: [CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/c5f30d3/CONTRIBUTING.md) in der Fassung vom 22.12.2026.
Laut `pruefungen/pr-129.md` gilt inzwischen der Stand `47eb9e8`, für diesen Eintrag ohne Unterschied. Außerdem gelesen:
[How to submit](https://palomar-registry.org/how-to-submit), [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate), die Versionslisten in PalomarSubmission.
**Nichts wurde eingereicht, auch kein Testlauf.** Nicht gelesen: das Protokoll für Agenten auf `submit.palomar-registry.org`, die Seite ist von hier gesperrt.

## Die drei Fragen

1. **Modulsystem: ja, für jede `.lean`-Datei im ganzen Repo**, auch solche außerhalb von `lean/`. In `lean/` ist alles umgestellt. Die Belege in `pruefungen/code/` heißen jetzt `.lean.txt`, ihr Inhalt ist unverändert. `lake env lean` liest sie auch so.
2. **Lean-Version:** mindestens v4.35.0-rc2. Wir haben v4.37.1, das passt und liegt im Fenster, für das Palomar die Darstellung zusagt (v4.37.0, v4.37.1, v4.38.0-rc2).
   Das Fenster wandert, also vor der Einreichung noch einmal nachsehen. Mathlib v4.37.1 passt dazu.
3. **Unterordner `lean/`: erlaubt.** Er wird im Formular als Projektpfad angegeben. Mehrere registrierte Einträge von Justus liegen so.

## Gefordert, vorhanden, fehlt

| Gefordert | Stand |
|---|---|
| Öffentliches Repo, fester Commit | vorhanden |
| Genau eine Lizenzdatei im Hauptordner, gleich wie in den Metadaten | vorhanden, Apache-2.0 |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | vorhanden |
| Keine Submodule, kein Git LFS, keine Baudateien, höchstens 500 MiB | erfüllt |
| Höchstens 10.000 Zeilen je Lean-Datei | erfüllt |
| Kopfzeile `module` in jeder Lean-Datei | erfüllt |
| Aussagedatei, möglichst nur Mathlib, unter 300 Zeilen | `Challenge.lean`, nur Mathlib, 937 Zeilen, 45 KiB. Erlaubt sind 1.000 Zeilen und 100 KiB, **über den empfohlenen 300 Zeilen und 32 KiB, das gibt eine Warnung**, siehe unten |
| Beweisdatei mit denselben Aussagen | `Solution.lean` |
| `comparator.json` | vorhanden |
| `formalization.yaml` | ausgefüllt, keine offene Stelle |
| Nur die drei Standardaxiome | erfüllt |
| Klartext zu jeder Aussage, Grenzen, Verhältnis zu den Quellen | in `Challenge.lean` und `EXPLAINER.md` |
| Beweisidee, falls angegeben, muss zum Lean-Beweis passen | vorhanden, von einer anderen Sitzung gelesen (`pr-036`) |
| Ehrliche Angaben zu KI und Prüfung | vorhanden |
| Autor und Verantwortlicher sind Menschen | erfüllt, Justus mit ORCID in einem eigenen Feld. KI-Beiträge stehen unter `automation` und `review` |
| Neuheit nur mit guter Suche behaupten | Text sagt „unbekannt“. Luo u. a. 2021 ist seit dem 24.12.2026 im Volltext gelesen und abgegrenzt. MathSciNet und Google Scholar fehlen, ebenso die Volltexte von Fan u. a. 2018, Muroya u. a. 2015 und Yang u. a. 2017 |

## Aufbau der Aussagedatei

| Satz in `Challenge.lean` | Zeile | Inhalt | Quelle in `lean/SIRS/` |
|---|---|---|---|
| `threshold` | 299 | **Hauptsatz** | `Unified/` |
| `lyapunov` | 307 | Funktion V dazu | in `Solution.lean` aus `Unified/` hergeleitet, steht nur hier |
| `threshold_any_deaths` | 369 | Hauptmodell mit beliebigen positiven Sterberaten, bei R0 > 1 Konvergenz unter (Z) oder (B) je Stadt | `Unordered/` |
| `not_every_solution_settles` | 393 | Es gibt ein Netz mit positiven Sterberaten und R0 > 1, in dem ein Verlauf mit Infektion auf keinen Zustand zuläuft | `Unordered/Counterexample/` |
| `threshold_basic` | 485 | Gatti und Como in ihrer Form | Sonderfall, hergeleitet aus `Unified/` |
| `lyapunov_basic` | 492 | V mit ausdrücklichem Gewicht y* bei den Immunen, die Gewichte zwischen den Städten existieren nur | `Demography/`, Fall μ = 0 |
| `threshold_stages` | 637 | beliebig viele Infektionsstadien, gleiche Genesungsrate je Stadt | `Stages/` |
| `threshold_two_stages` | 769 | zwei Infektionsstadien | `TwoStage/` |
| `threshold_immune_stages` | 866 | zwei Immunstufen | `ImmuneStages/` |
| `three_stages_unstable` | 928 | Gegenbeispiel mit drei Stufen | `ImmuneStages/ThreeStages.lean` |

Entscheidungen, die Justus oder der Koordinator noch ändern können:

- **Geburten und Latenzzeit haben keinen eigenen Satz mehr.** Beide sind Sonderfälle (von `threshold` und `threshold_two_stages`) und im Text genannt.
- **Nur ein Gegenbeispiel statt zwei.** Die Modelle mit drei Immunstufen und mit drei Infektionsstadien, von denen nur das erste ansteckt, haben dieselben Gleichungen. Der Text erklärt beide Lesarten.
  Das zweite Beispiel (321/300) steht weiter in der Bibliothek.
- **`threshold` bleibt neben `threshold_any_deaths` stehen**, obwohl er ein Sonderfall ist. Er ist ohne technische Bedingungen lesbar, und fremde Modelle haben genau diese Aussage gelesen.
- **Länge:** Müsste gekürzt werden, dann zuerst `threshold_stages` (rund 140 Zeilen) oder das einfache Modell (rund 110 Zeilen).

## Sagt der Lean-Text dasselbe wie der Klartext?

Geantwortet habe ich, der Verfasser der Datei. Eine andere Sitzung hat die acht bisherigen Sätze gelesen, auch `lyapunov`, und in Lean nichts beanstandet (`pruefungen/pr-036.md`, Stand 220a109). Zeilen beziehen sich auf `Challenge.lean`.

| Frage | Antwort | Stelle |
|---|---|---|
| Ist R0 der Spektralradius der Next-Generation-Matrix? | **Ja**, über den komplexen Zahlen. Im einfachen Modell steht W_ij/γ_i wie bei Gatti und Como, das hat denselben Spektralradius. Im Gegenbeispiel mit einer Stadt ist es β/γ | 290, 461, 588, 760, 857, 916 |
| Darf die Ansteckungsmatrix unsymmetrisch sein? | **Ja.** Verlangt sind keine negativen Einträge und ein Weg von jeder Stadt zu jeder | 225, 421, 601, 719, 794 |
| Sind alle Raten je Stadt verschieden und unabhängig? | **Im Hauptsatz bis auf die genannten Ordnungen der Sterberaten**, in `threshold_any_deaths` ohne sie. Bei mehreren Stadien sind Geburten- und Sterberate gleich, bei beliebig vielen auch die Genesungsraten der Stadien einer Stadt | wie oben |
| Ist die Größe einer Stadt frei? | **Nur im Hauptsatz und in `threshold_any_deaths`.** Sonst sind es Anteile mit Summe 1 | 260 |
| Welcher Start zählt als „mit Infektion“ bei mehreren Stadien? | Jemand ist in einem Stadium, aus dem noch Ansteckungen möglich sind | 594, 735 |
| Fällt V streng? | **Ja**, zu jeder Zeit t > 0, solange das Gleichgewicht nicht erreicht ist | 179 |

## Hinweise für die Texte aus den Prüfberichten und der Literatur

- Bei beliebig vielen Stadien immer „gleiche Genesungsrate in allen Stadien einer Stadt“ mitnennen (Bericht zu 54). Erledigt.
- Beim Gegenbeispiel keine Aussage über Größe oder Dauer der Ausschläge (Berichte zu 48 und 62). Erledigt.
- **Neuheitsbericht (Pull Request 79) eingearbeitet:** Das Gegenbeispiel mit drei Stufen steht überall als formaler Beweis eines seit 1981 bekannten Ergebnisses. Für eine Stadt sind auch zwei Immunstufen bekannt. Für Netze steht „nicht gefunden“, nie „neu“.
- **Meine Folgerung, nicht im Literaturbericht:** Der Hauptsatz deckt den Fall f(S) = S bei Tang, Teng, Jiang 2015 ab, sofern δ > 0 ist. ChatGPT (Dot) hat das am 23.12. mit Umrechnung der Variablen bestätigt, mit den genannten Einschränkungen.

## Getestet am 22.12.2026, lokal

- Quelltextprüfung (`source_check.py`) mit den Regeln aus Pull Request 45 und 68: bestanden.
- Bau von `SIRS`, den Kontrollen, `Challenge` und `Solution`: bestanden.
- `scripts/check.sh compare`: bestanden, einschließlich seiner Kontrollen. Lean, `con-ron` und `nanoda` nehmen alle acht Sätze an (Stand vom 22.12.).
- `scripts/check.sh verify` (Axiome aller Module, Kernel-Nachprüfung, alle Kontrollen): bestanden, „ALL CHECKS PASSED“.
- GitHub-Prüfungen am Stand 220a109: beide bestanden. Seitdem sind nur Texte und Kommentare geändert. Ein Lauf bei Palomar wird nur von Justus ausgelöst.

**Fassung mit neun Sätzen, 23.12.2026, lokal:** Quelltextprüfung und Bau von `SIRS`, `Challenge` und `Solution` bestanden. `lake comparator` direkt aufgerufen: Lean, `con-ron` und `nanoda` nehmen alle neun Sätze an, nur mit den drei Standardaxiomen.
`check.sh compare` und `check.sh verify` mit ihren Kontrollen liefen lokal nicht, sie laufen auf GitHub.

**Fassung mit zehn Sätzen, 23.12.2026, lokal**, mit dem Stand `94bbdd1` aus Pull Request 146:

| Prüfung | Ergebnis | Zeit | Speicher, größter einzelner Prozess |
|---|---|---|---|
| Quelltextprüfung | bestanden | | |
| Bau von `Challenge` und `Solution`, eigene Dateien neu, Mathlib aus dem Speicher, vier Kerne | bestanden | rund 4 Minuten | 2,7 GiB, alles zusammen 10,4 GiB |
| `lake comparator` direkt aufgerufen: Lean, `con-ron` und `nanoda` | nehmen alle zehn Sätze an | rund 8 Minuten | 7,0 GiB (Ausgabe der Beweise) |
| Axiome von `not_every_solution_settles` | nur die drei üblichen | | |

`check.sh` mit seinen Kontrollen lief lokal nicht, das macht GitHub.

**Grenzen von Palomar mit dem Zahlenteil** (`CONTRIBUTING.md`, am 23.12.2026 gelesen): längste Lean-Datei 1.213 von 10.000 Zeilen, Repo rund 15 von 500 MiB, `Challenge.lean` 937 von 1.000 Zeilen und 45 von 100 KiB, Abstract unter 10.000 Zeichen. Die Grenzen für Bauzeit und Speicher stehen in `PalomarSubmission` (nach `pruefungen/palomar-eintrag1-gegenbeispiel.md`): 16 Kerne, 32 GiB, 5,5 Stunden für alles zusammen, `con-ron` beim ersten Versuch höchstens eine Stunde, `nanoda` höchstens eine halbe Stunde und 60 % des Speichers.
Kommt `con-ron` an eine Grenze, wiederholt Palomar den Lauf mit mehr Spielraum. Hier brauchte er das nicht.

Zwei Fallen, bitte nicht wieder ändern: `Challenge.lean` importiert ganz Mathlib, und die Definitionen stehen dort Wort für Wort wie in `SIRS`, auch die Zeilen mit `variable`. Sonst meldet der Vergleich ungleiche Aussagen.

## Vor der Einreichung

Erledigt:

- [x] Letzte Textänderungen von der Prüfsitzung gelesen, bestanden (`pruefungen/pr-087.md`, Kopf `b882962`).
- [x] Alle Klartexte zu den Lean-Sätzen nennen den Status geprüft und das Urteil dazu.
- [x] Sätze zur eigenen Rolle von Justus gelesen und bestätigt.
- [x] Gegenlesen durch ein Modell einer anderen Familie (Protokoll, Abschnitt 8, verlangt Aussage und Beweis): GPT 6.2 Sol hat alle acht Aussagen gelesen (`pruefungen/gegenlesen-gpt.md`) und den Handbeweis des Hauptsatzes nachgerechnet (`pruefungen/gegenlesen-hauptsatz.md`). Nicht gelesen hat es die Lean-Beweise und die Handbeweise der übrigen Sätze, und Lean lief dort nicht. Justus hat dem Umfang am 22. Dezember 2026 zugestimmt.
- [x] Zusätzlich gelesen am Kopf `6432012`: das ganze Paket von ChatGPT (Dot), Titel und Abstract von Gemini 4 Neon. Umfang und Folgen in `pruefungen/gegenlesen-dot.md` und `pruefungen/gegenlesen-gemini.md`.

Offen:

- [x] Pull Request 126 (Bedingung (Z)) ist unabhängig geprüft und auf `main`, der Prüfbericht ist unter `review` in `formalization.yaml` nachgetragen.
- [x] Eine frische Sitzung hat den Stand `b912d9d` gelesen (`pruefungen/pr-129.md`), die Befunde sind eingearbeitet.
- [x] Dieselbe Sitzung hat die Nacharbeit am Stand `bea70f0` gelesen, bestanden (`pruefungen/pr-129.md`). Danach sind nur einzelne Textstellen geändert.
- [x] ChatGPT (Dot) hat am Stand `535578a` die Aussage von `threshold_any_deaths` gelesen und den Handbeweis nachgerechnet (Protokoll, Abschnitt 8). Kein Lean-Lauf, die übrigen acht Sätze nicht erneut gelesen (`pruefungen/gegenlesen-dot-2.md`). Gemini 4 Neon hat Titel und Abstract gelesen (`pruefungen/gegenlesen-gemini-2.md`). Die Änderungen danach hat keines von beiden gelesen.
- [x] Zahlenteil in Lean fertig, `Solution.lean` benutzt `Counterexample.counterexample` aus Pull Request 146.
- [x] Der vollständige Lean-Beweis des Gegenbeispiels ist von einer anderen Sitzung geprüft, bestanden (`pruefungen/pr-146.md`). Danach wurden dort nur ein Ordner umbenannt und Kommentare berichtigt.
- [x] Eine andere Sitzung hat den Stand `1ad3717` dieses Eintrags gelesen, bestanden (`pruefungen/palomar-eintrag1-gegenbeispiel.md`). Die Befunde K1 bis K3 sind eingearbeitet. Die Folgerung zu Tang, Teng, Jiang 2015 hat sie am Original bestätigt.
- [x] Drei Lean-Dateien außerhalb von `lean/` ohne Kopfzeile `module` heißen jetzt `.lean.txt` (Pull Request 147).
- [x] 140 bis 142 und 145 bis 149 sind auf `main` und in diesen Zweig übernommen. Alle Prüfberichte, die die Texte nennen, liegen damit im selben Commit.
- [x] ChatGPT (Dot) hat am Stand `e7f6a3d` `not_every_solution_settles` geprüft (Protokoll, Abschnitt 8): Aussage, Handbeweis des Übergangs und die gespeicherten Zahlen mit einem eigenen Programm. Kein mathematischer Fehler. Kein Lean-Lauf, die neun älteren Sätze nicht neu geprüft (`pruefungen/gegenlesen-dot-3.md`). Befunde K1 bis K6 eingearbeitet, diese Änderungen hat es nicht gelesen.
- [x] Eine andere Sitzung hat den Unterschied von `e7f6a3d` zu `eaec0f5` gelesen, bestanden. Danach ist nur ein Satz der KURZFASSUNG nach ihrem Vorschlag geändert und diese Liste ergänzt.
- [x] Justus hat am 23.12.2026 ein kürzeres Abstract geschickt, geschrieben vom Begleitchat (Claude Opus 5.6). Es ist übernommen, mit drei von Justus freigegebenen Korrekturen. Was dort wegfällt (Tang, Teng und Abdurahman 2017, Scarabel u. a. 2025, Li u. a. 2026, die genauen Voraussetzungen der Stufenmodelle), steht weiter unter `sources` in `formalization.yaml` oder in `Challenge.lean`.
- [x] Eine andere Sitzung hat jeden Satz des neuen Abstracts gegen `Challenge.lean` gelesen. Ihre drei Befunde sind die genannten Korrekturen.
- [ ] Die Pull Requests 183 (Suche in Lean-Repos) und 185 (Prüfbericht) sind auf `main`. Diese Texte verweisen auf ihre Dateien, sie dürfen also erst danach gemergt werden.
- [x] Öffentliche Repos sind nach früheren Lean-Beweisen durchsucht (`literatur/2026-12-24_lean-repos.md`), der Neuheitssatz ist angepasst.
- [x] Justus hat den letzten Absatz des Abstracts am 24.12.2026 in einer kürzeren Fassung freigegeben, sie ist wörtlich übernommen und gegen `related_formalizations` gehalten. Den Satz zu Luo u. a. (2021) hat Justus am selben Tag nach dem Lesen des Volltexts in neuer Fassung freigegeben.
- [ ] Kurz vor dem Einreichen ist die Suche in den Lean-Repos wiederholt, denn sie wachsen täglich.
- [ ] GitHub-Prüfungen am Stand, der eingereicht wird.

## Was Justus selbst tun muss

Einreichen und nach der automatischen Begutachtung selbst über die Registrierung entscheiden. Schon mit dem Einreichen sind Repo, Commit und technischer Prüflauf öffentlich, das Gutachten
erst nach der Registrierung.

## Was gute Einträge machen

Angesehen über die öffentlichen Daten: [PALOMAR-2026-10-11-000011](https://palomar-registry.org/entry?id=PALOMAR-2026-10-11-000011) (Dynamik chemischer Netze, am nächsten an unserem Thema),
[PALOMAR-2026-11-20-000024](https://palomar-registry.org/entry?id=PALOMAR-2026-11-20-000024) (stabile Mannigfaltigkeit) und
[PALOMAR-2026-12-19-000075](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000075) (Lyapunov-Funktionen).

- Sie erklären jede Definition in einem Satz und nennen die Quellen schon in der Aussagedatei.
- Der letzte bekam eine Anmerkung, weil ein Vergleich mit früherer Arbeit ohne Quelle erwähnt war.
- Der [jüngste Eintrag von Justus](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000180) bekam eine Anmerkung, weil er als „original“ geführt wurde, ein Teil aber fremde Arbeit formalisiert.
  Deshalb ist unser Entwurf als **quellenbasiert** eingestuft (`adapts` für Gatti und Como): Der Satz enthält deren Theoreme 2 und 3.
- Zu SIRS gibt es bei Palomar bisher keinen Eintrag, zu „epidemic“ zwei über Infektionsbäume.

## Größtes Risiko bei der Begutachtung

Die automatische Begutachtung verlangt, dass das Ergebnis für Fachleute interessant ist, sonst lehnt sie ab. Dafür spricht, dass die Frage aus einer aktuellen Arbeit stammt und
Lin und So sie schon 1993 ein herausragendes ungelöstes Problem nannten. Neuheit
verlangt sie nicht, eine falsche Behauptung dazu schadet aber. Diese Einschätzung ist meine.
