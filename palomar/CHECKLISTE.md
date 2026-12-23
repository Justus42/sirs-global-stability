# Checkliste für Palomar

Stand 23.12.2026, Claude Opus 5.6, **erweiterte Fassung mit zehn Sätzen**. Die Fassung mit acht Sätzen ist Pull Request 93, Justus wählt zwischen beiden.
Neu sind `threshold_any_deaths` (Pull Request 114, Bericht `pr-114`) und `vaccinated_two_stages` (Pull Request 113, Bericht `pr-113`). Die acht alten Aussagen sind Zeichen für Zeichen unverändert.
48, 54, 62 und 71 sind auf `main`. Prüfberichte: `pr-034`, `pr-037`, `pr-048`, `pr-054`, `pr-062`, `pr-071` und für diese Fassung `pr-036`.

Gelesen an der Quelle: [CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/c5f30d3/CONTRIBUTING.md) in der Fassung vom 22.12.2026,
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
| Aussagedatei, möglichst nur Mathlib, unter 300 Zeilen | Entwurf `Challenge.lean`, nur Mathlib, 997 Zeilen, 47 KiB. Erlaubt sind 1.000 Zeilen und 100 KiB, **über den empfohlenen 300 Zeilen und 32 KiB, das gibt eine Warnung**, siehe unten |
| Beweisdatei mit denselben Aussagen | Entwurf `Solution.lean` |
| `comparator.json` | Entwurf |
| `formalization.yaml` | ausgefüllt, keine offene Stelle |
| Nur die drei Standardaxiome | erfüllt |
| Klartext zu jeder Aussage, Grenzen, Verhältnis zu den Quellen | Entwurf in `Challenge.lean` und `EXPLAINER.md` |
| Beweisidee, falls angegeben, muss zum Lean-Beweis passen | Entwurf, von einer anderen Sitzung gelesen (`pr-036`) |
| Ehrliche Angaben zu KI und Prüfung | Entwurf |
| Autor und Verantwortlicher sind Menschen | erfüllt, Justus mit ORCID in einem eigenen Feld. KI-Beiträge stehen unter `automation` und `review` |
| Neuheit nur mit guter Suche behaupten | Text sagt „unbekannt“. Luo u. a. 2021 steht als möglicherweise vorwegnehmend und ungelesen darin. MathSciNet und Google Scholar fehlen, ebenso die Volltexte von Fan u. a. 2018, Muroya u. a. 2015 und Yang u. a. 2017 |

## Aufbau der Aussagedatei

| Satz in `Challenge.lean` | Zeile | Inhalt | Quelle in `lean/SIRS/` |
|---|---|---|---|
| `threshold` | 280 | **Hauptsatz** | `Unified/` |
| `lyapunov` | 288 | Funktion V dazu | in `Solution.lean` aus `Unified/` hergeleitet, steht nur hier |
| `threshold_any_deaths` | 348 | Hauptmodell mit beliebigen positiven Sterberaten, bei R0 > 1 Konvergenz nur unter (K) oder (B) je Stadt | `Unordered/` |
| `threshold_basic` | 453 | Gatti und Como in ihrer Form | Sonderfall, hergeleitet aus `Unified/` |
| `lyapunov_basic` | 460 | V mit ausdrücklichem Gewicht y* bei den Immunen, die Gewichte zwischen den Städten existieren nur | `Demography/`, Fall μ = 0 |
| `threshold_stages` | 605 | beliebig viele Infektionsstadien, gleiche Genesungsrate je Stadt | `Stages/` |
| `threshold_two_stages` | 737 | zwei Infektionsstadien | `TwoStage/` |
| `vaccinated_two_stages` | 821 | eine Stadt, zwei Infektionsstadien mit Impfung, Vermutung 15 aus arXiv 2109.05122 für κ ≥ γ und δ > 0 | `VaccinatedStages/` |
| `threshold_immune_stages` | 926 | zwei Immunstufen | `ImmuneStages/` |
| `three_stages_unstable` | 988 | Gegenbeispiel mit drei Stufen | `ImmuneStages/ThreeStages.lean` |

Entscheidungen, die Justus oder der Koordinator noch ändern können:

- **Geburten und Latenzzeit haben keinen eigenen Satz mehr.** Beide sind Sonderfälle (von `threshold` und `threshold_two_stages`) und im Text genannt.
- **Nur ein Gegenbeispiel statt zwei.** Die Modelle mit drei Immunstufen und mit drei Infektionsstadien, von denen nur das erste ansteckt, haben dieselben Gleichungen. Der Text erklärt beide Lesarten.
  Das zweite Beispiel (321/300) steht weiter in der Bibliothek.
- **Beide neuen Sätze passen hinein**, aber mit nur 3 Zeilen Reserve. Dafür sind ihre Definitionen knapper kommentiert, der Kopf ist neu umbrochen, und die Aussagen stehen ohne Hilfsnamen direkt im Satz.
- **Soll einer der beiden neuen Sätze draußen bleiben, dann `vaccinated_two_stages`** (rund 95 Zeilen). `threshold_any_deaths` erweitert den Hauptsatz und braucht kein neues Modell. Der andere hat ein eigenes Modell, betrifft nur eine Stadt und
  entscheidet die Vermutung nur zum Teil, alle Zahlenbeispiele des Originals liegen außerhalb. Dafür spricht, dass er einen Teil einer veröffentlichten, namentlich genannten Vermutung beweist.
- **Länge:** Müsste weiter gekürzt werden, dann zuerst `threshold_stages` (rund 140 Zeilen) oder das einfache Modell (rund 110 Zeilen).

## Sagt der Lean-Text dasselbe wie der Klartext?

Geantwortet habe ich, der Verfasser der Datei. Eine andere Sitzung hat die acht alten Sätze gelesen, auch `lyapunov`, und in Lean nichts beanstandet (`pruefungen/pr-036.md`, Stand 220a109). Zeilen beziehen sich auf `Challenge.lean`.

| Frage | Antwort | Stelle |
|---|---|---|
| Ist R0 der Spektralradius der Next-Generation-Matrix? | **Ja**, über den komplexen Zahlen. Im einfachen Modell steht W_ij/γ_i wie bei Gatti und Como, das hat denselben Spektralradius. Im Gegenbeispiel mit einer Stadt ist es β/γ. Bei `vaccinated_two_stages` steht die Formel (5) des Originals | 271, 429, 556, 728, 808, 917, 976 |
| Darf die Ansteckungsmatrix unsymmetrisch sein? | **Ja.** Verlangt sind keine negativen Einträge und ein Weg von jeder Stadt zu jeder | 206, 389, 569, 687, 854 |
| Sind alle Raten je Stadt verschieden und unabhängig? | **Im Hauptsatz bis auf die genannten Ordnungen der Sterberaten.** In `threshold_any_deaths` ohne diese Ordnung. Bei mehreren Stadien sind Geburten- und Sterberate gleich, bei beliebig vielen auch die Genesungsraten der Stadien einer Stadt | wie oben |
| Ist die Größe einer Stadt frei? | **Nur im Hauptsatz und in `threshold_any_deaths`.** Sonst sind es Anteile mit Summe 1 | 241 |
| Welcher Start zählt als „mit Infektion“ bei mehreren Stadien? | Jemand ist in einem Stadium, aus dem noch Ansteckungen möglich sind | 562, 703 |
| Fällt V streng? | **Ja**, zu jeder Zeit t > 0, solange das Gleichgewicht nicht erreicht ist | 160 |

## Hinweise für die Texte aus den Prüfberichten und der Literatur

- Bei beliebig vielen Stadien immer „gleiche Genesungsrate in allen Stadien einer Stadt“ mitnennen (Bericht zu 54). Erledigt.
- Beim Gegenbeispiel keine Aussage über Größe oder Dauer der Ausschläge (Berichte zu 48 und 62). Erledigt.
- **Neuheitsbericht (Pull Request 79) eingearbeitet:** Das Gegenbeispiel mit drei Stufen steht überall als formaler Beweis eines seit 1981 bekannten Ergebnisses. Für eine Stadt sind auch zwei Immunstufen bekannt. Für Netze steht „nicht gefunden“, nie „neu“.
- **Meine Folgerung, nicht im Literaturbericht:** Der Hauptsatz deckt den Fall f(S) = S bei Tang, Teng, Jiang 2015 ab, sofern δ > 0 ist. Bitte beim Gegenlesen prüfen.

## Getestet am 22.12.2026, lokal

- Quelltextprüfung (`source_check.py`) mit den Regeln aus Pull Request 45 und 68: bestanden.
- Bau von `SIRS`, den Kontrollen, `Challenge` und `Solution`: bestanden.
- `scripts/check.sh compare`: bestanden, einschließlich seiner Kontrollen. Lean, `con-ron` und `nanoda` nehmen alle acht Sätze an (Fassung mit acht Sätzen, die erweiterte steht unten).
- `scripts/check.sh verify` (Axiome aller Module, Kernel-Nachprüfung, alle Kontrollen): bestanden, „ALL CHECKS PASSED“.
- GitHub-Prüfungen am Stand 220a109: beide bestanden. Seitdem sind nur Texte und Kommentare geändert. Ein Lauf bei Palomar wird nur von Justus ausgelöst.

**Erweiterte Fassung, 23.12.2026, lokal:** Quelltextprüfung und Bau von `SIRS`, `Challenge` und `Solution` bestanden. `lake comparator` direkt aufgerufen: Lean, `con-ron` und `nanoda` nehmen alle zehn Sätze an, nur mit den drei Standardaxiomen.
Nicht gelaufen sind hier `check.sh compare` und `check.sh verify` mit den Kontrollen und die GitHub-Prüfungen. Sie laufen erst am Pull Request.

Zwei Fallen, bitte nicht wieder ändern: `Challenge.lean` importiert ganz Mathlib, und die Definitionen stehen dort Wort für Wort wie in `SIRS`, auch die Zeilen mit `variable`. Sonst meldet der Vergleich ungleiche Aussagen.

## Vor der Einreichung

Erledigt:

- [x] Letzte Textänderungen von der Prüfsitzung gelesen, bestanden (`pruefungen/pr-087.md`, Kopf `b882962`).
- [x] Alle Klartexte zu den Lean-Sätzen nennen den Status geprüft und das Urteil dazu.
- [x] Sätze zur eigenen Rolle von Justus gelesen und bestätigt.
- [x] Gegenlesen durch ein Modell einer anderen Familie (Protokoll, Abschnitt 8, verlangt Aussage und Beweis): GPT 6.2 Sol hat alle acht Aussagen gelesen (`pruefungen/gegenlesen-gpt.md`) und den Handbeweis des Hauptsatzes nachgerechnet (`pruefungen/gegenlesen-hauptsatz.md`). Nicht gelesen hat es die Lean-Beweise und die Handbeweise der übrigen Sätze, und Lean lief dort nicht. Justus hat dem Umfang am 22. Dezember 2026 zugestimmt.
- [x] Zusätzlich gelesen am Kopf `6432012`: das ganze Paket von ChatGPT (Dot), Titel und Abstract von Gemini 4 Neon. Umfang und Folgen in `pruefungen/gegenlesen-dot.md` und `pruefungen/gegenlesen-gemini.md`.

Offen:

- [ ] Erweiterte Fassung: eine andere Sitzung liest die zwei neuen Aussagen in `Challenge.lean` und alle geänderten Texte, auch das Abstract.
- [ ] Erweiterte Fassung: ein Modell einer anderen Familie liest die zwei neuen Aussagen und ihre Beweise (Protokoll, Abschnitt 8). Die bisherigen Gegenlesen decken sie nicht ab.
- [x] Pull Requests 102 bis 104 und 113 bis 116 sind auf `main`, denn die Texte verweisen darauf.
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
