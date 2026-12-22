# Checkliste für Palomar

Stand 22.12.2026, Claude Opus 5.6. Gelesen an der Quelle: [CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/c5f30d3/CONTRIBUTING.md) in der Fassung vom 22.12.2026,
[How to submit](https://palomar-registry.org/how-to-submit), [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate), die Versionslisten in PalomarSubmission.
**Nichts wurde eingereicht, auch kein Testlauf.** Nicht gelesen: das Protokoll für Agenten auf `submit.palomar-registry.org`, die Seite ist von hier gesperrt.

## Die drei Fragen

1. **Modulsystem: ja, für jede `.lean`-Datei im ganzen Repo**, auch unbenutzte und solche außerhalb von `lean/`. Es sind 45, keine ist umgestellt: 26 in `SIRS`, 12 Kontrollen,
   `AxiomAudit.lean` und 6 in `pruefungen/code/`. Dazu kommen die 6 neuen aus PR 34. In einer Kopie getestet: Bei `SIRS` genügen je Datei drei mechanische Änderungen, danach baut alles.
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
| Kopfzeile `module` in jeder Lean-Datei | **fehlt**, siehe Umbau |
| Aussagedatei, möglichst nur Mathlib, unter 300 Zeilen | Entwurf `Challenge.lean`, 190 Zeilen, nur Mathlib |
| Beweisdatei mit denselben Aussagen | Entwurf `Solution.lean` |
| `comparator.json` | Entwurf |
| `formalization.yaml` | Entwurf, offene Stellen mit `TEMPLATE` markiert |
| Nur die drei Standardaxiome | erfüllt |
| Klartext zu jeder Aussage, Grenzen, Verhältnis zu den Quellen | Entwurf in `Challenge.lean` und `EXPLAINER.md` |
| Beweisidee, falls angegeben, muss zum Lean-Beweis passen | Entwurf, noch nicht unabhängig geprüft |
| Ehrliche Angaben zu KI und Prüfung | Entwurf |
| Autor und Verantwortlicher sind Menschen | **offen, nur Justus** |
| Neuheit nur mit guter Suche behaupten | Text sagt „unbekannt“. MathSciNet, zbMATH, Google Scholar und die Arbeit von 2015 fehlen |

## Getestet

In einer Kopie mit PR 34, umgestellt auf das Modulsystem, lief Palomars Vergleichsprogramm `lake comparator` mit diesen drei Dateien: **angenommen**, auch von den beiden unabhängigen
Kernen `con-ron` und `nanoda`. Gegenprobe: Mit einer Lücke statt des Gesamtsatzes lehnt es ab. Das ist ein Test auf unserer Maschine, nicht der Lauf bei Palomar.

Zwei Fallen dabei, bitte nicht wieder ändern:

- `Challenge.lean` importiert ganz Mathlib. Mit einzelnen Importen wählt Lean intern andere Bausteine, und der Vergleich meldet ungleiche Aussagen.
- Die Definitionen müssen in derselben Form dastehen wie in `SIRS`, auch die Zeilen mit `variable`.

Ein eigener Projektordner `palomar/`, der auf `lean/` verweist, scheiterte beim lokalen Vergleich. Deshalb gehören die Dateien nach `lean/`.

## Umbau, sobald PR 34 gemergt ist

1. `Challenge.lean`, `Solution.lean`, `comparator.json` und `formalization.yaml` nach `lean/` verschieben, in `lakefile.toml` zwei Bibliotheken `Challenge` und `Solution` ergänzen.
2. In jede Datei von `SIRS`: oben `module`, aus `import` wird `public import`, danach `@[expose] public section`. In `SIRS.lean` nur die ersten beiden.
3. Kontrollen und `AxiomAudit.lean` ebenso kennzeichnen. In der Kopie erkannte die Prüfung die umgestellten Kontrollen weiter als falsch.
4. Die 6 Dateien in `pruefungen/code/` sind Belege der Prüfer. Vorschlag: in `.lean.txt` umbenennen statt ändern.
5. **`source_check.py` und `check.sh` müssen angepasst werden:** `public import` zulassen, `Challenge.lean` als einzige Datei mit `sorry` erlauben, `Solution.lean` mitprüfen, `lake comparator` in GitHub Actions
   ergänzen. Das lockert eine Prüfung an einer Stelle. Ob das unter die Ausnahme in Abschnitt 5 fällt, entscheidet der Koordinator, im Zweifel merged Justus.
6. Klartext in `lean/README.md` aufnehmen oder von dort verlinken, Haupt-README anpassen.

## Was Justus selbst tun muss

1. Name (auf Wunsch mit ORCID) in die Metadaten eintragen oder dafür freigeben. Der Eintrag ist öffentlich und auf Dauer angelegt.
2. Die Sätze zur eigenen Rolle in `formalization.yaml` prüfen (`automation.notes`).
3. Die fertige Fassung von ChatGPT gegenlesen lassen.
4. Einreichen und nach der automatischen Begutachtung selbst über die Registrierung entscheiden. Schon mit dem Einreichen sind Repo, Commit und technischer Prüflauf öffentlich, das Gutachten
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

Die automatische Begutachtung verlangt, dass das Ergebnis für Fachleute interessant ist, sonst lehnt sie ab. Dafür spricht, dass die Frage aus einer aktuellen Arbeit stammt. Neuheit
verlangt sie nicht, eine falsche Behauptung dazu schadet aber. Diese Einschätzung ist meine.
