# Checkliste für Palomar

Stand 22.12.2026, Claude Opus 5.6, zweite Fassung mit drei Modellen. Der Schwellensatz (PR 34) ist gemergt und geprüft. Die Sätze mit Geburten und Latenzzeit (PR 37) sind
**behauptet**, die Prüfung läuft.

Gelesen an der Quelle: [CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/c5f30d3/CONTRIBUTING.md) in der Fassung vom 22.12.2026,
[How to submit](https://palomar-registry.org/how-to-submit), [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate), die Versionslisten in PalomarSubmission.
**Nichts wurde eingereicht, auch kein Testlauf.** Nicht gelesen: das Protokoll für Agenten auf `submit.palomar-registry.org`, die Seite ist von hier gesperrt.

## Die drei Fragen

1. **Modulsystem: ja, für jede `.lean`-Datei im ganzen Repo**, auch unbenutzte und solche außerhalb von `lean/`. Es sind 45, keine ist umgestellt: 26 in `SIRS`, 12 Kontrollen,
   `AxiomAudit.lean` und 6 in `pruefungen/code/`. Dazu kommen 6 neue aus PR 34, 13 aus PR 37 und eine in der Prüfung von PR 34. In einer Kopie getestet: Bei `SIRS` genügen je Datei drei mechanische Änderungen, danach baut alles.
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
| Aussagedatei, möglichst nur Mathlib, unter 300 Zeilen | Entwurf `Challenge.lean`, nur Mathlib, 408 Zeilen. Erlaubt sind 1.000, **über den empfohlenen 300**, siehe unten |
| Beweisdatei mit denselben Aussagen | Entwurf `Solution.lean` |
| `comparator.json` | Entwurf |
| `formalization.yaml` | Entwurf, offene Stellen mit `TEMPLATE` markiert |
| Nur die drei Standardaxiome | erfüllt |
| Klartext zu jeder Aussage, Grenzen, Verhältnis zu den Quellen | Entwurf in `Challenge.lean` und `EXPLAINER.md` |
| Beweisidee, falls angegeben, muss zum Lean-Beweis passen | Entwurf, noch nicht unabhängig geprüft |
| Ehrliche Angaben zu KI und Prüfung | Entwurf |
| Autor und Verantwortlicher sind Menschen | **offen, nur Justus** |
| Neuheit nur mit guter Suche behaupten | Text sagt „unbekannt“. MathSciNet, zbMATH, Google Scholar fehlen, ebenso Fan u. a. 2018, Muroya u. a. 2015 und Tang u. a. 2017 |

## Aufbau der Aussagedatei

Sechs Sätze, je Modell zwei: das Schwellenverhalten und die Funktion V. Was „Schwellenverhalten“ heißt, steht nur einmal da (`ThresholdLaw`), ebenso, was V leisten muss (`StrictLyapunov`).

- **Doppelt ist das Grundmodell:** Es ist der Fall μ = 0 des Modells mit Geburten. Es bleibt eigens stehen, weil die Vermutung dafür formuliert ist. Die Datei sagt das offen.
- **Länge:** Über 300 Zeilen liegt sie, weil drei Modelle zu definieren sind. Weglassen würde ich nichts: Die drei Sätze über V kosten zusammen rund 45 Zeilen, und V ist der Kern der
  Beweisidee. Müsste gekürzt werden, dann zuerst `lyapunov`, weil `lyapunov_births` ihn enthält.
- **V ist die einfachere Funktion** aus `erweiterung/SATZ.md` mit demselben Term in jeder Gruppe. Die alte mit z ln z kommt im Eintrag nicht mehr vor.
- Ansteckung schon im ersten Stadium (Modell C) steht nicht im Eintrag, weil der Satz nur von Hand und nur unter einer Bedingung bewiesen ist.

## Sagt der Lean-Text dasselbe wie der Klartext?

Die Fragen kamen aus einem Gegenlesen der Kurzfassung durch Gemini, das den Lean-Text nicht kannte. Geantwortet habe ich, der Verfasser der Datei. Eine unabhängige Prüfung ersetzt das nicht.
Zeilen beziehen sich auf `Challenge.lean`.

| Frage | Antwort | Stelle |
|---|---|---|
| Ist R0 der Spektralradius der Next-Generation-Matrix, keine Ersatzgröße? | **Ja**, über den komplexen Zahlen. Im Grundmodell steht W_ij/γ_i wie bei Gatti und Como statt W_ij/γ_j. Beide Matrizen haben denselben Spektralradius, in Lean bewiesen (`Demography.Params.R0_of_μ_eq_zero`, PR 37) | `R0`: 183, 268, 381; `nextGen`: 251, 360 |
| Darf die Ansteckungsmatrix beliebig unsymmetrisch sein? | **Ja.** Verlangt wird nur: keine negativen Einträge und ein Weg von jeder Stadt zu jeder. Die ausgeglichenen Gewichte c im Satz über V sind Ergebnis, nicht Voraussetzung | `W`: 133, 306; `Valid`: 143, 318 |
| Sind alle Raten je Stadt verschieden und unabhängig voneinander? | **Ja**, jede ist eine eigene Funktion der Stadt. Verlangt wird nur α, γ, δ > 0 und μ ≥ 0. **Aber:** Geburten- und Sterberate einer Stadt sind dieselbe Größe μ | 135, 137, 237, 308 bis 314 |
| Ist die Gesamtzahl je Stadt frei? | **Nein.** Gerechnet wird mit Anteilen, x ist als 1 minus die übrigen definiert, die Summe ist also immer 1. Eine Stadt mit veränderlicher Größe ist nicht erfasst. Das steht jetzt in allen Texten | `x`: 162, 342 |
| Welcher Start genügt bei Latenzzeit? | Eine Stadt mit latent Angesteckten **oder** Ansteckenden | `infected`: 351 |
| Fällt V streng oder nur „nie größer“? | **Streng**, zu jeder Zeit t > 0, solange das Gleichgewicht nicht erreicht ist. LaSalle wird nicht gebraucht | `StrictLyapunov`, benutzt in 217, 284, 397 |

## Getestet

In einer Kopie von PR 37 (Kopf `55075c6`), umgestellt auf das Modulsystem, lief Palomars Vergleichsprogramm `lake comparator` mit diesen drei Dateien: **alle sechs Sätze angenommen**, auch von den
beiden unabhängigen Kernen `con-ron` und `nanoda`. Gegenprobe mit der ersten Fassung: Mit einer Lücke statt des Gesamtsatzes lehnte es ab. Das ist ein Test auf unserer Maschine, nicht der Lauf bei
Palomar.

Zwei Fallen dabei, bitte nicht wieder ändern:

- `Challenge.lean` importiert ganz Mathlib. Mit einzelnen Importen wählt Lean intern andere Bausteine, und der Vergleich meldet ungleiche Aussagen.
- Die Definitionen müssen in derselben Form dastehen wie in `SIRS`, auch die Zeilen mit `variable` und an derselben Stelle. Sonst
  vergibt Lean andere interne Namen, und der Vergleich scheitert.

Ein eigener Projektordner `palomar/`, der auf `lean/` verweist, scheiterte beim lokalen Vergleich. Deshalb gehören die Dateien nach `lean/`.

## Zwischenstand des Umbaus, 22.12.2026 (**angehalten**, weil vor der Einreichung größere Ziele geprüft werden)

**Getan**

- Punkt 1: Palomar-Dateien liegen in `lean/`, `lakefile.toml` hat die Bibliotheken `Challenge` und `Solution`.
- Punkt 2 und 3: Alle Lean-Dateien in `lean/` haben den Modulkopf. Alles baut lokal, auch die Kontrollen.
- Das Vergleichsprogramm nimmt mit diesem Stand alle sechs Sätze an (Lean, con-ron, nanoda, lokaler Lauf).
- **Nachweis, dass nichts anderes geändert ist, gegen `main` bei `6508bde`:** Lässt man in den 58 vorhandenen Lean-Dateien die Zeilen `module`, `@[expose] public section`, Leerzeilen und das Wort `public` vor `import` weg,
  sind 56 Zeile für Zeile gleich. Die zwei übrigen sind `scripts/AxiomAudit.lean` (`public` vor `main`) und die Kontrolle `controls/scan/Attribute.lean` (`meta` vor `def`), beide brauchen das im Modulsystem.
- Zweiter Nachweis an den fertigen Dateien (`umstellung/ExportConstants.lean`): Alle 698 Sätze und Definitionen außer automatisch erzeugten Hilfsnamen gibt es vorher und nachher, Aussage und Art haben dieselbe Prüfsumme.
  Nur bei `Demography.fractions` und `Latency.fractions` unterscheidet sich die Prüfsumme des Inhalts, vermutlich wegen anders nummerierter Hilfsbeweise. Das ist noch nicht nachgesehen.

**Offen**

- Punkt 4: Belege in `pruefungen/code/` umbenennen, samt den neuen aus den Pull Requests 40 und 42, und Verweise mitziehen.
- Punkt 5: Prüfskripte, macht ein eigener Thread. Bis das auf `main` ist, sind die GitHub-Prüfungen hier rot.
- Punkt 6: `lean/README.md` und Haupt-README.
- Axiomprüfung aller Module und Kernel-Nachprüfung am umgestellten Stand, dazu die Kontrollen im vollen `check.sh`.
- Texte, `erweiterung/LEAN.md` und `stufe4/schwellensatz/LEAN.md` auf „geprüft“ bringen (Berichte in 39, 40 und 42). Wo hier noch „behauptet“ oder „review pending“ steht, ist das überholt.
- Hinweise der Prüfer aufnehmen: Eine einzelne Stadt ganz ohne eigene Ansteckung ist nicht erfasst. V' steht im Satz nur als „es gibt“, die Formel in `Vdot_eq`.

## Umbauplan

1. `Challenge.lean`, `Solution.lean`, `comparator.json` und `formalization.yaml` nach `lean/` verschieben, in `lakefile.toml` zwei Bibliotheken `Challenge` und `Solution` ergänzen.
2. In jede Datei von `SIRS`: oben `module`, aus `import` wird `public import`, danach `@[expose] public section`. In `SIRS.lean` nur die ersten beiden.
3. Kontrollen und `AxiomAudit.lean` ebenso kennzeichnen. In der Kopie erkannte die Prüfung die umgestellten Kontrollen weiter als falsch.
4. Die 6 Dateien in `pruefungen/code/` sind Belege der Prüfer. Vorschlag: in `.lean.txt` umbenennen statt ändern.
5. **`source_check.py` und `check.sh` anpassen, als eigener kleiner Pull Request vor dem Rest. Den gibt Justus frei.** Nötig sind: `public import` zulassen, `Challenge.lean` als einzige Datei mit
   `sorry` erlauben, `Solution.lean` mitprüfen. Damit die Prüfung insgesamt nicht schwächer wird: Kein Modul darf `Challenge` importieren, `Solution` und `SIRS` bleiben ohne `sorry` und nur mit
   den drei Axiomen, und `lake comparator` läuft in GitHub Actions zusätzlich mit. Für jede Regel eine Kontrolle, die abgelehnt werden muss.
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

Die automatische Begutachtung verlangt, dass das Ergebnis für Fachleute interessant ist, sonst lehnt sie ab. Dafür spricht, dass die Frage aus einer aktuellen Arbeit stammt und
Lin und So sie schon 1993 ein herausragendes ungelöstes Problem nannten. Neuheit
verlangt sie nicht, eine falsche Behauptung dazu schadet aber. Diese Einschätzung ist meine.
