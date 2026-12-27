# Checkliste für den Palomar-Eintrag 4 (SIRS, nachlassende Immunität)

Stand 27.12.2026, Claude Opus 5.6. **Entwurf, nichts eingereicht.** Einreichen tut nur Justus, und nur nach seiner Freigabe des Wortlauts.

## Angaben im Formular

| Feld | Wert |
|---|---|
| Projektpfad | `lean` |
| Vergleichsdatei | `lean/comparator-waning-sirs.json` |
| Metadaten | `palomar-sirs-einpendeln/formalization.yaml` |
| Commit | erst nach dem Merge |

## Sätze im Eintrag

| Satz in `lean/ChallengeWaningSIRS.lean` | Grundlage | Prüfbericht |
|---|---|---|
| `exactly_one_course` | `SIRS.InfectionAge.exactlyOneCourse` | `pruefungen/pr-371.md` |
| `exactly_one_level` | `SIRS.InfectionAge.endemicLevel` | `pruefungen/pr-371.md` |
| `always_settles` | `SIRS.InfectionAge.settling` | `pruefungen/pr-371.md` |
| `network_exactly_one_course` | `SIRS.InfectionNetwork.exactlyOneCourse` | `pruefungen/schutzverlauf-sirs-netz-lean.md` |
| `network_exactly_one_level` | `SIRS.InfectionNetwork.endemicLevel` | `pruefungen/schutzverlauf-sirs-netz-lean.md` |
| `network_always_settles` | `SIRS.InfectionNetwork.settling` | `pruefungen/schutzverlauf-sirs-netz-lean.md` |
| `waves_exist` | `SIRS.FixedProtection.wavesExist` | `pruefungen/pr-393.md` |
| `wave_in_numbers` | `SIRS.FixedProtection.waveInNumbers` | `pruefungen/pr-393.md` |
| `past_determines_course` | `SIRS.FixedProtection.uniqueCourse` | `pruefungen/pr-393.md` |
| `ordinary_case` | `SIRS.FixedProtection.ordinaryCase` | `pruefungen/pr-393.md` |
| `settles_with_ordinary_protection` | `SIRS.FixedProtection.onlyTheDistributionMatters` | `pruefungen/pr-393.md` |
| `little_variation_gives_waves` | `SIRS.ProtectionSpread.littleVariationGivesWaves` | `pruefungen/pr-395.md` |
| `gamma_waves` | `SIRS.ProtectionSpread.gammaWaves` | `pruefungen/pr-395.md` |
| `caution_exactly_one_course` | `SIRS.InfectionResponse.exactlyOneCourse` | `pruefungen/schutzverlauf-vorsicht-lean/BERICHT.md` |
| `caution_exactly_one_level` | `SIRS.InfectionResponse.endemicLevel` | `pruefungen/schutzverlauf-vorsicht-lean/BERICHT.md` |
| `caution_always_settles` | `SIRS.InfectionResponse.settling` | `pruefungen/schutzverlauf-vorsicht-lean/BERICHT.md` |
| `caution_one_population` | `SIRS.InfectionResponse.onePopulation` | `pruefungen/schutzverlauf-vorsicht-lean/BERICHT.md` |
| `caution_examples` | `SIRS.InfectionResponse.exampleResponses` | `pruefungen/schutzverlauf-vorsicht-lean/BERICHT.md` |

Nicht aufgenommen: `noResponse` (ohne Vorsicht ist es das bisherige Netzmodell), `leastVariation`, `leastVariationSharp` (Bedingung an Sinusmittel, für Leser schwer verständlich), `ProtectionSpread.wavesExist` (allgemeine Fassung mit Schranke für R0), `meanDuration`, `fixedTimeCase`, `exampleTheorem` (die Voraussetzungen sind erfüllbar), `onePopulation` (ein Netz mit einer Stadt ist das Modell für eine Bevölkerung) und `MeanDuration` (Bedeutung von `duration`). Sie bleiben in der Bibliothek.

## Platz für weitere Sätze

Justus hat am 27.12.2026 entschieden, dass auch die Grenze der Schwankung und die Vorsicht bei hohen Fallzahlen hineinkommen. Aufbau: `AUFBAU.md`. Drin sind seit dem 27.12.2026 das Gegenbeispiel (393), die Wellen bei wenig Schwankung (395) und die Vorsicht bei hohen Fallzahlen (Prüfbericht 401). **Es fehlt** nur das Einpendeln bei Gammaform bis 2 samt der genauen Grenze (Lean-Beweis fertig, in Prüfung).

Je Satz zu ergänzen: `ChallengeWaningSIRS.lean` und `SolutionWaningSIRS.lean`, der Name in `comparator-waning-sirs.json`, Abstract, `EXPLAINER.md`, `KURZFASSUNG.md`, `scope` und `alignment`, Bild 2 rechts. Offene Stellen sind markiert: Kommentar „ENTWURF, NOCH OFFEN“ in `EXPLAINER.md`, Kasten „Noch offen“ in `KURZFASSUNG.md`, Zeile „OPEN“ in `formalization.yaml`.

## Erledigt (im Container, 27.12.2026)

- [x] Beide Dateien gebaut, nur die drei üblichen Axiome, `leanchecker` für die Lösungsdatei bestanden.
- [x] Eigener Abgleich beider Dateien am gebauten Stand: mit achtzehn Sätzen 315 Deklarationen, kein Unterschied. Das ersetzt `lake comparator` nicht.
- [x] Prüfskripte um das fünfte Paar erweitert, mit eigenen Negativkontrollen. Vorhandene Prüfungen unverändert. Quelltextprüfung samt Kontrollen bestanden.
- [x] Metadaten gegen das Schema v0.4 geprüft. Einzige Abweichung: Autor und Verantwortlicher als Objekt mit ORCID, wie im registrierten Netzsatz.
- [x] Abstract in `formalization.yaml` und `KURZFASSUNG.md` gleich.

## Offen

- [ ] Pull Requests 392, 393, 395 und 401 auf `main`, dazu der noch fehlende zum Lean-Beweis für die Vorsicht. `lean/SIRS/InfectionResponse/` auf diesem Zweig ist eine unveränderte Kopie der geprüften Dateien (`SHA256SUMS` stimmt). `BEWEIS.md` dazu fehlt hier noch, `EXPLAINER.md` verweist schon auf `verallgemeinerung/schutzverlauf-vorsicht-lean/BEWEIS.md`. Pfad nach dem Merge prüfen. Vorher gelten die Sätze als „behauptet“, die Prüfberichte liegen vor.
- [ ] `lake comparator` und voller Lauf auf GitHub. Der Build dauerte mit vier Einträgen 47 von erlaubten 75 Minuten, der fünfte Vergleich kommt dazu. Zeit ansehen.
- [ ] Gegenlese des Eintrags durch eine andere Sitzung, danach `review` ergänzen.
- [ ] Möglichst ein Modell einer anderen Familie für die Lean-Aussagen (macht Justus). Antigravity las nur den Handbeweis, der ein anderer ist als der in Lean.
- [ ] **Fremde Lean-Repos sind für diese Sätze noch nicht durchsucht.** Vor dem Einreichen nachholen und `related_formalizations` anpassen.
- [ ] Den fehlenden Satz einfügen oder die offenen Stellen entfernen. Titel und Abstract gehen erst danach zur Freigabe an Justus (Koordinator, 27.12.2026).
- [ ] Freigabe von Titel und Abstract durch Justus.
- [ ] Von Justus bestätigen lassen: Frage und Aufbau des Eintrags kamen aus dem Begleitchat (Claude Opus 5.6), so steht es in `automation`. Und: Dot suchte alle drei nicht gelesenen Arbeiten.
- [ ] Namen von Peng und Yang (2020) vollständig, falls auffindbar.

## Wortlaut, der leicht falsch wird

- **Immer dazu: der Schutz des gewöhnlichen SIRS-Modells** (zwei Phasen mit konstanten Raten). „Pendelt sich immer ein“ ohne diesen Zusatz ist falsch.
- **Latenzzeit ja, SEIRS nein.** Eine Latenzzeit ist erlaubt, aber die erste Phase beginnt mit der Ansteckung und nicht erst nach der Latenzzeit.
- **Nichts über Tempo und Wellen.** Die Sätze schließen nur Wellen aus, die nie abklingen.
- **Bild und 1,78** sind gerechnet. Bewiesen ist die Formel (1 − 1/R0)/T für das Niveau.
- **Nichts als neu darstellen.** Huo, Yang und Xiang (2019) können den Satz für eine Bevölkerung enthalten.
- **Teil 4 nie ohne „R0 knapp über 1“ und „passend gebauter Ansteckungsverlauf“.** Die Zahlen 1,31 (Form 3) und 1,03 (Form 2,2) sind gerechnet.
- **„Ab 71 % pendelt sich alles ein“** ist bisher nur für den Schutz des gewöhnlichen SIRS-Modells bewiesen, für andere Gammaformen bis 2 noch nicht.
- **Feste Schutzdauer:** nicht „immer Wellen“. Bei r = 2,2 und R0 = 3 pendelt sich die Simulation ein. (r + 1)/n ist eine Periode, nicht unbedingt die kleinste.
- **„Alles gleich“** nie ohne „mittlerer Ansteckungsverlauf“. Gleiche Vergangenheit heißt gleich viele frühere Ansteckungen, am Start sind 57 statt 41 % empfänglich (bei r = 2,3139, Start am Gipfel, gerechnet).
- **Zahlen nicht auf r = 2,3 runden,** die Ausschläge hängen empfindlich davon ab.
- **Vorsicht** nie ohne „sofort“ und „nicht so stark, dass mehr Ansteckende weniger anstecken“, und nur beim Schutz des gewöhnlichen SIRS-Modells. Nicht schreiben, der Satz enthalte den von Enatsu, Nakata und Muroya: Die Sättigung sitzt dort an anderer Stelle. Auch nicht, er beantworte eine offene Frage.
