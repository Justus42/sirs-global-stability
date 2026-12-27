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
| `gamma_exactly_one_course` | `SIRS.GammaProtection.exactlyOneCourse` | `pruefungen/schutzverlauf-gamma-lean-beweis/BERICHT.md` |
| `gamma_settles` | `SIRS.GammaProtection.settling` | `pruefungen/schutzverlauf-gamma-lean-beweis/BERICHT.md` |
| `gamma_exact_limit` | `SIRS.GammaProtection.exactBorder` | `pruefungen/schutzverlauf-gamma-lean-beweis/BERICHT.md` |
| `delay_exactly_one_course` | `SIRS.InfectionDelay.exactlyOneCourseAnySize` | `pruefungen/schutzverlauf-verzoegerung-lean-aussage-2/BERICHT.md` (Aussage), Beweis steht aus |
| `delay_exactly_one_level` | `SIRS.InfectionDelay.endemicLevel` | `pruefungen/schutzverlauf-verzoegerung-lean-aussage-2/BERICHT.md` (Aussage), Beweis steht aus |
| `delay_globally_stable` | `SIRS.InfectionDelay.stableAnySize` | `pruefungen/schutzverlauf-verzoegerung-lean-aussage-2/BERICHT.md` (Aussage), Beweis steht aus |
| `delay_both_conditions_fail` | `SIRS.InfectionDelay.bothFailAnySize` | `pruefungen/schutzverlauf-verzoegerung-lean-aussage-2/BERICHT.md` (Aussage), Beweis steht aus |
| `delay_both_fail_example` | `SIRS.InfectionDelay.bothFailExample` | `pruefungen/schutzverlauf-verzoegerung-lean-aussage-2/BERICHT.md` (Aussage), Beweis steht aus |

Nicht aufgenommen: aus `InfectionDelay` `exactlyOneCourse`, `settling`, `bothFail` (Fassung mit fester Anfangsgröße, in der anderen enthalten), aus `GammaProtection` `noWave` (steckt in `gamma_exact_limit`), `oneEquilibrium`, `meanAndVariation`, `specialShapes`, `exampleTheorem`, dann `noResponse` (ohne Vorsicht ist es das bisherige Netzmodell), `leastVariation`, `leastVariationSharp` (Bedingung an Sinusmittel, für Leser schwer verständlich), `ProtectionSpread.wavesExist` (allgemeine Fassung mit Schranke für R0), `meanDuration`, `fixedTimeCase`, `exampleTheorem` (die Voraussetzungen sind erfüllbar), `onePopulation` (ein Netz mit einer Stadt ist das Modell für eine Bevölkerung) und `MeanDuration` (Bedeutung von `duration`). Sie bleiben in der Bibliothek.

## Inhalt

**In Prüfung:** Feste Verzögerung mit Sättigung, System (6.1) von Enatsu, Nakata und Muroya (Ja von Justus am 27.12.2026). Lean, Texte und Metadaten sind in **einem** Commit eingebaut, damit er sich mit `git revert` zurücknehmen lässt. Die Aussage ist gelesen, der Beweis noch nicht.

Seit dem 27.12.2026 ist alles drin, was Justus festgelegt hat (Schwankung der Schutzdauer, Vorsicht bei hohen Fallzahlen). Gemischter Schutz (Punkt 2) bleibt draußen, bis er etwas anderes sagt. Aufbau: `AUFBAU.md`. Noch markiert sind der ausstehende GitHub-Lauf und die Prüfung des Teils zur festen Verzögerung: Kommentare „OFFEN“ in `EXPLAINER.md`, Zeilen „OPEN“ in `formalization.yaml`, Kopf der `KURZFASSUNG.md`.

## Erledigt (im Container, 27.12.2026)

- [x] Beide Dateien gebaut, nur die drei üblichen Axiome, `leanchecker` für die Lösungsdatei bestanden.
- [x] Eigener Abgleich beider Dateien am gebauten Stand: mit sechsundzwanzig Sätzen 438 Deklarationen, kein Unterschied. Das ersetzt `lake comparator` nicht.
- [x] Prüfskripte um das fünfte Paar erweitert, mit eigenen Negativkontrollen. Vorhandene Prüfungen unverändert. Quelltextprüfung samt Kontrollen bestanden.
- [x] Metadaten gegen das Schema v0.4 geprüft. Einzige Abweichung: Autor und Verantwortlicher als Objekt mit ORCID, wie im registrierten Netzsatz.
- [x] Abstract in `formalization.yaml` und `KURZFASSUNG.md` gleich.

## Offen

- [ ] **Feste Verzögerung:** Prüfung des Lean-Beweises, dann Bericht in `EXPLAINER.md`, `review` und Tabelle oben eintragen. Die neuen Textstellen und die fünf Aussagen im Eintrag sind gelesen (`pruefungen/eintrag-sirs-einpendeln.md`, Abschnitt 9), die Befunde eingearbeitet. Die Lean-Dateien stammen unverändert aus dem Bündel des Verfassers (Commit `e08f851`), sein Pull Request muss vorher auf `main`.
- [ ] Pull Requests 392, 393, 395, 403 und der Sammel-PR zu Vorsicht und Gammaverteilungen (Commit `0bb3d00`) auf `main`. Dieser Zweig enthält sie schon, `GammaProtection` hat den geprüften Git-Baum `62548d95`.
- [ ] `lake comparator` und voller Lauf auf GitHub. Der Build dauerte mit vier Einträgen 47 von erlaubten 75 Minuten, der fünfte Vergleich kommt dazu. Zeit ansehen.
- [x] Gegenlese des Eintrags durch eine andere Sitzung (`pruefungen/eintrag-sirs-einpendeln.md`, Stand `c0108e9`), zehn Textbefunde eingearbeitet. Nachgelesen am Stand `96e6578` (Abschnitt 8 des Berichts), danach nur noch zwei Wortänderungen nach Vorschlag des Lesers.
- [ ] Möglichst ein Modell einer anderen Familie für die Lean-Aussagen (macht Justus). Antigravity las nur den Handbeweis, der ein anderer ist als der in Lean.
- [ ] Suche in fremden Lean-Repos **kurz vor dem Einreichen wiederholen** und das Datum in `related_formalizations` und `EXPLAINER.md` anpassen. Erste Suche am 27.12.2026, nichts gefunden (`literatur/2026-12-27_sirs-lean-repos.md`, Pull Request 407, gegengelesen, Stand `6727d7c`).
- [ ] Freigabe von Titel und Abstract durch Justus. Erst, wenn der Beweis zur festen Verzögerung geprüft ist.
- [ ] Von Justus bestätigen lassen: Frage und Aufbau des Eintrags kamen aus dem Begleitchat (Claude Opus 5.6), so steht es in `automation`. Und: Dot suchte alle drei nicht gelesenen Arbeiten.
- [ ] Namen von Peng und Yang (2020) vollständig, falls auffindbar.

## Wortlaut, der leicht falsch wird

- **Immer dazu: der Schutz des gewöhnlichen SIRS-Modells** (zwei Phasen mit konstanten Raten). „Pendelt sich immer ein“ ohne diesen Zusatz ist falsch.
- **Latenzzeit ja, SEIRS nein.** Eine Latenzzeit ist erlaubt, aber die erste Phase beginnt mit der Ansteckung und nicht erst nach der Latenzzeit.
- **Nichts über Tempo und Wellen.** Die Sätze schließen nur Wellen aus, die nie abklingen.
- **Bild und 1,78** sind gerechnet. Bewiesen ist die Formel (1 − 1/R0)/T für das Niveau.
- **Nichts als neu darstellen.** Huo, Yang und Xiang (2019) können den Satz für eine Bevölkerung enthalten.
- **Wellen bei wenig Schwankung nie ohne „R0 knapp über 1“ und „passend gebauter Ansteckungsverlauf“.** Die Zahlen 1,31 (Form 3) und 1,03 (Form 2,2) sind gerechnet.
- **„Ab 71 % pendelt sich alles ein“** nur für Gammaverteilungen und den Schutz des gewöhnlichen SIRS-Modells, und für Gammaverteilungen nur in einer Bevölkerung ohne Geburten und Todesfälle. Form bis 2: jeder zulässige Ansteckungsverlauf, jedes R0 über 1. Form über 2: nur passend gebaute Verläufe, nur R0 knapp über 1.
- **Thieme und van den Driessche (1999):** nur die Autorenfassung gelesen, keine Sätze daraus zitieren.
- **Feste Schutzdauer:** nicht „immer Wellen“. Bei r = 2,2 und R0 = 3 pendelt sich die Simulation ein. (r + 1)/n ist eine Periode, nicht unbedingt die kleinste.
- **„Alles gleich“** nie ohne „mittlerer Ansteckungsverlauf“. Gleiche Vergangenheit heißt gleich viele frühere Ansteckungen, am Start sind 57 statt 41 % empfänglich (bei r = 2,3139, Start am Gipfel, gerechnet).
- **Zahlen nicht auf r = 2,3 runden,** die Ausschläge hängen empfindlich davon ab.
- **Vorsicht** nie ohne „sofort“ und „nicht so stark, dass mehr Ansteckende weniger anstecken“, und nur beim Schutz des gewöhnlichen SIRS-Modells. Nicht schreiben, der Satz zur Vorsicht enthalte den von Enatsu, Nakata und Muroya für verteilte Verzögerungen: Die Sättigung sitzt dort an anderer Stelle.
- **Feste Verzögerung** immer mit: System (6.1), jeder Start mit Infektion, R0 > 1, δ > 0. Nicht erfasst: verteilte Verzögerungen, andere Ansteckungsgesetze G, δ = 0. Die offenen Fragen der beiden allgemeineren Arbeiten sind nicht beantwortet. Nichts von „erste Antwort“, die Suche hat Lücken. α = 1,1 und δ = 0,003 ist kein Beispiel für den offenen Fall.
- **Vorsicht richtet sich nach der augenblicklichen Ansteckungskraft,** nicht nach gemeldeten Fällen, neuen Ansteckungen oder Todesfällen.
- **Netze** nie ohne die Bedingung, dass die Infektion von jeder Stadt in jede gelangen kann.
- **Die Schwankung allein entscheidet nur bei Gammaverteilungen.** Gegenbeispiel in `EXPLAINER.md`: 133 % und trotzdem Wellen.
