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
| `delay_exactly_one_course` | `SIRS.InfectionDelay.exactlyOneCourseAnySize` | `pruefungen/schutzverlauf-verzoegerung-lean/BERICHT.md` |
| `delay_exactly_one_level` | `SIRS.InfectionDelay.endemicLevel` | `pruefungen/schutzverlauf-verzoegerung-lean/BERICHT.md` |
| `delay_globally_stable` | `SIRS.InfectionDelay.stableAnySize` | `pruefungen/schutzverlauf-verzoegerung-lean/BERICHT.md` |
| `delay_both_conditions_fail` | `SIRS.InfectionDelay.bothFailAnySize` | `pruefungen/schutzverlauf-verzoegerung-lean/BERICHT.md` |
| `delay_both_fail_example` | `SIRS.InfectionDelay.bothFailExample` | `pruefungen/schutzverlauf-verzoegerung-lean/BERICHT.md` |
| `mixed_exactly_one_course` | `SIRS.MixedProtection.exactlyOneCourse` | `pr-435.md` |
| `mixed_exactly_one_level` | `SIRS.MixedProtection.oneEquilibrium`, `meanDurations` | `pr-435.md` |
| `mixed_settles` | `SIRS.MixedProtection.settlingAlways` | `schutzverlauf-mischungen-alle-lean.md` |
| `mixed_ordinary_equations` | `SIRS.MixedProtection.ordinaryEquations` | `pr-435.md` |
| `mixed_example` | `SIRS.MixedProtection.exampleInNumbers`, `exampleTheorem` | `pr-435.md` |
| `partial_protection_settles` | `SIRS.PartialProtection.endemicLevel`, `exactlyOneCourse`, `settling` | `schutzverlauf-zwei-schritte-lean-beweis/BERICHT.md` |

Nicht aufgenommen: aus `PartialProtection` die Kontrollen (`waningAlone`, `constantCourse`, `exampleTheorem`), aus `MixedProtection` die schwächere Fassung bis R0 = 10 samt `shareSuffices` und der Rest von `meanDurations` (Dauer je Art), dann aus `InfectionDelay` `exactlyOneCourse`, `settling`, `bothFail` (Fassung mit fester Anfangsgröße, in der anderen enthalten), aus `GammaProtection` `noWave` (steckt in `gamma_exact_limit`), `oneEquilibrium`, `meanAndVariation`, `specialShapes`, `exampleTheorem`, dann `noResponse` (ohne Vorsicht ist es das bisherige Netzmodell), `leastVariation`, `leastVariationSharp` (Bedingung an Sinusmittel, für Leser schwer verständlich), `ProtectionSpread.wavesExist` (allgemeine Fassung mit Schranke für R0), `meanDuration`, `fixedTimeCase`, `exampleTheorem` (die Voraussetzungen sind erfüllbar), `onePopulation` (ein Netz mit einer Stadt ist das Modell für eine Bevölkerung) und `MeanDuration` (Bedeutung von `duration`). Sie bleiben in der Bibliothek.

## Inhalt

**Feste Verzögerung** mit Sättigung, System (6.1) von Enatsu, Nakata und Muroya: Ja von Justus am 27.12.2026, eingebaut. Der Beweis hat die Prüfung bestanden (Pull Request 414).

Seit dem 27.12.2026 ist alles drin, was Justus festgelegt hat (Schwankung der Schutzdauer, Vorsicht bei hohen Fallzahlen). Gemischter Schutz mit Krankheitstoten (Punkt 2): Ja von Justus am 1.1.2027, Beweis für jedes R0 über 1 in Pull Request 452. Schutz, der in zwei Schritten nachlässt (Punkt 3), für eine Bevölkerung: Ja von Justus am 1.1.2027 für den Fall, dass der Beweis rechtzeitig fertig ist, Beweis in Pull Request 436, mit 452 auf `main`. Die Fassung für Netze (in Lean bewiesen, Bericht `schutzverlauf-zwei-schritte-netz-lean.md`) ist nicht Teil des Eintrags. Aufbau: `AUFBAU.md`. Der volle GitHub-Lauf samt Comparator gehört zu Pull Request 417. Gemergt wird nur, wenn er grün ist und Justus Titel und Abstract freigegeben hat. Markierungen stehen deshalb keine mehr in den Texten.

## Erledigt (im Container, 27.12.2026 und 1.1.2027)

- [x] Beide Dateien gebaut, nur die drei üblichen Axiome, `leanchecker` für die Lösungsdatei bestanden.
- [x] Eigener Abgleich beider Dateien am gebauten Stand: mit zweiunddreißig Sätzen 496 Deklarationen, kein Unterschied (1.1.2027). Das ersetzt `lake comparator` nicht.
- [x] Prüfskripte um das fünfte Paar erweitert, mit eigenen Negativkontrollen. Vorhandene Prüfungen unverändert. Quelltextprüfung samt Kontrollen bestanden.
- [x] Metadaten gegen das Schema v0.4 geprüft. Einzige Abweichung: Autor und Verantwortlicher als Objekt mit ORCID, wie im registrierten Netzsatz.
- [x] Abstract in `formalization.yaml` und `KURZFASSUNG.md` gleich.

## Offen

- [ ] Pull Request 416 (feste Verzögerung) auf `main`. Dieser Zweig enthält seinen Kopf `b4954e2`. Die Prüfsummen der acht Dateien in `lean/SIRS/InfectionDelay/` stimmen mit der Tabelle im Prüfbericht überein. Textstellen und Aussagen gelesen (`pruefungen/eintrag-sirs-einpendeln.md`, Abschnitt 9), Befunde eingearbeitet.
- [x] Die übrigen Beweise sind auf `main` (Pull Requests 392 und 410), die Bibliotheksordner sind hier dieselben.
- [ ] `lake comparator` und voller Lauf auf GitHub. Der Build dauerte mit vier Einträgen 47 von erlaubten 75 Minuten, der fünfte Vergleich kommt dazu. Zeit ansehen.
- [x] Gegenlese des Eintrags durch eine andere Sitzung (`pruefungen/eintrag-sirs-einpendeln.md`, Stand `c0108e9`), zehn Textbefunde eingearbeitet. Nachgelesen am Stand `96e6578` (Abschnitt 8 des Berichts), danach nur noch zwei Wortänderungen nach Vorschlag des Lesers.
- [ ] Möglichst ein Modell einer anderen Familie für die Lean-Aussagen (macht Justus). Antigravity las nur den Handbeweis, der ein anderer ist als der in Lean.
- [ ] Suche in fremden Lean-Repos **kurz vor dem Einreichen wiederholen** und das Datum in `related_formalizations` und `EXPLAINER.md` anpassen. Zweite Suche am 1.1.2027, auch nach gemischtem Schutz und Schutz in zwei Schritten: kein fremder Beweis dieser Sätze, ein Nachbarmodell zu Malaria ist jetzt genannt (`literatur/2027-01-01_mischungen-lean-und-literatur.md`). Liegt das Einreichen später als wenige Tage, noch einmal suchen. Erste Suche am 27.12.2026, nichts gefunden (`literatur/2026-12-27_sirs-lean-repos.md`, Pull Request 407, gegengelesen, Stand `6727d7c`).
- [ ] Freigabe von Titel und Abstract durch Justus. Sie haben sich am 1.1.2027 geändert, es gilt der Wortlaut in `KURZFASSUNG.md`. Ohne sein Ja nichts mehr daran ändern.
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
- **Thieme und van den Driessche (1999):** nur die Autorenfassung gelesen. Zitiert werden daraus nur Theorem 3.1 und Corollary 3.2.
- **Schutz in zwei Schritten** nie als „allmählich nachlassender Schutz“ allgemein. Immer dazu: eine geschlossene Bevölkerung, ansteckend nur bei vollem Schutz, beide Phasen mit konstanten Raten. Thieme und Yang (2002) nur im Abstract gelesen.
- **Feste Schutzdauer:** nicht „immer Wellen“. Bei r = 2,2 und R0 = 3 pendelt sich die Simulation ein. (r + 1)/n ist eine Periode, nicht unbedingt die kleinste.
- **„Alles gleich“** nie ohne „mittlerer Ansteckungsverlauf“. Gleiche Vergangenheit heißt gleich viele frühere Ansteckungen, am Start sind 57 statt 41 % empfänglich (bei r = 2,3139, Start am Gipfel, gerechnet).
- **Zahlen nicht auf r = 2,3 runden,** die Ausschläge hängen empfindlich davon ab.
- **Vorsicht** nie ohne „sofort“ und „nicht so stark, dass mehr Ansteckende weniger anstecken“, und nur beim Schutz des gewöhnlichen SIRS-Modells. Nicht schreiben, der Satz zur Vorsicht enthalte den von Enatsu, Nakata und Muroya für verteilte Verzögerungen: Die Sättigung sitzt dort an anderer Stelle.
- **Feste Verzögerung** immer mit: System (6.1), jeder Start mit Infektion, R0 > 1, δ > 0. Nicht erfasst: verteilte Verzögerungen, andere Ansteckungsgesetze G, δ = 0. Die offenen Fragen der beiden allgemeineren Arbeiten sind nicht beantwortet. Nichts von „erste Antwort“, die Suche hat Lücken. α = 1,1 und δ = 0,003 ist kein Beispiel für den offenen Fall.
- **Vorsicht richtet sich nach der augenblicklichen Ansteckungskraft,** nicht nach gemeldeten Fällen, neuen Ansteckungen oder Todesfällen.
- **Gemischter Schutz** immer mit: jede Art endet mit konstanter Rate oder nie, eine Bevölkerung, nach jeder Ansteckung neu gezogen, lebenslanger Schutz und Krankheitstote nur mit Geburten und natürlichen Todesfällen. Nichts, was nach festen Gruppen klingt. Immer dazu: Bei konstanter Ansteckungsfähigkeit ist das bekannt (Thieme und van den Driessche 1999, Theorem 3.1, am 1.1.2027 an der Autorenfassung nachgesehen).
- **Wirklichkeitsnähere Ansteckungsverläufe:** nur gerechnet, nur kleine Störungen, keine Regel für Epidemien.
- **Netze** nie ohne die Bedingung, dass die Infektion von jeder Stadt in jede gelangen kann.
- **Die Schwankung allein entscheidet nur bei Gammaverteilungen.** Gegenbeispiel in `EXPLAINER.md`: 133 % und trotzdem Wellen.
