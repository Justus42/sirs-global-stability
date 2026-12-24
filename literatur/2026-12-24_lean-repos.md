# Nehmen öffentliche Lean-Repos etwas von uns vorweg?

Stand 24.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Anlass: Fremde Lean-Beweise zu Vermutung 15 für eine Stadt (`2026-12-23_vermutung-15-netz-langsame-impfung.md`, Abschnitt 8.3).
Verglichen mit den Aussagen von Palomar-Eintrag 1 (Commit `f152cfa`) und dem Netzsatz (`lean/SIRS/VaccinatedNetwork/GeneralStatement.lean`).

Zeichen: [T] Quelltext der Aussage oder Teile gelesen, [A] nur Suchauszug, [E] eigene, ungeprüfte Überlegung.
**Kein fremder Code wurde übersetzt oder nachgerechnet.** Commit-Daten setzen die Autoren selbst. Uhrzeiten in deutscher Zeit.

## 1. Antwort, Aussage für Aussage

| Unsere Aussage | Fremder Lean-Beweis gefunden? |
|---|---|
| **Eintrag 1:** Hauptsatz für Netz-SIRS, samt Vermutung von Gatti und Como | **Nicht gefunden.** Verwandt sind (1) und (2) in Abschnitt 2, beide sind nicht enthalten und enthalten ihn nicht [E] |
| Beliebige positive Sterberaten | **Nicht gefunden** |
| Gegenbeispiel mit 400 Städten | **Nicht gefunden** |
| Stufenmodell (1), beliebig viele ansteckende Stufen, gleiche Genesungsrate | **Nicht gefunden** |
| Stufenmodell (2), zwei ansteckende Stufen, ohne Impfung | **Für eine Stadt: ja**, enthalten in den Beweisen zu Vermutung 15 (15. und 16.12.2026) [E]. **Für mehrere Städte nicht gefunden**, bis auf Sonderfälle wie (1) |
| Stufenmodell (3), zwei Immunstufen | **Nicht gefunden** |
| Instabiles Beispiel mit drei Immunstufen | **Nicht gefunden.** Ein ähnliches Beispiel mit drei **ansteckenden** Stufen gibt es, siehe (3) |
| **Netzsatz SAIRS**, alle Raten | Der ganze Satz: **nicht gefunden.** Sonderfälle sind bewiesen: eine Stadt, (1) und (2) |

## 2. Die nächsten Funde

**(1) Malaria-Modell Ross-Macdonald, zwei gekoppelte Gruppen** [T]

- Konto bigdog69-lab, Commit [`a679fb5`](https://github.com/bigdog69-lab/left-to-solve-biology/tree/oma/biology-ross-macdonald-proof), 16.12.2026, 6:38 Uhr. Fork-Zweig, kein Pull Request gefunden. 1104 Zeilen, kein `sorry`, kein `axiom`. Ein beigelegtes Protokoll des Autors meldet „accepted“.
- **Aussage:** Menschen mit nachlassender Immunität (SIRS) und Mücken (SI) stecken einander an. Bei R0 > 1 gibt es genau ein Gleichgewicht mit Infektion, es ist stabil, und alle Verläufe mit positivem Start laufen dorthin.
- **Voraussetzungen:** alle Raten positiv, Todesfälle durch die Krankheit erlaubt (Rate ≥ 0). Keine weitere Bedingung.
- **Verhältnis zum Netzsatz [E]:** Ohne Todesfälle durch die Krankheit und mit Gesamtzahlen im Gleichgewicht ist es ein Sonderfall: n = 2, WA = WI, κ = γ, bei den Mücken κ = γ = 0, Ansteckung nur zwischen den Gruppen. Mit Todesfällen durch die Krankheit geht der fremde Satz über unseren hinaus.
- **Verhältnis zu Eintrag 1 [E]:** nicht enthalten, weil Mücken nicht genesen und Eintrag 1 in jeder Stadt γ > 0 verlangt.
- Vorarbeiten im selben Repo: Pull Requests 38 (Aussage), 214, 217, 220, 381, 399, 402, 697 (Teilergebnisse). Eine Übertragung auf beliebig viele Gruppen habe ich dort nicht gefunden.

**(2) SIR mit beliebig vielen Gruppen, lebenslange Immunität** [T]

- `facebookresearch/atlas-lean`, [Pull Request 58530](https://github.com/facebookresearch/atlas-lean/pull/58530), akiezun, Commit `93cf593`, 18.12.2026, 11:07 Uhr. 864 Zeilen, kein `sorry`. Auf dem Hauptzweig vom 17.12. steht der Satz noch als offenes Ziel.
- **Aussage:** der Satz von Guo, Li und Shuai (2006, Theorem 3.3), mit Geburten, Impfung und Todesfällen. Bei R0 > 1 und unzerlegbarem Netz ist das Gleichgewicht eindeutig, stabil und zieht alle Verläufe aus dem Inneren an.
- **Verhältnis [E]:** Eintrag 1 verlangt Immunitätsverlust (δ > 0) und enthält ihn nicht. Der Netzsatz enthält den Fall gleicher Sterberaten je Gruppe ohne geimpfte Neugeborene (δ = 0, κ = γ, WA = WI). Mathematisch ist das seit 2006 bekannt.

**(3) Drei ansteckende Stufen: instabiles Gleichgewicht** [T]

- [`sntntHb/hlth-20760-sir-ph-epidemic-lean4`](https://github.com/sntntHb/hlth-20760-sir-ph-epidemic-lean4), erster Commit 17.12.2026, 6:50 Uhr, auch auf [Zenodo](https://doi.org/10.5281/zenodo.25316726). 3215 Zeilen, kein `sorry`.
- **Aussage:** eine Bevölkerung, drei ansteckende Stufen, Immunitätsverlust, Impfung und Todesfälle. Für ein Zahlenbeispiel ist das Hurwitz-Kriterium verletzt. Dazu **lokale** Stabilität bei zwei Stufen (SAIRS) für alle Raten.
- **Grenze:** Beide Aussagen betreffen nur das charakteristische Polynom, nicht die Verläufe. Unser Beispiel mit drei **Immun**stufen ist ein anderes und beweist die Instabilität für Verläufe. Dass solche Stufen Instabilität bringen können, ist ohnehin seit 1981 bekannt.

**(4) Weitere Sätze in atlas-lean, bewiesen, aber weiter entfernt** [T]

- SIS mit mehreren Gruppen: Aussterben, und in Pull Request 55868 (16.12.) auch das Gleichgewicht. Keine Immunität.
- Eine Bevölkerung: SIRS mit Todesfällen durch die Krankheit (`SIRSDiseaseMortality.lean`), SIR und SEIR mit gekrümmter Ansteckung (`NonlinearIncidenceGlobalStability.lean`), SIRS mit Verhaltensreaktion (`EpidemicPopulationGameEDM`).
- Immunstufen in einer Stadt: `StagedWaningImmunity.lean` (Schwelle, lokale Stabilität bei sehr langsamem Verlust in Pull Request 55885), `SIRWSImmunityPartition.lean` (nur lokales Kriterium, mit Auffrischung durch Kontakt).

**(5) Nur ausgesprochen, nicht bewiesen** [T]

- `NetworkSIRSWanted.lean`, auf dem Hauptzweig von atlas-lean: **unser Grundmodell** auf ungerichteten Netzen mit gleichen Raten und Impfung, nach Ottaviano und Bonaccorsi (arXiv 1912.11287). Verlangt werden Aussterben bei R0 ≤ 1, Eindeutigkeit und lokale Stabilität. Konvergenz bei R0 > 1 wird nur für reguläre Netze mit überall gleichem Start verlangt. Die Vermutung von Gatti und Como steht dort nicht.
- `MultiGroupSAIRSGlobalStabilityWanted.lean`, Pull Request 41738: siehe Bericht vom 23.12., Abschnitt 8.3.
- `NetworkedSEIRSFlowsWanted.lean`, Pull Request 41485: SEIRS mit Reisenden, nur Gleichgewichte.

## 3. Vorschlag für den Neuheitssatz von Eintrag 1

Zum Einsetzen nach „For several populations, we know of proofs only under additional conditions“, den Satz dabei wie folgt ergänzen:

> For several populations, we know of proofs only under additional conditions or for special couplings. In a limited search of public Lean repositories, ended on 24 December 2026, we found no Lean proof of these theorems for networks. Earlier public Lean proofs treat neighbouring cases; we have read their statements but not checked the proofs: multi-group SIR with lifelong immunity (facebookresearch/atlas-lean, pull request 58530), a malaria model that couples humans with waning immunity to mosquitoes (bigdog69-lab, commit a679fb5), and the model with two infection stages for one city (lefttosolve-bio, pull request 769).

- „Novelty is unknown“ und der Hinweis auf Luo u. a. 2021 bleiben. Nicht „first“, nicht „new“, nicht „first formalization“.
- Für den **Netzsatz**: (1) und (2) als verwandte Arbeiten nennen. Nicht schreiben, frühere Lean-Beweise gebe es nur für eine einzelne Bevölkerung.

## 4. Was durchsucht wurde

| Quelle | Umfang | Tiefe |
|---|---|---|
| `lefttosolve-bio/left-to-solve-biology` | 1264 Pull Requests, alle Zweige, 95 Aufgaben | Alle Dateinamen und Aufgabentitel. Texte zu SIRS, SAIRS, SIS und Ross-Macdonald nach Stichworten, die Funde gelesen |
| Forks davon | 0thomas, bigdog69-lab, CaseyRDolan, keiichisince1986-bot | Alle Zweignamen, die Epidemie-Zweige im Text |
| `facebookresearch/atlas-lean`, Hauptzweig vom 17.12.2026 | 4293 Dateien zu Biologie, Dynamik und Differentialgleichungen | Volltext nach Stichworten, rund 20 Dateien in Teilen gelesen |
| atlas-lean, Vorschläge und Zweige | 57.793 Pull Requests, 22.665 Zweige, jeweils letzter Stand | Dieselben Ordner nach Stichworten, dazu 5668 Begleitseiten zur Epidemiologie |
| Palomar | 4190 Einträge über die öffentliche Suche | 24 Stichworte. Treffer zu „SIR“ und „epidemic“ betreffen Zufallsbäume und Räuber-Beute-Modelle |
| GitHub allgemein, andere Beweissysteme | 11 Websuchen | Nur Auszüge, drei Repos geholt, eines davon gelesen (3) |

## 5. Lücken

- Die GitHub-Codesuche über alle fremden Repos steht dieser Sitzung nicht offen. Ein Repo, das die Websuche nicht kennt, sehen wir nicht. Private Repos ohnehin nicht.
- Forks anderer Konten sind nicht durchsucht. Bei (1) lag der Beweis nur in einem Fork, das kann also wieder vorkommen.
- In atlas-lean zählen nur die genannten Ordner. Ein Beweis an ungewohnter Stelle oder in einer früheren, wieder gelöschten Fassung fällt durch.
- Kommentare und Entscheidungen auf den Seiten der Pull Requests sind nicht gelesen.
- Die Suche galt Lean-Repos. Die Lücken bei Fachartikeln (Luo u. a. 2021, Fan u. a. 2018, Thieme 1983) bestehen unverändert.
- Beide Repos wachsen täglich. Vor dem Einreichen lohnt eine kurze Wiederholung.
