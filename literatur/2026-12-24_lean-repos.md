# Nehmen öffentliche Lean-Repos etwas von uns vorweg?

Stand 24.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Anlass: Fremde Lean-Beweise zu Vermutung 15 für eine Stadt (`2026-12-23_vermutung-15-netz-langsame-impfung.md`, Abschnitt 8.3).
Verglichen mit den Aussagen von Palomar-Eintrag 1 (Commit `f152cfa`) und dem Netzsatz (`lean/SIRS/VaccinatedNetwork/GeneralStatement.lean`).

Zeichen: [T] Quelltext der Aussage oder Teile gelesen, [A] nur Suchauszug, [E] eigene, ungeprüfte Überlegung.
**Kein fremder Code wurde übersetzt oder nachgerechnet.** Commit-Daten setzen die Autoren selbst. Uhrzeiten in deutscher Zeit.

**Nachtrag vom Nachmittag des 24.12.2026:** Die Suche ist wiederholt, siehe Abschnitt 6. Zwei weitere Lean-Beweise zum Modell Ross-Macdonald kamen dazu, einer davon ist früher als der unter (1) genannte.

## 1. Antwort, Aussage für Aussage

| Unsere Aussage | Fremder Lean-Beweis gefunden? |
|---|---|
| **Eintrag 1:** Hauptsatz für Netz-SIRS, samt Vermutung von Gatti und Como | **Nicht gefunden.** Verwandt sind (1) und (2) in Abschnitt 2, beide sind nicht enthalten und enthalten ihn nicht [E] |
| Beliebige positive Sterberaten | **Nicht gefunden** |
| Gegenbeispiel mit 400 Städten | **Nicht gefunden** |
| Stufenmodell (1), beliebig viele ansteckende Stufen, gleiche Genesungsrate | **Nicht gefunden** |
| Stufenmodell (2), zwei ansteckende Stufen, ohne Impfung | **Für eine Stadt: ja**, bei R0 > 1 ganz enthalten im Beweis 769 (16.12.2026). Zwei weitere Beweise in Forks gelten nur für Starts im Inneren, `51fa2e1` zur Aussage 1133 und `59e1e76` zur Aussage 989, letzterer nur mit Geburten (`pruefungen/pr-179.md`). **Für mehrere Städte nicht gefunden**, bis auf Sonderfälle wie (1) |
| Stufenmodell (3), zwei Immunstufen | **Nicht gefunden** |
| Instabiles Beispiel mit drei Immunstufen | **Nicht gefunden.** Ein ähnliches Beispiel mit drei **ansteckenden** Stufen gibt es, siehe (3) |
| **Netzsatz SAIRS**, alle Raten | Der ganze Satz: **nicht gefunden.** Sonderfälle sind bewiesen: eine Stadt und (2). Mit (1) überschneidet er sich. Die erweiterte Fassung mit Todesfällen enthält (1) ganz, siehe Nachtrag dort |

## 2. Die nächsten Funde

**(1) Malaria-Modell Ross-Macdonald, zwei gekoppelte Gruppen** [T]

- **Nicht der früheste gefundene Beweis:** siehe Abschnitt 6, Punkt 1.
- Konto bigdog69-lab, Commit [`a679fb5`](https://github.com/bigdog69-lab/left-to-solve-biology/tree/oma/biology-ross-macdonald-proof), 16.12.2026, 6:38 Uhr. Fork-Zweig, kein Pull Request gefunden. 1104 Zeilen, kein `sorry`, kein `axiom`. Ein Protokoll desselben Kontos meldet „accepted“, es liegt im Zweig `oma/biology-ross-macdonald-review`, `verification/ross-macdonald/`.
- **Aussage:** Menschen mit nachlassender Immunität (SIRS) und Mücken (SI) stecken einander an. Bei R0 > 1 gibt es genau ein Gleichgewicht mit Infektion, es ist stabil, und alle Verläufe mit positivem Start laufen dorthin.
- **Voraussetzungen:** alle Raten positiv, Todesfälle durch die Krankheit erlaubt (Rate ≥ 0). Keine weitere Bedingung.
- **Verhältnis zum Netzsatz [E]:** Ohne Todesfälle durch die Krankheit und für Starts, bei denen die Zahl der Menschen im Gleichgewicht ist, ist es ein Sonderfall (Rechnung im Anhang): n = 2, WA = WI, κ = γ, Ansteckung nur zwischen den Gruppen. Die Zahl der Mücken ist beliebig. Mit Todesfällen durch die Krankheit geht der fremde Satz über unseren hinaus.
- **Verhältnis zu Eintrag 1 [E]:** nicht enthalten, weil Mücken nicht genesen und Eintrag 1 in jeder Stadt γ > 0 verlangt.
- **Herkunft:** Die Aufgabe stützt sich auf Djaoue, Richard, Perasso und Damakoa 2026 ([arXiv 2603.15201](https://arxiv.org/abs/2603.15201), hier nicht gelesen) und führt die globale Stabilität bei nachlassender Immunität als offen.
- **Nachtrag vom 24.12.2026, zur erweiterten Netzaussage:** Die Punkte „Verhältnis zum Netzsatz“ oben und im Anhang gelten der Fassung ohne Todesfälle. Die erweiterte Fassung (Pull Request 196, `lean/SIRS/FatalNetwork/Statement.lean`) erlaubt Todesfälle durch die Krankheit und **enthält den Satz ganz**, auch für mehr als zwei Gruppen mit einem Stadium. Dazu wird das Stadium in zwei geteilt und jede Gruppe in Einheiten ihrer Größe ohne Infektion gezählt. Beleg: `RossMacdonald.lean`, eine Lean-Herleitung zum Palomar-Entwurf des Netzsatzes (Pull Request 164, inzwischen hochgeladen als `RossMacdonald.lean.txt`). Eine andere Sitzung hat daraus die fremde Originalaussage in Lean hergeleitet. Ich selbst habe beides nur gelesen. Der fremde Beweis bleibt der frühere und gehört weiter genannt.
- **Nachtrag zur Herkunft:** Die Quelle ist inzwischen in Teilen gelesen, siehe `2026-12-24_netz-todesfaelle.md`, Abschnitt 5 (Pull Request 197).
- Vorarbeiten im selben Repo: Pull Requests 38 (Aussage), 214, 217, 220, 381, 399, 402, 697 (Teilergebnisse). Eine Übertragung auf beliebig viele Gruppen habe ich dort nicht gefunden.

**(2) SIR mit beliebig vielen Gruppen, lebenslange Immunität** [T]

- `facebookresearch/atlas-lean`, [Pull Request 58530](https://github.com/facebookresearch/atlas-lean/pull/58530), akiezun, Commit `93cf593`, 18.12.2026, 11:07 Uhr. 864 Zeilen, kein `sorry`. Auf dem Hauptzweig (Commit `59c1512`, eingetragen am 23.12.) steht der Satz noch als offenes Ziel.
- **Aussage:** der Satz von Guo, Li und Shuai (2006, Theorem 3.3), mit Geburten, Impfung und Todesfällen. Bei R0 > 1 und unzerlegbarem Netz ist das Gleichgewicht eindeutig, stabil und zieht alle Verläufe aus dem Inneren an.
- **Verhältnis [E]:** Eintrag 1 verlangt Immunitätsverlust (δ > 0) und enthält ihn nicht. Der Netzsatz enthält ihn ganz (δ = 0, κ = γ, WA = WI), siehe Anhang. Das hat die Gegenlese gefunden (`pruefungen/pr-183.md`), eine frühere Fassung sagte „nur zum Teil“. Mathematisch ist das seit 2006 bekannt.

**(3) Drei ansteckende Stufen: instabiles Gleichgewicht** [T]

- [`sntntHb/hlth-20760-sir-ph-epidemic-lean4`](https://github.com/sntntHb/hlth-20760-sir-ph-epidemic-lean4), erster Commit 17.12.2026, 6:50 Uhr, auch auf [Zenodo](https://doi.org/10.5281/zenodo.25316726). 3215 Zeilen, kein `sorry`.
- **Aussage:** eine Bevölkerung, drei ansteckende Stufen, Immunitätsverlust, Impfung und Todesfälle. Für ein Zahlenbeispiel ist das Hurwitz-Kriterium verletzt. Dazu **lokale** Stabilität bei zwei Stufen (SAIRS) für alle Raten.
- **Grenze:** Beide Aussagen betreffen nur das charakteristische Polynom, nicht die Verläufe. Unser Beispiel mit drei **Immun**stufen ist ein anderes und beweist die Instabilität für Verläufe. Dass solche Stufen Instabilität bringen können, ist ohnehin seit 1981 bekannt.

**(4) Weitere Sätze in atlas-lean, bewiesen, aber weiter entfernt** [T]

- SIS mit mehreren Gruppen: Aussterben, und in Pull Request 55868 (16.12.) auch das Gleichgewicht. Keine Immunität.
- Eine Bevölkerung: SIRS mit Todesfällen durch die Krankheit (`SIRSDiseaseMortality.lean`), SIR und SEIR mit gekrümmter Ansteckung (`NonlinearIncidenceGlobalStability.lean`), SIRS mit Verhaltensreaktion (`EpidemicPopulationGameEDM`).
- Immunstufen in einer Stadt: `StagedWaningImmunity.lean` (Schwelle, lokale Stabilität bei sehr langsamem Verlust in Pull Request 55885), `SIRWSImmunityPartition.lean` (nur lokales Kriterium, mit Auffrischung durch Kontakt).

**(5) Nur ausgesprochen, nicht bewiesen** [T]

- `NetworkSIRSWanted.lean`, auf dem Hauptzweig von atlas-lean: **unser Grundmodell** auf ungerichteten Netzen mit gleichen Raten und Impfung, nach Ottaviano und Bonaccorsi (arXiv 1912.11287). Verlangt werden Aussterben bei R0 ≤ 1, Eindeutigkeit, gleichmäßiges Fortbestehen der Infektion und lokale Stabilität, letztere nur, wenn die Impfrate höchstens so groß ist wie die Genesungsrate. Konvergenz bei R0 > 1 wird nur für reguläre Netze mit überall gleichem Start verlangt. Die Vermutung von Gatti und Como steht dort nicht.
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
| `facebookresearch/atlas-lean`, Hauptzweig, Commit `59c1512` (verfasst 17.12., eingetragen 23.12.2026) | 4293 Dateien zu Biologie, Dynamik und Differentialgleichungen | Volltext nach Stichworten, rund 20 Dateien in Teilen gelesen |
| atlas-lean, Vorschläge und Zweige | 57.793 Pull Requests, 22.665 Zweige, jeweils letzter Stand | Dieselben Ordner nach Stichworten, dazu 5668 Begleitseiten zur Epidemiologie |
| Palomar | 4190 Einträge über die öffentliche Suche | 24 Stichworte. Treffer zu „SIR“ und „epidemic“ betreffen Zufallsbäume und Räuber-Beute-Modelle |
| GitHub allgemein, andere Beweissysteme | 11 Websuchen | Nur Auszüge, drei Repos geholt, eines davon gelesen (3) |

## 5. Lücken

- Die GitHub-Codesuche über alle fremden Repos steht dieser Sitzung nicht offen. Ein Repo, das die Websuche nicht kennt, sehen wir nicht. Private Repos ohnehin nicht.
- Forks anderer Konten waren am Vormittag nicht durchsucht (Nachtrag: Abschnitt 6). Bei (1) lag der Beweis nur in einem Fork, das kann also wieder vorkommen.
- In atlas-lean zählen nur die genannten Ordner. Ein Beweis an ungewohnter Stelle oder in einer früheren, wieder gelöschten Fassung fällt durch.
- Kommentare und Entscheidungen auf den Seiten der Pull Requests sind nicht gelesen.
- Die Suche galt Lean-Repos. Die Lücken bei Fachartikeln (Luo u. a. 2021, Fan u. a. 2018, Thieme 1983) bestehen unverändert.
- Beide Repos wachsen täglich. Vor dem Einreichen lohnt eine kurze Wiederholung.

## 6. Wiederholung am Nachmittag des 24.12.2026

Anlass: Kontrolle vor dem Einreichen des Netzsatzes. Verglichen mit der erweiterten Netzaussage auf `main` (`lean/SIRS/FatalNetwork/Statement.lean`) und dem Palomar-Entwurf in Pull Request 164. Fremder Code wurde nur gelesen, nicht übersetzt.

**Ergebnis:** Einen Lean-Beweis des ganzen Netzsatzes oder der globalen Stabilität des SAIRS-Modells in mehreren Städten habe ich **nicht gefunden**. Zum Modell Ross-Macdonald gibt es zwei weitere Beweise.

1. **wzwzwz9394**, Commit [`d8d4c93`](https://github.com/wzwzwz9394/left-to-solve-biology/blob/d8d4c93fd6b0a9f26174a928059fa356e1f55419/proofs/ross-macdonald-waning-immunity-global-stability.lean), 11.12.2026, 22:17 Uhr UTC [T]
   - Zweig in einem Fork, kein Pull Request gefunden. 1901 Zeilen, kein `sorry`, kein `axiom`.
   - Dieselbe Aussage aus Pull Request 38 wie bei bigdog69-lab, gut vier Tage früher. Die Forkliste von GitHub nennt als letzte Änderung des Forks ebenfalls den 11.12.
   - Verhältnis: in der erweiterten Netzaussage enthalten, denn `palomar-netzsatz/RossMacdonald.lean.txt` (Pull Request 164) leitet genau diese Aussage her.
2. **Bakeas**, [`ross-macdonald-global-stability`](https://github.com/Bakeas/ross-macdonald-global-stability), Commit `c357a80` (Version 3.1.0, [Zenodo](https://doi.org/10.5281/zenodo.25362395)), 17.12.2026, 23:41 Uhr UTC, neueste Version 3.2.0 vom 22.12. [T]
   - `lean/RossMacdonaldMain.lean`, 9234 Zeilen, kein `sorry`, kein `axiom`. Das Repo nennt den Beweis von bigdog69-lab als früheren.
   - Satz `statement_T2`: wie oben, aber auch für r1 = 0 (niemand genest) oder r2 = 0 (Immunität bleibt) und für alle Starts ≥ 0 mit Infektion.
   - Verhältnis [E]: **nicht ganz enthalten.** Für r1, r2 > 0 deckt ihn dieselbe Datei ab. Bei r1 = 0, r2 > 0 und delt > 0 erfüllen die Menschen keine der Bedingungen (A), (B), (C). Die übrigen Fälle passen zu (C) (r2 = 0) oder (A) (delt = 0), sind für diesen Satz aber nicht in Lean hergeleitet.

**Ohne neuen Beweis für unsere Aussagen:**

- atlas-lean: Hauptzweig unverändert `59c1512`, seit dem Vormittag kein neuer oder geänderter Zweig oder Vorschlag. 41738 steht weiter bei `78e7157`, ist offen und enthält nur Aussagen. 33137 (SAIRS, eine Stadt) beweist Existenz und Eindeutigkeit des Gleichgewichts, die globale Stabilität ist nur ausgesprochen. Die Seiten beider Vorschläge kenne ich nur über eine automatische Zusammenfassung.
- wirewedoingthis, Fork von left-to-solve-biology, Commit `c416197`, 21.12.2026: SAIRS in einer Stadt für einen kleinen Bereich von Zahlenwerten, mit einem Python-Programm, kein Lean.
- Palomar, 4291 Einträge, 24 Stichworte: kein Treffer zu SAIRS, SIRS, Impfung oder endemischem Gleichgewicht.

**Umfang:** left-to-solve-biology mit seiner Forkliste (8 Seiten, rund 185 Konten), dazu 10 Websuchen. Keine Suche wurde von einem Sicherheitsfilter gestoppt.

**Lücken:** Die Forks wurden nur nach Zweignamen durchsucht, ein Beweis unter unpassendem Namen fällt durch. Von den Forks von atlas-lean sind nur drei Konten durchgesehen (neelsomani, akiezun, CharlesArnal). Die GitHub-Codesuche über fremde Repos steht weiter nicht offen.

**Folge für den Netzsatz:** Beide Beweise in Abstract, Erklärtext und Metadaten nennen. Der Zeitraum der fremden Beweise beginnt am 11.12., nicht am 15.12. (UTC). Nicht schreiben, der Netzsatz enthalte alle drei Beweise zu Ross-Macdonald ganz.

## Anhang: genaue Aussagen zu (1) und (2)

Aus dem Quelltext übertragen [T]. Die Umrechnungen am Ende jedes Teils sind [E] und müssen nachgerechnet werden.

### (1) Ross-Macdonald

**Fundstelle:** Konto bigdog69-lab, Commit `a679fb5669446dd307d0e0d156aaabdb03e373df`, 2026-12-16 05:38:38 UTC, [Datei im Fork](https://github.com/bigdog69-lab/left-to-solve-biology/blob/a679fb5669446dd307d0e0d156aaabdb03e373df/proofs/ross-macdonald-waning-immunity-global-stability.lean). Die bewiesene Aussage stammt aus [Pull Request 38](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/38) (theopavlove).

**Gleichungen**, in Anzahlen, durch keine Gesamtzahl geteilt:

```
S_h' = Lamh - betav*I_v*S_h - muh*S_h + r2*R_h
I_h' = betav*I_v*S_h - (muh + delt + r1)*I_h
R_h' = r1*I_h - (r2 + muh)*R_h
S_v' = Lamv - betah*S_v*I_h - muv*S_v
I_v' = betah*S_v*I_h - muv*I_v
```

Die Menschen haben S, I und R. Genesene gehen nach R und von dort mit Rate r2 zurück nach S. Mücken genesen nicht.

**Raten:** Lamh, Lamv, betah, betav, muh, muv, r1, r2 > 0, delt ≥ 0. Das Netz ist fest: Ansteckung nur zwischen Menschen und Mücken.

**Starts:** alle fünf Werte > 0, Gesamtzahlen beliebig. Verläufe werden als auf [0, ∞) definiert und positiv bleibend vorausgesetzt. Existenz wird nicht behauptet.

**Aussage** bei R0 > 1, mit R0 = √(betah·betav·Lamh·Lamv / (muh·muv²·(muh + delt + r1))): genau ein Gleichgewicht mit allen Werten > 0, Lyapunov-stabil, und jeder solche Verlauf läuft dorthin. Zu R0 ≤ 1 sagt der Satz nichts.

**Umrechnung [E]:** nur für delt = 0 und Starts mit S_h + I_h + R_h = Lamh/muh. Infiziert = a + y, α beliebig > 0.
Menschen, geteilt durch Lamh/muh: μ = muh, κ = γ = r1, δ = r2, ν = 0.
Mücken, geteilt durch Lamv/m mit einer frei gewählten Zahl 0 < m ≤ muv: μ = m, κ = γ = ν = muv − m, δ = 0. Ist m klein genug, passt jede Zahl von Mücken am Start.
WA = WI, Einträge betav·Lamv/m (Mücke zu Mensch) und betah·Lamh/muh (Mensch zu Mücke), Diagonale 0. Das ist unzerlegbar, und R0 stimmt überein.
**Nicht enthalten:** andere Gesamtzahlen der Menschen am Start und delt > 0. Als ganzer Satz ist er also kein Sonderfall.

### (2) Guo, Li und Shuai

**Fundstelle:** Konto akiezun, Commit `93cf593972071ba4c311a0d4f348be74f40d6b54`, 2026-12-18 10:07:55 UTC, [Pull Request 58530](https://github.com/facebookresearch/atlas-lean/pull/58530), Datei `Domains/Biology/Epidemiology/MultigroupSIRGlobalStability.lean`, Satz `exists_endemic_globallyStable`.

**Gleichungen**, in Anzahlen, durch keine Gesamtzahl geteilt:

```
S_k' = (1 - p_k)*Λ_k - (dS_k + θ_k)*S_k - Σ_j β_kj*S_k*I_j
I_k' = Σ_j β_kj*S_k*I_j - (dI_k + ε_k + γ_k)*I_k
```

Der Zustand hat nur S und I. Genesene und Geimpfte verlassen das System und kommen nicht zurück. dR kommt nur in der Menge der Starts vor.

**Raten und Netz:** Λ, dS, dI, dR > 0, 0 ≤ p < 1, θ, ε, γ ≥ 0, β ≥ 0 und unzerlegbar, mindestens eine Gruppe, endlich viele.

**Starts**, in jeder Gruppe: S, I > 0, S < S⁰ = (1 − p)Λ/(dS + θ) und S + I < Λ / min(dS, dI + ε, dR). Verläufe auf [0, ∞) werden vorausgesetzt.

**Aussage** bei R0 > 1, mit R0 als Spektralradius von F·V⁻¹, F = (β_ij·S⁰_i), V = diag(dI + ε + γ): Es gibt genau ein Gleichgewicht mit allen Werten > 0, es ist Lyapunov-stabil, und jeder solche Verlauf läuft dorthin. Zu R0 ≤ 1 sagt der Satz nichts.

**Umrechnung** (aus der Gegenlese, in Lean bestätigt: `pruefungen/code/pr-183/GuoLiShuai.lean.txt`): Weil niemand nach S zurückkehrt, ist unsere Rate μ frei wählbar.
Man nehme eine Zahl m mit 0 < m ≤ min(dS + θ, dI + ε + γ) in allen Gruppen und teile durch M_k = (1 − p_k)Λ_k/m. In den Buchstaben unseres Netzsatzes, α beliebig > 0:

| Netzsatz | Wert |
|---|---|
| μ | m |
| ν | dS + θ − m |
| κ = γ | dI + ε + γ − m |
| δ | 0 |
| WA = WI | β_kj·M_j |

R0 ist für jedes m gleich. Ist m klein genug, passt jeder Start. **Der Netzsatz enthält den fremden Satz also ganz.**
