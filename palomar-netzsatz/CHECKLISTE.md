# Checkliste für den Palomar-Eintrag zum Netzsatz

Stand 25.12.2026, Claude Opus 5.6. **Registriert am 25.12.2026 als [PALOMAR-2026-12-25-000226](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000226&version=1), Version 1.** Grundlage der eingereichten Aussage: `widerFatalTheorem` und `widerExtinctionTheorem` in `lean/SIRS/FatalNetwork/WiderMain.lean`, `unconditionalTheorem` in `Main.lean`, `counterexample` in `Counterexample/Final.lean`.

## Zweite Fassung mit Todesfällen (maßgeblich)

Die Punkte weiter unten beschreiben die erste Fassung ohne Todesfälle. Für die zweite gilt:

- [x] Pull Requests 196 (Beweis), 197 (Literatur), 198 (Prüfung) und 200 (Lesebericht zum Eintrag) sind auf `main`, die Texte verweisen darauf.
- [x] Lesebericht zum Eintrag verlinkt (`pruefungen/netzsatz-eintrag-fassung-2.md`). Er gilt für Commit 2ad28e4, danach nur „extra“ ergänzt und (C) als „lifelong immunity“ gekürzt.
- [x] Luo u. a. 2021 im Volltext gelesen (Literaturthread), Wortlaut angepasst. Vor dem Hochladen mit dem freigegebenen Wortlaut in Eintrag 1 vergleichen.
- [x] Muroya u. a. 2013 und 2014 sind enthalten: Modell und Annahmen vom Literaturthread am Volltext abgeglichen, in Lean hergeleitet (`Muroya.lean.txt`), auch die Gleichheit der R0 und der Fall R0 ≤ 1.
- [x] Lesung von Titel und Abstract durch Gemini 4 Neon (high), 24.12.2026, eingearbeitet.
- [x] Lesung von Titel und Abstract durch ChatGPT (Dot), 24.12.2026, verglichen mit `FatalNetwork/Statement.lean`, ohne Lean-Lauf. Zwei Präzisierungen, an Lean geprüft und eingearbeitet.
- [x] Suche in fremden Lean-Repos am Nachmittag des 24.12.2026 wiederholt: der ganze Satz nicht gefunden, zwei weitere Beweise zu Ross-Macdonald (wzwzwz9394, Bakeas) ergänzt.
- [x] Die vier geänderten Stellen im Abstract (Zeitraum, vier Beweise, Zusatz zu Ross-Macdonald, „we do not prove“ statt „open“) von Justus freigegeben (24.12.2026, Stand e6ac501).
- [x] Gegenbeispiel für Impfung nach der Geburt mit zusätzlich sterbenden Immunen (`verallgemeinerung/todesfaelle-netz-luecken/SATZ.md`, 7b und 7c, Pull Request 219) im Abstract, in den Texten und im Kommentar der Challenge genannt, ebenso der Satz zu Lean im letzten Absatz angepasst. Von einer anderen Sitzung gelesen, von Justus freigegeben (24.12.2026, Stand e0fdb1d vor dem Umsetzen auf `main`).
- [x] Gegenbeispiel als vierter Satz aufgenommen (`not_every_solution_converges`, Grundlage `lean/SIRS/FatalNetwork/Counterexample/`, Pull Request 232, geprüft in 234). Ersetzt den Hinweis auf den informellen Beweis. Von einer anderen Sitzung gelesen, Wortlaut von Justus freigegeben (24.12.2026, Stand 6db7b54).
- [x] Bedingung an die zusätzlichen Todesfälle der Immunen gelockert (mR ≤ mA und mR ≤ mI statt mR = 0), Abstract auf rund 450 Wörter gekürzt, vierter Satz um 0 < δI und δA = δI ergänzt. Beweis: Pull Request 252, geprüft in 255 (`pruefungen/pr-252.md`). Eintrag und Texte von einer anderen Sitzung gelesen (Teil 12 des Leseberichts). Rückfall: Commit dbb9965.
- [x] Wortlaut des neuen Abstracts von Justus freigegeben (25.12.2026, Stand eb08e5d).
- [x] Rückmeldung von Gemini 4 Neon zum neuen Abstract und zur Übersetzung (25.12.2026), an Lean geprüft und eingearbeitet, Lean unverändert.
- [x] Abstract nach Gemini und Dot von Justus freigegeben (25.12.2026, mit „by the weaker inequalities“, 454 Wörter). Die Freigabe gilt nur für den Wortlaut, nicht für die Einreichung.
- [x] Lesung der neuen Aussagen und Texte durch ChatGPT (Dot) am Stand eb08e5d, also mit dem Abstract vor den Änderungen nach Gemini (`pruefungen/gegenlesen-dot-netzsatz-2.md`). Kein Widerspruch, Befunde geprüft und eingearbeitet.
- [x] Suche in fremden Lean-Repos am 25.12.2026, 08:53 Uhr (UTC), wiederholt (Literaturthread): kein weiterer Beweis gefunden, die genannten Repos sind unverändert. Lücken: Forks nur nach Zweignamen, von den atlas-lean-Forks nur drei Konten, keine Codesuche auf GitHub. Das Datum im Abstract stimmt.
- [x] Pull Requests 250, 252 und 255 sind auf `main`, die Texte verweisen darauf.
- [ ] Beide Prüfungen auf GitHub grün, am Commit nach dem Merge.
- [x] Frühere Fassung von Titel und Abstract von Justus freigegeben (24.12.2026, Stand ebcc06d). Für jede Änderung am Abstract gilt: nur mit neuer Freigabe.

## Angaben im Formular (nach der Einreichung nicht mehr ändern)

| Feld | Wert |
|---|---|
| Projektpfad | `lean` |
| Vergleichsdatei | `lean/comparator-network-sairs.json` |
| Metadaten | `palomar-netzsatz/formalization.yaml` |
| Commit | erst nach dem Merge |

## Fertig

- [x] `lean/ChallengeNetworkSAIRS.lean` (drei Aussagen, nur Mathlib) und `lean/SolutionNetworkSAIRS.lean` bauen, Kernel-Nachprüfung der Lösungsdatei bestanden. Grundlage: `everyNetworkTheorem`, Commit f2943a0 (Pull Request 165), geprüft in Pull Request 174.
- [x] Prüfskripte um das dritte Paar erweitert, mit eigenen Negativkontrollen. Alte Prüfungen unverändert.
- [x] Entwurf der Metadaten und des englischen Textes.
- [x] Krankheitstabelle gestrichen: Sie prüfte Bedingungen, die es nicht mehr gibt. Letzter Stand in Commit e67654e. Was das Modell weglässt, steht jetzt in `EXPLAINER.md`.
- [x] Mit der unabhängigen Fassung `ChallengeN` aus Pull Request 174 verglichen, siehe unten.

## Offen

- [x] **Nicht als neu dargestellt:** lebenslange Immunität bei gleichen Raten (Theorem 14 in arXiv 2202.02993), ebenso Aussterben und genau ein Gleichgewicht bei gleichen Raten (Theoreme 5, 6, 9).
- [x] **Wortlaut in allen Texten:** nicht „jeder Verlauf mit Infizierten“, sondern jeder Verlauf, bei dem am Anfang noch jemand andere anstecken kann. „Für alle Raten“ nur zusammen mit den Voraussetzungen.
- [x] **Frühere Beweise für eine Stadt genannt**, mit Link, Datum (UTC) und dem Zusatz, dass wir sie nicht geprüft haben: drei fremde öffentliche Lean-Beweise, laut Commit-Daten rund eine Woche älter als unserer, sind in Metadaten und Text genannt (Grundlage: Literaturbericht in Pull Request 173, Abschnitt 8). Nur 769 enthält den Beweis selbst. 1133 und 989 enthalten nur die Aussage, die Beweise liegen in Forks (Commits 51fa2e1 und 59e1e76) und gelten nur für Starts im Inneren, 989 nur mit Geburten (Pull Request 185, Befund 1).
- [x] Laufzeit bei GitHub: Der dritte Vergleich beginnt mit frischem `.lake`. Grenze des Schritts Build deshalb von 45 auf 75 Minuten erhöht. Erster Lauf mit drei Vergleichen: 24 Minuten, die alte Grenze hätte also gereicht. Die Laufzeit schwankt aber (vorher rund 28 Minuten mit zwei).
- [x] Andere Sitzung hat Aussagen, Übersetzung, Texte und Skripte gelesen (Pull Request 175, `pruefungen/pr-164.md`): Lean bestanden, vier mittlere und neun kleine Textbefunde, alle am Original oder am Beweis nachgesehen und eingearbeitet.
- [x] Veröffentlichte Fassung von Ottaviano u. a. 2023 mit arXiv v2 verglichen (frei zugänglich bei iris.polito.it, Handle 11583/2993453): Modell, Annahme 1, Lemma 2 mit (6), (9), (10), Theoreme 4, 5, 6, 9, 14, 15 und die offene Frage stimmen überein. ChatGPT (Dot) kam zum selben Ergebnis. Die Beweise wurden nicht verglichen.
- [x] Andere Sitzung hat das gekürzte Abstract gelesen (Stand 5aa0694, `pruefungen/pr-164.md`, Abschnitt 11): bestanden, drei kleine Änderungen, eingearbeitet.
- [ ] Abstract Justus im Wortlaut zeigen, übernimmt der Koordinator. Danach keine Änderung mehr ohne neue Freigabe.
- [x] Gegenlese durch ein fremdes Modell: ChatGPT (Dot), kein mathematischer Einwand, fünf Textbefunde (`pruefungen/gegenlesen-dot-netzsatz.md`). Kein Lean-Lauf, innere Hilfssätze nicht nachgerechnet. Gemini kennt nur Titel und Abstract.
- [ ] Vor der Einreichung kurz nachsehen, ob in den fremden Lean-Repos etwas dazugekommen ist, auch in atlas-lean 41738.
- [x] 165, 174 und 175 sind auf `main`.
- [x] **Eine einzelne Stadt ist eingeschlossen**, an den Lean-Aussagen geprüft, siehe unten.
- [x] Genauere Suche in öffentlichen Lean-Repos eingearbeitet (Pull Request 183, `literatur/2026-12-24_lean-repos.md`): der ganze Satz nicht gefunden, zwei fremde Beweise mit mehreren Gruppen überschneiden sich mit ihm, einen davon enthält er ganz, siehe unten.
- [ ] 181 (mit `GuoLiShuai.lean.txt`) und 183 vor diesem Pull Request mergen, die Texte verweisen darauf.
- [x] Auf Wunsch von Justus (24.12.2026) ergänzt: die übrigen Starts bei R0 > 1 als Teil von `convergence`, und ein Absatz dazu, was der Satz für Dauerwellen im Modell heißt.
- [x] Andere Sitzung hat die Änderungen bis efa54da gelesen, auch die geänderte Aussage `convergence` (`pruefungen/pr-164.md`, Abschnitte 8 und 9): bestanden, eine empfohlene und vier kleine Änderungen, alle eingearbeitet. Ebenso den Stand 82256cc (Abschnitt 10): bestanden, zwei kleine Änderungen, eingearbeitet.
- [ ] Einreichen: nur Justus. Die Reihenfolge mit Eintrag 1 entscheidet er. Der eigene Eintrag zu Vermutung 15 (`palomar-vermutung-15/`) ist zurückgezogen, dieser hier tritt an seine Stelle.

## Rückmeldungen zum Abstract vom 24.12.2026

Grundlage des jetzigen Abstracts ist die Kurzfassung des Begleitchats (Claude Opus 5.6). Dazu kam eine Rückmeldung von Gemini 4 Neon, das nur Titel und Abstract einer früheren Fassung kannte. Beides ist an `ChallengeNetworkSAIRS.lean` geprüft.

| Punkt von Gemini | Befund | Folge |
|---|---|---|
| γ + μ > 0 fehle bei Vermutung 15 | kein Fehler: folgt aus R0 > 1, das die Vermutung voraussetzt, ebenso β_A + β_I > 0 (`valid_of_one_lt` in `EineStadt.lean.txt`) | steht jetzt ausdrücklich da |
| Anteile ≥ 0 mit Summe 1, endlich viele Städte | stimmt (`Admissible`, `Fin n`) | übernommen |
| Startbedingung als Formel | stimmt (`Infectious`) | übernommen |
| R0 ≤ 1: Konvergenz und Stabilität | in `extinction` bewiesen | übernommen |
| Beide Stadien in jeder Stadt > 0 | in `convergence` bewiesen | übernommen |
| Guo, Li, Shuai: verschiedene Sterberaten | Der fremde Satz erlaubt sie, er ist trotzdem ganz enthalten, siehe unten. In Lean hergeleitet | Wortlaut bleibt, Einzelheiten in den Metadaten |
| Ross-Macdonald: dieselbe Bedingung für Mücken? | nein, ihre Zahl ist beliebig, siehe unten | Einzelheiten in den Metadaten |
| Fortschritt gegenüber der Quelle | stimmt | übernommen |
| „unstable“, „in the source“ | stimmt | übernommen |
| Titel „multi-group“ | so heißt das Modell in der Quelle | übernommen, im Text bleibt „city“ |
| Erklärung der Next-Generation-Matrix | im Abstract nur noch genannt | erklärt in `EXPLAINER.md` |
| Ein Modell oder mehrere | Beweise und Texte: nur Claude Opus 5.6. Rückmeldung von Gemini unter `review` | Wortlaut bleibt |
| „no mathematician has read“ schärfen | stimmt so | bleibt |
| LaTeX | alle Einträge hier verwenden einfachen Text | nicht übernommen |

Abweichungen von der Kurzfassung: „always settles“ nur mit den Voraussetzungen; bei den drei Beweisen für eine Stadt gelten zwei nur für Starts im Inneren; Daten der fremden Beweise bleiben im Abstract, die Links stehen unter `related_formalizations`; was die Quelle zu R0 ≤ 1 und zum Gleichgewicht schon beweist, ist wieder genannt; „open“ nur für nachlassende Immunität; Suchdaten getrennt nach Artikeln und Lean-Repos.

## Lean gegen das Original (arXiv 2202.02993v2)

| Original | Lean | Unterschied |
|---|---|---|
| α, δ_A, δ_I, γ in allen Gruppen gleich | je Stadt | allgemeiner |
| β_A und β_I beide irreduzibel, Diagonale positiv | nur β_A + β_I irreduzibel | allgemeiner |
| γ ≥ 0 | γ + μ > 0 | lebenslange Immunität nur mit Geburten |
| Theoreme 5, 6: R0 < 1, ohne Impfung auch R0 = 1 | `extinction`: R0 ≤ 1 | allgemeiner |
| Theoreme 9, 14, 15, zweiter Teil von Theorem 4 | `convergence`: R0 > 1 | allgemeiner (Raten je Stadt, keine Bedingung an das Gleichgewicht), für γ + μ > 0 |
| Theorem 10: örtliche Stabilität unter anderen Bedingungen | in `convergence` enthalten, soweit unsere Voraussetzungen gelten | allgemeiner |
| offene Frage: β_A ≠ β_I, δ_A ≠ δ_I | `convergence` | enthalten |
| Starts bei R0 > 1 im Inneren (Theoreme 5 und 6: ganz Γ) | alle Starts in Γ̄: wo noch jemand andere anstecken kann (`Attracts`), und die übrigen (`Fades`, genau die Verneinung) | allgemeiner |

**R0 im Original [in Pull Request 174 von einer zweiten Sitzung nachgerechnet, von keinem uns bekannten Menschen]:** Die gedruckte Matrix trägt die Sterberate der angesteckten Gruppe i, die Matrix der nächsten Generation braucht die der ansteckenden Gruppe j. Bei gleichen Sterberaten ist beides gleich. In 2000 zufälligen Beispielen mit zwei Gruppen wich die gedruckte Formel um bis zu 45 % ab. Wir verwenden j. Der Beweis zum Gleichgewicht im Original rechnet ebenfalls mit j. Bestätigt haben den Index auch ChatGPT (Dot) mit eigener Rechnung und die Lean-Datei in atlas-lean 41738, die ihn ausdrücklich gegenüber der Quelle berichtigt. Den Kommentar eines Prüfprogramms dort hat nur Dot gesehen.

## Vergleich mit `ChallengeN` aus Pull Request 174

| Punkt | dort | hier |
|---|---|---|
| Voraussetzungen | jede Stadt erreicht jede in einem oder mehreren Schritten | `IsIrreducible` von β_A + β_I, dasselbe |
| Verlauf | stetig für t ≥ 0, Ableitung nur für t > 0 | Ableitung für t ≥ 0, bei 0 einseitig. Dort formal etwas schwächer verlangt, gleichwertig, weil die rechten Seiten stetig sind |
| R0 | Eigenwerte der 2n×2n-Matrix F V⁻¹ | Spektralradius der n×n-Matrix der nächsten Generation. Dass beides dieselbe Schwelle gibt, ist dort in Lean bewiesen |
| R0 ≤ 1, R0 > 1 | `dies_out`, `settles` | `extinction`, `convergence`, derselbe Inhalt. Hier zusätzlich die Starts ohne Ansteckungsfähige, S < S₀ und R > 0, falls in der Stadt jemand immun wird |
| Vermutung 15 | eigener Satz | in `convergence` mit n = 1 enthalten, siehe unten |

## Eine einzelne Stadt (n = 1)

In Lean aus den drei Aussagen des Eintrags hergeleitet, `EineStadt.lean.txt`, nur die drei Standardaxiome. Nachmachen: Datei als `lean/EineStadt.lean` ablegen, `lake build SolutionNetworkSAIRS`, dann `lake env lean EineStadt.lean`.

| Frage | Ergebnis |
|---|---|
| Was heißt „unzerlegbar“? | genau β_A + β_I > 0 (`irreducible_iff`, `valid_iff`) |
| β_A = β_I = 0 | **ausgeschlossen**, R0 wäre 0. Dort steckt sich niemand an, die Vermutung betrifft den Fall nicht |
| R0 | genau die Formel aus arXiv 2109.05122, Lemma 2 (`R0_eq`) |
| Vermutung 15 | folgt aus `convergence` für α > 0, δ_I + μ > 0, übrige Raten ≥ 0. γ + μ > 0 und β_A + β_I > 0 folgen aus R0 > 1 (`valid_of_one_lt`, `conjecture15`) |
| Starts | alle in Γ̄ mit A > 0, oder mit I > 0 und β_I > 0. Das Innere ist enthalten |
| Gegenüber `lean/ChallengeSAIRS.lean` | dieselben Voraussetzungen und Starts |
| R0 ≤ 1 | `extinction` gilt auch für eine Stadt, braucht aber γ + μ > 0 und β_A + β_I > 0 |

## Fremde Beweise mit mehreren Gruppen: was der Netzsatz davon enthält

**Guo, Li, Shuai (93cf593): ganz. Ross-Macdonald (a679fb5): nur zum Teil.** Eine frühere Fassung dieser Tabelle legte μ = dS fest und kam deshalb auch beim ersten nur auf einen Teil. Berichtigt nach dem Gegenlesen: Kehrt in einer Gruppe niemand aus der Immunität zurück, ist μ dort frei wählbar. Der Teil zu Guo, Li, Shuai ist von der Gegenlese-Sitzung in Lean aus `convergence` hergeleitet (`pruefungen/code/pr-183/GuoLiShuai.lean.txt`) und hier von Hand nachgerechnet. Ross-Macdonald ist nur von Hand gerechnet.

Gleichungen und Voraussetzungen der fremden Sätze stammen aus dem Anhang von `literatur/2026-12-24_lean-repos.md`. Links die Buchstaben des Eintrags, rechts die fremden. Immer β_A = β_I = W, δ_A = δ_I, α beliebig > 0, dann verhält sich A + I wie eine einzige Stufe.

| | Ross-Macdonald, Menschen | Ross-Macdonald, Mücken | Guo, Li, Shuai, Gruppe k |
|---|---|---|---|
| Freie Zahl | keine | 0 < m ≤ muv | 0 < m ≤ min(dS + θ, dI + ε + γ) |
| Geteilt durch | N_h = Lamh/muh | N_v = Lamv/m | M = (1 − p)Λ/m |
| μ | muh | m | m |
| ν | 0 | muv − m | dS + θ − m |
| δ_A = δ_I | r1 | muv − m | dI + ε + γ − m |
| γ | r2 | 0 | 0 |
| W | durch Mücken: betav·N_v | durch Menschen: betah·N_h | durch Gruppe j: β_kj·M_j |
| R | R_h/N_h | 1 − (S_v + I_v)/N_v | 1 − (S + I)/M |
| Erlaubte Starts | nur Gesamtzahl N_h | alle, m klein genug wählen | alle, m klein genug wählen |
| Nicht enthalten | delt > 0, andere Gesamtzahlen am Start | nichts | nichts |

Probe für die Gruppen ohne Rückkehr: Mit R = 1 − S − (A + I) folgt R' = ν·S + δ_A·(A + I) − μ·R, wie im Modell. R0 hängt nicht von m ab.

## Namen

Buchstaben in der Bibliothek und in den Klartexten: κ, γ, δ für δ_A, δ_I, γ hier.
