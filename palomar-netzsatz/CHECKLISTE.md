# Checkliste für den dritten Palomar-Eintrag: Netzsatz

Stand 23.12.2026, Claude Opus 5.6. **Entwurf, nichts eingereicht.** Aussage noch nicht endgültig, siehe „Offen“.

## Angaben im Formular (nach der Einreichung nicht mehr ändern)

| Feld | Wert |
|---|---|
| Projektpfad | `lean` |
| Vergleichsdatei | `lean/comparator-network-sairs.json` |
| Metadaten | `palomar-netzsatz/formalization.yaml` |
| Commit | erst nach dem Merge |

## Fertig

- [x] `lean/ChallengeNetworkSAIRS.lean` (vier Aussagen, nur Mathlib) und `lean/SolutionNetworkSAIRS.lean` bauen, Kernel-Nachprüfung der Lösungsdatei bestanden. Grundlage: `lifelongUnconditionalTheorem` und `lifelongThresholdTheorem`, Commit 1a5b763 (Pull Request 165).
- [x] Prüfskripte um das dritte Paar erweitert, mit eigenen Negativkontrollen. Alte Prüfungen unverändert.
- [x] Entwurf der Metadaten und des englischen Textes, Krankheitstabelle.

## Offen

- [ ] **Prüfung des Satzes in der Bibliothek** mit γ = 0 (Commit 1a5b763) abwarten. Ohne γ = 0 bestanden, Bericht in Pull Request 170.
- [x] **Nicht als neu dargestellt:** lebenslange Immunität bei gleichen Raten (Theorem 14 in arXiv 2202.02993), ebenso Aussterben und genau ein Gleichgewicht bei gleichen Raten (Theoreme 5, 6, 9).
- [x] **Wortlaut in allen Texten:** nicht „jeder Verlauf mit Infizierten“, sondern jeder Verlauf, bei dem am Anfang noch jemand andere anstecken kann. „Für alle Raten“ nur zusammen mit den Voraussetzungen.
- [x] **Eine Stadt nicht als neu dargestellt:** drei fremde öffentliche Lean-Beweise, laut Commit-Daten rund eine Woche älter als unserer, sind in Metadaten und Text genannt (Grundlage: Literaturbericht in Pull Request 173, Abschnitt 8).
- [ ] **Endfassung voraussichtlich ohne Bedingungen** bei R0 > 1. Handbeweis in Pull Request 171, Prüfung in 172, Lean wird gebaut. Danach Aussagen und Texte noch einmal umstellen. Dann ist SEIRS ganz enthalten, die Lücke bei Fan u. a. 2018 und Thieme 1983 wiegt schwerer.
- [x] Laufzeit bei GitHub: Der dritte Vergleich beginnt mit frischem `.lake`. Grenze des Schritts Build deshalb von 45 auf 75 Minuten erhöht. Erster Lauf mit drei Vergleichen: 24 Minuten, die alte Grenze hätte also gereicht. Die Laufzeit schwankt aber (vorher rund 28 Minuten mit zwei).
- [ ] Andere Sitzung liest Aussagen gegen das Original, Übersetzung, Texte und Skripte.
- [ ] Veröffentlichte Fassung von Ottaviano u. a. 2023 vergleichen, soweit zugänglich. Bisher nur arXiv v2.
- [ ] Abstract Justus im Wortlaut zeigen, erst wenn die Prüfung bestanden ist.
- [ ] Gegenlese durch ein fremdes Modell, falls Justus das möchte. Bisher hat keines den Netzsatz gelesen.
- [ ] atlas-lean 41738 vor der Einreichung noch einmal ansehen.
- [ ] Einreichen: nur Justus, erst nach Eintrag 1.

## Lean gegen das Original (arXiv 2202.02993v2)

| Original | Lean | Unterschied |
|---|---|---|
| α, δ_A, δ_I, γ in allen Gruppen gleich | je Stadt | allgemeiner |
| β_A und β_I beide irreduzibel, Diagonale positiv | nur β_A + β_I irreduzibel | allgemeiner |
| γ ≥ 0 | γ + μ > 0 | lebenslange Immunität nur mit Geburten |
| Theoreme 5, 6: R0 < 1, ohne Impfung auch R0 = 1 | `extinction`: R0 ≤ 1 | allgemeiner |
| Theorem 9, zweiter Teil von Theorem 4 | `equilibrium` | allgemeiner (Raten je Stadt) |
| Theorem 14: γ = 0 | `convergence`, dritte Bedingung | allgemeiner (Raten je Stadt), für μ > 0 |
| Theorem 15: δ_A = δ_I, δ > ν_i, (μ_i + ν_i)S_i* ≥ γR_i* | `convergence`, erste Bedingung: δ_A ≤ δ_I | allgemeiner |
| Theorem 10: örtliche Stabilität unter anderen Bedingungen | fehlt | **nicht enthalten** |
| offene Frage: β_A ≠ β_I, δ_A ≠ δ_I | `convergence` | nur unter einer der drei Bedingungen |

**R0 im Original [unsere Lesart, ungeprüft]:** Die gedruckte Matrix trägt die Sterberate der angesteckten Gruppe i, die Matrix der nächsten Generation braucht die der ansteckenden Gruppe j. Bei gleichen Sterberaten ist beides gleich. In 2000 zufälligen Beispielen mit zwei Gruppen wich die gedruckte Formel um bis zu 45 % ab. Wir verwenden j. Der Beweis zum Gleichgewicht im Original rechnet ebenfalls mit j.

## Namen

Buchstaben in der Bibliothek und in den Klartexten: κ, γ, δ für δ_A, δ_I, γ hier.
