# Checkliste für den dritten Palomar-Eintrag: Netzsatz

Stand 23.12.2026, Claude Opus 5.6. **Entwurf, nichts eingereicht, Umfang der Aussagen offen.**

## Angaben im Formular (nach der Einreichung nicht mehr ändern)

| Feld | Wert |
|---|---|
| Projektpfad | `lean` |
| Vergleichsdatei | `lean/comparator-network-sairs.json` |
| Metadaten | `palomar-netzsatz/formalization.yaml` |
| Commit | erst nach dem Merge |

## Fertig

- [x] `lean/ChallengeNetworkSAIRS.lean` (fünf Aussagen, nur Mathlib) und `lean/SolutionNetworkSAIRS.lean` bauen, Kernel-Nachprüfung der Lösungsdatei bestanden.
- [x] Prüfskripte um das dritte Paar erweitert, mit eigenen Negativkontrollen. Alte Prüfungen unverändert.
- [x] Entwurf der Metadaten und des englischen Textes, Krankheitstabelle.

## Offen

- [ ] **Umfang**, Stand 23.12.2026, 22:23 UTC laut Koordinator, endgültig erst, wenn Lean steht: je Stadt δ_A ≤ δ_I **oder** γ + ν ≤ δ_I **oder** γ = 0 (Bibliothek: κ ≤ γ, δ + ν ≤ γ, δ = 0), dazu R0 ≤ 1 für alle Raten. Bisher nur von Hand (166, Prüfung 169). Danach Aussagen, Kopf der Aussagedatei, Metadaten und Texte anpassen; `KRANKHEITEN.md` ist schon umgestellt.
- [ ] **Nicht als neu darstellen:** lebenslange Immunität bei gleichen Raten ist Theorem 14 in arXiv 2202.02993.
- [ ] **Wortlaut in allen Texten:** nicht „jeder Verlauf mit Infizierten“, sondern jeder Verlauf, bei dem am Anfang noch jemand andere anstecken kann. „Für alle Raten“ nur zusammen mit den Voraussetzungen (bei R0 ≤ 1: α, δ, γ + μ > 0 in den Buchstaben der Bibliothek, und ein zusammenhängendes Netz).
- [x] Laufzeit bei GitHub: Der dritte Vergleich beginnt mit frischem `.lake`. Grenze des Schritts Build deshalb von 45 auf 75 Minuten erhöht. Erster Lauf mit drei Vergleichen: 24 Minuten, die alte Grenze hätte also gereicht. Die Laufzeit schwankt aber (vorher rund 28 Minuten mit zwei).
- [ ] Andere Sitzung liest Aussagen gegen das Original, Übersetzung, Texte und Skripte.
- [ ] Veröffentlichte Fassung von Ottaviano u. a. 2023 vergleichen, soweit zugänglich. Bisher nur arXiv v2.
- [ ] Abstract Justus im Wortlaut zeigen, erst wenn der Umfang feststeht.
- [ ] Gegenlese durch ein fremdes Modell, falls Justus das möchte. Bisher hat keines den Netzsatz gelesen.
- [ ] atlas-lean 41738 vor der Einreichung noch einmal ansehen.
- [ ] Einreichen: nur Justus, erst nach Eintrag 1.

## Lean gegen das Original (arXiv 2202.02993v2)

| Original | Lean | Unterschied |
|---|---|---|
| α, δ_A, δ_I, γ in allen Gruppen gleich | je Stadt | allgemeiner |
| β_A und β_I beide irreduzibel, Diagonale positiv | nur β_A + β_I irreduzibel | allgemeiner |
| γ ≥ 0 | γ > 0 | **enger**, Theorem 14 fehlt |
| Theorem 15: δ_A = δ_I, δ > ν_i, (μ_i + ν_i)S_i* ≥ γR_i* | `globallyStable_of_equal_recovery`: δ_A = δ_I, ν ≤ δ_I | allgemeiner für γ > 0 |
| offene Frage: β_A ≠ β_I, δ_A ≠ δ_I | `globallyStable`, `globallyStable_of_rates` | nur unter (d) oder (e) |

**R0 im Original [unsere Lesart, ungeprüft]:** Die gedruckte Matrix trägt die Sterberate der angesteckten Gruppe i, die Matrix der nächsten Generation braucht die der ansteckenden Gruppe j. Bei gleichen Sterberaten ist beides gleich. In 2000 zufälligen Beispielen mit zwei Gruppen wich die gedruckte Formel um bis zu 45 % ab. Wir verwenden j. Der Beweis zum Gleichgewicht im Original rechnet ebenfalls mit j.

## Namen

`CondD`, `CondE`, `CondE'` entsprechen (d), (e), (e') in `verallgemeinerung/impfung-netz-langsam/SATZ.md`. Buchstaben dort und in der Bibliothek: κ, γ, δ für δ_A, δ_I, γ hier.
