# Checkliste für den zweiten Palomar-Eintrag: Vermutung 15, eine Stadt

**Zurückgezogen am 24.12.2026 von Justus, nicht registriert.** An die Stelle tritt der Netzsatz, siehe [`palomar-netzsatz/CHECKLISTE.md`](../palomar-netzsatz/CHECKLISTE.md). Die Angabe, es sei keine frühere Lösung gefunden, ist überholt: Drei ältere fremde Lean-Beweise sind bekannt, dort genannt und von uns nicht geprüft. Der Rest dieser Datei ist der alte Stand.

Stand 23.12.2026, Claude Opus 5.6. **Nichts eingereicht**. Aussage, Texte und Prüfskripte hat eine andere Sitzung gelesen (`pruefungen/pr-128.md`, Pull Request 133), die Befunde sind eingearbeitet.

## Zwei Einträge aus einem Repo: erlaubt

Gelesen am 23.12.2026: [CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/47eb9e891fe247d781b4a554a10f2160c7e6845a/CONTRIBUTING.md) und [How to submit](https://palomar-registry.org/how-to-submit).

- **Ein Eintrag entspricht genau einer Vergleichsdatei** (Abschnitt 2 dort). Ein Repo mit mehreren wird mehrmals eingereicht, je mit eigenem Pfad. Auch derselbe Commit darf das sein.
- Aussage- und Lösungsdatei dürfen anders heißen. Die Vergleichsdatei muss im Lean-Projekt liegen und auf `.json` enden.
- Die Metadaten dürfen überall im Repo liegen, müssen aber genau `formalization.yaml` heißen. Deshalb der eigene Ordner.
- Eine spätere Fassung eines Eintrags muss Repo, Projektpfad und Vergleichspfad behalten. **Die Pfade unten also nach der Einreichung nicht mehr ändern.**
- Dass der erste Eintrag vorher registriert sein muss, steht in den Regeln **nicht**. Nach Entscheidung vom 23.12.2026 darf dieser Eintrag auch zuerst eingereicht werden. Die Texte setzen Eintrag 1 nicht voraus.

## Angaben im Formular

| Feld | Wert |
|---|---|
| Repo | `Justus42/sirs-global-stability` |
| Commit | der volle SHA auf `main`, erst nach dem Merge |
| Projektpfad | `lean` |
| Vergleichsdatei | `lean/comparator-sairs.json` |
| Metadaten | `palomar-vermutung-15/formalization.yaml` (nicht leer lassen, sonst gilt die Datei von Eintrag 1) |
| Bestehende Palomar-ID | leer, es ist ein neuer Eintrag |

## Dateien

| Datei | Inhalt |
|---|---|
| `lean/ChallengeSAIRS.lean` | zwei Aussagen, nur Mathlib, in den Buchstaben des Originals, unter den empfohlenen 300 Zeilen und 32 KiB |
| `lean/SolutionSAIRS.lean` | dieselben Definitionen, Übersetzung aus `lean/SIRS/VaccinatedStages/` |
| `lean/comparator-sairs.json` | `SAIRS.solutions`, `SAIRS.conjecture15` |
| `formalization.yaml`, `EXPLAINER.md` | Texte dieses Ordners |
| `lean/lakefile.toml`, `lean/scripts/` | zweites Paar eingetragen. Alle bisherigen Prüfungen bleiben, das zweite Paar wird genauso geprüft, mit eigenen Negativkontrollen |

Die Übersetzung in `SolutionSAIRS.lean` folgt der unabhängigen Fassung des Prüfers von Pull Request 113 (`pruefungen/code/pr113_eigene_fassung.lean.txt`), erweitert auf alle Raten.

## Lean gegen das Original

Verglichen mit dem LaTeX-Quelltext von arXiv 2109.05122v1, vom Verfasser der Datei und danach von einer anderen Sitzung.

| Original | Lean |
|---|---|
| System (1) | `Rates.dS`, `dA`, `dI`, `dR`, gleiche Buchstaben |
| R0, Formel (5) | `Rates.R0`, dieselbe Formel |
| Menge Γ̄ | `Admissible` |
| Vermutung 15: global asymptotisch stabil im Inneren von Γ̄, falls R0 > 1 | `conjecture15`: genau ein Gleichgewicht mit Infektion, stabil, zieht alle Starts mit Ansteckungsfähigen an, das Innere ist enthalten |
| keine Angabe zu Vorzeichen | α > 0, δ_I + μ > 0, übrige ≥ 0 |

**Randfall:** Wird nie jemand immun (δ_A = δ_I = ν = 0), ist im Gleichgewicht R = 0, es liegt also am Rand. Das steht in allen Texten.

## Fremde Lean-Arbeit

Am 23.12.2026 angesehen, nur gelesen, nichts kommentiert:

- **atlas-lean 33137** (Commit `c21397f`): am 22.12. vom dortigen Gutachter freigegeben, die Freigabe am 23.12. zurückgesetzt, weil sich die Basis geändert hatte. Offen, nicht gemergt. Bewiesen sind Lösungen, R0 und genau ein Gleichgewicht im Inneren. Theorem 11, 12 und 14 sind offene Ziele. Im Code steht ausdrücklich, dass Vermutung 15 nicht dabei ist.
- **atlas-lean 41738** (Commit `78e7157`): ebenfalls am 22.12. freigegeben, nur Aussagen zum Modell mit mehreren Gruppen.

Beide stehen unter `related_formalizations`. Vor der Einreichung am 23.12.2026 noch einmal angesehen: Commits unverändert, Vermutung 15 wird in keinem der beiden behauptet. Teile unserer Aussage (Lösungen, genau ein Gleichgewicht) sind dort schon formalisiert, „erstmals formalisiert“ wäre also falsch.

## Offen vor der Einreichung

- [x] Prüfung von Pull Request 125: bestanden (`pruefungen/pr-125.md`, Pull Request 130). Die Hinweise zu Voraussetzungen und Randfall sind hier eingearbeitet.
- [x] Pull Requests 125, 133 und 128 gemergt. `formalization.yaml` verweist auf `pruefungen/pr-128.md` aus 133, die Datei liegt auf `main`.
- [x] Andere Sitzung hat `ChallengeSAIRS.lean` gegen das Original gelesen, dazu Texte und Prüfskripte.
- [x] Cai, Sun 2024 gelesen (siehe Risiken).
- [x] Am Ende noch einmal: `review` in `formalization.yaml`, Kopf und „Who did what“ in `EXPLAINER.md` und der Schluss von `ChallengeSAIRS.lean` auf den dann wahren Stand bringen.
- [x] Gegenlese durch Modelle einer anderen Familie (Protokoll, Abschnitt 8) am Stand `b92cf2b`: ChatGPT (Dot) hat Aussagen, Beweisweg und Texte gelesen, ohne Lean-Lauf (`pruefungen/gegenlesen-dot-vermutung-15.md`). Gemini 4 Neon hat nur die Metadaten gelesen (`pruefungen/gegenlesen-gemini-vermutung-15.md`). Befunde eingearbeitet.
- [x] Andere Sitzung hat die Fassung nach diesen Befunden nachgelesen (`pruefungen/pr-128.md`, Abschnitt 00, Kopf `e76a479`). Die zwei Textfehler von dort sind im verlangten Wortlaut berichtigt.
- [ ] Sechs Textkorrekturen von Justus vom 23.12.2026 (nur Texte und Kommentare): Andere Sitzung liest den Unterschied.
- [ ] GitHub-Prüfungen grün am Stand, der eingereicht wird. Das zeigt sich erst nach dem Merge und steht dann bei GitHub, nicht in dieser Datei.
- [x] Lean-Fenster von Palomar am 23.12.2026 noch einmal nachgesehen, unverändert: v4.37.0, v4.37.1, v4.38.0-rc2. Wir haben v4.37.1.

Einreichen und registrieren kann nur Justus.

## Größte Risiken

- **Cai und Sun 2024** (doi 10.12677/pm.2024.145165, chinesisch), im Volltext gelesen: nimmt Vermutung 15 nicht vorweg. Dasselbe Modell mit Sättigung c > 0, Satz 3 behandelt nach unserer Lesart nur γ = 0. Den Beweis konnten wir nicht bestätigen, und der gedruckten Schwelle bei γ = 0 fehlt der Faktor μ/(μ + ν) (`pruefungen/gegenlesen-dot-vermutung-15.md`).
- **Neuheit:** Li, Chen, Zhang 2024 und Essak, Boukanjime 2023 sind nur aus Auszügen bekannt. Der Text sagt das offen und behauptet keine Neuheit.
- **Theorem 14 des Originals:** Wir können nicht bestätigen, wie der Beweis das Kriterium anwendet (`pruefungen/gegenlesen-dot-vermutung-15.md`, genauer als `pruefungen/pr-073.md`). Kein Mensch hat das geprüft. Die Stelle ist in der arXiv-Fassung und in der Zeitschriftenfassung gleich (`literatur/`, Pull Request 134). Lu und Lu 2017 hat nur ChatGPT (Dot) gelesen. Der Eintrag nennt den Einwand, sagt, dass er von uns stammt und nicht bestätigt ist, und dass er nur den Beweis trifft, nicht die Aussage.
