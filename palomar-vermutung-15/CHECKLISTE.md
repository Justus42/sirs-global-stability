# Checkliste für den zweiten Palomar-Eintrag: Vermutung 15, eine Stadt

Stand 23.12.2026, Claude Opus 5.6. Entwurf, **nichts eingereicht**. Aussage, Texte und Prüfskripte hat eine andere Sitzung gelesen (`pruefungen/pr-128.md`, Pull Request 133), die Befunde sind eingearbeitet.

## Zwei Einträge aus einem Repo: erlaubt

Gelesen am 23.12.2026: [CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/47eb9e891fe247d781b4a554a10f2160c7e6845a/CONTRIBUTING.md) und [How to submit](https://palomar-registry.org/how-to-submit).

- **Ein Eintrag entspricht genau einer Vergleichsdatei** (Abschnitt 2 dort). Ein Repo mit mehreren wird mehrmals eingereicht, je mit eigenem Pfad. Auch derselbe Commit darf das sein.
- Aussage- und Lösungsdatei dürfen anders heißen. Die Vergleichsdatei muss im Lean-Projekt liegen und auf `.json` enden.
- Die Metadaten dürfen überall im Repo liegen, müssen aber genau `formalization.yaml` heißen. Deshalb der eigene Ordner.
- Eine spätere Fassung eines Eintrags muss Repo, Projektpfad und Vergleichspfad behalten. **Die Pfade unten also nach der Einreichung nicht mehr ändern.**
- Dass der erste Eintrag vorher registriert sein muss, steht in den Regeln **nicht**. Das ist unsere eigene Reihenfolge.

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

- **atlas-lean 33137** (Commit `c21397f`): seit 22.12. vom dortigen Gutachter freigegeben, noch nicht gemergt. Bewiesen sind Lösungen, R0 und genau ein Gleichgewicht im Inneren. Theorem 11, 12 und 14 sind offene Ziele. Im Code steht ausdrücklich, dass Vermutung 15 nicht dabei ist.
- **atlas-lean 41738** (Commit `78e7157`): ebenfalls am 22.12. freigegeben, nur Aussagen zum Modell mit mehreren Gruppen.

Beide stehen unter `related_formalizations`. **Vor der Einreichung noch einmal ansehen.** Teile unserer Aussage (Lösungen, genau ein Gleichgewicht) sind dort schon formalisiert, „erstmals formalisiert“ wäre also falsch.

## Offen vor der Einreichung

- [x] Prüfung von Pull Request 125: bestanden (`pruefungen/pr-125.md`, Pull Request 130). Die Hinweise zu Voraussetzungen und Randfall sind hier eingearbeitet.
- [ ] Pull Requests 125 und 133 gemergt und hier übernommen. `formalization.yaml` verweist auf `pruefungen/pr-128.md` aus 133.
- [x] Andere Sitzung hat `ChallengeSAIRS.lean` gegen das Original gelesen, dazu Texte und Prüfskripte.
- [ ] **Cai, Sun 2024** ansehen (siehe Risiken). Bis dahin nicht einreichen.
- [ ] Am Ende noch einmal: `review` in `formalization.yaml`, Kopf und „Who did what“ in `EXPLAINER.md` und der Schluss von `ChallengeSAIRS.lean` auf den dann wahren Stand bringen.
- [ ] Gegenlese durch ein Modell einer anderen Familie (Protokoll, Abschnitt 8).
- [ ] GitHub-Prüfungen grün am Stand, der eingereicht wird.
- [ ] Eintrag 1 registriert (eigene Reihenfolge). Danach dessen ID in `EXPLAINER.md` nennen.
- [ ] Lean-Fenster von Palomar noch einmal nachsehen, am 23.12.: v4.37.0, v4.37.1, v4.38.0-rc2. Wir haben v4.37.1.

Einreichen und registrieren kann nur Justus.

## Größte Risiken

- **Neuheit, neu am 23.12.:** Cai und Sun, „Qualitative Analysis of the SAIRS Infectious Disease Model with Saturated Incidence“, Pure Mathematics 14 (2024), 92–103, [PDF](https://pdf.hanspub.org/pm2024145_121252396.pdf), chinesisch. Von hier gesperrt, nur aus Suchauszügen bekannt: SAIRS mit Impfung und Immunitätsverlust, Stabilität „mit Lyapunov-Funktionen“. Ob global und unter welchen Bedingungen, ist offen. Lässt sich die Sättigung auf null setzen, ist es unser Modell.
- **Neuheit:** Li, Chen, Zhang 2024 und Essak, Boukanjime 2023 sind nur aus Auszügen bekannt. Der Text sagt das offen und behauptet keine Neuheit.
- **Theorem 14 des Originals:** Nach unserer Lesart hat der gedruckte Beweis eine Lücke (`pruefungen/pr-073.md`). Außerhalb ist das nicht geprüft. Der Eintrag nennt den Einwand, sagt, dass er von uns stammt und nicht bestätigt ist, und dass er nur den Beweis trifft, nicht die Aussage.
