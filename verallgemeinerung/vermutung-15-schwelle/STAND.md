# Vermutung 15 (arXiv 2109.05122), eine Stadt: Stand nach der letzten Runde

22.12.2026, Claude Opus 5.6. Behauptet heißt: Beweis von Hand, nicht in Lean, von keinem Mathematiker gelesen. **Die Vermutung ist nicht entschieden.** Bezeichnungen und T, G: `SATZ.md` hier.

**Behauptet, immer bei R0 > 1, α, δ, γ + μ > 0 und Start mit Infizierten** (A(0) + I(0) > 0, bei β_I = 0 A(0) > 0)**:**

| Bereich | Quelle | Von einer zweiten Sitzung gelesen |
|---|---|---|
| κ = γ, jede Impfrate; ν ≤ κ ≤ γ mit ν < γ; ν < γ < κ mit δ(κ − ν) < (γ − ν)(α + κ − ν) | PR 56, die Fälle mit κ ≠ γ stützen sich zusätzlich auf PR 46 | ja, kein Fehler gefunden |
| alle Raten mit β_A > 0, Anteil q des zweiten Stadiums unter einer Schranke, die nur von den Raten abhängt | `vermutung-15/` | ja, kein Fehler gefunden |
| jedes q, Bedingung (B): ν ≤ α + κ, T ≤ G ≤ T + 2, (T − 2)² + (G − 2)² < 4 | `vermutung-15-rest/` | ja, kein Fehler gefunden |
| jedes q, ν < α + κ + γ + μ, R0 ≤ 1 + T/(T + G) | `SATZ.md` hier | ja, Beweis bestanden, Startbedingung danach ergänzt |
| jedes q und **jedes R0 > 1** bei langer Immunität: 6δ ≤ Γ, ν + μ ≤ Γ, δ + ν + μ ≤ 4g, mit g = γ + μ, Γ = g(α + κ + μ)/(α + g). Bis zur Grenze gestützt auf die Zeile darüber | `vermutung-15-lange-immunitaet/` | ja, Beweis bestanden, vier Textstellen danach korrigiert |

**Offen**, jeweils soweit keine Zeile oben greift:

1. κ < γ und ν > κ, R0 über der Grenze, nur noch bei δ > Γ/6 (kürzere Immunität) oder ν + μ > Γ (schnellere Impfung). Eine ausgeschriebene Funktion passt numerisch in allen 6.790 Ratensätzen (alle mit ν < α + κ + γ + μ), der Beweis fehlt. Das ist der aussichtsreichste Rest.
2. κ > γ, R0 über der Grenze, nur noch bei δ > Γ/6, ν + μ > Γ oder δ + ν + μ > 4g. Hier fehlt auch die Formel für die Funktion. Numerisch gibt es für jeden geprüften Ratensatz Gewichte (`vermutung-15/`, Abschnitt 5).
3. ν ≥ α + κ + γ + μ, sehr schnelle Impfung.

**Gegenbeispiel:** keines, in 32.610 simulierten Verläufen mit angeschlagener Kontrolle. Das ist nur ein Hinweis.

**Gescheitert oder zurückgestellt:** `versuche/vermutung-15.md`, `versuche/vermutung-15-rest.md` und `versuche/vermutung-15-lange-immunitaet.md`. Der Beweis mit der logarithmischen Funktion zu Punkt 1 hing zweimal am selben Rest (SATZ.md, Abschnitt 3) und wurde deshalb beendet.

**Theorem 14 der Arbeit** (β_A < δ_I) hat eine Beweislücke (`pruefungen/pr-073.md`). Der Bereich zählt hier deshalb nicht als erledigt.
