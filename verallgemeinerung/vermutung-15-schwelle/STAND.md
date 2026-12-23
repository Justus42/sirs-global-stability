# Vermutung 15 (arXiv 2109.05122), eine Stadt: Stand nach dem Ansatz mit Passivität

22.12.2026, Claude Opus 5.6. Behauptet heißt: Beweis von Hand, nicht in Lean, von keinem Mathematiker gelesen. **Für κ ≥ γ (im Original δ_A ≥ δ_I) ist sie mit α, δ, γ + μ > 0 ganz behauptet, für κ < γ nur zum Teil. Entschieden ist die Vermutung also nicht.** Bezeichnungen und T, G: `SATZ.md` hier.

**Behauptet, immer bei R0 > 1, α, δ, γ + μ > 0 und Start mit Infizierten** (A(0) + I(0) > 0, bei β_I = 0 A(0) > 0)**:**

| Bereich | Quelle | Von einer zweiten Sitzung gelesen |
|---|---|---|
| κ = γ, jede Impfrate; ν ≤ κ ≤ γ mit ν < γ; ν < γ < κ mit δ(κ − ν) < (γ − ν)(α + κ − ν) | PR 56, die Fälle mit κ ≠ γ stützen sich zusätzlich auf PR 46 | ja, kein Fehler gefunden |
| alle Raten mit β_A > 0, Anteil q des zweiten Stadiums unter einer Schranke, die nur von den Raten abhängt | `vermutung-15/` | ja, kein Fehler gefunden |
| jedes q, Bedingung (B): ν ≤ α + κ, T ≤ G ≤ T + 2, (T − 2)² + (G − 2)² < 4 | `vermutung-15-rest/` | ja, kein Fehler gefunden |
| jedes q, ν < α + κ + γ + μ, R0 ≤ 1 + T/(T + G) | `SATZ.md` hier | ja, Beweis bestanden, Startbedingung danach ergänzt |
| jedes q und **jedes R0 > 1** bei langer Immunität: 6δ ≤ Γ, ν + μ ≤ Γ, δ + ν + μ ≤ 4g, mit g = γ + μ, Γ = g(α + κ + μ)/(α + g). Bis zur Grenze gestützt auf die Zeile darüber | `vermutung-15-lange-immunitaet/` | ja, Beweis bestanden, vier Textstellen danach korrigiert |
| **κ ≥ γ, jedes q, jedes R0 > 1.** Satz 1 für ν + μ ≥ Γ oder (γ − ν)(α + κ − ν) ≤ δ(κ − ν), der Rest ist die erste Zeile | `vermutung-15-passivitaet/`, im Rest PR 56 und PR 46 | ja, Beweis bestanden, fünf Textstellen danach korrigiert |
| κ < γ, jedes q, mit Bedingung (N), die für 0,3 Γ ≤ ν + μ ≤ 4(α + κ + γ + 2μ) immer gilt: √R0 ≤ 1 + 2(ν + μ)/δ, oder ν + μ ≥ Γ und √R0 ≤ 1 + 2(α + κ + γ + 2μ)/δ | `vermutung-15-passivitaet/`, Satz 2 (a), (b) | wie oben |
| κ < γ, jedes q und **jedes R0 > 1**: ν + μ ≥ Γ und die Ungleichung (c) dort | `vermutung-15-passivitaet/`, Satz 2 (c) | wie oben |

**Offen, nur noch κ < γ mit ν > κ**, jeweils soweit keine Zeile oben greift:

1. κ < ν und ν + μ < Γ, R0 über der Grenze und über (a), nur noch bei δ > Γ/6 oder δ + ν + μ > 4g.
2. ν + μ ≥ Γ, R0 über der Grenze und über (a) und (b), und (c) verletzt. Numerisch genügt für q = 1 eine Mischung zweier Bausteine des neuen Beweises, Formel und Beweis fehlen.
3. (N) verletzt, etwa κ = 0 bei extrem schneller Impfung und sehr kurzer Immunität zugleich, oder ν + μ klein gegen Γ.

Zu 1 und 2 passt für ν < α + κ + γ + μ die ausgeschriebene logarithmische Funktion aus `SATZ.md` hier, Abschnitt 3, numerisch in allen 6.790 Ratensätzen, der Beweis fehlt. Bei δ über etwa 15 Γ stieg die verwandte Fassung aus `vermutung-15-lange-immunitaet/` in einer späteren Erkundung dagegen irgendwo an (`versuche/vermutung-15-passivitaet.md`, Punkt 2, ohne Programm).

δ = 0 (lebenslange Immunität) ist im Original Theorem 11, hier nicht geprüft.

**Gegenbeispiel:** keines, in 32.610 simulierten Verläufen mit angeschlagener Kontrolle. Das ist nur ein Hinweis.

**Gescheitert oder zurückgestellt:** `versuche/vermutung-15.md`, `versuche/vermutung-15-rest.md`, `versuche/vermutung-15-lange-immunitaet.md` und `versuche/vermutung-15-passivitaet.md`. Der Beweis mit der logarithmischen Funktion hing zweimal am selben Rest (SATZ.md, Abschnitt 3) und wurde deshalb beendet.

**Theorem 14 der Arbeit** (β_A < δ_I) hat eine Beweislücke (`pruefungen/pr-073.md`). Der Bereich zählt hier deshalb nicht als erledigt.
