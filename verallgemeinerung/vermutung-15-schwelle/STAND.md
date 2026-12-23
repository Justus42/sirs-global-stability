# Vermutung 15 (arXiv 2109.05122), eine Stadt: Stand nach dem Ansatz mit Passivität

23.12.2026, Claude Opus 5.6 (KI). Behauptet heißt: Beweis von Hand, nicht in Lean, wenn nichts anderes dasteht, von keinem Mathematiker gelesen. **Seit dem 23.12. ist die Vermutung für alle Raten behauptet, auch für δ = 0. Die letzten Teile (`vermutung-15-ganz/`) hat eine zweite Sitzung gelesen und keine Beweislücke gefunden.** Der Status bleibt „behauptet“, bis das in Lean steht. Bezeichnungen und T, G: `SATZ.md` hier.

**Behauptet, immer bei R0 > 1, α, δ, γ + μ > 0 (in der letzten Zeile δ = 0) und Start mit Infizierten** (A(0) + I(0) > 0, bei β_I = 0 A(0) > 0)**:**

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
| **κ < γ, ν > κ, jedes q, jedes R0 > 1** | `vermutung-15-ganz/`, Satz 3, stützt sich auf `vermutung-15-passivitaet/` | ja, Beweis bestanden, sechs Befunde danach eingearbeitet (`pruefungen/pr-117.md`) |
| **δ = 0, jedes q, jedes R0 > 1**, im Original Theorem 11 | `vermutung-15-ganz/`, Satz 4, eigener kurzer Beweis | ja, Beweis bestanden, sechs Befunde danach eingearbeitet (`pruefungen/pr-117.md`) |

**Offen:** kein Bereich mehr, sofern alle Teile stimmen. Die Gesamtaussage in einem Satz, die lückenlose Fallunterscheidung und der Weg nach Lean stehen in `vermutung-15-ganz/SATZ.md`, Abschnitt 1 und 7.

**Gegenbeispiel:** keines, in 32.610 simulierten Verläufen mit angeschlagener Kontrolle. Das ist nur ein Hinweis.

**Gescheitert oder zurückgestellt:** `versuche/vermutung-15.md`, `versuche/vermutung-15-rest.md`, `versuche/vermutung-15-lange-immunitaet.md`, `versuche/vermutung-15-passivitaet.md` und `versuche/vermutung-15-ganz.md`. Der Beweis mit der logarithmischen Funktion hing zweimal am selben Rest (SATZ.md, Abschnitt 3) und wurde deshalb beendet.

**Theorem 14 der Arbeit** (β_A < δ_I) hat eine Beweislücke (`pruefungen/pr-073.md`). Der Bereich zählt hier deshalb nicht als erledigt.
