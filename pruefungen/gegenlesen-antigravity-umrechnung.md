# Gegenlesen: Umrechnung auf mR = 0 (Netzsatz mit Todesfällen)

**Prüfer:** Antigravity (unabhängige KI-Sitzung; genaue Modellkennung in der Laufzeitumgebung nicht ausgewiesen)
**Datum:** 25.12.2026
**Geprüfter Commit:** `7b2e4ac4478a008e5e1a6f0f19faa8d5fce5ede2` (`main`)
**Gelesene Grundlage:** `CLAUDE.md`, `PROTOKOLL.md` (Abschn. 4), `verallgemeinerung/todesfaelle-netz-luecken/SATZ.md` (Abschn. 1–3), `lean/ChallengeNetworkSAIRS.lean`. `pruefungen/pr-219.md` wurde **erst nach** Festlegung des eigenen Urteils gelesen.
**Bezeichnungen (wie in Lean):** `δA` (= κ), `δI` (= γ), `γ` (= δ), `mR` (= η), `mA` (= d_a), `mI` (= d_y); `α, ν, μ, p` gleich. Zustände `S, A, I, R`, Matrizen `βA, βI`.

---

## Teil 1: Urteil

**Gesamturteil: stimmt mit Lücken** (kleine Begründungs- und Präzisionslücken im Text von `SATZ.md`, Abschn. 2–3; kein Fehler, der Lemma 1 zerstört).

Nach Protokoll Abschn. 4 gilt nichts hier als „bewiesen“ (kein Lean-Beweis geprüft).

### a) Lemma 1 (selbst hergeleitet; zusätzlich gerechnet)
**Stimmt** für `ν, mR, γ, α, δI > 0` und `(M)`.
- *Vorzeichen / Zulässigkeit (selbst hergeleitet):* `D(−q) = q² − (γ + mR + ν)q + mR·ν` hat `D(0) = mR·ν > 0` und `D(−mR) = −γ·mR < 0`, `D(−ν) = −γ·ν < 0`. Also liegt die kleinere Nullstelle `f₁` in `(0, min(ν, mR))`, sodass `μ~ = μ + f₁ > μ > 0`, `ν~ = ν − f₁ > 0`, `γ~ = γ + mR − f₁ > γ > 0`, `mR~ = 0`, `mA~ = 0`, `δA~ = δA·γ/γ~ ≥ 0`. Aus `N(−f₁) = γ~·α~·(δI + mI − f₁) − γ·α·δI` folgt mit `(M)` (`f₁ < δI + mI` und `N(−f₁) ≥ 0`) sofort `α~ > 0`, `δI~ = γ·α·δI/(γ~·α~) > 0` und `mI~ = N(−f₁)/(γ~·α~) ≥ 0`. `D(−f₁) = 0` ergibt `ν~·γ~ = γ·ν`.
- *Gleichungen (selbst hergeleitet):* Mit `S~ = S`, `A~ = A`, `I~ = (α~/α)·I`, `R~ = (γ/γ~)·R` und **Spaltenskalierung** `βI~ i j = βI i j · α j / α~ j` bleiben `μ + ν`, `r = α + δA + mA + μ`, `ρ = δI + mI + μ`, `e_z = γ + mR + μ`, `γ~·R~ = γ·R` und `force` exakt erhalten. Alle vier ODEs gehen ineinander über (vor der Größenskalierung für Lean, s. c)).
- *Textlücken in `SATZ.md` (selbst bemerkt):* (1) Zeile 69 schreibt „mit `W^I·α/α~` statt `W^I`“ ohne Angabe, dass Spalte `j` gemeint ist. (2) „`x, a, J` und `R0` ändern sich nicht“ gilt für `x, a, J` nur *vor* der Größenskalierung `c_i` (s. c)). (3) Zeile 73 begründet `R0` nur skalar, nicht als Matrixähnlichkeit im Netz (s. d)).

### b) Folgt `(M)` aus `mR ≤ mA` und `mR ≤ mI`? (selbst hergeleitet; Randfälle gerechnet)
**Ja für `(M): f₁ ≤ l₁`**, in allen untersuchten Fällen einschließlich Gleichheit `mR = mA = mI`, `δA = 0`, `δI = 0`, `γ = 0`, `ν = 0`, `mR = 0`.
- *Beweis (selbst hergeleitet):* Identität `N(−q) = (mR − q)(r̂ − q)(ρ̂ − q) + γ[(α + mA − q)(δI + mI − q) − α·δI]`, mit `r̂ = α + δA + mA`, `ρ̂ = δI + mI`. Für `0 ≤ q < mR` und `mR ≤ mA, mR ≤ mI` sind `mR − q > 0`, `r̂ − q > α > 0`, `ρ̂ − q ≥ mI − q > 0` und `(α + mA − q)(mI − q) + (mA − q)δI > 0`. Also gilt `N(−q) > 0` für alle `0 ≤ q < mR` (auch bei `δI = 0`, `δA = 0`, `γ = 0` und Gleichheit `mR = mA = mI`).
  - Bei `ν, mR, γ > 0`: `0 < f₁ < min(ν, mR) ≤ mR ≤ l₁` und `f₁ < mR ≤ mI ≤ ρ̂`, also `(M)` **strikt** (`f₁ < l₁`, `N(−f₁) > 0`, `f₁ < ρ̂`).
  - Bei `ν = 0` oder `mR = 0`: `f₁ = 0 ≤ l₁`.
  - Bei `γ = 0` (lebenslange Immunität): `f₁ = min(ν, mR)`, `l₁ = min(mR, r̂, ρ̂) = mR` (da `r̂ > mA ≥ mR` und `ρ̂ ≥ mI ≥ mR`), also `f₁ ≤ l₁`.
  - Geschlossene Städte (`μ = 0`) haben nach `Valid.closed` stets `mR = 0`.
- *Textlücke in `SATZ.md`, Zeile 51–52 und 58 (selbst hergeleitet):*
  - Die behauptete Äquivalenz `f₁ ≤ l₁ ⇔ (f₁ < ρ̂ ∧ N(−f₁) ≥ 0)` **versagt am Rand `δI = 0`** bei `ρ̂ = f₁`: (i) `ν·mR = 0, mI = 0` ⇒ `f₁ = l₁ = ρ̂ = 0`; (ii) `γ = 0, ν ≥ mR = mI` ⇒ `f₁ = l₁ = ρ̂ = mR`. Dort ist `f₁ ≤ l₁` wahr, `f₁ < ρ̂` aber falsch. Für `δI > 0` (wie in Lemma 1) gilt `f₁ < ρ̂` stets.
  - Zeile 58 schreibt für `q < mR`: „`q < d_a`, also das Zweite > 0“; sauber braucht man dafür `d_y − q > 0` (folgt aus `q < mR ≤ mI`) oder `δI > 0`. Außerdem gilt `mR > f₁` nur bei `γ > 0` (bei `γ = 0, ν ≥ mR` ist `f₁ = mR`).
- *Hinweis zu `δI = 0, γ, ν, mR > 0`:* Mit `mR ≤ mA ∧ mR ≤ mI` ist sogar Lemma 1 direkt gültig (`δI~ = 0`, `mI~ = mI − f₁ > 0`, `α~ > 0`, `leave_I` gilt wegen `μ~ = μ + f₁ > 0`). Ohne `mR ≤ mI` kann `mI~ < 0` werden (Zeuge im Skript).

### c) Geimpfte Neugeborene (`p > 0`, auch `p = 1`) und Größenskalierung (selbst hergeleitet; gerechnet)
**Ja, stimmt.** In `SATZ.md` Zeile 75 fehlen jedoch die expliziten Formeln:
- Nach Lemma 1 (noch ohne Größenskalierung) sind die Geburtenzuflüsse `Λ_S~ = μ(1 − p)` in `S~` und `Λ_R~ = μ·p·(γ/γ~)` in `R~`, gesamt `Λ~ = μ(1 − p + p·γ/γ~) = μ(1 − p(mR − f₁)/γ~) > 0`.
- Neuer Impfanteil: `p~ = Λ_R~/Λ~ = (p·γ) / (γ + (1 − p)(mR − f₁)) ∈ [0, 1]`. Für `p = 0`: `p~ = 0`; für `0 < p < 1`: `0 < p~ < p`; für `p = 1`: `p~ = 1` (und `renewal` `γ~ + μ~(1 − p~) = γ~ > γ > 0` bleibt erfüllt!).
- **Skalierung für Lean (Geburtenrate = natürliche Sterberate `μ~ = μ + f₁`):** Setze `c_i = Λ~_i / μ~_i ∈ (0, 1)` (für `p = 0`: `μ/(μ + f₁)`; für `p = 1`: `μ·γ / ((μ + f₁)(γ + mR − f₁))`) für umgerechnete Städte, sonst `c_i = 1`. Teile alle vier Zustände der Stadt `i` durch `c_i`:
  `Ŝ_i = S_i/c_i`, `Â_i = A_i/c_i`, `Î_i = (α~_i/(c_i·α_i))·I_i`, `R̂_i = (γ_i/(c_i·γ~_i))·R_i`,
  und skaliere **Spalte `j`** beider Infektionsmatrizen:
  `βA~ i j = c_j · βA i j`, `βI~ i j = c_j · (α_j / α~_j) · βI i j`.

### d) `R0`, Stabilität, Einpendeln, zulässige Starts in gemischten Netzen (selbst hergeleitet; gerechnet)
**Ja, alles bleibt exakt erhalten**, auch wenn nur einige Städte umgerechnet werden (übrige: `c_i = 1`, unveränderte Raten).
- `S₀~ i = S₀ i / c_i` und `R₀~ i = (γ_i / (c_i·γ~_i)) · R₀ i` (identisch, auch für `p = 1`).
- `nextGen~ i j = S₀~ i · (βA~ i j / r~_j + βI~ i j · α~_j / (r~_j·ρ~_j)) = c_i⁻¹ · nextGen i j · c_j`, also **`nextGen~ = D⁻¹ · nextGen · D`** mit `D = diag(c_i)` (`c_i > 0`). Ähnliche Matrizen haben dasselbe Spektrum über `ℂ`, daher `R0~ = R0` exakt.
- Die Transformation `T` ist ein zeitunabhängiger, strikt positiver diagonaler linearer Homöomorphismus (bi-Lipschitz in `ℓ^∞`). Sie erhält `Valid` (inkl. `Irreducible`, `renewal`, `leave_I`, `closed`), `Admissible` (geschlossene Städte bleiben unberührt wegen `Valid.closed`), `Solves`, `Infectious` (`0 < βI~ i j ⇔ 0 < βI i j`), `Endemic`, `Stable`, `Attracts`, `Fades` und `DiesOut`.

### e) Die beiden Ungleichungen in Lean-Bezeichnung (selbst hergeleitet; gerechnet)
**Beide** (nicht entweder/oder):
- `(I₁)` bleibt unverändert: **`δA (α + δA + mA) ≤ δA (δI + mI) + α δI`**
- `(I₂⁺)` ändert sich zu: **`δA (γ + mR) ≤ δA (δI + mI) + α δI`** (aus `δA~·γ~ ≤ δA~·(δI~ + mI~) + α~·δI~` nach Kürzen von `γ/γ~ > 0`, wegen `γ~ − (δI~ + mI~) = γ + mR − (δI + mI)`).
Ohne `+ mR` wäre die geplante Aussage falsch. Expliziter Zeuge (gerechnet): `α=1, δA=2, δI=1, γ=3, ν=4, mA=10, mI=2, mR=2` erfüllt `mR ≤ mA, mR ≤ mI` und das alte `(I₂)` (`6 ≤ 7`), verletzt aber `(I₁)` (`26 ≤ 7`) und `(I₂⁺)` (`10 ≤ 7`) sowie nach Umrechnung beide Lean-Ungleichungen.

### f) Widerspruch zu `not_every_solution_converges`? (nur gelesen & logisch geprüft)
**Nein.** In `not_every_solution_converges` gilt für alle Städte `mA i = mI i = 0`, und jede nicht-`Covered` Stadt hat `0 < mR i`. Damit sind `mR ≤ mA` und `mR ≤ mI` dort verletzt; der erweiterte Satz `convergence` greift nicht. Da `Covered → Covered'`, bleibt die Aussage von `not_every_solution_converges` auch unter `Covered'` wahr.

### g) Eigenes Programm (gerechnet; **kein** Beweis!)
Datei: `pruefungen/code/gegenlesen-antigravity-umrechnung/check_umrechnung.py` (nur Python-Stdlib, keine Repo-Programme genutzt). Ausgabe: `output.txt`.
- **Exakte Bruch-Arithmetik (`Fraction`, Fehler = 0)** über rationale `f₁` (via `γ = (ν − f₁)(mR − f₁)/f₁`):
  - 500 Zufallsstädte (`mR ≤ mA, mR ≤ mI`, `p ∈ [0,1]`), 600 gezielte Randfälle (`mR = mA`, `mR = mI`, `mR = mA = mI`, `δA = 0`, `p = 0`, `p = 1`, `δI = 0`), 49 exakte Fälle `f₁ = l₁` (`mI~ = 0`), 63 bzw. 100 exakte Gleichheitsfälle für `(I₁)` bzw. `(I₂⁺)`: alle bestanden.
  - Negativkontrollen: 103/500 allgemeine Städte verletzen `(M)` → `mI~ < 0` oder `α~ ≤ 0`; obiger `(I₂)`-Zeuge und `δI = 0`-Randfälle bestätigt.
  - 200 gemischte Zufallsnetze (`n = 1..5`, inkl. geschlossener Städte, `p = 0`, `p = 1`, `δI = 0`, `mR = mA = mI`): `Valid`, Irreduzibilität, `S₀`, `R₀`, `nextGen = D⁻¹ M D`, charakteristisches Polynom, `force` und alle `4n` ODE-Rechte-Seiten exakt identisch.
- **Hochpräzision (`Decimal`, 100 Stellen, irrationale `f₁`):**
  - 1000 Zufallsstädte (Skala `10⁻⁶..10⁶`): max. rel. Residuum `D(−f₁)` `9,87·10⁻¹⁰⁰`, Summen `4,50·10⁻⁸⁹`, ODE-RHS `1,80·10⁻⁸⁹`, `S₀` `2,49·10⁻⁹⁰`.
  - 200 gemischte Netze (`n = 2..5`): max. rel. Residuum `nextGen`-Ähnlichkeit `4,84·10⁻⁹⁴`, `charpoly` `1,25·10⁻⁹⁰`.
  - 5 extreme Randkonfigurationen (Verhältnisse bis `10⁴⁵`, `mR = mA = mI`, `p = 1`, `δA = 0`, `δI = 0`): kein Gegenbeispiel.
- **Numerische Illustration (RK4, `float64`):** 3-Städte-Netz (2 umgerechnet mit `p = 0,4`, `mR = mA = mI` und `p = 1`, 1 geschlossen), `t ∈ [0, 20]`, `dt = 0,005`: max `|T(u(t)) − u~(t)| = 3,78·10⁻¹⁵`.

### Abgleich mit `pruefungen/pr-219.md` (erst nach obigem Urteil gelesen)
*Nur gelesen:* `pr-219.md` bestätigt Lemma 1, `(M)`, `(I₁)/(I₂⁺)` und das Fehlen eines Widerspruchs zu Lean (dort u. a. `lemma1.py` mit Brüchen). Die expliziten Formeln für `p~`, `c_i`, `βA~`, `βI~`, `nextGen~ = D⁻¹ M D`, der `(I₂)`-Zeuge und der Randhinweis `δI = 0, ρ̂ = f₁` zur Äquivalenz `(M)` gehen über `pr-219.md` hinaus.

### Nicht geprüft
- Kein Lean-Build, kein Prüfen von `SolutionNetworkSAIRS.lean` (nur `ChallengeNetworkSAIRS.lean` gelesen).
- Abschnitte 4–11 von `SATZ.md` sowie die zitierten Dateien `[G], [D], [E], [T], [K], [Z]` nicht gelesen/geprüft.
- `Infectious`-Äquivalenz wurde nur von Hand hergeleitet, nicht explizit im Skript assertiert.
- Stabilität/Konvergenz in `Check (d)` wurden analytisch (über Homöomorphismus/bi-Lipschitz) geprüft; das Skript testet nur Gleichungen, `nextGen`, `charpoly` und ein kurzes RK4-Beispiel.

---

## Teil 2: Was sich ergibt (vermutet, keine ausgeführten Beweise)

1. **In Lean `mR ≤ mA ∧ mR ≤ mI` statt `(M)` als `Covered`-Voraussetzung behalten:** Das ist polynomiell/wurzelfrei in der öffentlichen Aussage und leicht lesbar; `(M)` wird nur intern im Beweis abgeleitet.
2. **Ein gemeinsames Transformations-Lemma für `convergence` und `extinction`:** Dasselbe Lemma 1 + `c_i`-Skalierung (für `i` mit `γ, ν, mR > 0`, auch bei `δI = 0`) würde in `extinction` ebenfalls die Abschwächung von `ν = 0 ∨ mR = 0 ∨ γ = 0` zu `ν = 0 ∨ (mR ≤ mA ∧ mR ≤ mI) ∨ γ = 0` erlauben.
3. **Skalierung und Lemma 1 in Lean trennen:** Ein separates, kurzes Reskalierungs-Lemma (`Ŝ_i = S_i/c_i`, `βA~ i j = c_j βA i j`, `βI~ i j = c_j βI i j`) für positive Faktoren `c_i` könnte die Beweise für `p~`, `Λ~`, `nextGen`-Ähnlichkeit und `R0` entzerren.
