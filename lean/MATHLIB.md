# Was Mathlib bietet und was fehlt

Stand: Mathlib v4.37.1 (Commit `58f6e1a`), Quelltext durchsucht am 22.12.2026. Pfade relativ zu `Mathlib/`.
„Fehlt“ heißt: per Textsuche nicht gefunden. Beweisskizzen hier sind **behauptet**, nicht geprüft.

## Kurzantwort

**Nachtrag 22.12.2026:** Die Vermutung ist in Lean bewiesen (`globalStabilityConjecture` in `SIRS/Global/Main.lean`, Urteil in
`pruefungen/pr-026.md`). Was dafür nötig war und in Mathlib fehlt, steht in `SIRS/`. LaSalle,
Perron-Frobenius und Brouwer wurden nicht gebraucht.

Modell und Vermutung lassen sich sauber formulieren (`SIRS/Model.lean`). Für den Schritt von „V sinkt“ zu
„jeder Verlauf läuft ins Gleichgewicht“ fehlt in Mathlib kein tiefes Gebiet, aber mehrere Standardsätze:
LaSalle, Fortsetzung für alle Zeiten auf einer kompakten Menge und Invarianz des Zustandsraums.
Was dieses Projekt davon braucht, steht inzwischen in `SIRS/Dynamics/` (siehe unten; Klartext und Status in
`stufe1/konvergenz/SATZ.md`). Sinkt V **strikt** (V' < 0 außer im Gleichgewicht), wird LaSalle dafür nicht gebraucht. Deshalb
gibt es in `SIRS/Lyapunov.lean` zwei Aussagen: `VNonincreasing` und `VStrictlyDecreasing`.

## Bestand

| Thema | Vorhanden | Fehlt |
|---|---|---|
| Lokale Existenz | `Analysis/ODE/ExistUnique.lean:60` (Picard-Lindelöf), `:160` (C¹-Feld, kurzes Zeitintervall) | – |
| Eindeutigkeit | `Analysis/ODE/ExistUnique.lean:197` (ab Startzeit, Lipschitz auf Mengen), `:282`, `:344` | – |
| Stetige Abhängigkeit vom Start | `Analysis/ODE/Gronwall.lean:213`; lokal `Analysis/ODE/ExistUnique.lean:82` | globaler Fluss eines Vektorfelds als `Flow` |
| Fortsetzung für alle Zeiten | nur „gleichmäßige Zeit“: `Geometry/Manifold/IntegralCurve/UniformTime.lean:173`, für Mannigfaltigkeiten ohne Rand und alle t ∈ ℝ | Satz „bleibt die Lösung in einer kompakten Menge, existiert sie für alle t ≥ 0“; maximale Lösung |
| Invariante Mengen | Begriffe `IsInvariant`, `IsForwardInvariant`: `Dynamics/Flow.lean:51`, `:60`. Vergleichssätze für reelle Funktionen: `Analysis/Calculus/MeanValue.lean:77`, `:211` | Kriterium am Rand (Nagumo) für Differentialgleichungen |
| Omega-Limesmengen | Definition `Dynamics/OmegaLimit.lean:52`, abgeschlossen `:86`, nichtleer `:277`, invariant `:310` (nur für einen `Flow`) | Verbindung zu Lösungen einer Differentialgleichung |
| LaSalle, Ljapunow-Stabilität, Barbalat | nichts; Treffer für „Lyapunov“ sind nur die Ungleichung über Mittelwerte | alles |
| Konvergenz aus Kompaktheit | `Topology/Compactness/Compact.lean:182`: nur ein Häufungspunkt, also Konvergenz | – |
| V monoton aus V' ≤ 0 | `Analysis/Calculus/Deriv/MeanValue.lean:478` | – |
| Irreduzible Matrizen | `LinearAlgebra/Matrix/Irreducible/Defs.lean:86`, Potenzkriterium `:163`, Transponierte `:210` | – |
| Spektralradius | `Analysis/Normed/Algebra/Spectrum.lean` (`spectralRadius`), Gelfand-Formel `Analysis/Normed/Algebra/GelfandFormula.lean:128` | – |
| Perron-Frobenius | nur als Schlagwort in `Irreducible/Defs.lean:68` | Satz selbst: positiver Eigenvektor zum Spektralradius, einfacher Eigenwert. Auch Brouwers Fixpunktsatz wurde nicht gefunden |

## Der Weg zur Konvergenz: was im Repo steht und was fehlt

Alles für beliebig viele Städte, Dateien in `SIRS/Dynamics/`.

1. **Zustandsraum invariant:** Aus einem zulässigen Start folgt x, y, z ≥ 0 für alle t ≥ 0.
   In Lean: `Params.IsSolution.admissible` (`Existence.lean`).
2. **Existenz für alle Zeiten:** `GlobalExistence` steht für alle nichtnegativen Raten in Lean
   (`Params.globalExistence`), dazu die Eindeutigkeit (`Params.IsSolution.eq_of_eq`), beides in `Existence.lean`.
   `GloballyStable` spricht weiter nur über gegebene Lösungen. Wer ein Hauptergebnis meldet, nennt deshalb beides.
3. **Infektion überall:** Ist y(0) ≠ 0, dann sind alle y_i(t) > 0 für t > 0 (nutzt Irreduzibilität).
   In Lean: `Params.IsSolution.y_pos` (`Positivity.lean`). Das klassische V ist nur dort sinnvoll. Achtung:
   In Lean ist `log 0 = 0`, V sähe bei y_i = 0 also harmlos endlich aus.
4. **Von V zur Konvergenz:**
   - *V' < 0 außer im Gleichgewicht:* V wächst nahe y_i = 0 über alle Grenzen, der Verlauf bleibt also in einer
     kompakten Menge mit y > 0. Dort genügt ein Kompaktheitsargument, ohne Fluss und ohne LaSalle. In Lean:
     `Params.tendsto_of_strictLyapunov` (`Convergence.lean`), für das klassische V `tendsto_of_VStrictlyDecreasing`
     (`ClassicalV.lean`).
   - *Nur V' ≤ 0:* braucht LaSalle, also zusätzlich den Fluss auf dem Zustandsraum und die Untersuchung der
     Menge V' = 0. **Fehlt.**
5. **Gleichgewicht:** Die Existenz bei R0 > 1 steht in Lean (`exists_isEndemic` in `Equilibrium.lean`), ohne
   Perron-Frobenius und ohne Brouwer. Die Eindeutigkeit folgt aus der Konvergenz aller Lösungen
   (`globallyStable_of_tendsto` in `ClassicalV.lean`). Bei gültigen Raten und R0 > 1 gilt sie damit immer
   (`globallyStable` in `SIRS/Global/Main.lean`).
6. **Gewichte ohne Perron-Frobenius:** Zu einer irreduziblen Matrix gibt es c > 0, sodass c_i A_ij gleiche Zeilen- und Spaltensummen hat.
   In Lean: `exists_balancing_weights` (`SIRS/Global/Weights.lean`).

Keine der verbleibenden Lücken steckt als Annahme in einem Satz.

## Festlegungen bei der Formulierung

- Gespeichert werden nur y und z; x ist als 1 − y − z definiert.
- R0 ist der Spektralradius über ℂ mit Werten in [0, ∞]. Kontrolle: Für eine Stadt ist R0 = W/γ bewiesen.
- `Matrix.IsIrreducible` enthält „nichtnegativ“ und verlangt bei einer Stadt W > 0. Das schränkt nichts ein, weil
  R0 > 1 dort ohnehin W > 0 erzwingt.
- Zeitableitung bei t = 0 einseitig, Lösungen auf [0, ∞).
- Städte sind `Fin n`; der Fall n = 0 ist leer, weil dort R0 = 0 ist.
