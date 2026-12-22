# Was Mathlib bietet und was fehlt

Stand: Mathlib v4.37.1 (Commit `58f6e1a`), Quelltext durchsucht am 22.12.2026. Pfade relativ zu `Mathlib/`.
„Fehlt“ heißt: per Textsuche nicht gefunden. Beweisskizzen hier sind **behauptet**, nicht geprüft.

## Kurzantwort

Modell und Vermutung lassen sich sauber formulieren (`SIRS/Model.lean`). Für den Schritt von „V sinkt“ zu
„jeder Verlauf läuft ins Gleichgewicht“ fehlt in Mathlib kein tiefes Gebiet, aber mehrere Standardsätze:
LaSalle, Fortsetzung für alle Zeiten auf einer kompakten Menge und Invarianz des Zustandsraums.
Sinkt V **strikt** (V' < 0 außer im Gleichgewicht), wird LaSalle voraussichtlich nicht gebraucht. Deshalb gibt
es in `SIRS/Lyapunov.lean` zwei Aussagen: `VNonincreasing` und `VStrictlyDecreasing`.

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

## Lücken auf dem Weg zur Konvergenz

1. **Zustandsraum invariant:** Aus einem zulässigen Start folgt x, y, z ≥ 0 für alle t ≥ 0. Noch nicht bewiesen.
2. **Existenz für alle Zeiten:** als `GlobalExistence` nur *formuliert*. `GloballyStable` spricht über
   gegebene Lösungen und wäre ohne Punkt 2 schwächer, als die Vermutung klingt. Wer ein Hauptergebnis
   meldet, muss `GlobalExistence` mitbeweisen oder offen nennen.
3. **Infektion überall:** Ist y(0) ≠ 0, dann sind alle y_i(t) > 0 für t > 0 (nutzt Irreduzibilität). V ist
   nur dort sinnvoll. Achtung: In Lean ist `log 0 = 0`, V sähe bei y_i = 0 also harmlos endlich aus.
4. **Von V zur Konvergenz:**
   - *V' < 0 außer im Gleichgewicht:* V wächst nahe y_i = 0 über alle Grenzen, der Verlauf bleibt also in einer
     kompakten Menge mit y > 0. Dort genügt ein Kompaktheitsargument, ohne Fluss und ohne LaSalle.
   - *Nur V' ≤ 0:* braucht LaSalle, also zusätzlich den Fluss auf dem Zustandsraum und die Untersuchung der
     Menge V' = 0.
5. **Gleichgewicht:** Existenz und Eindeutigkeit bei R0 > 1 sind Teil von `GloballyStable` und nicht bewiesen.
   Der übliche Weg nutzt Perron-Frobenius. Bewiesen ist nur: Ist die Infektion irgendwo vorhanden, dann
   überall (`IsEndemic.y_pos`).

Keine dieser Lücken steckt als Annahme in einem Satz. Die Punkte 1 bis 3 und der strikte Fall von 4 hängen
nicht von der offenen Vermutung ab und lassen sich vorab beweisen.

## Festlegungen bei der Formulierung

- Gespeichert werden nur y und z; x ist als 1 − y − z definiert.
- R0 ist der Spektralradius über ℂ mit Werten in [0, ∞]. Kontrolle: Für eine Stadt ist R0 = W/γ bewiesen.
- `Matrix.IsIrreducible` enthält „nichtnegativ“ und verlangt bei einer Stadt W > 0. Das schränkt nichts ein, weil
  R0 > 1 dort ohnehin W > 0 erzwingt.
- Zeitableitung bei t = 0 einseitig, Lösungen auf [0, ∞).
- Städte sind `Fin n`; der Fall n = 0 ist leer, weil dort R0 = 0 ist.
