# Unabhängige Gegenlese: Eintrag 3 (kurze Infektion) und gewöhnliches SIRS

*Zwischenstand nach Block A (noch in Bearbeitung).*

**Geprüfter Stand:** `github.com/Justus42/sirs-global-stability`, Branch `main`, Commit `7f6d791` (HEAD beim Klonen `fb6a716`, Differenz betrifft nur `pruefungen/schutzverlauf-sirs-lean-aussage/`).
**Modell:** Antigravity (genaue Modellkennung im Systemprompt nicht genannt).
**Lean-Toolchain:** In dieser Umgebung nicht installiert (`lean`/`lake` fehlen); Lean-Code nur statisch gelesen, nicht kompiliert und `#print axioms` nicht selbst ausgeführt.
**Vorhandene Prüfberichte:** noch nicht gelesen.

## Vorläufiges Urteil Block A: stimmt (mit kleinen Text-Ungenauigkeiten)

- `RateBounds`, `ForceAtMost` und die drei neuen Sätze in `lean/ChallengeAgeSIRS.lean` stimmen mit `lean/SolutionAgeSIRS.lean` und `lean/SIRS/AgeStructure/ShortStatement.lean` überein (Textvergleich, statisch).
- Abstract Punkt 4 (`KURZFASSUNG.md` / `formalization.yaml`) trifft `low_level_in_numbers` genau; kleinere Ungenauigkeiten liegen in `EXPLAINER.md` Z. 24 („at every age“ statt „almost every age“), in der Kopfzeile `ChallengeAgeSIRS.lean` Z. 55 („for every age“) und in der Prosa-Erklärung von `1,5·γ₀` (fehlender Faktor `1 − exp(−γ₀σ)` bei Ansteckungsfähigkeit nahe Alter 0; `EXPLAINER.md` Z. 26, `AUSSAGE.md` Z. 24, `KURZFASSUNG.md` Z. 12).
- Alle Zahlen geprüft (`pruefungen/code/antigravity-sirs-satz/check_block_a.py`, `Decimal`/60 Stellen und Gleitkomma); Voraussetzungen sind erfüllbar (`ShortExampleTheorem` verifiziert, `R₀ = 1,35`).
- Handbeweis (`BEWEIS.md`, Abschnitte 1–3) Schritt für Schritt nachgerechnet: lückenlos und korrekt (ohne Beachtung des fehlenden `δ₀ ≥ 0` im Lemma-Wortlaut, der aus `0 ≤ w ≤ δ₀` folgt).
