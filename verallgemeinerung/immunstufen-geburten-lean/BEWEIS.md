# Zwei Immunstufen mit Geburten, wie es in Lean steht

Stand 25.12.2026, Claude Opus 5.6 (KI). **Status: geprüft.** Lean nimmt den Beweis an, ohne Lücke und nur mit den drei üblichen Axiomen, die GitHub-Prüfungen an `30ff2b8` waren grün. Eine andere Sitzung hat die Aussage vorab gelesen, eine dritte den Beweis geprüft, beide ohne Befund, der eine Änderung verlangt (`pruefungen/pr-248.md`). Alle Sitzungen sind dasselbe KI-Modell. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Zur Neuheit wird nichts behauptet, für eine Stadt ist der Satz bekannt (`../immunstufen-geburten/SATZ.md`, Abschnitt 9).

Grundlage: Abschnitte 1 bis 5 von `../immunstufen-geburten/SATZ.md`, geprüft in `pruefungen/pr-236.md`. Der Zusatz über drei Stufen (Abschnitt 6 dort) ist nicht in Lean.

## 1. Was bewiesen ist

Aussage: `ThresholdTheorem` in `lean/SIRS/ImmuneBirths/Statement.lean`. Beweis: `thresholdTheorem` in `Main.lean` im selben Ordner.

**Modell.** Städte i = 1, …, n mit Anteilen x (empfänglich), y (infiziert), z₁ und z₂ (erste und zweite Immunstufe), Summe 1 in jeder Stadt. W_ij ist die Ansteckungsrate von Stadt j nach Stadt i.

```
x_i'  = μ_i (1 − x_i) + δ₂_i z₂_i − x_i Σ_j W_ij y_j
y_i'  = x_i Σ_j W_ij y_j − (γ_i + μ_i) y_i
z₁_i' = γ_i y_i − (δ₁_i + μ_i) z₁_i
z₂_i' = δ₁_i z₁_i − (δ₂_i + μ_i) z₂_i
```

μ_i ist zugleich Geburten- und Sterberate. Neugeborene sind empfänglich, die Krankheit tötet nicht, die Größe jeder Stadt bleibt gleich.

**Voraussetzungen**, mehr nicht:
1. Endlich viele Städte, beliebig viele.
2. W ist nichtnegativ und irreduzibel: Jede Stadt kann jede andere anstecken, auch über Umwege (bei einer Stadt: W_11 > 0).
3. In jeder Stadt γ > 0, δ₁ > 0, μ ≥ 0, δ₂ ≥ 0 und δ₂ + μ > 0.

Alle Raten dürfen je Stadt verschieden sein. Städte mit und ohne Geburten dürfen gemischt vorkommen. δ₂ = 0 heißt: Wer die zweite Stufe erreicht, bleibt lebenslang immun. Das ist nur in Städten mit Geburten erlaubt.

**R0** ist der Spektralradius der Matrix W_ij / (γ_j + μ_j), über den komplexen Zahlen. „Zulässig“ heißt x, y, z₁, z₂ ≥ 0 in jeder Stadt. „Mit Infektion“ heißt y_i ≠ 0 in mindestens einer Stadt. „Krankheitsfrei“ heißt x = 1, sonst alles 0.

> **`thresholdTheorem`.**
> - **Immer:** Zu jedem zulässigen Start gibt es für t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
> - **R0 ≤ 1, auch R0 = 1:** Es gibt kein zulässiges Gleichgewicht mit Infektion. Der krankheitsfreie Zustand ist stabil, und jede zulässige Lösung läuft dorthin.
> - **R0 > 1:** Es gibt genau ein zulässiges Gleichgewicht mit Infektion. Es ist stabil, und jede zulässige Lösung, die mit Infektion startet, läuft dorthin. Der krankheitsfreie Zustand ist nicht stabil. Zu ihm laufen nur die Lösungen, die ohne Infektion starten.

„Stabil“ ist die Definition `StableIn`, erklärt in `erweiterung/LEAN.md`.

**Die Funktion V** (`exists_lyapunov_function` in `Endemic.lean`) ist die aus `SATZ.md`, Abschnitt 1. Auf allen Zuständen mit positiven Anteilen gilt V ≥ 0 und V' ≤ 0. Aus V' = 0 folgt x = x* in jeder Stadt und y = y* in jeder Stadt mit δ₂ > 0. Eine Formel für V' ist `Vdot_eq`.

## 2. Was nicht enthalten ist

- Tod durch die Krankheit, verschiedene Sterberaten innerhalb einer Stadt, Impfung, Latenzzeit, Umzug.
- Ein direkter Ausstieg aus der ersten Stufe in die Empfänglichkeit, und δ₁ = 0 (lebenslang immun schon in der ersten Stufe).
- Mehr als zwei Stufen. Ohne Geburten ist der Satz mit drei Stufen falsch (`SIRS/ImmuneStages/ThreeStages.lean`).
- Wie lange das Einpendeln dauert.

## 3. Weg des Beweises

| Datei in `lean/SIRS/ImmuneBirths/` | Inhalt | `SATZ.md` |
|---|---|---|
| `Statement` | Modell, Voraussetzungen, Aussage | 1 |
| `Reduction` | Gleichgewichte und R0 aus dem Modell mit einer Immunstufe. Kontrolle: Für μ = 0 ist alles das Modell aus `ImmuneStages/` | 2 |
| `Dynamics` | Existenz, Eindeutigkeit, Infektion sofort überall | 2 |
| `LyapunovV` | V, die Formel für V' und V' ≤ 0. `mixLoss_ge` ist die Mischung im Verhältnis (1 − k) : k | 3 |
| `WeakV` | Konvergenz, wenn V nur nicht steigt, allgemein formuliert | 4 |
| `Endemic` | das Gleichgewicht mit Infektion ist stabil und zieht alles an | 4 |
| `Main` | R0 ≤ 1, Starts ohne Infektion, der Satz | 5 |
| `Example` | zwei Beispiele, und der Satz ohne Geburten als Spezialfall | |

Der schwere Teil, die Ungleichung (P) für eine Stadt, ist `city_pos` in `lean/SIRS/ImmuneStages/OneCity.lean`. Sie ist unverändert übernommen (geprüft in `pruefungen/pr-062.md`).

**Im Handbeweis ist beim Formalisieren kein Fehler aufgefallen.** Abweichungen:

- **LaSalle.** Mathlib hat dieses Prinzip nicht. `exists_limit_const` beweist den Teil, der gebraucht wird: Von einem Häufungspunkt des Verlaufs aus bleibt V konstant. Der Verlauf von dort läuft ins Gleichgewicht, und weil dieses stabil ist, tut es auch der ursprüngliche. Das Argument „auch rückwärts beschränkt“ entfällt.
- **Alle Fälle zusammen.** `SATZ.md` trennt „alle δ₂ > 0“ und „einige δ₂ = 0“. Lean behandelt beide auf einmal.
- **Stabilität** benutzt aus V nur, dass y nahe bei y* bleibt. z₁ und z₂ folgen aus ihren linearen Gleichungen.
- **R0 ≤ 1** läuft nicht über die Summe L, sondern wie im Satz ohne Geburten über die größte der Zahlen y_i/v_i, b₁_i z₁_i, b₂_i z₂_i (`../IMMUNSTUFEN_LEAN.md`, mit δ₁ + μ und δ₂ + μ statt δ₁ und δ₂).
- Zusätzlich zu `SATZ.md`, Abschnitt 1: Der krankheitsfreie Zustand ist bei R0 > 1 nicht stabil.

## 4. Beispiele

Drei Städte im gerichteten Ring, W_12 = 2, W_23 = 4, W_31 = 6, sonst 0. Die erste Stadt hat keine Geburten (μ = 0), in der zweiten hält die zweite Stufe lebenslang (δ₂ = 0), in der dritten gibt es beides. δ₁ = (1/100, 1/50, 1), δ₂ = (1/200, 0, 1/10), μ = (0, 1/50, 1/10). Die Voraussetzungen sind in Lean nachgewiesen.

- `ringMixed`: γ = (1, 2, 3). R0 > 1, es gibt ein stabiles Gleichgewicht mit Infektion, das alle Starts mit Infektion anzieht.
- `ringMixedCritical`: γ + μ = (2, 4, 6). R0 ist **genau 1**, jede zulässige Lösung läuft zum krankheitsfreien Zustand.

`immuneStages_thresholdTheorem`: Der neue Satz enthält den früheren ohne Geburten.

## 5. Prüfen

`cd lean && lake exe cache get && scripts/check.sh`. Im Container gelaufen sind der Bau der neuen Dateien, die Quelltextprüfung, die Axiomprüfung und `leanchecker` für jede neue Datei. Die volle Prüfung macht GitHub.
