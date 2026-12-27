# Aussage: Bei gammaverteilter Schutzdauer mit Form höchstens 2 pendelt sich die Infektion immer ein

Stand 27.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/GammaProtection/Statement.lean`. Die Aussage hat eine andere Sitzung vor dem Beweis gelesen (`../../pruefungen/schutzschwankung-gamma-lean-aussagen/`). **Der Beweis in Lean liegt vor** (`BEWEIS.md`), geprüft ist er noch nicht. Status **behauptet**. Handbeweis: `../schutzverlauf-verstaerkung/SATZ.md`, Folgerung 3, Richtung „pendelt sich ein“. Einordnung in die Literatur: `../../literatur/2026-12-27_schutzverlauf-sirs-neuheit.md`. Neuheit wird nicht behauptet.

## Modell

Modell und Schreibweise sind unverändert die der beiden anderen Dateien zu diesem Thema: `IsCourse` und `IsPast` aus `lean/SIRS/FixedProtection/Statement.lean`, `stillProtected`, `IsInfectivity`, `mean`, `variation` und `HasWave` aus `lean/SIRS/ProtectionSpread/Statement.lean` (andere Threads, beide noch nicht auf `main`). Es geht um eine Bevölkerung ohne Geburten und Todesfälle, mit beliebiger Vergangenheit. Die Zeit von der Ansteckung bis zum Ende des Schutzes ist **gammaverteilt mit Form `k` und Rate `r`** (`gammaMeasure k r`). Die ansteckende Zeit zählt mit.

- Mittelwert `T = k/r`. Die Schwankung (Standardabweichung durch Mittelwert) ist `1/√k`. **`k ≤ 2` heißt: Die Schutzdauer schwankt um mindestens rund 71 % ihres Mittelwerts.**
- `k = 1` ist die Exponentialverteilung, `k = 2` sind zwei gleich lange Abschnitte hintereinander.
- **Ansteckungsverlauf `lam`:** beliebig, aber messbar, nicht negativ und höchstens ein festes Vielfaches der Wahrscheinlichkeit, noch geschützt zu sein.
- **Start mit Infektion (`Infected`):** Die vor der Zeit 0 Angesteckten üben später nicht fast überall die Ansteckungskraft 0 aus.

## Aussagen

> **`ExactlyOneCourse`.** Für jede Form `k > 0` hat jede zulässige Vergangenheit genau einen Verlauf, mit `0 ≤ S ≤ 1` und `F ≥ 0`.

> **`Settling` (Hauptsatz).** Ist `0 < k ≤ 2` und `R0 > 1`, läuft jeder Verlauf mit Infektion gegen `S = 1/R0` und `F = (R0−1)/T`.

> **`NoWave`.** Für `0 < k ≤ 2` gibt es also bei keinem `R0 > 1` eine Dauerwelle, im selben Sinn wie in `ProtectionSpread.GammaWaves`. Dort steht für jedes `k > 2`, dass es bei manchen Ansteckungsverläufen Dauerwellen gibt. Zusammen ist `k = 2` die genaue Grenze, sobald beide Beweise vorliegen.

> **`OneEquilibrium`.** Es gibt nur diesen einen konstanten Zustand mit Infektion, und nach einer Vergangenheit in diesem Zustand bleibt der Verlauf dort.

Kontrollen: **`MeanAndVariation`**, **`SpecialShapes`** (`k = 1` und `k = 2` in Formeln) und **`ExampleTheorem`** (die Voraussetzungen sind für alle `k`, `r`, `R0` erfüllbar, auch mit Latenz).

**Nicht enthalten:** andere Verteilungen, mehrere Städte, Geburten und Todesfälle, vorsichtigeres Verhalten, `R0 ≤ 1`, Geschwindigkeit.

## Beweis

Siehe `BEWEIS.md`.

## Selbst nachgesehen

- Für alle Aussagen liegt ein Lean-Beweis vor (`lean/SIRS/GammaProtection/Main.lean`), noch ungeprüft. Die Prüfläufe stehen in `BEWEIS.md`, Abschnitt 12.
- Die Formel für das Gedächtnis `N` in `BEWEIS.md`, Abschnitt 6, ist vorab für `r = 1` und `k = 1,1`, `1,5`, `1,9` numerisch nachgerechnet (Abweichung unter 10⁻⁹).
