# Aussage: Bei gammaverteilter Schutzdauer mit Form höchstens 2 pendelt sich die Infektion immer ein

Stand 27.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/GammaProtection/Statement.lean`. Die Aussage hat eine andere Sitzung vor dem Beweis gelesen (`../../pruefungen/schutzschwankung-gamma-lean-aussagen/`). Der Beweis in Lean steht in `BEWEIS.md`. Eine dritte Sitzung hat ihn geprüft (`../../pruefungen/schutzverlauf-gamma-lean-beweis/BERICHT.md`, bestanden). Status **geprüft**: Der volle GitHub-Lauf zu PR 410, der diesen Beweis enthält, ist grün, gemergt als `0082185`. Handbeweis: `../schutzverlauf-verstaerkung/SATZ.md`, Folgerung 3, Richtung „pendelt sich ein“. Einordnung in die Literatur: `../../literatur/2026-12-27_schutzverlauf-sirs-neuheit.md`. Neuheit wird nicht behauptet.

## Modell

Modell und Schreibweise sind unverändert die der beiden anderen Dateien zu diesem Thema: `IsCourse` und `IsPast` aus `lean/SIRS/FixedProtection/Statement.lean`, `stillProtected`, `IsInfectivity`, `mean`, `variation` und `HasWave` aus `lean/SIRS/ProtectionSpread/Statement.lean` (andere Threads, PR 393 und 395). Es geht um eine Bevölkerung ohne Geburten und Todesfälle, mit beliebiger Vergangenheit. Die Zeit von der Ansteckung bis zum Ende des Schutzes ist **gammaverteilt mit Form `k` und Rate `r`** (`gammaMeasure k r`). Die ansteckende Zeit zählt mit.

- Mittelwert `T = k/r`. Die Schwankung (Standardabweichung durch Mittelwert) ist `1/√k`. **`k ≤ 2` heißt: Die Schutzdauer schwankt um mindestens rund 71 % ihres Mittelwerts.**
- `k = 1` ist die Exponentialverteilung, `k = 2` sind zwei gleich lange Abschnitte hintereinander.
- **Ansteckungsverlauf `lam`:** beliebig, aber messbar, nicht negativ und höchstens ein festes Vielfaches der Wahrscheinlichkeit, noch geschützt zu sein.
- **Start mit Infektion (`Infected`):** Die vor der Zeit 0 Angesteckten üben später nicht fast überall die Ansteckungskraft 0 aus.

## Aussagen

> **`ExactlyOneCourse`.** Für jede Form `k > 0` hat jede zulässige Vergangenheit genau einen Verlauf, mit `0 ≤ S ≤ 1` und `F ≥ 0`.

> **`Settling` (Hauptsatz).** Ist `0 < k ≤ 2` und `R0 > 1`, läuft jeder Verlauf mit Infektion gegen `S = 1/R0` und `F = (R0−1)/T`.

> **`NoWave`.** Für `0 < k ≤ 2` gibt es also bei keinem `R0 > 1` eine Dauerwelle, im selben Sinn wie in `ProtectionSpread.GammaWaves`. Dort steht für jedes `k > 2`, dass es bei manchen Ansteckungsverläufen Dauerwellen gibt. Zusammen ist `k = 2` die genaue Grenze, siehe `ExactBorder`.

> **`OneEquilibrium`.** Es gibt nur diesen einen konstanten Zustand mit Infektion, und nach einer Vergangenheit in diesem Zustand bleibt der Verlauf dort.

> **`ExactBorder`** (in `lean/SIRS/GammaProtection/Border.lean`). Für jede Form `k > 0` und Rate `r > 0` sind gleichbedeutend: `k ≤ 2`; Schwankung mindestens `1/√2`; bei jedem Ansteckungsverlauf mit `R0 > 1` pendelt sich jeder Verlauf mit Infektion ein; es gibt bei keinem Ansteckungsverlauf mit `R0 > 1` eine Dauerwelle.

Für `k > 2` heißt das nur: Es gibt passend gebaute Ansteckungsverläufe mit Dauerwellen, gezeigt für `R0` knapp über 1. Über eine bestimmte Krankheit, über großes `R0` oder über andere Verteilungen mit derselben Schwankung sagt der Satz nichts. `ExactBorder` ist erst nach dem Beweis formuliert, gelesen hat sie die dritte Sitzung.

Kontrollen: **`MeanAndVariation`**, **`SpecialShapes`** (`k = 1` und `k = 2` in Formeln) und **`ExampleTheorem`** (die Voraussetzungen sind für alle `k`, `r`, `R0` erfüllbar, auch mit Latenz).

**Nicht enthalten:** andere Verteilungen, mehrere Städte, Geburten und Todesfälle, vorsichtigeres Verhalten, `R0 ≤ 1`, Geschwindigkeit.

## Beweis

Siehe `BEWEIS.md`.

## Selbst nachgesehen

- Für alle Aussagen liegt ein Lean-Beweis vor (`lean/SIRS/GammaProtection/Main.lean` und `Border.lean`). Die Prüfläufe stehen in `BEWEIS.md`, Abschnitt 12.
- Die Formel für das Gedächtnis `N` in `BEWEIS.md`, Abschnitt 6, ist vorab für `r = 1` und `k = 1,1`, `1,5`, `1,9` numerisch nachgerechnet (Abweichung unter 10⁻⁹).
