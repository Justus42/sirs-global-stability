# Aussage zum Gegenlesen: Tudors Vermutung von 1985 in Lean

26.12.2026, Claude Opus 5.6 (KI), kein Mathematiker beteiligt. Datei: `lean/SIRS/AgeGroups/Statement.lean`. Sie übersetzt, enthält aber nur Definitionen und Aussagen.
**Status: behauptet, noch kein Lean-Beweis.** Handbeweise: `../tudor-eindeutigkeit/BEWEIS.md` für (a). Für (b) und (c) stehen hier **neue Beispiele**, die alten bleiben gültig.

## 1. Tudors Wortlaut neben der Lean-Aussage

Tudor, Math. Biosci. 73 (1985) 131–147, 10.1016/0025-5564(85)90081-1. Das Zitat ist am Volltext gelesen, die Seiten 137 und 139 auch als Bild.

> S. 142/143: „To summarize at this point, we have proven, in the case of an SIR model with γ_i > θ_i for all i (…) If S(A) > 0, there exists an interior equilibrium point corresponding to endemicity of the disease. This endemic equilibrium point cannot be globally asymptotically stable, because all solutions starting on the manifold M where all I_i = 0 will tend to the boundary point. **Based on numerous numerical calculations, we conjecture that in the case S(A) > 0 the interior equilibrium point is unique and an asymptotic stability region for this equilibrium point is B − M.**“

„γ_i > θ_i“ ist in der Textfassung verstümmelt. Lesart nach Theorem 3.8, S. 141, siehe `pruefungen/pr-303.md`.

| Tudor | Lean |
|---|---|
| Gleichungen (2.4a), (2.4b), S. 137, mit ε_i | `field`. `before` ist der Wert der vorigen Gruppe, bei der ersten Gruppe der Zustrom (1 − φ)·Geburten |
| (2.3a), (2.3b): gleichbleibende Gruppengrößen; ρ_n = 0 | `Valid.balance`, `Valid.ρ_last` |
| B, Inneres von B, M | `box`, `inside`, `healthy` |
| SIR, also lebenslange Immunität: ε_i = 0 | `Lifelong` |
| γ_i > θ_i (Theorem 3.8) | `Assumptions.recovery` |
| Matrix A, S. 139. S(A): größter Realteil ihrer Eigenwerte | `matrixA`. `SAPositive`: Am Gleichgewicht ohne Infektion hat A einen Eigenwert mit positivem Realteil |
| „the interior equilibrium point is unique“ | `UniqueHalf n`: nie zwei verschiedene innere Gleichgewichte. Dass es eines gibt, ist Tudors Theorem 3.8 und nicht Teil der Aussage |
| „an asymptotic stability region … is B − M“ | `StableHalf n`: Jedes innere Gleichgewicht ist stabil, und jeder Verlauf mit Start in B − M läuft hinein |
| die Vermutung | `TudorConjecture n` = beide Hälften, für n Gruppen |

**Ausdrücklich verlangt, bei Tudor nur stillschweigend:** N_i > 0, ρ_i > 0 außer in der letzten Gruppe, mindestens eine Geburt, alle Raten ≥ 0, 0 ≤ φ ≤ 1.
**Lesart von mir:** „asymptotic stability region“ umfasst Stabilität und Anziehen. Wer nur das Anziehen meint, braucht für drei Gruppen (c+), siehe unten.

## 2. Die Aussagen

> **(a) `AtMostThreeTheorem`.** Bei höchstens drei Altersgruppen und lebenslanger Immunität gibt es höchstens ein Gleichgewicht, in dem es in jeder Gruppe Infizierte gibt. S(A) > 0 und γ_i > θ_i werden nicht gebraucht, Raten und Kontakte dürfen null sein.

> **(b) `FourGroupsTheorem`.** Das Beispiel `fourGroups` mit vier Gruppen erfüllt alle Voraussetzungen der Vermutung, alle Raten und Kontakte sind positiv (siehe 3.), und es gibt drei verschiedene innere Gleichgewichte. Ob es mehr gibt und welche stabil sind, steht nicht da.

> **(c) `ThreeGroupsTheorem`.** Das Beispiel `threeGroups` mit drei Gruppen erfüllt alle Voraussetzungen der Vermutung, alle Raten und Kontakte sind positiv. Es gibt genau ein inneres Gleichgewicht, und es ist instabil.

**„Instabil“ ist eine Aussage über Verläufe, nicht über Eigenwerte** (`not_stableIn_iff`, schon bewiesen): Es gibt einen festen Abstand r > 0, sodass beliebig nahe am Gleichgewicht Verläufe in B starten, die später mindestens r davon entfernt sind.
Nicht gesagt ist, was sie danach tun, und nichts über Dauerwellen.

> **(c+) `ThreeGroupsMissTheorem`, stärkere Fassung.** Im selben Beispiel gibt es beliebig nahe an jedem Zustand aus B Startwerte in B − M, deren Verlauf **nicht** in das innere Gleichgewicht läuft. B − M ist also nicht einmal ein Einzugsbereich.

> **`ConjectureFailsTheorem`.** Die erste Hälfte der Vermutung ist für vier Gruppen falsch, die zweite für drei. Folgt aus (b) und (c).

## 3. Die Beispiele

**Beide haben dieselbe Bevölkerung.** Zeiteinheit ist die mittlere Zeit in einer Gruppe. Bei 20 Jahren dauert die Krankheit 20 Jahre/500, also rund zwei Wochen, und es gibt 80 oder 60 Lebensjahre in vier oder drei Gruppen.

| Größe | Wert |
|---|---|
| N | 1; 19/20; 361/400; (6859/8000) |
| ρ, μ | 19/20 und 1/20; in der letzten Gruppe 0 und 1 |
| θ, γ, φ | 1/19; 499; 1/20 |
| η (für alle gleich) | 8000/29679 bei vier, 400/1141 bei drei Gruppen |

**Welche Größen sind null?** Nur ε_i, weil es um lebenslange Immunität geht, und ρ in der letzten Gruppe, weil Tudor das verlangt (S. 137). **Alles andere ist positiv**, auch alle Kontakte (`Positive`). Die Nullen der früheren Beispiele waren also nicht nötig.

**Kontakte λ_ij** (Zeile: wer angesteckt wird, Spalte: wer ansteckt), gerundet. Die exakten Brüche stehen in Lean.

| vier Gruppen | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| 1 | 196,7 | 9,9 | 10,9 | 3700 |
| 2 | 6,9 | 1139,7 | 9,6 | 5 |
| 3 | 57,0 | 3968,3 | 25,6 | 50 |
| 4 | 99,6 | 4,2 | 4,2 | 3796 |

| drei Gruppen | 1 | 2 | 3 |
|---|---|---|---|
| 1 | 100 | 100 | 855,6 |
| 2 | 100 | 100 | 2423,1 |
| 3 | 100 | 100 | 723,1 |

**Gleichgewichte, exakt:**

| | S | I |
|---|---|---|
| vier, A | 24187/30000; 130321/300000; 130321/1200000; 7428297/80000000 | 19/93750; 261877/375000000; 120294377/187500000000; 359426667/15625000000000 |
| vier, Mitte | 361/625; 253783/600000; 912247/4800000; 27237089/240000000 | 171/250000; 24947/93750000; 167387701/375000000000; 13319420413/93750000000000 |
| vier, B | 361/800; 116603/300000; 130321/500000; 56950277/480000000 | 19/20000; 323/3750000; 286007/1250000000; 2039697709/7500000000000 |
| drei | 19/25; 38/75; 152/375 | 3/10000; 6809/15000000; 1206809/7500000000 |

**Neu gegenüber den alten Beispielen:**
- Die drei Gleichgewichte bei vier Gruppen sind jetzt Brüche. Sie lassen sich in Lean einsetzen, ohne Intervallrechnung.
- Das instabile Beispiel kommt mit zwei Wochen Krankheit und höchstens 25-fachen Unterschieden zwischen den λ_ij aus. Vorher waren es rund acht Monate (bei 70 Lebensjahren) und mehr als das 4000-fache. **Künstlich bleibt es:** Bei weitem am ansteckendsten ist die älteste Gruppe.
- Bei vier Gruppen sind die Unterschiede rund 950-fach.

**Schon nachgerechnet:** Voraussetzungen aus `Valid`, Positivität und alle vier Gleichgewichte in Lean (Probedatei, nicht im Repo) und mit `code/check.py` in Brüchen direkt aus (2.4). S(A) > 0 nur mit `check.py`, über das Vorzeichen von det(t − A).
**Nur in Gleitkomma:** Instabilität bei drei Gruppen, Eigenwerte 0,156 ± 11,25 i. Das ist der Teil, den der Lean-Beweis zeigen muss.

## 4. Nicht enthalten, im Eintrag offen zu sagen

- Widerlegt würde die **allgemeine** Fassung. Für Tudors besondere Kontaktform λ_ij = b_i·a_j (Abschnitt IV, Masern) bleibt die Stabilität offen. Beide Beispiele haben diese Form nicht.
- Instabilität war bei **stetigem** Alter schon bekannt (Thieme, Andreasen), ebenso mehrere Gleichgewichte (Franceschetti, Pugliese, Breda 2012). Hethcote schrieb 2000 ohne Beispiel, sie sei auch bei Altersgruppen möglich. Quellen: `pruefungen/tudor-1985.md`, Abschnitt 6, und `../tudor-eindeutigkeit/BEWEIS.md`, Abschnitt 7.
- Stabilität der äußeren Gleichgewichte bei vier Gruppen, mehr als vier Gruppen, Dauerwellen.
- **Nichts über echte Krankheiten.**

## 5. Aufwand (Schätzung)

| Teil | Aufwand | Weg |
|---|---|---|
| (a) | mittel | Handbeweis Satz 1, auf drei Gruppen beschränkt |
| (b) | klein | Einsetzen. Für S(A) > 0 ein Vorzeichenwechsel von det(t − A) |
| (c) | klein bis mittel | quadratische Form, die nahe am Gleichgewicht entlang jedes Verlaufs wächst. Hilfssatz `not_stableIn_of_growth` steht schon im Repo |
| (c+) | rund das Doppelte von (c), etwas unsicher | siehe unten |

**Beweisidee (c+), nicht gegengelesen:** Dieselbe Form wächst auch für den Abstand zweier Verläufe, solange beide nahe am Gleichgewicht sind, denn die Gleichungen sind quadratisch.
Liefe ein ganzer offener Bereich hinein, dann bliebe nach dem Satz von Baire ein kleinerer offener Bereich ab einer festen Zeit n ganz in der Nähe.
Weil man Verläufe auch rückwärts rechnen kann, findet man darin zwei Starts, deren Abstand zur Zeit n in der wachsenden Richtung liegt. Der Abstand müsste dann über alle Grenzen wachsen. Widerspruch.

**Empfehlung:** (a), (b), (c) zuerst. (c+) danach, denn erst damit scheitert die zweite Hälfte bei drei Gruppen auch für Leser, die nur „zieht alles an“ lesen. Bei vier Gruppen scheitert diese Lesart schon an (b): Wer in einem anderen Gleichgewicht startet, bleibt dort.
