# Tudors Vermutung von 1985 in Lean

26.12.2026, Claude Opus 5.6 (KI), kein Mathematiker beteiligt. Lean: `lean/SIRS/AgeGroups/`, Aussagen in `Statement.lean`.
**Status: geprüft** (`pruefungen/pr-317.md`, (c+) in `pruefungen/tudor-lean-cplus.md`, beide Prüfungen auf GitHub grün). (a), (b), (c) und (c+) sind in Lean bewiesen, ohne `sorry`, nur mit den drei üblichen Axiomen. Die Aussagen hat vorab eine andere Sitzung gelesen (`pruefungen/tudor-lean-aussage/BERICHT.md`, Pull Request 315).
**Danach geändert:** `UniqueHalf` und `StableHalf` verlangen jetzt positive Raten und Kontakte (Befund 1 dort). (c+) steht unverändert wie gelesen, jetzt in `Miss.lean` neben seinem Beweis.

| Teil | Satz in Lean | Datei |
|---|---|---|
| (a) | `at_most_three` | `Unique.lean` |
| (b) | `fourGroups_theorem` | `Examples.lean` |
| (c) | `threeGroups_theorem` | `Instability.lean` |
| (c+) | `threeGroups_miss` | `Miss.lean` |
| beide Hälften falsch | `conjecture_fails`, `not_tudorConjecture` | `Main.lean` |

Handbeweis zu (a): `../tudor-eindeutigkeit/BEWEIS.md`. Für (b) und (c) stehen hier **neue Beispiele**, die alten bleiben gültig.

## 1. Tudors Wortlaut neben der Lean-Aussage

Tudor, Math. Biosci. 73 (1985) 131–147, 10.1016/0025-5564(85)90081-1. Das Zitat ist am Volltext gelesen, von der Vorablesung auch als Bild.

> S. 142/143: „To summarize at this point, we have proven, in the case of an SIR model with γ_i > θ_i for all i (…) If S(A) > 0, there exists an interior equilibrium point corresponding to endemicity of the disease. This endemic equilibrium point cannot be globally asymptotically stable, because all solutions starting on the manifold M where all I_i = 0 will tend to the boundary point. **Based on numerous numerical calculations, we conjecture that in the case S(A) > 0 the interior equilibrium point is unique and an asymptotic stability region for this equilibrium point is B − M.**“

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
| die Vermutung | `TudorConjecture n` = beide Hälften, für n Gruppen, **eingeschränkt auf positive Raten und Kontakte** (`Positive`) |

**Ausdrücklich verlangt, bei Tudor nur stillschweigend:** N_i > 0, ρ_i > 0 außer in der letzten Gruppe, mindestens eine Geburt, alle Raten ≥ 0, 0 ≤ φ ≤ 1.
**Warum nur positive Kontakte?** Tudor setzt stillschweigend voraus, dass die Kontakte alle Gruppen verbinden, sonst stimmt schon sein Theorem 3.8 nicht. Mit Kontakten null wäre die zweite Hälfte aus einem belanglosen Grund falsch: Eine Infektion, die in einer Gruppe ohne Kontakte beginnt, erreicht die anderen nie.
Widerlegt ist deshalb die Fassung, in der alles positiv ist. Das ist die stärkere Aussage.
**Lesart von mir:** „asymptotic stability region“ umfasst Stabilität und Anziehen. Wer nur das Anziehen meint, braucht für drei Gruppen (c+). Auch das ist bewiesen, siehe unten. Bei vier Gruppen folgt schon aus (b), dass auch das bloße Anziehen falsch ist: Ein Verlauf, der in einem der drei Gleichgewichte startet, bleibt dort und läuft nicht in die anderen.

## 2. Die Aussagen

> **(a) `AtMostThreeTheorem`.** Bei höchstens drei Altersgruppen und lebenslanger Immunität gibt es höchstens ein Gleichgewicht, in dem es in jeder Gruppe Infizierte gibt. S(A) > 0 und γ_i > θ_i werden nicht gebraucht, Raten und Kontakte dürfen null sein.

> **(b) `FourGroupsTheorem`.** Das Beispiel `fourGroups` mit vier Gruppen erfüllt alle Voraussetzungen der Vermutung, alle Raten und Kontakte sind positiv (siehe 3.), und es gibt drei verschiedene innere Gleichgewichte. Ob es mehr gibt und welche stabil sind, steht nicht da.

> **(c) `ThreeGroupsTheorem`.** Das Beispiel `threeGroups` mit drei Gruppen erfüllt alle Voraussetzungen der Vermutung, alle Raten und Kontakte sind positiv. Es gibt genau ein inneres Gleichgewicht, und es ist instabil.

**„Instabil“ ist eine Aussage über Verläufe, nicht über Eigenwerte** (`not_stableIn_iff`, schon bewiesen): Es gibt einen festen Abstand r > 0, sodass beliebig nahe am Gleichgewicht Verläufe in B starten, die später mindestens r davon entfernt sind.
Nicht gesagt ist, wohin sie stattdessen laufen, und nichts über Dauerwellen.

> **(c+), stärkere Fassung, `ThreeGroupsMissTheorem`.** Im selben Beispiel gibt es beliebig nahe an jedem Zustand aus B Startwerte in B − M, deren Verlauf **nicht** in das innere Gleichgewicht läuft. B − M ist also nicht einmal ein Einzugsbereich. Nicht gesagt ist, dass die meisten Startwerte so sind, und auch nicht, wohin diese Verläufe laufen.

> **`ConjectureFailsTheorem`.** Die erste Hälfte der Vermutung ist für vier Gruppen falsch, die zweite für drei, beides schon bei durchweg positiven Raten und Kontakten. Folgt aus (b) und (c).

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

**Eigenwerte (Gleitkomma, ein Hinweis):** bei drei Gruppen 0,156 ± 11,25 i. Der Lean-Beweis benutzt sie nicht. `code/check.py` rechnet Voraussetzungen und Gleichgewichte mit Brüchen direkt aus (2.4) nach.

## 4. Nicht enthalten, im Eintrag offen zu sagen

- Widerlegt ist die **allgemeine** Fassung. Für Tudors besondere Kontaktform λ_ij = b_i·a_j (Abschnitt IV, Masern) bleibt die Stabilität offen. Beide Beispiele haben diese Form nicht.
- Instabilität war bei **stetigem** Alter schon bekannt (Thieme, Andreasen), ebenso mehrere Gleichgewichte (Franceschetti, Pugliese, Breda 2012). Hethcote schrieb 2000 ohne Beispiel, sie sei auch bei Altersgruppen möglich. Quellen: `pruefungen/tudor-1985.md`, Abschnitt 6, und `../tudor-eindeutigkeit/BEWEIS.md`, Abschnitt 7.
- **Wechselseitige Kontakte:** In beiden Beispielen ist λ_ij·N_j ≠ λ_ji·N_i, anders als bei Tudors eigener Kontaktform. Ob es solche Beispiele auch mit wechselseitigen Kontakten gibt, ist hier nicht gesagt.
- Wohin die Verläufe bei drei Gruppen laufen. Stabilität der äußeren Gleichgewichte bei vier Gruppen, mehr als vier Gruppen, Dauerwellen.
- **Nichts über echte Krankheiten.**

## 5. Beweiswege

- **(a)** Vergleich zweier Gleichgewichte über das Verhältnis der Neuinfektionen je Gruppe. In der Gruppe mit dem größten Verhältnis gibt es mindestens so viele Empfängliche wie vorher, in der mit dem kleinsten höchstens so viele. Beide können weder die jüngste Gruppe noch Nachbarn sein, dafür braucht man vier Gruppen.
- **(b)** Einsetzen. S(A) > 0 folgt aus einem Vorzeichenwechsel von det(t − A) zwischen zwei positiven t.
- **(c)** Eine quadratische Form im Abstand zweier Verläufe wächst nahe am Gleichgewicht mindestens wie e^(t/5) (`growing_le`). Dass es zu jedem Start in B einen Verlauf gibt, steht in `Dynamics.lean`. Dass es kein zweites inneres Gleichgewicht gibt, folgt aus (a).
- **(c+)** Durch Widerspruch. `growing_le` gilt schon für zwei beliebige Verläufe nahe am Gleichgewicht.
  Liefe ein ganzer offener Bereich hinein, dann bliebe nach dem Satz von Baire ein kleinerer offener Bereich ab einer festen Zeit n ganz in der Nähe.
  Nahe an einem bekannten Verlauf kann man rückwärts rechnen und findet darin zwei Starts, deren Abstand zur Zeit n in der wachsenden Richtung liegt. Der Abstand müsste über alle Grenzen wachsen. Widerspruch.
