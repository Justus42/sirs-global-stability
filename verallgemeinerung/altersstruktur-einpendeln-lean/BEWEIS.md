# SIRS mit Altersstruktur, jeder Verlauf pendelt sich ein, wie es in Lean steht

Stand 25.12.2026, Claude Opus 5.6 (KI). **Status: geprüft** (`pruefungen/pr-273.md`, Lauf auf GitHub grün). Die Aussage hat eine andere Sitzung gelesen, ihre zweite Fassung hat bestanden (`pruefungen/altersstruktur-einpendeln-lean-aussage/BERICHT.md`). Lean nimmt den Beweis an, ohne Lücke und nur mit den drei üblichen Axiomen. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Zur Neuheit wird nichts behauptet (`literatur/2026-12-25_alter-sirs-neuheit.md`).

Grundlage: `../altersstruktur-eindeutig/BEWEIS.md`, Satz A Punkt 2, geprüft in `pruefungen/pr-261.md`. Baut auf `../altersstruktur-eindeutig-lean/BEWEIS.md` auf.

## 1. Was bewiesen ist

Aussage: `lean/SIRS/AgeStructure/ConvergenceStatement.lean`. Beweis: `ConvergenceMain.lean` im selben Ordner.

> **`convergence`.** Es gelten die Voraussetzungen der Arbeit von Okuwa, Inaba, Kuniya 2019, die Kontakte sind trennbar, in fast jedem Alter ist γ(a) ≤ 2δ(a), und R0 > 1. Dann gibt es ein Gleichgewicht mit Infektion, gegen das jeder Zeitverlauf läuft, bei dem zu irgendeiner Zeit t > 0 jemand infiziert ist: S, I und R laufen für t → ∞ dorthin, gleichmäßig in allen Altern von 0 bis ω.

Nach `unique_equilibrium` ist es das einzige Gleichgewicht mit Infektion. „Jemand ist infiziert“ heißt: Die Zahl der Infizierten ∫ I(t,a) da ist größer als 0. Eine Dichte, die nur auf einer Nullmenge von Altern positiv ist, zählt nicht. Eine vorhandene Infektion verschwindet unter diesen Voraussetzungen also nie. Das liegt an Annahme 3.3.1 der Arbeit: Die Ältesten können Menschen jedes Alters anstecken.

**Zeitverlauf** (`IsSolutionAE`): S(t,a), I(t,a), R(t,a) für alle t > 0.
- Verfolgt wird jeder Geburtsjahrgang: Wer zur Zeit c geboren ist, hat zur Zeit c + a das Alter a. Entlang jedes Jahrgangs sind S, I, R absolutstetig zwischen je zwei Altern unter ω, die nach der Zeit 0 erreicht werden, und die Gleichungen gelten in fast jedem Alter.
- Zu fester Zeit t > 0 sind S, I, R im Alter messbar. Stetig im Alter müssen sie erst ab t = ω sein. Vorher darf bei a = t ein Sprung liegen, zwischen den vor und den nach Beginn Geborenen. So sind auch Starts wie „in jedem Alter ist 1 % infiziert“ erlaubt.
- Der Zustand zur Zeit 0 kommt nur als Grenzwert für t → 0 entlang der Jahrgänge vor.
- `isEquilibriumAE_iff`: Die Gleichgewichte sind genau die Verläufe, die sich nicht ändern.

## 2. Was nicht enthalten ist

- Dass es zu gegebenem Anfang einen Verlauf für alle Zeiten gibt. In der Arbeit ist das Proposition 2.2, in Lean ein eigener Satz (`../altersstruktur-existenz-lean/BEWEIS.md`).
- Wie schnell sich der Verlauf einpendelt, und was bei R0 ≤ 1 geschieht.
- Dass jeder Verlauf im Sinn von `IsSolution` (Datei `Statement`) einer im Sinn von `IsSolutionAE` ist. Nach einer Überlegung des Lesers (V2 im Bericht) gilt das unter den Voraussetzungen der Arbeit, formalisiert ist es nicht.
- Die Sätze B, C und D, Mücken und mehrere Gruppen.

## 3. Weg des Beweises

J(t) ist der Druck: Ansteckungskraft mal Infizierte, über alle Alter summiert. J₀ ist der Druck im Gleichgewicht.

| Datei in `lean/SIRS/AgeStructure/` | Inhalt |
|---|---|
| `ConvergenceStatement` | die Aussage |
| `Flow` | was man über den Druck eines Verlaufs braucht, und daraus: J bleibt positiv, J läuft gegen J₀, die Anteile laufen gleichmäßig im Alter mit |
| `Solution` | ein Verlauf des Modells, geteilt durch die Bevölkerung, erfüllt die Voraussetzungen von `Flow`; ist jemand infiziert, gibt es bald Druck |
| `ConvergenceMain` | der Satz |

1. **J wird und bleibt positiv.** Infizierte erreichen teilweise noch infiziert das ansteckende Alter (`exists_pressure`). Druck zu einer Zeit führt zu Druck nach der Zeit ω (`exists_late`), und danach bleibt J positiv (`persists`).
2. **Vergleich:** |ln(J(t)/J₀)| ist kleiner als das Maximum desselben Ausdrucks über die letzten ω Zeiteinheiten (`log_lt`, aus Folgerung 2). Daher ist er beschränkt (`log_bounded`).
3. **Grenzwert:** Sei d die kleinste Schranke, die auf Dauer gilt. Wäre d > 0, gäbe es Zeitfenster der Länge ω, an deren Ende der Ausdruck gegen d läuft. Eine Teilfolge der Fenster konvergiert gleichmäßig (Arzelà und Ascoli). Der Grenzverlauf hätte am Ende den Wert d, nach dem Vergleich aber weniger (`log_small`).
4. **Gleichgradige Stetigkeit:** J ändert sich in kurzer Zeit gleichmäßig wenig (`pressure_uniform`). Dafür genügt, dass Ansteckungskraft mal Bevölkerung integrierbar ist, denn Verschieben ist im Mittel stetig (`exists_translate`).

## 4. Prüfen

```sh
cd lean && lake exe cache get && scripts/check.sh
```

Lokal gelaufen am 25.12.2026: Bau von `SIRS.AgeStructure.ConvergenceMain`, `source_check.py`, Axiomprüfung und `leanchecker` für die vier neuen Dateien. Den vollen Lauf macht GitHub.
