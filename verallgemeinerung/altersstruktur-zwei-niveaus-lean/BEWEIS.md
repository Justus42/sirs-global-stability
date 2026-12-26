# SIRS mit Altersstruktur, zwei stabile Niveaus, wie es in Lean steht

Stand 25.12.2026, Claude Opus 5.6 (KI). **Status: behauptet**, bis eine andere Sitzung den Beweis geprüft hat und der Lauf auf GitHub grün ist. Lean nimmt den Beweis lokal an, ohne Lücke und nur mit den drei üblichen Axiomen. Die Aussage hat eine andere Sitzung vor dem Beweis gelesen (Pull Request 284). Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Zur Neuheit wird nichts behauptet.

Grundlage: `../altersstruktur-zwei-niveaus/BEWEIS.md`, Satz 1 (Teil 2), Satz 2 und das Beispiel aus Abschnitt 6. Baut auf den Dateien zu `../altersstruktur-einpendeln-lean/BEWEIS.md` auf.

**Die Raten sind künstlich. Es folgt nichts über echte Krankheiten oder Programme.**

## 1. Was bewiesen ist

Aussagen: `lean/SIRS/AgeStructure/LevelsStatement.lean`. Beweise: `LevelsMain.lean` im selben Ordner. Modell, Voraussetzungen, R0, Gleichgewicht und Verlauf sind die vorhandenen Definitionen, unverändert.

> **`two_levels`.** Für jede Geburtenzahl B > 0 erfüllen die Raten `levelRates B` alle Voraussetzungen der Arbeit von Okuwa, Inaba, Kuniya 2019, die Kontakte sind trennbar, und R0 liegt zwischen 14,5 und 14,6. Es gibt zwei Gleichgewichte mit Infektion, ein unteres mit einem Niveau zwischen 1/50 und 1/20 und ein oberes mit einem Niveau zwischen 3 und 5. Für beide gilt:
> 1. **Stabil:** Zu jedem η > 0 gibt es ein ε > 0, sodass jeder Verlauf, der zu irgendeiner Zeit t₀ > 0 um höchstens ε abweicht, danach für immer um höchstens η abweicht.
> 2. **Einzugsbereich nach Zustand:** Jeder Verlauf, der zu irgendeiner Zeit t₀ > 0 um höchstens 1/1100 (unten) oder 1/7 (oben) abweicht, läuft gegen dieses Gleichgewicht, S, I und R gleichmäßig in allen Altern.
> 3. **Einzugsbereich nach Niveau:** Jeder Verlauf, dessen Niveau von einer Zeit t₀ > 0 bis t₀ + 70 zwischen den beiden Grenzen liegt, läuft gegen dieses Gleichgewicht.

> **`middle_level`** (Zusatz). Es gibt ein drittes Gleichgewicht mit Infektion, mit einem Niveau zwischen 1/20 und 3.

**Niveau** (`level`): die Infizierten aller Alter, gewichtet mit ihrer Ansteckungskraft. Ansteckungsdruck im Alter a = Empfänglichkeit(a) mal Niveau (`force_levelRates`).

**„Weicht um höchstens ε ab“** (`Near`): In jedem Alter von 0 bis 70 unterscheiden sich S, I und R je um höchstens den Anteil ε der Menschen dieses Alters. 1/7 sind rund 14 Prozentpunkte, 1/1100 sind 0,09.

**Unterschiede zum Handbeweis**
- Die Empfänglichkeit ist in den Altern ohne nennenswerte Ansteckung 1/10^8 statt 0, weil Annahme 3.3.1 der Arbeit sie überall positiv verlangt.
- 1/7 oben ist mehr als die 9,9 Prozentpunkte dort, 1/1100 unten etwas weniger als die 0,099. Hier wird direkt gezeigt, dass das Niveau im Fenster bleibt, ohne den genauen Wert des Gleichgewichts zu benutzen.
- Der Abstand ist die größte Abweichung über alle Alter, der Handbeweis nimmt den L¹-Abstand. Weicht nur ein schmaler Altersstreifen stark ab, erfasst das Satz 2 dort, `Near` hier nicht.

## 2. Was nicht enthalten ist

- Dass es zu gegebenem Anfang einen Verlauf gibt (Proposition 2.2 der Arbeit, eigener Auftrag). Die Gleichgewichte selbst sind Verläufe, die Bereiche sind also nicht leer. Dass es dort auch andere Verläufe gibt, steht in `level_starts`, siehe `../altersstruktur-existenz-lean/BEWEIS.md`.
- „Genau drei“ Gleichgewichte und die Instabilität des mittleren.
- Wie schnell sich ein Verlauf einpendelt. Im Beweis halbiert sich der Abstand des Niveaus je Lebensspanne, in der Aussage steht das nicht.
- Beliebige Raten in der Nähe (Satz 3 dort), Mücken (Satz 4), die befristete Maßnahme (Satz 5).
- Was mit Verläufen außerhalb der Bereiche geschieht.

## 3. Weg des Beweises

| Datei in `lean/SIRS/AgeStructure/` | Inhalt |
|---|---|
| `LevelsStatement` | die Aussagen |
| `LevelsChain` | Abschätzungen für einen Geburtsjahrgang in einem Altersabschnitt, auch für den Unterschied zweier Jahrgänge |
| `LevelsCohort` | ein Leben durch die sieben Altersstufen, und der Unterschied zweier Leben |
| `LevelsRates` | das Beispiel erfüllt die Voraussetzungen, R0, Gewichte der ansteckenden Alter |
| `LevelsWindow` | die beiden Fenster [1/50, 1/20] und [3, 5] |
| `LevelsMain` | Gleichgewichte, Verläufe und die Sätze |

1. **Fenster halten** (`Window.hold`): Lag das Niveau ein Leben lang im Fenster, liegt das daraus entstehende Niveau streng im Inneren, auch wenn die Anteile um 1/1100 oder 1/7 gestört sind.
2. **Fenster ziehen zusammen** (`Window.contract`): Unterscheiden sich zwei Niveaus im Fenster um höchstens d, unterscheiden sich die daraus entstehenden um höchstens d/2.
3. **Gleichgewichte** (`exists_equilibrium`): Zwischenwertsatz in jedem Fenster und dazwischen.
4. **Verlauf nahe am Gleichgewicht** (`follow`): Wer zur Zeit t₀ schon lebte, wird mit jemandem verglichen, der bis t₀ im Gleichgewicht lebte und danach demselben Niveau ausgesetzt ist. Der anfängliche Unterschied wächst nicht (`Chain.abs_le`).
5. **Für immer im Fenster** (`stays`): Das Niveau ist stetig und liegt nach 1 immer im Inneren, es kann das Fenster also nicht verlassen.
6. **Einpendeln und Stabilität** (`window_main`): Nach 2 halbiert sich der Abstand je Lebensspanne. Für die Stabilität wird 5 mit einem kleinen Fenster um das Gleichgewicht benutzt.

## 4. Prüfen

```sh
cd lean && lake exe cache get && scripts/check.sh
```

Lokal gelaufen am 25.12.2026: Bau von `SIRS`, `source_check.py`, Axiomprüfung aller Dateien in `AgeStructure` und `leanchecker` für die sechs neuen Dateien. Den vollen Lauf macht GitHub.
