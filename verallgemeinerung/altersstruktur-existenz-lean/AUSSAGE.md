# Aussage zum Gegenlesen: SIRS mit Altersstruktur, zu jedem Anfang genau ein Verlauf

Stand 25.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/AgeStructure/ExistenceStatement.lean`. **Status: behauptet, noch kein Lean-Beweis.** Die Datei baut (Lean 4.37.1).

Modell und Voraussetzungen (`Valid`) wie im Gegenbeispiel, Verlauf (`IsSolutionAE`) unverändert wie in `convergence`. In der Arbeit von Okuwa, Inaba, Kuniya 2019 ist die erste Aussage Proposition 2.2.

> **1. `ExistenceTheorem`.** Es gelten die Voraussetzungen der Arbeit. Dann gibt es zu jedem zulässigen Anfang einen Verlauf für alle Zeiten t > 0, der dort beginnt. Jeder andere Verlauf mit demselben Anfang stimmt zu jeder Zeit t > 0 und in jedem Alter von 0 bis ω mit ihm überein.
>
> **2. `StartTheorem`.** Umgekehrt beginnt jeder Verlauf in genau einem zulässigen Anfang.
>
> **3. `AlmostEqualTheorem`.** Stimmen zwei Anfänge in fast jedem Alter überein, dann stimmen die Verläufe zu jeder Zeit t > 0 in fast jedem Alter überein, und bei allen nach der Zeit 0 Geborenen (Alter a < t) in jedem Alter.
>
> **4. `SettlingTheorem`.** Zusätzlich seien die Kontakte trennbar, γ(a) ≤ 2δ(a) in fast jedem Alter und R0 > 1. Dann gibt es ein Gleichgewicht mit Infektion, sodass gilt: Zu jedem zulässigen Anfang, bei dem jemand infiziert ist (∫ I₀(a) da > 0), gibt es genau einen Verlauf, und S, I, R laufen für t → ∞ gegen dieses Gleichgewicht, gleichmäßig in allen Altern von 0 bis ω.

Für 1 bis 3 müssen die Kontakte **nicht** trennbar sein, und über R0 und γ, δ wird nichts weiter verlangt.

**Zulässiger Anfang** (`IsStart`): S₀, I₀, R₀ sind im Alter messbar, nicht negativ, und zusammen ergeben sie die Bevölkerung N(a). Stetig müssen sie nicht sein. Das ist der Zustandsraum C aus (2.9), dort in Anteilen: i, r ≥ 0 und i + r ≤ 1. Im Alter 0 ist jeder Wert erlaubt, auch wenn Neugeborene sonst gesund sind. Über das Alter ω wird nichts verlangt, es erreicht niemand.

**Beginnt in** (`StartsAt`): Wer zur Zeit 0 das Alter a hat, hat zur Zeit t das Alter a + t. Für t → 0 laufen S, I, R entlang jedes dieser Jahrgänge gegen den Wert des Anfangs im Alter a.

**Unterschiede zur Arbeit:**

- Die Arbeit rechnet mit Klassen von Funktionen, die in fast jedem Alter gleich sind, und mit „mild solutions“, also der Integralgleichung (2.17). Hier hat jeder Verlauf in jedem Alter einen Wert, und die Gleichungen gelten entlang jedes Jahrgangs in fast jedem Alter. Dass das keinen Unterschied macht, soll Aussage 3 absichern. Die Gleichheit mit (2.17) selbst ist nicht formalisiert.
- Schranken an die Raten gelten hier in jedem Alter, in der Arbeit in fast jedem (steckt in `Valid`).

**Nicht enthalten:** wie stark der Verlauf vom Anfang abhängt, Verläufe rückwärts in der Zeit, Mücken, mehrere Gruppen, zeitabhängige Raten.

**Kontrolle, dass die Voraussetzung erfüllbar ist:** In jedem Alter ist derselbe Anteil θ zwischen 0 und 1 infiziert, der Rest empfänglich. Das ist für alle zulässigen Raten ein zulässiger Anfang (lokal in Lean geprüft, kommt mit dem Beweis ins Repo).
