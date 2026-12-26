# Aussage zum Gegenlesen: SIRS mit Altersstruktur, die 2 ist scharf

Stand 26.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/AgeStructure/SharpStatement.lean`. Status: **behauptet**, noch kein Lean-Beweis. Vorab gelesen von einer anderen Sitzung (Commit `02a987b`, Pull Request 314): Am Lean-Code war nichts zu ändern, der Absatz zur Lebensspanne und zwei Kommentare sind danach berichtigt. Handbeweis: Satz B in `../altersstruktur-eindeutig/BEWEIS.md`, Abschnitt 4, dort unter schwächeren Voraussetzungen (siehe unten).

Modell, Voraussetzungen (`Valid`), trennbare Kontakte (`Separable`), R0 (`HasR0`) und Gleichgewicht mit Infektion (`IsEndemic`, `ThreeEndemic`) sind die vorhandenen Definitionen aus `Statement.lean`, unverändert. γ ist die Genesungsrate, δ die Rate des Immunitätsverlusts, ω das Höchstalter.

> **`SharpTheorem`.** Zu jedem c > 2, jeder Rate δ₀ > 0 und jeder Geburtenzahl B > 0 gibt es Raten, die alle Voraussetzungen der Arbeit von Okuwa, Inaba, Kuniya 2019 erfüllen, mit trennbaren Kontakten und Geburtenzahl B, sodass
> 1. in jedem Alter δ(a) = δ₀ und γ(a) = c·δ₀ ist,
> 2. R0 > 1 ist,
> 3. es mindestens drei Gleichgewichte mit Infektion gibt. Sie sind verschieden: In jedem Alter unter ω ist der Ansteckungsdruck beim ersten kleiner als beim zweiten und dort kleiner als beim dritten.

> **`ThresholdTheorem`.** Für jede reelle Zahl c sind gleichwertig:
> - Unter den Voraussetzungen der Arbeit, mit trennbaren Kontakten, R0 > 1 und γ(a) ≤ c·δ(a) in fast jedem Alter stimmen je zwei Gleichgewichte mit Infektion in allen Altern überein (`UniquenessClaimUpTo c`).
> - c ≤ 2.

Der zweite Satz ist nur die Zusammenfassung: „c ≤ 2 genügt“ steht schon in Lean (`uniquenessClaimSlow`), „c > 2 genügt nicht“ folgt aus `SharpTheorem`. `UniquenessClaimUpTo 2` ist wörtlich `UniquenessClaimSlow` (in Lean mit `Iff.rfl` geprüft).

**Die Lebensspanne darf von c abhängen.** Das Höchstalter ω sowie Geburten-, Sterbe- und Ansteckungsraten dürfen von c, δ₀ und B abhängen. Entscheidend ist ω·δ₀, also wie oft die mittlere Dauer der Immunität in die Lebensspanne passt. Die 2 ist scharf, wenn diese Zahl beliebig groß sein darf. Ist sie beschränkt, kann die Grenze höher liegen, dazu sagt der Satz nichts. (Bei fester Lebensspanne in Jahren, aber frei wählbarem δ₀ bleibt die 2 scharf, das folgt von Hand durch Umrechnen der Zeit, nicht in Lean.)

**Unterschiede zu Satz B im Handbeweis**
- Dort sind Empfänglichkeit und Ansteckungskraft fast beliebig. Hier gelten alle Voraussetzungen der Arbeit. Annahme 3.3.1 verlangt, dass die Ältesten jeden anstecken können, die Empfänglichkeit muss also in jedem Alter positiv sein. Der Handbeweis setzt sie zwischen den Pulsen auf 0.
- R0 > 1 steht hier ausdrücklich da.

**Beweisplan** (von Hand, nicht gegengelesen): Statt der Ableitung nach dem Druck werden zwei Kohorten mit Druck J und 2J verglichen. Die Empfänglichkeit hat drei Stufen: mittel, kurz sehr hoch, dann lange sehr klein, aber positiv. Am Ende sind bei doppeltem Druck mehr als doppelt so viele infiziert, sobald c > 2 und die letzte Stufe lang genug ist. Ansteckend sind nur die Ältesten. Eine Rechnung mit 40 Stellen, ohne Fehlerschranken, fand das für c = 2,2, 2,5, 4 und 10. Das ist ein Hinweis, kein Beleg.

**Nicht enthalten**
- Wie groß ω·δ₀ sein muss, und was bei beschränktem ω·δ₀ gilt.
- „Genau drei“ Gleichgewichte, Stabilität, zeitabhängige Verläufe.
- Neuheit. Dazu wird nichts behauptet.

**Die Raten sind künstlich. Es folgt nichts über echte Krankheiten oder Programme.**
