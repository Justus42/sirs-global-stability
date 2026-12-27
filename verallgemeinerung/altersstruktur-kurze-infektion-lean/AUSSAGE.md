# Aussage: SIRS mit Altersstruktur, kurze Infektion und langer Schutz

Stand 27.12.2026, Claude Opus 5.6 (KI). Datei: `lean/SIRS/AgeStructure/ShortStatement.lean`. Status: **geprüft** (`pruefungen/pr-350.md`, beide Prüfungen auf GitHub grün). Lean nimmt die Beweise an (`ShortMain.lean`), nur mit den drei üblichen Axiomen. Kein Mathematiker hat das gelesen. Beweisweg: `BEWEIS.md`. Die Aussage hat eine andere Sitzung vorab gelesen (Pull Request 344), danach wurden `LowTransmissionNumbers` und `ShortExampleTheorem` geändert. Die Neuheit ist nicht belegt (`literatur/2026-12-26_kurze-infektion-neuheit.md`).

Modell, Voraussetzungen (`Valid`), trennbare Kontakte (`Separable`), R0 (`HasR0`) und Gleichgewicht mit Infektion (`IsEndemicAE`, Gleichungen in fast jedem Alter) sind die vorhandenen Definitionen, dieselben wie in `ChallengeAgeSIRS.lean`. Alle Raten sind nur messbar. Neu sind zwei Abkürzungen:

- `RateBounds γ₀ δ₀`: In fast jedem Alter ist γ ≥ γ₀ (Genesung) und δ ≤ δ₀ (Schutzverlust).
- `ForceAtMost I x`: In fast jedem Alter ist die Ansteckungskraft, die von I ausgeht, höchstens x. Das ist die Rate, mit der sich Empfängliche dieses Alters anstecken.

Überall gelten die Voraussetzungen der Arbeit von Okuwa, Inaba, Kuniya 2019, trennbare Kontakte und δ₀ ≤ γ₀.

> **`LowLevelTheorem`, höchstens ein niedriges Niveau.** Liegt die Ansteckungskraft bei zwei Gleichgewichten mit Infektion in fast jedem Alter höchstens bei (√γ₀ − √δ₀)², dann sind es dieselben.

> **`LowTransmissionTheorem`, genau ein Niveau bei schwacher Übertragung.** Wäre die ganze Bevölkerung infiziert, sei die Ansteckungskraft in fast jedem Alter höchstens γ₀ + (√γ₀ − √δ₀)². Ist außerdem R0 > 1, gibt es genau ein Gleichgewicht mit Infektion.

**In Zahlen, Raten pro Jahr.** Die Infektion dauert in jedem Alter im Mittel höchstens 14 Tage (γ ≥ 365/14), der Schutz mindestens ein halbes Jahr (δ ≤ 2):

> **`LowLevelNumbers`.** Es gibt höchstens ein Gleichgewicht mit Infektion, bei dem sich Empfängliche in jedem Alter höchstens 13-mal im Jahr anstecken würden. (Genau ist die Grenze 13,6.)

> **`LowTransmissionNumbers`.** Sei γ₀ ≥ 365/14 eine untere Schranke der Genesungsrate. Ist R0 > 1 und wäre die Ansteckungskraft höchstens 1,5·γ₀, wenn alle infiziert wären, gibt es genau ein Gleichgewicht mit Infektion.

> **`ShortExampleTheorem`.** Die Voraussetzungen von `LowTransmissionNumbers` sind erfüllbar, zu jeder Geburtenzahl, auch wenn die Empfänglichkeit mit dem Alter sinkt: Jeder über einem Alter c ist weniger empfänglich als jeder unter c (im Beispiel c = 2). Verglichen wird die Ansteckung durch Infizierte über einem Alter d, denn Jüngere stecken im Beispiel niemanden an.

**Was 1,5·γ₀ heißt.** Die Infektion dauere in jedem Alter im Mittel höchstens 14 Tage und der Schutz mindestens ein halbes Jahr, die Kontakte seien trennbar. Selbst wenn alle zugleich infiziert wären, sollen sich Empfängliche in fast jedem Alter mit einer Rate anstecken, die höchstens 1,5-mal so groß ist wie die langsamste Genesungsrate. Ist außerdem R0 größer als 1, gibt es genau ein Dauerniveau.

Aus der Bedingung folgt R0 ≤ 1,5, aber nicht umgekehrt: „R0 höchstens 1,5“ allein genügt nicht, sobald Raten vom Alter abhängen (`BEWEIS.md`, Abschnitt 4, Handrechnung). Bis zum 27.12.2026 stand hier eine Umschreibung mit einer gedachten Bevölkerung, in der ein Infizierter höchstens etwa 1,5 andere ansteckt. Sie verlangte weniger als `LowTransmissionNumbers` und versprach deshalb etwas zu viel: Ein junger Mensch ist erst seit Kurzem ansteckbar, daher liegt dieses gedachte R0 immer unter Ansteckungskraft geteilt durch γ₀, je nach Altersverteilung der Ansteckenden auch deutlich.

Hängt keine Rate vom Alter ab und ist das Leben viel länger als die Infektion, heißt die Bedingung ungefähr: R0 höchstens 1,5. Dann ist die Eindeutigkeit aber schon ohne diesen Satz klar, bei jedem R0 (Satz C in `../altersstruktur-eindeutig/BEWEIS.md`, Handbeweis). Neues sagt der Satz nur für Raten, die vom Alter abhängen.

**„Im Mittel höchstens 14 Tage“** meint die Rate in jedem Alter: Bei fester Rate γ dauert die Infektion im Mittel 1/γ.

**Unterschiede zum Hilfssatz** (`../altersstruktur-realismus/BERICHT.md`, Abschnitt 3)
- Dort steht höchstes Ansteckungsniveau mal größte Empfänglichkeit, hier dasselbe als Ansteckungskraft in fast jedem Alter. Der Fall δ₀ = 0 (lebenslanger Schutz) ist eingeschlossen.
- Der Hilfssatz sagt „Φ fällt“. Hier steht nur die Folgerung für Gleichgewichte.
- `LowTransmissionTheorem` ist neu gegenüber dem Hilfssatz.

**Genügt eine Bedingung nur an R0?** Nein, nach unserer Handrechnung nicht, auch nicht zusammen mit γ₀ und δ₀. Ist δ₀ > 0 und γ₀ > 2δ₀, gibt es zu jedem η > 0 Raten mit γ = γ₀ und δ = δ₀ in jedem Alter, mindestens drei Gleichgewichten und 1 < R0 < 1 + η (`BEWEIS.md`, Abschnitt 4, behauptet, nicht in Lean). In diesen Beispielen ist die Lebensspanne gemessen an der Schutzdauer lang und die Empfänglichkeit in einem kurzen Altersabschnitt sehr hoch. Deshalb begrenzt `LowTransmissionTheorem` die Übertragung statt R0.

**Nicht enthalten**
- Gleichgewichte über der Grenze. Sie sind nicht abwegig: Ohne Altersunterschiede, bei 14 Tagen und 6 Monaten, liegt schon das normale Niveau ab R0 ≈ 8,3 darüber (Näherung für ein langes Leben).
- Ob sich die Infektion auf das Niveau einpendelt, Stabilität, zeitabhängige Verläufe.
- Kontakte, die nicht trennbar sind.

**14 Tage und 6 Monate sind Annahmen für jedes Alter, keine Messwerte. Es folgt nichts über Impfprogramme oder einzelne Krankheiten.**
