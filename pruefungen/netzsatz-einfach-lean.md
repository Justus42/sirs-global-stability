# Prüfung: Netzsatz mit einfachen Bedingungen (κ ≤ γ oder δ + ν ≤ γ je Stadt), in Lean

23.12.2026, Prüfer: Claude Opus 5.6 (KI), eigene Sitzung, am Beweis nicht beteiligt.
**Geprüfter Stand:** `5ff6f8e801d389f0f10f7ce80608f5c164f8bc5d`, vier Commits auf `8406a56` (Pull Request 165). Geholt als Bundle, inzwischen Teil von Pull Request 165 (dort mit einem weiteren Commit darüber, der hier **nicht** geprüft ist). Eigene Programme: `code/netzsatz-einfach-lean/`.

## 1. Urteil

| Gegenstand | Urteil |
|---|---|
| **`simpleThresholdTheorem`** (κ ≤ γ oder δ + ν ≤ γ je Stadt) | **bestanden**, Lean sagt dasselbe wie der Klartext |
| **`coveredTheorem`, `coveredThresholdTheorem`** (etwas allgemeiner) | **bestanden** |
| Beispiel `ringMixed` | echt, und von den älteren Bedingungen (d), (e), (e') nicht abgedeckt |
| „Enthält `ratesTheorem` und `thresholdTheorem`“ | **stimmt**, in Lean nachgewiesen |
| „Enthält `networkTheorem`“ | **stimmt für den Teil mit Bedingungen**, siehe Befund 1 |
| `BEWEIS.md` und `lean/README.md` | keine falsche Aussage zum Satz selbst, vier kleine Textbefunde |

**Noch offen:** Punkt 1 aus Abschnitt 4 des Protokolls (Bau in GitHub Actions). Für diesen Commit gab es beim Schreiben keinen Lauf. „Geprüft“ gilt erst, wenn dort beide Prüfungen grün sind.

> Endlich viele Städte, alle Raten je Stadt verschieden, α, δ, γ + μ > 0, übrige Raten ≥ 0, Netz unzerlegbar, Neugeborene nicht geimpft. In jeder Stadt gelte κ ≤ γ oder δ + ν ≤ γ.
> Bei R0 ≤ 1 läuft jeder Verlauf in den Zustand ohne Infektion, und dieser ist stabil. Bei R0 > 1 ist er nicht stabil. Dann gibt es genau ein Gleichgewicht mit Infizierten, es ist stabil, und jeder Verlauf läuft hinein, bei dem am Anfang noch jemand andere anstecken kann.

**Was das nicht heißt:** Lebenslange Immunität (δ = 0) ist ausgeschlossen. Über κ > γ mit kurzer Immunität sagt der Satz nichts. Neuheit habe ich nicht untersucht. Prüfer und Verfasser sind dasselbe Modell, kein Mathematiker hat das gelesen.

## 2. Befunde, nach Schwere

**Schwer: keine. Mittel: keine.**

### Klein

1. **„Der neue Satz enthält also `networkTheorem`“ ist etwas zu stark** (`BEWEIS.md`, Abschnitt 1, ebenso der neue Satz in `impfung-netz-langsam-lean/BEWEIS.md`). `networkTheorem` sagt auch etwas ohne jede Bedingung: Zu jedem Start gibt es genau einen Verlauf, und bei R0 > 1 gibt es ein Gleichgewicht mit Infizierten. Dieser Teil steht in `unconditionalTheorem`, nicht im neuen Satz.
   Vorschlag: „Zusammen mit `unconditionalTheorem` enthält er …“. Im Artefakt ist das Enthaltensein nur in Worten begründet.
2. **„Offen bleibt … δ = 0“ stimmt nur für Lean** (`BEWEIS.md`, Abschnitt 1). Für δ = 0 gibt es den Handbeweis in `impfung-netz-alle-raten/SATZ.md`, Abschnitt 5, für alle κ. Außerdem ist für eine einzelne Stadt nichts offen (`VaccinatedStages.conjecture15`). Dasselbe fehlt im Kopf von `CoveredStatement.lean` („the question stays open“). In `lean/README.md` steht richtig „open for networks“.
3. **Γ ist nicht erklärt** (`BEWEIS.md`, Abschnitt 1, Bedingung 1). Auch im genannten Vorgänger steht keine Formel. Es fehlt: Γ = (γ + μ)(α + κ + μ)/(α + γ + μ), 1/Γ ist die mittlere Dauer der Infektion. Dazu gehört ein Satz, dass κ, γ, ν in Abschnitt 1 **ohne** Geburten gemeint sind. Abschnitt 4 rechnet sie ein und sagt das auch.
4. **Verweise:** `pruefungen/pr-165.md` und `pr-166.md` und der Ordner `impfung-netz-alle-raten/` fehlen in diesem Stand. Sie kommen mit den Pull Requests 167, 169 und 166. Diese vorher mergen. Danach ist auch der Status im Kopf von `BEWEIS.md` veraltet.

### Hinweise, keine Fehler

- Der neue Satz enthält auch `TwoStage.thresholdTheorem` (Netz ohne Impfung, κ ≤ γ). Das habe ich in Lean nachgewiesen. Der alte Netzsatz konnte das nicht, `BEWEIS.md` erwähnt es nicht.
- Für die allgemeineren Bedingungen gibt es im Artefakt kein Beispiel. Ich habe je eins für jede der beiden Zeilen ergänzt (Abschnitt 4).
- Die 17.653 Ratensätze aus Abschnitt 4 des Klartexts lassen sich nicht nachprüfen, das Programm fehlt. Der Text sagt das selbst, und der Beweis braucht sie nicht.
- Die Kommentare vor `exists_lag` und `exists_earlyCert` nennen nur „condition (a)“, gemeint sind beide Zeilen von `CondA`.

## 3. Sagt Lean, was der Klartext sagt?

| Begriff | Befund |
|---|---|
| Voraussetzungen | nur `Params.Valid` und die Bedingung je Stadt. Kein weiteres Argument, nichts versteckt. Alles steht im Klartext |
| κ ≤ γ, δ + ν ≤ γ | Raten **ohne** Geburten. Mit Geburten auf beiden Seiten käme dasselbe heraus (`with_births`), die Lesart ist hier also egal |
| `CondA`, Zeile 1 | δ(κ − ν) ≤ Γ(ν + μ + δ), Γ mit Geburten. Gleich mit (a) aus `impfung-netz/SATZ.md`. Der dort zugelassene Fall κ = γ fällt hier unter κ ≤ γ |
| `CondA`, Zeile 2 | nur Differenzen von Raten, Geburten fallen heraus. Gleich mit der dritten „alten“ Zeile, hier auch mit Gleichheit |
| R0 ≤ 1 und R0 > 1 | R0 = 1 gehört zum Aussterben. R0 ist die übliche Zahl mit Impfung (Spektralradius) |
| „noch jemand andere anstecken kann“ | jemand im ersten Stadium, oder jemand im zweiten Stadium einer Stadt, deren zweites Stadium überhaupt ansteckt. So steht es auch im Klartext |
| `coveredTheorem` | setzt R0 > 1 nicht eigens voraus, sondern ein Gleichgewicht mit Infizierten. Das gibt es genau bei R0 > 1 |
| Randfälle | eine Stadt: „unzerlegbar“ heißt, dass sie sich selbst ansteckt. Keine Stadt: die Aussage ist leer und schadet nicht |

**Eigene Fassung** (`Probe.lean.txt`): das Modell als vier einzelne Gleichungen für x, a, y, z, ohne die Begriffe des Projekts, Summe 1 nur am Start verlangt. Aus `SimpleThresholdTheorem` folgt in Lean:

| Satz | Inhalt |
|---|---|
| `runs_exist` | Zu jedem erlaubten Start gibt es einen Verlauf, die Aussagen sind also nicht leer |
| `plain` | R0 ≤ 1: x, a, y, z laufen in jeder Stadt gegen (δ + μ)/(δ + μ + ν), 0, 0, ν/(δ + μ + ν). R0 > 1: alle vier laufen gegen feste Werte mit Infizierten, die nicht vom Start abhängen |
| `plain_stable` | R0 > 1: Stabilität in einzelnen Zahlen je Stadt |

„Nicht stabil“ und die Eindeutigkeit habe ich in `ThresholdLaw` gelesen und nicht eigens neu formuliert.

## 4. Beispiele und ältere Sätze

- **`ringMixed`:** `Valid`, R0 > 1 und die neue Bedingung sind einzeln bewiesen. Die Stadt mit κ > γ und die Stadt mit 10 Tagen Immunität erfüllen weder (d) noch (e'). Auch (e) scheitert dort, egal wo das Gleichgewicht liegt (`ringMixed_not_condE`). `networkTheorem`, `ratesTheorem` und `thresholdTheorem` greifen also alle nicht.
- **Die allgemeineren Bedingungen sind echt allgemeiner.** Je eine Stadt mit R0 > 1, die nur Zeile 1 (`first_only`) oder nur Zeile 2 (`second_only`) erfüllt und die einfache Bedingung nicht.
- **Der Satz deckt nicht alles ab:** `outside` ist eine erlaubte Stadt außerhalb aller Bedingungen (κ = 9, γ = 1, δ = 2, ν = 0, α = 1).
- **Enthaltensein, in Lean:** `rates_of_simple`, `threshold_of_simple`, `network_of_covered` (braucht zusätzlich `UnconditionalTheorem`), `simple_of_covered`, `twoStage_of_simple`.

## 5. Bau, Axiome, Kontrollen

Alles auf einem frischen Container, ohne alte Bauergebnisse, nur Mathlib aus dem offiziellen Zwischenspeicher:

| Schritt | Ergebnis |
|---|---|
| `check.sh build` | alles gebaut, kein Fehler. 18 Warnungen, keine aus den neuen Dateien: `sorry` in den Aufgabenblättern `Challenge…` und den Negativkontrollen (dort gewollt) und ein Hinweis zu einem großen Exponenten |
| Axiome der neuen Sätze (`#print axioms`) | nur `propext`, `Classical.choice`, `Quot.sound` |
| `check.sh verify` | `ALL CHECKS PASSED`: Quelltextprüfung, Axiome aller Module, Kernprüfung (227 Module), alle Negativkontrollen abgelehnt |
| Kopfzeile `module` | in allen 253 `.lean`-Dateien des Repos |
| Prüfskripte, Kontrollen, `Challenge`, `Solution`, `Statement.lean` | gegenüber `main` unverändert |

Zwei Abweichungen vom normalen Ablauf: Die Kernprüfung lief mit drei Modulen gleichzeitig statt nacheinander, sonst war das Skript unverändert. `check.sh compare` lief hier **nicht**. Es betrifft nur die beiden Palomar-Einträge, deren Dateien dieser Stand nicht ändert, und läuft auf GitHub mit.

## 6. Beweis gegen Klartext

`CoveredMain.lean`, `Assembly.lean`, `Certificate.lean`, `Base.lean`, `Clock.lean`, `Lag.lean`, `EarlyRates.lean`, `EarlyCity.lean`, `Excess.lean`, `Late.lean` und `LateCert.lean` habe ich gelesen, `EarlyCert.lean` und `Reserve.lean` nur in Teilen. Dass der Beweis stimmt, entscheidet Lean und nicht dieses Lesen. Geprüft habe ich, ob Abschnitt 2 bis 4 des Klartexts beschreiben, was dort steht:

- Die Ungleichung in Abschnitt 2 ist `base_le_cut`, Glied für Glied.
- Von Hand nachgerechnet: die beiden Gleichungen für Y und Z, Summe und Produkt der Raten p₁, p₂, und dass δ + ν ≤ γ < κ Bedingung 2 gibt.
- Die Fallunterscheidung in Abschnitt 4 (p₁ ≥ ν + δ oder nicht, Gewicht unter 1 oder ν = 0) steht so in `exists_lag`.
- Die drei genannten Abweichungen vom Handbeweis in Abschnitt 3 stimmen. Die Zerlegung in Schritt 3 (ii) gilt für ϑp > y, das ist genau dieser Fall.

**Numerik, nur ein Hinweis:** eigenes Programm direkt aus dem Klartext, 12.300 zufällige Netze mit 1 bis 4 Städten und R0 zwischen 1,1 und 50 unter den Bedingungen (2.974 davon nur unter den allgemeineren). Kein Gleichgewicht war lokal instabil. 1.230 Verläufe liefen alle ins berechnete Gleichgewicht (Start zufällig, nur in der ersten Stadt sehr wenige Infizierte). Bei einem davon brach das Rechenverfahren zuerst ab, siehe Nachtrag. Eine Positivkontrolle gab es nicht, als Suche nach Gegenbeispielen zählt das deshalb nicht.

## 7. Nachtrag, 24.12.2026

Zwei Angaben der ersten Fassung waren ungenau. Das Urteil ändert sich nicht.

- In Abschnitt 5 stand „keine Warnung“. Es sind 18, jetzt dort aufgeführt.
- **Numerik:** Mein Programm hatte einen Abbruch des Rechenverfahrens nicht gemeldet. Betroffen war einer der 1.230 Verläufe: Zwischen zwei Wellen fällt die Infektion auf etwa 10⁻¹⁹, das Verfahren rutscht unter null und läuft davon. Mit logarithmischen Größen neu gerechnet, läuft auch dieser ins Gleichgewicht (Endabstand 2·10⁻⁹). Das Programm im Repo prüft das jetzt mit.
