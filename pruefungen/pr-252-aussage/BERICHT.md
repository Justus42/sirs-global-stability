# Prüfung der gelockerten Netzsatz-Aussagen (Todesfälle)

25.12.2026, Claude Opus 5.6 (KI), unabhängige Sitzung, an Aussage und Beweis nicht beteiligt. Geprüft sind nur die Aussagen, nicht der Lean-Beweis.

## Urteil

**Die beiden geänderten Aussagen sind in Ordnung und können so bewiesen werden.** Lean und Klartext stimmen überein, alle alten Fälle sind enthalten, die Umrechnung trägt in allen Randfällen, beide Lean-Dateien sagen dasselbe. Ein Gegenbeispiel habe ich nicht gefunden.

**Eine Auflage vor dem Merge:** Der Kopfkommentar der Challenge-Datei beschreibt noch die alten Bedingungen (Befund 1). An Definitionen und Sätzen ist nichts zu ändern.

## Gelesene Dateien (sha256)

| Datei | Prüfsumme |
|---|---|
| `aussage/ChallengeNetworkSAIRS-vorschlag.lean` | `6ed9925e83f8463aa660d4fbd834d870c86bb7f399d51c18dd22b2d58bb82b6b` |
| `aussage/WiderStatement.lean` | `44b90316ada51ab17ceaf2374eaa5cd5dec794276aa88d2549560e9e3ddbd6ca` |
| `aussage/AUSSAGE.md` (nach den Lean-Dateien gelesen) | `ec0236f1dedf6a278f260793e97915f84d391c24e17c6175cc2ed21391409094` |
| `lean/ChallengeNetworkSAIRS.lean`, gleich auf `main` (`7b2e4ac`) und auf `dbb9965` | `424644b3fc835fb7dcb8ebd320423b4fa26b8d05bc2aefa1ba05cb1c8fa5f77b` |
| `lean/SIRS/FatalNetwork/Statement.lean` | `79b249699b8648798269ca6342239394f51f4098276d890718fc8a5479262a0d` |
| `verallgemeinerung/todesfaelle-netz-luecken/SATZ.md` | `a908d50652d797fab67feabd82fed54f96b9c3deef2298d061810b214f9b03b2` |

## Was in Lean steht

- **`extinction`:** Bei R0 ≤ 1 gibt es kein Gleichgewicht mit Infektion, ohne Bedingung. Gilt in jeder Stadt ν = 0 oder γ = 0 oder (mR ≤ mA und mR ≤ mI), dann ist der Zustand ohne Infektion stabil, und jede zulässige Lösung läuft dorthin. δI = 0 ist erlaubt.
- **`Covered`:** keine zusätzlichen Todesfälle; oder γ = 0; oder δI > 0 und [ν = 0, oder mR ≤ mA und mR ≤ mI und eine der Ungleichungen (I₁) δA(α + δA + mA) ≤ δA(δI + mI) + αδI, (I₂⁺) δA(γ + mR) ≤ δA(δI + mI) + αδI].
- **`not_every_solution_converges`:** Zeichen für Zeichen die alte Aussage, meint über `Covered` aber die neue Bedingung.

mA, mI, mR sind laut den Gleichungen zusätzliche Sterberaten von A, I, R, γ der Verlust der Immunität, ν die Impfung der Empfänglichen. Das passt zum Auftrag.

**Abgleich mit dem Klartext:** Der Klartext nennt mR = 0 bei `extinction` als eigenen Fall, Lean nicht. Das ist gleichwertig, weil `Valid` mA, mI ≥ 0 verlangt. In (B) ist nur die zweite Ungleichung angepasst, (I₁) ist unverändert, und das ist richtig so.

**Unterschiede zur Datei auf `main`** (`diff`): nur `Covered`, die Voraussetzung in `extinction` und die Kommentare an `Covered`, `extinction` und `not_every_solution_converges`. Sonst nichts.

## Nachgerechnet

In Lean (`code/Check.lean`, gegen beide vorgelegten Dateien und die alte Fassung; läuft ohne Fehler und ohne `sorry`, `code/Check.txt`; die geprüften Hauptpunkte nur mit den drei Standardaxiomen):

| Punkt | Name | Ergebnis |
|---|---|---|
| Alter `Covered`-Fall ist neuer Fall, für mR = 0 gleichwertig | `old_new`, `same_of_zero` | stimmt |
| Alte Voraussetzung von `extinction` gibt die neue | `ext_old_new` | stimmt |
| Kommentar „jede `Covered`-Stadt ist von dieser Art“ | `covered_ext` | stimmt |
| Beide Dateien sagen dasselbe (`Valid`, R0, `Covered`, Voraussetzung bei R0 ≤ 1) | `valid_iff`, `R0_eq`, `covered_iff`, `ext_iff` | stimmt |
| Gegenbeispiel: „`Covered`“ und „γ, ν, mR > 0“ schließen sich aus, alte und neue Bedingung sind dort gleich | `cex_excl`, `cex_same` | stimmt, kein Widerspruch |
| Umrechnung aus `AUSSAGE.md`: f und k existieren, alle neuen Raten ≥ 0, alle vier Gleichungen, beide Ungleichungen gleichwertig | `convert` | stimmt |
| Vorzeichen und αγ-Produkt aus Lemma 1 in `SATZ.md` unter mR ≤ mA, mI | `lemma1` | stimmt |
| Beispiele im Kommentar zu (I₁) und (I₂⁺) | `ex1`, `ex2` | stimmen |
| Voraussetzungen erfüllbar: eine Stadt, alle Raten > 0, neu erfasst und alt nicht; ebenso mit δI = 0 für `extinction` | `ex_valid`, `ex_new`, `ex_ext` | stimmt |

Von Hand: Die neue Stadt hat mR = 0 und erfüllt die alte Bedingung (B). Nach dem Wechsel der Einheit (Größe L = (μ(1−p) + kμp)/(μ+f)) erfüllt sie auch `Valid`. Die Umrechnung streckt nur S, A, I, R mit positiven Faktoren, also bleiben R0, zulässige Zustände, „ansteckend“, Gleichgewichte, Stabilität und Konvergenz erhalten. Damit folgen die neuen Aussagen aus den Sätzen, die für mR = 0 schon in Lean stehen.

**Randfälle**

| Fall | Ergebnis |
|---|---|
| μ = 0 | Dann ist nach `Valid` mA = mI = mR = 0, Fall (A). Umgerechnet wird nur bei mR > 0, also μ > 0 |
| mR = 0, ν = 0 oder γ = 0 | alte Fälle, keine Umrechnung nötig |
| mR = mA oder mR = mI | f < mR streng, die neuen Sterberaten sind > 0 |
| δI = 0 | bei `extinction` erlaubt; neu ist mI − f > 0 und μ + f > 0, `Valid` gilt. In `Covered` durch δI > 0 ausgeschlossen |
| δA = 0 | beide Ungleichungen gelten von selbst, richtig |
| p = 1 | es werden trotzdem Menschen empfänglich (γ > 0), L > 0 |
| Anfangswerte | positive bleiben positiv, null bleibt null, auch „ansteckend“ bleibt gleich |

Numerisch (`code/conv.py`): R0 vor und nach der Umrechnung gleich bis 4·10⁻¹⁵ (20.000 Netze). Von je 25 zufälligen Netzen aus neu erfassten Städten liefen bei R0 = 3 und 1,05 beide Starts in denselben Zustand, bei R0 = 0,95 und δI = 0 starb die Infektion aus.

## Suche nach einem Gegenbeispiel

`code/wave.py` sucht in den ursprünglichen Gleichungen, ohne die Umrechnung, nach Raten und einem periodischen Ansteckungsdruck, bei denen eine Stadt die Schwankung verstärkt. Das ist der Mechanismus des bekannten Gegenbeispiels.

- **Positivkontrolle** (mA = mI = 0 < mR): schlägt an, in 14 von 31 und 7 von 7 Läufen.
- **Neue Bedingung**, auch mit Gleichheit und mit δI = 0: in keinem Lauf ein Treffer.
- **mR ≤ mA, aber mR > mI:** Treffer in 5 von 14 Läufen. Die Bedingung mR ≤ mI scheint also nicht überflüssig zu sein. Für mR ≤ mI und mR > mA fand sich nichts.

Grenzen: Gleitkommarechnung, ein Hinweis und kein Beleg. Die Kontrolle schlägt nur an, wenn die Suche in der Gegend des bekannten Gegenbeispiels startet, aus rein zufälligen Starts nicht. Zwei frühere Fassungen, die nur kleine Schwankungen betrachteten, und die ersten Fassungen von `wave.py` fanden auch die Kontrolle nicht. Sie zählen deshalb nicht und liegen nicht bei.

## Befunde

1. **Auflage: Kopfkommentar der Challenge-Datei veraltet.** Er widerspricht der neuen Definition. `AUSSAGE.md` erwähnt das nicht.
   - Zeile 36 bis 37: „the immune do not die from additional causes and one of two inequalities holds“. Neu: höchstens so häufig wie die Infizierten in jedem der beiden Stadien.
   - Zeile 47 bis 49 und 66 bis 67: Aussterben sei nicht bewiesen, wenn geimpft wird, Immune zusätzlich sterben und die Immunität nachlässt. Neu fehlt es nur, wenn zudem mR > mA oder mR > mI ist.
   - Zeile 62 bis 66: Die „second kind“ ist nur noch: geimpft, und mR > mA oder mR > mI.
   - Dieselben Sätze stehen in `palomar-netzsatz/` (`EXPLAINER.md` 37 und 53, `KURZFASSUNG.md` 8 und 11, `formalization.yaml` 14, 16, 185, 252). `SolutionNetworkSAIRS.lean` wiederholt die Definitionen und muss mitgeändert werden.
2. **Gering, Wortlaut:** „as the infected of either stage“ kann man als „eines der Stadien“ lesen. Eindeutig wäre „of each of the two stages“. Betrifft beide Dateien.
3. **Gering, Wortlaut:** Kommentar zu (I₂⁺), „if immunity, counted without deaths, lasts on average at least as long as stage `I`“: Auch Stadium I ist hier ohne Todesfälle gezählt. Besser „both counted without deaths“.
4. **Gering:** `AUSSAGE.md`, Abschnitt 5, „Zu (b) gibt es das Gegenbeispiel“: Bewiesen ist es nur für mA = mI = 0. Für mR ≤ mA, mR > mI gibt es nur den numerischen Hinweis oben, für mR ≤ mI, mR > mA nichts. Das sollte auch im Kopfkommentar nicht weiter klingen.
