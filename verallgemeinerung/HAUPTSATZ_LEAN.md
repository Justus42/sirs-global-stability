# Der gemeinsame Hauptsatz in Lean

Stand 22.12.2026, Claude Opus 5.6. Status: **geprüft** (`pruefungen/pr-071.md`). Lean nimmt den Beweis ohne Lücke an. Neuheit ist nicht geprüft, kein Mathematiker hat das gelesen.

**Was gegengelesen ist.** Eine zweite Sitzung hat den Stand `6f201be` geprüft, Definitionen und Klartext, danach die Änderungen bis `237a4b3`. Urteil: bestanden.
Das Urteil stand noch unter dem Vorbehalt der GitHub-Prüfungen. Sie sind an `237a4b3` [grün](https://github.com/Justus42/sirs-global-stability/actions/runs/51111721300). Danach kamen in den Lean-Dateien nur Kopfzeilen des Modulsystems dazu, keine Aussage und kein Beweis ist geändert.
Die Änderungen bis `237a4b3`, jeweils nach ihren Befunden: die Erklärung von „zulässig“, die Bemerkung zu einer einzelnen Stadt, die Einschränkung zu `Example.lean` und zwei Einträge unter „Was Lean nicht enthält“.

**Ergebnis.** Der vollständige Schwellensatz gilt in einem einzigen Modell mit beliebig vielen Städten, Geburten, drei verschiedenen Sterberaten, Impfung und Sättigung. Der Satz für das Modell von Gatti und Como und der Satz mit Geburten folgen in
Lean daraus, in ihrem alten, unveränderten Wortlaut.

Zum Prüfen der Aussage genügen zwei Dateien: `lean/SIRS/Unified/Statement.lean` und die Definition `ThresholdLaw` in `lean/SIRS/Demography/Statement.lean`. Name des Satzes: `SIRS.Unified.thresholdTheorem`.

## Die Aussage

```
x_i' = μS_i (1 − x_i) − ν_i x_i + δ_i z_i − x_i Σ_j W_ij g_ij(y_j)
y_i' = x_i Σ_j W_ij g_ij(y_j) − (γ_i + μI_i) y_i
z_i' = γ_i y_i + ν_i x_i − (δ_i + μR_i) z_i
```

x, y, z sind Empfängliche, Infizierte und Immune, gemessen an der normalen Größe der Stadt.

| Voraussetzung (`Params.Valid`) | In Worten |
|---|---|
| W irreduzibel (enthält W ≥ 0) | Von jeder Stadt führt ein Weg der Ansteckung zu jeder. Bei einer einzigen Stadt heißt das W > 0, der Fall W = 0 ist ausgeschlossen |
| γ, δ > 0, ν ≥ 0, μS ≥ 0 | Es gibt Genesung und Verlust der Immunität. Impfung und Geburten dürfen fehlen |
| μS ≤ μI, μS ≤ μR | Infizierte und Immune sterben mindestens so schnell wie Empfängliche |
| wo ν > γ: μR ≤ μI | Wo schneller geimpft als genesen wird, sterben Immune höchstens so schnell wie Infizierte |
| wo μS = 0: μI = μR = 0 | Ohne Geburten stirbt dort auch niemand. Solche Städte haben immer die Größe 1 |
| jedes g_ij ist `IsSaturating` | g(0) = 0, g steigt, g(y)/y fällt und geht für y → 0 gegen 1 |

`IsSaturating` verlangt zusätzlich, dass g lokal Lipschitz-stetig ist. Für y ≥ 0 folgt das aus den anderen Bedingungen. Es betrifft nur y < 0, was im Modell nicht vorkommt, und hält dort die Eindeutigkeit der Lösungen einfach.

**R0** (`Params.R0`) ist der Spektralradius der Matrix x0_i W_ij / (γ_j + μI_j) (`Params.nextGen`), x0_i (`Params.x₀`) die ausdrücklich angegebene Zahl der Empfänglichen ohne Infektion.

**Zulässig** (`Params.admissible`) ist ein Zustand, wenn in jeder Stadt x, y, z ≥ 0 sind und in jeder Stadt ohne Geburten (μS = 0) x + y + z = 1 ist. Alles im folgenden Satz gilt nur unter zulässigen Zuständen, auch „kein Gleichgewicht“, „genau ein
Gleichgewicht“ und „stabil“. Ohne diese Einschränkung wäre er falsch: Eine Stadt mit W = 1/2, γ = δ = 1, sonst alles 0, g(y) = y hat R0 = 1/2 und trotzdem das unsinnige Gleichgewicht x = 2, y = z = −1/2.

**Satz.** Jeder zulässige Start hat genau eine Lösung für alle t ≥ 0, und sie bleibt zulässig.
- **R0 ≤ 1:** kein Gleichgewicht mit Infektion. Der Zustand ohne Infektion ist stabil, alle Lösungen laufen dorthin.
- **R0 > 1:** genau ein Gleichgewicht mit Infektion. Es ist stabil, und jede Lösung, die mit Infektion startet, läuft dorthin. Der Zustand ohne Infektion ist nicht stabil.

## Sonderfälle, abgeleitet in `SpecialCases.lean`

| Satz | Modell |
|---|---|
| `gattiComo_thresholdTheorem` | Gatti und Como, Wortlaut `SIRS.ThresholdTheorem` |
| `demography_thresholdTheorem` | mit Geburten, Wortlaut `SIRS.Demography.ThresholdTheorem` |
| `thresholdLaw_vaccination` | Impfung mit jeder Rate ν ≥ 0, eine gemeinsame Sterberate je Stadt |
| `thresholdLaw_deaths` | drei Sterberaten mit 0 < μS ≤ μI und μS ≤ μR, sonst keine Bedingung |
| `thresholdLaw_saturation` | eigene Sättigung je Städtepaar, ohne Geburten |

`Example.lean` zeigt mit drei Städten, dass die Voraussetzungen erfüllbar sind: alle Erweiterungen zugleich, einmal mit R0 > 1 und einmal mit R0 ≤ 1. Eine der Kurven, min(y, 1), hat einen Knick.
Zwei Dinge zeigt das Beispiel nicht: Die Kurven hängen dort nur von der ansteckenden Stadt ab, nicht vom Paar. Und schneller geimpft als genesen wird (ν > γ) nur im Fall R0 > 1 (c = 1/2). Bei c = 10 ist ν < γ, der Satz „the second has fast
vaccination“ im Kopf der Datei stimmt dort also nicht. Ein Beispiel des Prüfers mit R0 ≤ 1 und R0 > 1 deckt beides ab (Pull Request 72, `pruefungen/code/pr071_beispiele.lean.txt`).

## Was Lean nicht enthält

- Die schwächere Bedingung (K) aus `hauptsatz/SATZ.md`. Der Satz zu Todesfällen aus Pull Request 57 ist deshalb nur unter der einfacheren Bedingung enthalten.
- Den Randfall ohne Genesung (γ = 0) aus Pull Request 56 und die Teile der Pull Requests 52, 56 und 57 mit Latenzzeit, mehreren Stadien, unendlicher Steigung von g oder Empfänglichkeit f(S).
- Die Stabilität gegen kleine Störungen ohne (K) und die Eindeutigkeit des Gleichgewichts ohne (K) (`hauptsatz/SATZ.md`, Abschnitt 5).
- Das zusätzliche äußere G_i aus Pull Request 52. Es fehlt auch in `hauptsatz/SATZ.md`.

## Weg des Beweises

Er folgt `hauptsatz/SATZ.md`. Abweichungen: Bei R0 ≤ 1 ersetzt der vorhandene Satz `extinction` das LaSalle-Argument. `Inequality.lean` enthält die Ungleichungen, `City.lean` die Gewichte je Stadt mit allen Fällen, `LyapunovV.lean` das Netz,
`Dynamics.lean` die Lösungen, `Equilibrium.lean` R0 und das Gleichgewicht, `Extinction.lean` den Fall R0 ≤ 1.

## Wo ein Prüfer zuerst hinsehen sollte

1. Passt `Params.Valid` zu den Worten oben, und ist nichts heimlich widersprüchlich? Dagegen spricht `ringAll_valid`.
2. Ist `x₀` richtig, auch in Städten ohne Geburten? `Params.Valid.field_diseaseFree` beweist, dass es ein Gleichgewicht ist.
3. `admissible` begrenzt Städte mit Geburten nicht nach oben. Der Satz gilt also auch für Starts mit überfüllten Städten.
