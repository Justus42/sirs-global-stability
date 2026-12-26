# Prüfbericht: Lean-Aussage „SIRS mit Altersstruktur, die 2 ist scharf“

26.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweisplan nicht beteiligt.
Geprüfter Commit: **`02a987b`** (Zweig `claude/project-thread-a7dsva`), Dateien `lean/SIRS/AgeStructure/SharpStatement.lean` (sha256 beginnt mit `4889ad6e`) und `verallgemeinerung/altersstruktur-grenze-2-lean/AUSSAGE.md` (`54f38460`). Verglichen mit den Definitionen auf `main` (`9547ef7`), mit Satz B in `verallgemeinerung/altersstruktur-eindeutig/BEWEIS.md` und mit dem Verlags-PDF von Okuwa, Inaba, Kuniya 2019 (Modell, Annahmen 3.3 und 3.8, Abschnitt 8).
Geprüft ist nur die Aussage. `SharpTheorem` und `ThresholdTheorem` bleiben bis zum Beweis „behauptet“.

## Urteil

**Passt. Am Lean-Code ist nichts zu ändern, der Beweis kann beginnen.** Lean sagt genau den Klartext, an zwei Stellen mehr: Die Aussage gilt für jede Rate δ₀ > 0 und jede Geburtenzahl B > 0. Sie ist weder leer noch trivial, und eine eigene Rechnung findet passende Beispiele.

**Eine Textkorrektur ist nötig** (Kommentar und `AUSSAGE.md`): Entscheidend ist nicht die Lebensspanne ω allein, sondern ω·δ₀, siehe Abschnitt 4.

## 1. Lean gegen Klartext

| Klartext | Lean | Ergebnis |
|---|---|---|
| zu jedem c > 2 | `∀ c > 2`, dazu `∀ δ₀ > 0, ∀ B > 0` | passt, stärker. c, δ₀, B sind reelle Zahlen, nicht nur natürliche (mit ausgeschriebenen Typen nachgesehen) |
| gibt es Raten | `∃ P : Params` nach c, δ₀, B | passt, ω und alle übrigen Raten dürfen von c, δ₀, B abhängen |
| γ = c·δ in jedem Alter | `∀ a, P.δ a = δ₀ ∧ P.γ a = c * δ₀` | passt, beide Raten sind sogar konstant |
| Voraussetzungen der Arbeit | `P.Valid ∧ P.Separable` | passt, Definitionen unverändert von `main` |
| R0 > 1 | `∃ r, P.HasR0 r ∧ 1 < r` | passt, r ist eindeutig (`HasR0.unique`) |
| mindestens drei Gleichgewichte mit Infektion | `P.ThreeEndemic` | passt, paarweise verschieden auf [0, ω] (L) |
| Eindeutigkeit bei γ ≤ c·δ genau dann, wenn c ≤ 2 | `∀ c : ℝ, UniquenessClaimUpTo c ↔ c ≤ 2` | passt |

(L): in `code/PrueferCheck.lean.txt` bewiesen, nur die drei üblichen Axiome (`PrueferCheck.txt`). Der Commit baut mit Lean 4.37.1, die Quellprüfung `source_check.py` läuft durch.

## 2. Voraussetzungen

- **Arbeit.** `Valid` und `Separable` decken (2.5), die Bedingungen an m, γ, δ, β, μ, Annahme 3.3 und Annahme 3.8 ab. Beschränktheit und Annahme 3.3.1 gelten in Lean in jedem Alter, in der Arbeit in fast jedem. Für ein Gegenbeispiel ist das die strengere, also richtige Seite.
- **Gleichgewicht.** `IsEndemic` erlaubt nur endlich viele Ausnahmealter, die Arbeit eine Nullmenge. Auch hier ist Lean beim Gegenbeispiel strenger.
- **Empfänglichkeit überall positiv.** Der Hinweis in `AUSSAGE.md` stimmt: Unter `Valid` und trennbaren Kontakten liegt die Empfänglichkeit über einer positiven Konstanten (L, `suscept_ge`). Der Handbeweis von Satz B deckt die Lean-Aussage deshalb nicht wörtlich ab.
- **Bewiesene Sätze.** `UniquenessClaimUpTo 2` ist wörtlich das bewiesene `UniquenessClaimSlow` (L). `SharpTheorem` verlangt c > 2, ein Widerspruch zu `UniqueTheorem` entsteht nicht. Das vorhandene Gegenbeispiel `rates` hat Alter mit γ = 10 und δ = 0, es erledigt also kein c.

## 3. Leer, trivial, unerfüllbar? Randfälle

- **Nicht trivial.** δ₀ > 0 schließt den Fall ohne Genesung und Immunitätsverlust aus. Außerhalb von [0, ω] gibt es keinen Spielraum für Schein-Unterschiede.
- **Erfüllbar, nach eigener Rechnung** (`code/check.py`, Ausgabe `check.txt`). Eigenes Programm, jede Altersstufe exakt gelöst, hohe Stellenzahl, aber ohne Fehlerschranken. **Das ist ein Hinweis, kein Beleg.** Empfänglichkeit überall positiv, ansteckend nur die Ältesten:

| c = γ/δ | ω·δ₀ im Beispiel | R0 − 1 | Gleichgewichte mit Infektion |
|---|---|---|---|
| 100 | 4,1 | 0,019 | 3 |
| 10 | 4,5 | 0,020 | 3 |
| 4 | 7,1 | 0,0032 | 3 |
| 2,5 | 17 | 2·10⁻⁷ | 3 |
| 2,1 | 81 | 4·10⁻³⁵ | 3 |
| 2,05 | 161 | 7·10⁻⁷⁰ | 3 |

  Kontrolle: Bei c = 1, 1,9 und 2 findet dieselbe Bauart keinen Anstieg. In dieser Bauart liegt R0 nahe c = 2 nur winzig über 1. Der Lean-Beweis muss `1 < R0` deshalb aus einer strengen Ungleichung gewinnen, nicht aus einer runden Zahl.
- **c ≤ 2, auch 0 und negativ.** Diese Richtung gilt schon (L, `claim_of_le`). Bei c ≤ 0 bleiben nur Raten mit γ = 0 übrig, bei c < 0 auch δ = 0. Die Behauptung ist dort wahr und trägt wenig, stört aber nicht.
- **c = 2.** Gehört zur Seite „eindeutig“, wie im bewiesenen Satz.
- **c > 2.** Folgt aus `SharpTheorem` (L, `threshold_of_sharp`). `ThresholdTheorem` ist also wirklich nur eine Zusammenfassung. Umgekehrt ist es schwächer: Es liefert nur irgendwelche Raten mit γ ≤ c·δ und zwei Gleichgewichte. Die eigentliche Aussage bleibt `SharpTheorem`.

## 4. Nötige Textkorrektur

Im Dateikopf steht: „So 2 is the sharp factor if people may live arbitrarily long. For a fixed maximal age a larger factor may still give uniqueness; nothing is said about that.“ `AUSSAGE.md` sagt dasselbe („Bei fester Lebensspanne kann die Grenze höher liegen, dazu sagt der Satz nichts“).

**Das stimmt so nicht.** Rechnet man die Zeit in anderen Einheiten, bleibt das Modell dasselbe. Aus P mit Höchstalter ω und Raten δ₀, c·δ₀ wird für jedes k > 0 ein Beispiel mit Höchstalter k·ω und Raten δ₀/k, c·δ₀/k:

```
ω' = kω,  B' = B,  m', μ', γ', δ' = (1/k)·(m, μ, γ, δ)(a/k),  β'(a,σ) = β(a/k, σ/k)/k²,  S'(a) = S(a/k), ebenso I, R
```

Alle Voraussetzungen, R0 und die Zahl der Gleichgewichte bleiben. Aus `SharpTheorem` folgt so von Hand (nicht in Lean): Auch bei **fest vorgegebenem** Höchstalter ω gibt es zu jedem c > 2 ein Beispiel, nur ist dann δ₀ groß. Die 2 ist also auch bei fester Lebensspanne scharf, solange δ₀ frei ist. `check.txt` zeigt es für Höchstalter 10 und c = 4, 2,5 und 2,1.

Offen lässt der Satz den Fall, dass ω **und** δ₀ fest sind, also die Lebensspanne gemessen an der mittleren Dauer der Immunität 1/δ₀. In meiner Bauart mit c = 2,1 erscheint das Beispiel erst zwischen ω·δ₀ = 41 und 61.

Vorschlag für den Dateikopf:

> The maximal age `ω`, the birth, death and transmission rates may depend on `c`, `δ₀` and `B`. What matters is `ω * δ₀`, the maximal age measured in mean durations of immunity: 2 is the sharp factor if this number may be arbitrarily large. If it is bounded, a larger factor may still give uniqueness; nothing is said about that.

Vorschlag für `AUSSAGE.md`:

> Entscheidend ist ω·δ₀, also wie oft die mittlere Dauer der Immunität in die Lebensspanne passt. Die 2 ist scharf, wenn diese Zahl beliebig groß sein darf. Ist sie beschränkt, kann die Grenze höher liegen, dazu sagt der Satz nichts.

## 5. Vorschläge, nicht nötig

1. **„Eindeutig“ heißt hier „höchstens eines“.** `UniquenessClaimUpTo` behauptet keine Existenz. Im Kommentar zu `ThresholdTheorem` wäre „there is at most one equilibrium with infection“ genauer als „the equilibrium … is unique“.
2. **Fassung mit fast allen Altern.** `UniqueTheorem` benutzt den weiteren Begriff `IsEndemicAE`. Mit ihm gälte die Zusammenfassung ebenso, weil unter `Valid` jedes `IsEndemic` auch `IsEndemicAE` ist (`Params.IsEquilibrium.ae`). Das wäre näher an der Arbeit, ist aber für diesen Auftrag entbehrlich.
3. **Übernahme.** `threshold_of_sharp` darf für `ThresholdTheorem` übernommen werden. Dann muss jemand anderes als ich den Beweis prüfen.

## Nachtrag, 26.12.2026: Commit `ebbc218` nachgelesen

**Passt, nichts mehr offen.** Der Verfasser hat die Textkorrektur aus Abschnitt 4 und Vorschlag 1 eingesetzt. Geändert sind gegenüber `02a987b` nur der Dateikopf, der Kommentar zu `ThresholdTheorem` und `AUSSAGE.md`. Der Lean-Code ist Zeile für Zeile derselbe, die Datei baut, die Quellprüfung läuft durch. Prüfsummen: `SharpStatement.lean` `6a3279a8`, `AUSSAGE.md` `2f0e6c83`.
Der Verfasser übernimmt `threshold_of_sharp`. Den Beweis muss deshalb eine dritte Sitzung prüfen.
