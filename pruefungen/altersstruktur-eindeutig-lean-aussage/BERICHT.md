# Prüfbericht: Lean-Aussage „SIRS mit Altersstruktur, genau ein Gleichgewicht mit Infektion“

25.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweis nicht beteiligt.
Gegenstand: `../aussage/UniqueStatement.lean` (sha256 beginnt mit `e31f53fb`) und `../aussage/AUSSAGE.md` (`94323050`), auf dem Modell aus Pull Request 271 (Stand `8ee49dc`). Verglichen mit `verallgemeinerung/altersstruktur-eindeutig/BEWEIS.md` auf `main` (`65b7e20`) und mit dem Verlags-PDF von Okuwa, Inaba, Kuniya 2019 (Abschnitte 2 und 3 bis Annahme 3.8, Theorem 3.7 und der Satz zur offenen Eindeutigkeit in Abschnitt 8).
Geprüft ist nur die Aussage. Dieser Bericht ersetzt keinen Beweis, und `UniqueTheorem` bleibt bis dahin „behauptet“.

## Urteil

**Bestanden. Keine nötige Änderung.** Die Lean-Datei sagt, was `AUSSAGE.md` sagt, und nichts Schwächeres. „Genau ein“ ist richtig gefasst. Die Aussage ist weder leer noch durch Lean-Konventionen erschlichen. Fünf Vorschläge stehen am Ende.

## 1. Lean, Klartext und Handbeweis

Die Datei baut auf dem Stand von Pull Request 271 ohne Fehler und Warnung (Lean 4.37.1, `lake build SIRS.AgeStructure.UniqueStatement`).

| Punkt | Lean | Klartext | Handbeweis (Satz A Punkt 1) |
|---|---|---|---|
| γ ≤ 2δ | fast überall auf (0, ω), Gleichheit erlaubt | gleich | g ≤ 2w fast überall, gleich |
| R0 | existiert, Spektralradius von (3.14) | gleich | bei trennbaren Kontakten dieselbe Zahl: b = β₁, hπ = β₂·Bevölkerungsdichte |
| R0 ≤ 1, auch genau 1 | kein Gleichgewicht mit Infektion | gleich | gleich |
| R0 > 1 | eines existiert, jedes andere ist auf [0, ω] gleich | gleich | gleich |
| Größen | Dichten S, I, R | Dichten | Anteile s, i, r. Umrechnung S = s·N, für a < ω ist N > 0 |

- Der Handbeweis setzt R0 > 0 voraus. In Lean ist das nicht nötig: Annahme 3.3.1 erzwingt bei trennbaren Kontakten β₁ > 0 in jedem Alter, also R0 > 0.
- Die Reihenfolge „es gibt r mit HasR0 r und …“ ist unbedenklich, weil `HasR0.unique` nur ein solches r zulässt.
- `UniquenessClaimSlow` ist wörtlich `UniquenessClaim` mit der Zusatzvoraussetzung. In Lean nachgewiesen: Es folgt aus `UniqueTheorem` (`claimSlow_of_unique`).

## 2. „Genau ein“

- **Existenz und Eindeutigkeit** stehen beide da und beziehen sich auf denselben Begriff `IsEndemicAE`.
- **Außerhalb von [0, ω]** wird nichts behauptet. Das ist richtig, denn dort sind die Funktionen beliebig. Bei ω selbst sind alle drei 0, weil die Bevölkerungsdichte dort 0 ist.
- **Nullmengen:** Die Gleichheit gilt in jedem Alter, nicht nur fast überall. Das ist die stärkere Fassung und wegen der Stetigkeit angemessen.
- **Passender Raum:** Die Arbeit nimmt für die Anteile i, r absolutstetige Funktionen auf [0, ω] mit Startwert 0 (Formel (2.11)) und das System (3.1). Lean verlangt Absolutstetigkeit der Dichten auf jedem [0, a] mit a < ω. Das ist gleichwertig: Teilen durch N > 0 erhält sie, und die Ableitungen der Anteile sind beschränkt, also reicht sie bis ω.
- **Absolutstetigkeit ist nötig.** Ohne sie wären auch Funktionen zugelassen, die wie die Cantorfunktion wachsen, obwohl ihre Ableitung fast überall 0 ist. Dann wäre Eindeutigkeit nicht zu erwarten (Überlegung, nicht formalisiert).

## 3. Weder leer noch trivial

In Lean bewiesen (`code/PrueferCheck.lean`, nur die drei üblichen Axiome, Ausgabe in `PrueferCheck.txt`):

| Satz | Inhalt |
|---|---|
| `example_holds` | `ExampleTheorem` gilt vollständig: alle Voraussetzungen, γ ≤ 2δ, 10 < R0 < 10,001 |
| `isEquilibrium_ae` | Unter `Valid` ist jedes `IsEquilibrium` ein `IsEquilibriumAE` |
| `rates_not_slow` | Das Gegenbeispiel aus Pull Request 271 verletzt γ ≤ 2δ, also kein Widerspruch |
| `slow_needed` | Ohne γ ≤ 2δ ist die Aussage falsch. Die Voraussetzung trägt also wirklich |
| `integral_form` | I(a) ist das Integral der rechten Seite seiner Gleichung |
| `force_integrable` | Das Integral in der Ansteckungskraft existiert |
| `births_auto` | Die Geburtenbedingung folgt aus den übrigen, sie schließt nichts heimlich aus |

Die Beweise von `example_holds`, `rates_not_slow` und `slow_needed` benutzen die Lean-Beweise aus Pull Request 271. Das Beispiel erfüllt die neue Bedingung in den meisten Altern mit Gleichheit (γ = 10 = 2·5), liegt also am Rand des Erlaubten.

Numerik, nur ein Hinweis (`code/check.py`, Ausgabe `check.txt`): Gesucht wurde nach Ratenverläufen, bei denen 1 % mehr Ansteckungskraft in irgendeinem Alter mehr als 1 % mehr Infizierte macht. Das wäre der Weg zu mehreren Gleichgewichten. Bei γ/δ = 10 und 4 findet die Suche solche Fälle (Positivkontrolle), bei 2 und 1 keinen. Das Beispiel hat R0 = 10,0000266 und in der Rechnung genau ein Gleichgewicht, das ursprüngliche Gegenbeispiel mit demselben Programm drei.

## 4. Antworten auf die Fragen in AUSSAGE.md

1. **Steht in Lean genau das, was oben steht?** Ja, siehe Abschnitt 1.
2. **Ist `IsEquilibriumAE` der richtige Begriff, und ist jedes `IsEquilibrium` eines davon?** Ja zu beidem. Das zweite ist unter `Valid` in Lean bewiesen. `Valid` wird gebraucht, weil die Ableitungen integrierbar sein müssen.
3. **Stören nicht existierende Integrale oder Ableitungen?** Nein.
   - Die Gleichungen benutzen `HasDerivAt`. Das verlangt, dass die Ableitung existiert, der Ersatzwert 0 kommt nicht vor.
   - μ wird nur bis a < ω integriert, dort ist es nach Voraussetzung integrierbar. Ab ω ist `survival` ausdrücklich 0. Absolutstetigkeit wird ebenfalls nur bis a < ω verlangt, das schließt kein Gleichgewicht aus.
   - Ansteckungskraft und Geburten: beschränkte messbare Rate mal stetige Funktion, integrierbar. `net_reproduction` ergibt 1, das Integral existiert also.
   - Operator (3.14): innen beschränkter Faktor mal integrierbares φ, außen beschränkt.
4. **Sind die Voraussetzungen erfüllbar, reicht `ExampleTheorem`?** Ja. Mit R0 > 1 belegt es auch den eigentlichen Fall. Der Fall R0 ≤ 1 ist ebenfalls nicht leer: Man teilt β im Beispiel durch 20, dann ist R0 etwa 0,5 (nicht formalisiert, R0 ist proportional zu β).

## Nötige Änderungen

Keine.

## Vorschläge

1. **Was schon bekannt ist.** Existenz bei R0 > 1 und Nichtexistenz bei R0 ≤ 1 stehen als Theorem 3.7 schon in der Arbeit, ohne γ ≤ 2δ und ohne trennbare Kontakte. Offen lässt die Arbeit nur die Eindeutigkeit (Abschnitt 8). Ein Satz dazu in Datei und Klartext verhindert, dass der ganze Satz als Zugabe gelesen wird.
2. **Abweichungen vollständig nennen.** Lean ist gegenüber dem Handbeweis auch hier etwas enger: π kommt aus einer Sterberate, die bis zu jedem a < ω integrierbar ist und bei ω sicher tötet, und die Nettoreproduktion ist 1. Im Handbeweis ist π beliebig.
3. **Schranken in jedem Alter.** `Valid` und `Separable` verlangen Schranken und Produktform in jedem Alter, die Arbeit nur in fast jedem. Das schadet nicht, weil man Raten auf Nullmengen ändern darf, könnte aber in einem Halbsatz stehen.
4. **`IsEquilibrium.ae`:** Im Dateikopf „unter `Valid`“ ergänzen und „will say“ in die Gegenwart setzen, sobald der Satz bewiesen ist. Ein Beweis liegt in `code/PrueferCheck.lean` und darf übernommen werden. Dann muss ein anderer als ich den Beweis prüfen (Protokoll, Abschnitt 4, Punkt 4).
5. **Quelle im Dateikopf:** Bei „as in the paper“ die Stellen (2.11) und (3.1) nennen.
