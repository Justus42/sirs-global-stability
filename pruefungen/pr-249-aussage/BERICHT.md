# Prüfung der Aussage „zwei Schutzzustände mit beliebigen Raten“ (vor dem Beweis)

25.12.2026, Claude Opus 5.6 (KI), andere Sitzung als der Verfasser, an Aussage und Handbeweis nicht beteiligt. Geprüft ist nur die **Aussage**. Einen Beweis in Lean gibt es noch nicht.

**Geprüfte Fassung** (Ordner `aussage/`, zweite Fassung mit der Zeile `abbrev State`):

| Datei | SHA-256 |
|---|---|
| `Statement.lean` | `18bb96c6cc5ff2aa5587f68f88b383d99c0e59b483884c1d66a87819dfad3ecc` |
| `AUSSAGE.md` | `5f48ff3e2b14b7420ed6bcb9401540cb7672a2678c6b6dfda530f2a5d1307131` |

Dazu von `main` (7b2e4ac): `ImmuneStages/Statement.lean`, `Demography/Statement.lean`, `Model.lean`, `verallgemeinerung/schutzkurven-spaet/SATZ.md`. Zuerst `Statement.lean` gelesen und selbst notiert, was dort steht, danach `SATZ.md` und `AUSSAGE.md`.

## Ergebnis

**Die Lean-Aussage passt.** Sie sagt, was der Klartext sagt, ist nicht leer und nach meiner Prüfung nicht falsch. Am Lean-Code muss nichts geändert werden. Es gibt zwei kleine Ungenauigkeiten im erklärenden Text (B1, B2) und einen Hinweis für den Beweis (B3).

## Befunde

**B1 (Klartext, klein): „Beliebige Raten“ heißt nicht „auch null“.** Verlangt sind γ, δ₁, δ₂ > 0 und ε ≥ 0. So steht es in `Params.Valid`, `AUSSAGE.md` und `SATZ.md`, aber nicht im Klartext des Auftrags. Wo er weitergegeben wird, gehört „positiven“ dazu, mit der Ausnahme, dass der direkte Verlust aus dem ersten Zustand auch null sein darf.
- *δ₂ = 0 (Schutz endet im zweiten Zustand nie):* Dann ist die Aussage im Allgemeinen **falsch**. In einer solchen Stadt gibt es in keinem Gleichgewicht Infizierte (`no_infection_of_lifelong`, jedes Netz). Besteht das Netz nur aus dieser Stadt, scheitert `ThresholdLaw` bei R0 > 1, maschinell geprüft (`law_fails_of_lifelong`). In größeren Netzen kann die Infektion in den anderen Städten bleiben, das ist dann ein anderer Satz. Die Voraussetzung lässt sich also nicht einfach streichen.
- *δ₁ = 0 (niemand kommt in den zweiten Zustand), ε > 0:* ausgeschlossen, obwohl die Aussage dort vermutlich auch stimmt (60 Läufe, nur Hinweis). Inhaltlich fehlt fast nichts: Eine Stadt mit nur **einem** Schutzzustand ist als ε = δ₂ enthalten, denn dann folgt z₁ + z₂ genau der Gleichung mit einem Zustand (`constant_risk`). `SATZ.md` verlangt ebenfalls c > 0.

**B2 (`AUSSAGE.md`, klein): „Mehr als Satz 1“ ist nicht vollständig.** Neben Punkt 1, Punkt 2 und der Stabilität stehen drei weitere Teile von Punkt 3 nicht im Wortlaut von Satz 1: dass es genau ein Gleichgewicht mit Infektion gibt (steht in Abschnitt 4.3 des Beweises), dass der krankheitsfreie Zustand bei R0 > 1 nicht stabil ist, und dass Verläufe ohne Infizierte zum krankheitsfreien Zustand laufen.

**B3 (Beweis, keine Änderung der Aussage): Für die Stabilität gibt es im Handbeweis keine Vorlage, wenn eine Stadt ε ≥ δ₂ hat.** Die Funktion U aus Abschnitt 3 gilt nur für ε < δ₂. Der Handbeweis schließt die übrigen Fälle über invariante Maße und liefert Konvergenz, nicht ausdrücklich Stabilität. Wahr ist sie trotzdem, siehe unten.

## Was in Lean steht, und der Vergleich

Alle Definitionen sind in `PrueferCheck.lean`, Nr. 1, ausgeschrieben. Lean bestätigt die Gleichheit durch bloßes Aufklappen der Definitionen.

| Punkt | Lean | Urteil |
|---|---|---|
| Gleichungen | wie in `SATZ.md` mit e = ε, c = δ₁, δ = δ₂. `dx_eq` prüft die Gleichung für x | stimmt |
| Städte, Raten | für jede Zahl n und alle Raten, je Stadt verschieden. ε < δ₂, = und > dürfen gemischt sein | stimmt |
| R0 | Spektralradius von W_ij/γ_j. `SATZ.md` nimmt W_ij/γ_i. Beide sind gleich (`R0_eq`) | stimmt |
| Zulässig | alle vier Anteile ≥ 0, Summe 1 durch die Definition von x | stimmt |
| „Startet mit Infektion“ | y ≠ 0 in mindestens einer Stadt. Geschützte allein zählen nicht | stimmt |
| Reihenfolge | erst die Raten, dann das Gleichgewicht, dann alle Verläufe. Das Ziel hängt also nicht vom Start ab | stimmt |
| Lösung | Ableitung für alle t ≥ 0, bei 0 einseitig. Dass Verläufe zulässig bleiben, ist Teil der Behauptung und nicht vorausgesetzt | stimmt |
| Allgemeine Schutzkurven aus Satz 1 | nicht enthalten, `AUSSAGE.md` sagt das | wie verlangt |
| Zusatzbedingung in `SATZ.md`, dass auch anfangs Geschützte den Schutz verlieren | fehlt in Lean zu Recht, sie folgt hier aus δ₂ > 0 | stimmt |

Der Satz im Kommentar, das Verlustrisiko steige für ε < δ₂, sei konstant für ε = δ₂ und falle für ε > δ₂, ist richtig: Das Risiko ist (ε z₁ + δ₂ z₂)/(z₁ + z₂), und der Anteil im zweiten Zustand wächst mit der Zeit seit der Genesung immer.

## Voraussetzungen und Randfälle

| Fall | Ergebnis |
|---|---|
| Erfüllbar? | Ja. Zwei Städte, die eine mit steigendem, die andere mit fallendem Risiko, einmal mit R0 > 1 und einmal mit R0 ≤ 1 (`mixed_valid`, `mixed_not_le`, `mixed_le`) |
| Gleichgewicht vorhanden? | Beispiel mit ε > δ₂: x = 1/4, y = 3/10, z₁ = 3/20, z₂ = 3/10 (`one_equilibrium`) |
| ε = 0 | ergibt genau den Satz mit zwei Immunstufen auf `main` (`gives_immuneStages`) |
| Eine Stadt | „irreduzibel“ heißt genau W > 0 (`one_city`). Ausgeschlossen ist nur W = 0, dort steckt sich niemand an |
| Null Städte | nur der Fall R0 ≤ 1 kommt vor (`no_city`), harmlos |
| Städte ohne Infektion am Anfang, x = 0 am Anfang | zugelassen |
| „mit Infektion“ weglassen | dann wäre der Schluss falsch (`needs_infection`), er ist also nicht trivial |

## Ist die Aussage wahr?

Nach meiner Prüfung ja. Das ist keine Beweisprüfung.
- **R0 > 1, Konvergenz:** Satz 1 in `SATZ.md`, dort von einer anderen Sitzung geprüft (`pruefungen/pr-237.md`). Ich habe ihn nicht noch einmal geprüft.
- **R0 > 1, Stabilität, für alle Vorzeichen von ε − δ₂** (eigene Skizze): Sei v die y-Komponente eines Eigenvektors zu λ mit Re λ ≥ 0, F_i = (W y*)_i und P̂_i(λ) = (λ + δ₁ + δ₂)/((λ + δ₁ + ε)(λ + δ₂)). Dann ist (λ + γ_i + F_i(1 + γ_i P̂_i))v_i = x_i* Σ_j W_ij v_j. Auf der imaginären Achse hat Re P̂_i den Zähler (δ₁+ε)δ₂(δ₁+δ₂) + εω² > 0, also ist Re P̂_i ≥ 0 für Re λ ≥ 0. Links ist der Faktor dem Betrag nach größer als γ_i, rechts gilt x_i* Σ_j W_ij y_j* = γ_i y_i*. In der Stadt mit dem größten |v_i|/y_i* ist das ein Widerspruch, außer v = 0. Dann bleiben nur λ = −(δ₁+ε) und λ = −δ₂. Alle Eigenwerte haben also negativen Realteil.
- **R0 ≤ 1:** Es gibt w > 0 mit Σ_i w_i W_ij ≤ γ_j w_j. Dann ist (Σ w_i y_i)' ≤ −Σ w_i(1 − x_i)(Wy)_i ≤ 0. Das gibt Stabilität, auch bei R0 = 1. Bleibt die Summe konstant, müsste x_i = 1 sein, wo es Ansteckung gibt, und das geht mit Infizierten in jeder Stadt nicht.

**Rechnungen, nur Hinweis** (`randfaelle.py`, Ausgabe `randfaelle.txt`, 1 bis 5 Städte, Gleitkomma):

| Teil | Ergebnis |
|---|---|
| A: 3.000 Gleichgewichte, R0 ≥ 1,02 | alle stabil, größter Realteil −0,0019 |
| B: 150 Verläufe, R0 von 1,05 bis 4 | alle am Gleichgewicht, Abstand höchstens 8·10⁻¹² |
| C: 150 Verläufe, R0 von 0,2 bis 0,97 | alle erloschen |
| D: 30 Verläufe, R0 = 1 | langsam erlöschend, Abstand 1,4·10⁻³ bei t = 10³ und 2·10⁻⁵ bei t = 10⁵ |
| E: 60 Verläufe, δ₁ = 0 in einigen Städten, ε > 0 | alle am Gleichgewicht |
| F: Gegenprobe, 30 Verläufe mit δ₂ = 0 in einer Stadt | in dieser Stadt erloschen trotz R0 > 1, wie erwartet |

Im ersten Durchgang lief Teil E in einem Verlauf über. Ursache war das Rechenverfahren: Bei absoluter Toleranz 10⁻¹⁴ wurde ein Anteil −3·10⁻¹⁵, also unzulässig, und wuchs dann. Mit Toleranz 10⁻³⁰ tritt das nicht auf, damit sind A bis E gerechnet. Teil F brauchte damit zu lange und läuft mit 10⁻¹⁴. Er zeigt nur, dass y in der betroffenen Stadt verschwindet (höchstens 10⁻²⁰).

## Maschinelle Prüfung

`Statement.lean` übersetzt mit Lean 4.37.1 und Mathlib v4.37.1 gegen `main` ohne Meldung. `PrueferCheck.lean` übersetzt ohne Fehler, alle Sätze darin benutzen nur `propext`, `Classical.choice`, `Quot.sound`. Lokal im Container, nicht in GitHub Actions.

Die erste Fassung ohne `abbrev State` habe ich gelesen, aber nicht übersetzt. Vermutlich griff dort der Name `State` auf den Zustand mit nur einer Schutzstufe aus `Model.lean`. In der jetzigen Fassung zeigt Nr. 1, dass überall der richtige Zustand (y, z₁, z₂) gemeint ist.

## Nicht geprüft

Der Beweis in Lean (liegt nicht vor), der Handbeweis von Satz 1, Literatur und Neuheit.
