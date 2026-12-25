# Prüfbericht: Lean-Aussage „SIRS mit Altersstruktur, mindestens drei Gleichgewichte mit Infektion“

25.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweis nicht beteiligt.
Gegenstand: `../aussage/Statement.lean` (sha256 beginnt mit `8429574d`) und `../aussage/AUSSAGE.md` (`1743f16c`), verglichen mit `verallgemeinerung/altersstruktur-gegenbeispiel/BEWEIS.md` auf `main` (`65b7e20`) und mit dem Volltext von Okuwa, Inaba, Kuniya 2019 (PDF des Verlags, Abschnitte 2, 3 und 8 gelesen, die übrigen nach weiteren Annahmen durchsucht).
Geprüft ist nur die Aussage. Ein Lean-Beweis liegt noch nicht vor, dieser Bericht ersetzt ihn nicht.

## Urteil

**Bestanden. Keine nötige Änderung.** `Statement.lean` sagt, was `AUSSAGE.md` sagt, und nichts Schwächeres. Modell, Voraussetzungen und R0 stimmen mit der Arbeit überein. Die Aussage ist weder leer noch durch Lean-Konventionen erschlichen. Vier Vorschläge stehen am Ende.

Die Datei baut im Repo mit Lean 4.37.1 und Mathlib v4.37.1 ohne Fehler und Warnung (`lake build SIRS.AgeStructure.Statement`). Die beiden schon bewiesenen Kontrollsätze (`isEquilibrium_iff`, `HasR0.unique`) benutzen nur die drei üblichen Axiome.

## Was in Lean steht

`AUSSAGE.md` und Lean-Datei lagen mir gleichzeitig vor. Ich habe den Klartext also nicht unabhängig vorab aufgeschrieben.

Für jede Geburtenzahl B > 0 und die festen Raten der Tabelle gilt nach `CounterexampleTheorem`:

1. Alle Voraussetzungen der Arbeit sind erfüllt, auch trennbare Kontakte.
2. Es gibt eine Zahl r mit 10 < r < 10,001, die der Spektralradius des Operators (3.14) auf den komplexwertigen integrierbaren Funktionen auf (0, 27) ist.
3. Es gibt drei Tripel (S, I, R), stetig auf [0, 27], nirgends negativ, mit S + I + R = N, S(0) = B, I(0) = R(0) = 0. Sie erfüllen die zeitunabhängigen Gleichungen in jedem Alter außer endlich vielen und haben Infizierte. In jedem Alter von 0 bis unter 27 ist der Ansteckungsdruck positiv und vom ersten zum dritten Tripel streng größer.

## Vergleich mit der Arbeit

| Punkt | Okuwa u. a. 2019 | Lean | Ergebnis |
|---|---|---|---|
| Gleichungen S, I, R | (2.1) | gleich, Vorzeichen und Terme einzeln verglichen | passt |
| Ansteckungsdruck | (2.2), ∫ β(a,σ) I(σ) dσ | `force` | passt |
| Neugeborene | (2.1): S(t,0) = ∫ m N, I(t,0) = R(t,0) = 0 | `births`, `newborn` | passt |
| Überleben, Bevölkerung | (2.4), (2.6): ℓ, N = Bℓ, ℓ(ω) = 0 | `survival`, `pop`, ab ω auf 0 gesetzt | passt |
| Nettoreproduktion 1 | (2.5) | `net_reproduction` | passt |
| m, γ, δ, β | L∞, ≥ 0 | messbar, überall in (0, ω) beschränkt und ≥ 0 | passt, etwas strenger |
| μ | lokal integrierbar, ≥ 0, ∫_0^ω μ = ∞ | integrierbar von 0 bis zu jedem Alter unter ω, Integral geht gegen ∞ | passt (ohne Integrierbarkeit ab 0 wäre ℓ nicht erklärt) |
| Annahme 3.3 (1) | β ≥ Konstante für fast alle Paare (a, η) mit η nahe ω | für alle Paare | passt, etwas strenger |
| Annahme 3.3 (2) | Mittel geht gegen 0, gleichmäßig in η, Fortsetzung durch 0 | `continuous_in_mean` mit `βext`, h beiderlei Vorzeichens | passt |
| Annahme 3.8 | β = β₁(a) β₂(σ), beide L∞, ≥ 0 | `Separable` | passt |
| Gleichgewicht | (3.1), (3.2) für Anteile s = S/N usw. | für S, I, R selbst | gleichwertig, siehe unten |
| R0 | Spektralradius von (3.14) auf L¹(0, ω) | `nextGen`, `HasR0` | passt, Integrale vertauscht (erlaubt nach Fubini, der Integrand ist beschränkt mal φ) |
| Offene Frage | Abschnitt 8: „we have not yet known whether the endemic steady state is unique or not even in the separable mixing case“ | im Kopfkommentar wiedergegeben | passt |

Weitere Annahmen an die Raten habe ich in der Arbeit nicht gefunden. (5.22) verlangt Stetigkeit im Mittel auch von γ und δ, die hat jede integrierbare Funktion von selbst.

**Raten des Beispiels:** Tabelle, `rates` und `BEWEIS.md`, Abschnitte 3 und 5, stimmen überein, auch an den Sprungstellen 20, 21, 22 und 24. m = 2/51 ist 1/25,5.

## Leer, trivial oder zu schwach?

Die mit L markierten Punkte sind in `code/PrueferCheck.lean` gegen die unveränderte Datei bewiesen, ohne `sorry`, nur übliche Axiome (`code/PrueferCheck.txt`).

- **„Verschieden“ ist echt (L).** Der Ansteckungsdruck hängt nur von I auf [0, ω] ab. Aus `CounterexampleTheorem` folgt daher tatsächlich, dass `UniquenessClaim` falsch ist. Dreimal dasselbe Gleichgewicht, nur außerhalb von [0, ω] verändert, erfüllt `ThreeEndemic` nicht.
- **Ansteckungsdruck (L).** Unter den Voraussetzungen existiert das Integral immer, Lean ersetzt es nie durch 0.
- **Ableitungen.** `HasDerivAt` behauptet, dass die Ableitung existiert und den Wert hat. Der Ersatzwert 0 von `deriv` kommt nicht vor.
- **Geburten (L).** `births` folgt aus `total` und (2.5) und sagt nur S(0) = B. Keine versteckte Zusatzforderung.
- **Übrige Integrale.** `net_reproduction` hat rechts 1, ein Ersatzwert 0 könnte das nicht erfüllen. In `continuous_in_mean` ist der Integrand messbar und beschränkt. In `nextGen` ist er messbar und durch eine Konstante mal ‖φ‖ beschränkt, sobald `Valid` gilt.
- **Frei wählbare Größen.** Frei ist nur B > 0, und dafür gilt die Aussage für alle Werte. B ist ein reiner Maßstab. r ist durch `HasR0` eindeutig bestimmt.
- **Widerlegte Behauptung nicht zu stark formuliert.** `Valid`, `HasR0` und `IsEndemic` verlangen eher mehr als die Arbeit. Widerlegt wird also die schwächere Eindeutigkeitsbehauptung, das macht das Ergebnis stärker.

## Rechenprobe (Gleitkomma, Hinweis, kein Beleg)

`code/check.py`, eigenes Programm, Gleichungen mit Sterberate direkt aus der Lean-Datei, Ausgabe in `code/check.txt`:

- Vorzeichenwechsel bei J ≈ 0,00128003; 0,00540981; 0,63082071, gleich für B = 1 und B = 1000. Sie liegen in den drei Bereichen aus Satz 1. S, I, R bleiben bis auf Rundung nichtnegativ, S + I + R trifft N.
- R0 nach (3.21): 10 + 2,66·10⁻⁵. Auch von Hand: Mit x = σ − 22 ist das innere Integral 0,1 + c·e^(−10x) mit 0 < c < 2002, das Gesamtgewicht ist 100, also 10 < R0 < 10 + 3·10⁻⁵. Die Schranken in Lean sind erreichbar.
- Der Operator aus `nextGen`, ohne Trennbarkeit direkt diskretisiert, liefert 10,76, 10,09 und 10,01 bei 200, 600 und 1800 Punkten.
- Kontrolle: Ohne Immunitätsverlust findet dasselbe Programm genau einen Vorzeichenwechsel.

## Antworten auf die Fragen in `AUSSAGE.md`

1. **Steht genau das in Lean?** Ja. Lean sagt an einer Stelle etwas mehr: Der Ansteckungsdruck ist in jedem Alter unter ω auch positiv.
2. **Stimmen Gleichungen, Voraussetzungen, R0?** Ja, siehe Tabelle.
3. **Ersatzwerte 0, besonders bei a = ω?** Kein Fall, in dem etwas anderes behauptet wird. Bei a = ω wäre die Formel exp(−∫ μ) in Lean tatsächlich falsch, nämlich 1 statt 0 (L). Die Fallunterscheidung in `survival` behebt das. 1/(27 − a) wird nur für a < 27 gebraucht, denn alle Bedingungen an μ und die Gleichungen gelten nur für Alter echt zwischen 0 und ω. 200/(3B) ist wegen B > 0 unproblematisch.
4. **Ausnahme für endlich viele Alter harmlos?** Ja. S, I, R müssen auch dort stetig sein, Sprünge sind also ausgeschlossen. Für die Anteile s = S/N usw. fällt μ aus den Gleichungen heraus, ihre Ableitungen sind beschränkt. Damit sind sie absolut stetig und Lösungen im Sinn der Arbeit. Zu gegebenem Ansteckungsdruck gibt es höchstens eine solche Lösung, zusätzliche Scheinlösungen entstehen nicht. Im Beispiel springen Raten nur bei 20, 21, 22 und 24.

## Nötige Änderungen

Keine.

## Vorschläge

1. **Widerlegung als eigener Satz.** `UniquenessClaim` ist bisher nur definiert. `AUSSAGE.md` nennt sie widerlegt, also sollte neben `CounterexampleTheorem` auch `¬ UniquenessClaim` als Satz im Repo stehen. Der Schluss ist kurz, siehe `check_refutes`.
2. **Hinweis auf die vertauschten Integrale** auch im Kommentar zu `nextGen`. Bisher steht er nur in `AUSSAGE.md`, der Kommentar nennt (3.14) ohne Zusatz.
3. **Endlich viele Ausnahmen** im Kommentar oder in `AUSSAGE.md` einordnen: Die Arbeit erlaubt beliebige messbare Raten, dort gelten die Gleichungen nur für fast alle Alter. Die Definitionen in Lean sind für solche Raten enger. Dem Gegenbeispiel schadet das nicht, es macht die Widerlegung stärker.
4. **`AUSSAGE.md`, Voraussetzung 1:** B > 0 und ω > 0 sowie „messbar“ auch für μ ergänzen. In Lean steht es.
