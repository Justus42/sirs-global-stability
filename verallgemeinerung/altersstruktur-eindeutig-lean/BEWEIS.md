# SIRS mit Altersstruktur, genau ein Gleichgewicht mit Infektion, wie es in Lean steht

Stand 25.12.2026, Claude Opus 5.6 (KI). **Status: behauptet**, bis der volle Lauf auf GitHub grün ist. Den Beweis hat eine dritte Sitzung geprüft und nichts beanstandet (`pruefungen/pr-273.md`). Lean nimmt den Beweis an, ohne Lücke und nur mit den drei üblichen Axiomen. Die Aussage hat eine andere Sitzung vorab gelesen und nichts beanstandet (`pruefungen/altersstruktur-eindeutig-lean-aussage/BERICHT.md`), danach änderte sich in `UniqueStatement.lean` nur der Kommentar im Dateikopf. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Zur Neuheit wird nichts behauptet (`literatur/2026-12-25_alter-sirs-neuheit.md`).

Grundlage: `../altersstruktur-eindeutig/BEWEIS.md`, Lemma 1, Folgerung 2 und Satz A Punkt 1, geprüft in `pruefungen/pr-261.md`.

## 1. Was bewiesen ist

Aussagen: `lean/SIRS/AgeStructure/UniqueStatement.lean`. Beweise: `UniqueMain.lean` im selben Ordner. Das Modell, die Voraussetzungen der Arbeit (`Valid`), trennbare Kontakte (`Separable`) und R0 (`HasR0`) sind dieselben wie im Gegenbeispiel (`../altersstruktur-gegenbeispiel-lean/BEWEIS.md`).

> **`unique_equilibrium`.** Es gelten die Voraussetzungen der Arbeit von Okuwa, Inaba, Kuniya 2019, die Kontakte sind trennbar, und in fast jedem Alter ist die Genesungsrate höchstens doppelt so groß wie die Rate des Immunitätsverlusts, γ(a) ≤ 2δ(a). Dann:
> - R0 existiert.
> - Bei R0 ≤ 1 gibt es kein Gleichgewicht mit Infektion.
> - Bei R0 > 1 gibt es eines, und jedes Gleichgewicht mit Infektion stimmt in jedem Alter von 0 bis ω mit ihm überein.
>
> **`uniquenessClaimSlow`.** Die im Gegenbeispiel widerlegte Behauptung `UniquenessClaim` wird mit γ ≤ 2δ richtig.
>
> **`example_unique`.** Das Beispiel aus dem Gegenbeispiel mit δ = 5 in jedem Alter erfüllt alle Voraussetzungen, 10 < R0 < 10,001.

Für den Fall R0 ≤ 1 hat der Prüfer ein Beispiel ergänzt: `below_one` in `pruefungen/code/pr-273/Gegen.lean`, Raten mit 0,5 < R0 < 0,6, die alle Voraussetzungen erfüllen.

Die Raten sind beliebig messbar. Die Gleichungen gelten in fast jedem Alter, S, I, R sind absolutstetig bis zu jedem Alter unter ω (`IsEquilibriumAE`). `Params.IsEquilibrium.ae`: Jedes Gleichgewicht im Sinn des Gegenbeispiels ist auch eines in diesem Sinn.

**Schon bekannt** ist laut der Arbeit die Existenz bei R0 > 1 und die Nichtexistenz bei R0 ≤ 1 (Theorem 3.7, ohne γ ≤ 2δ). Offen lässt sie die Eindeutigkeit.

## 2. Was nicht enthalten ist

- Das Einpendeln, Satz A Punkt 2. Es steht in `../altersstruktur-einpendeln-lean/BEWEIS.md`.
- Die Sätze B, C und D, Mücken und mehrere Gruppen.
- Etwas enger als der Handbeweis: Dort sind Empfänglichkeit, Ansteckungskraft und Überlebenskurve fast beliebig. Hier gilt, was die Arbeit verlangt: Die Ältesten können jeden anstecken, die Überlebenskurve kommt aus einer Sterberate mit sicherem Tod bei ω, die Nettoreproduktion ist 1. Schranken und Produktform gelten in jedem Alter, in der Arbeit in fast jedem.

## 3. Weg des Beweises

| Datei in `lean/SIRS/AgeStructure/` | Inhalt |
|---|---|
| `UniqueStatement` | die Aussagen |
| `AEDeriv` | Rechenregeln für absolutstetige Funktionen mit Ableitung fast überall; das lineare System mit messbaren Raten hat eine Lösung (Fixpunktsatz), und sie ist höchstens ein festes Vielfaches der Störung |
| `Response` | Lemma 1: Bei γ ≤ 2δ ändert sich der Anteil der Infizierten relativ um weniger als der Druck |
| `Compare` | Folgerung 2: Unterscheiden sich zwei Drücke in jedem Alter höchstens um den Faktor e^d, dann die Infizierten um weniger als e^d |
| `Balance` | Eindeutigkeit, Schwelle und Existenz des Drucks J, der sich selbst erzeugt |
| `Operator` | der Operator (3.14) bei trennbaren Kontakten |
| `Equilibrium` | Übersetzung zwischen Modell und Anteilen, R0 |
| `UniqueMain` | der Satz und die Folgerungen |

**Im Handbeweis ist beim Formalisieren kein Fehler aufgefallen.** Abweichungen:

- **Lemma 1, streng:** Weil die Arbeit eine positive Untergrenze der Empfänglichkeit erzwingt, ist der Druck in jedem Alter positiv. Schritt 5 wird dadurch kürzer.
- **R0 ≤ 1:** Statt s < 1 benutzt Lean den Vergleich mit dem halben Druck J/2.
- **Existenz:** Der Zwischenwertsatz wird auf J ↦ ∫ H i angewandt, nicht auf Φ(J). H ist Ansteckungskraft mal Bevölkerung.
- **R0** ist der Spektralradius des Operators selbst, nicht der Grenzwert Φ(0+).

**Herkunft:** `ac_of_deriv`, `Params.IsEquilibrium.ae`, `example_unique` und der Beweis von `uniquenessClaimSlow` stammen von der Sitzung, die die Aussage gelesen hat. Den Beweis hat deshalb eine dritte Sitzung geprüft. `Operator` ist die allgemeine Fassung der entsprechenden Teile von `Reproduction`.

## 4. Prüfen

```sh
cd lean && lake exe cache get && scripts/check.sh
```

Lokal gelaufen am 25.12.2026: Bau von `SIRS.AgeStructure.UniqueMain`, `source_check.py`, Axiomprüfung und `leanchecker` für die acht neuen Dateien. Den vollen Lauf macht GitHub.
