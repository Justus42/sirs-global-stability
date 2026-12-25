# SIRS mit Altersstruktur, mehrere Gleichgewichte mit Infektion, wie es in Lean steht

Stand 25.12.2026, Claude Opus 5.6 (KI). **Status: geprüft** (`pruefungen/pr-271.md`, Lauf auf GitHub grün). Lean nimmt den Beweis an, ohne Lücke und nur mit den drei üblichen Axiomen. Die Aussage hat eine andere Sitzung vorab gelesen und nichts beanstandet (`pruefungen/altersstruktur-gegenbeispiel-lean-aussage/BERICHT.md`), danach änderten sich in `Statement.lean` nur zwei Kommentare. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Zur Neuheit wird nichts behauptet (`literatur/2026-12-25_alter-sirs-neuheit.md`).

Grundlage: Satz 1 in `../altersstruktur-gegenbeispiel/BEWEIS.md` mit der vollständigen Wahl aus Abschnitt 5 dort, geprüft in `pruefungen/pr-262.md`.

## 1. Was bewiesen ist

Aussage: `CounterexampleTheorem` in `lean/SIRS/AgeStructure/Statement.lean`. Beweis: `counterexample` in `Main.lean` im selben Ordner.

**Modell** von Okuwa, Inaba, Kuniya 2019 (Math. Biosci. Eng. 16(5), 6071–6102), Nummern wie dort. S, I, R sind Zahlen von Menschen je Lebensjahr, Alter a von 0 bis zum Höchstalter ω:

```
(∂t + ∂a) S = −(μ(a) + λ) S + δ(a) R        λ(t,a) = ∫ β(a,σ) I(t,σ) dσ
(∂t + ∂a) I = λ S − (μ(a) + γ(a)) I         S(t,0) = ∫ m(a) (S + I + R) da
(∂t + ∂a) R = γ(a) I − (μ(a) + δ(a)) R      I(t,0) = R(t,0) = 0
```

Die Krankheit tötet nicht, und S + I + R = B ℓ(a) mit B Geburten je Zeiteinheit und dem Anteil ℓ(a) der Überlebenden. Ein Gleichgewicht ist eine Lösung, die nicht von der Zeit abhängt (`isEquilibrium_iff`). Die Gleichungen gelten in jedem Alter außer endlich vielen, S, I, R sind überall stetig.

**Raten** (`rates B`), ω = 27, m = 2/51:

| Alter | Empfänglichkeit | γ | δ | μ | Ansteckungskraft |
|---|---|---|---|---|---|
| 0 bis 20 | 1 | 10 | 0 | 0 | 0 |
| 20 bis 21 | 2000 | 0 | 0 | 0 | 0 |
| 21 bis 22 | 1 | 0 | 10 | 0 | 0 |
| 22 bis 24 | 1 | 10 | 0 | 0 | 0 |
| 24 bis 27 | 1 | 10 | 0 | 1/(27 − a) | 200/(3B) |

> **`counterexample`.** Für jedes B > 0:
> - Das Beispiel erfüllt alle Voraussetzungen der Arbeit aus Abschnitt 2 und Annahme 3.3 (`Valid`), und die Kontakte sind trennbar, Annahme 3.8 (`Separable`).
> - 10 < R0 < 10,001. R0 ist wie in der Arbeit der Spektralradius des Operators (3.14) auf L¹(0, ω).
> - Es gibt mindestens drei Gleichgewichte mit Infektion. In jedem Alter unter 27 ist der Ansteckungsdruck im ersten kleiner als im zweiten und dort kleiner als im dritten.
>
> **`not_uniquenessClaim`.** Es ist also falsch, dass es unter diesen Voraussetzungen bei R0 > 1 immer nur ein Gleichgewicht mit Infektion gibt.

## 2. Was nicht enthalten ist

- Dass es genau drei sind, und ob eines davon stabil ist. Nach Rechnung sind alle drei instabil.
- Das Modell mit Mücken (Satz 2) und die allgemeinere Fassung von Satz 1 mit beliebigem Gewicht H.
- Eine Aussage über echte Krankheiten. Die Raten sind künstlich.

## 3. Weg des Beweises

| Datei in `lean/SIRS/AgeStructure/` | Inhalt |
|---|---|
| `Statement` | Modell, Voraussetzungen, R0, Beispiel, Aussage |
| `Cohort` | Formeln für die Anteile bei festem Druck J auf den vier Altersstücken: stetig, nicht negativ, sie erfüllen die Gleichungen |
| `Pressure` | Bevölkerung, `pressure J` (der Druck, den die Infizierten selbst erzeugen), `pressure J = J` gibt ein Gleichgewicht, vier Vergleiche, Zwischenwertsatz |
| `Assumptions` | die Voraussetzungen der Arbeit |
| `Reproduction` | der Operator hat Rang eins, sein Spektralradius ist der eine Eigenwert ≠ 0, und der liegt zwischen 10 und 10,001 |
| `Main` | der Satz und die Folgerung |

**Im Handbeweis ist beim Formalisieren kein Fehler aufgefallen.** Abweichungen:

- **Fest I = 100**, wie in Abschnitt 10 dort vorgeschlagen. Es genügt an den vier Stellen J = 1/10000, 1/400, 1/5 und 8 der Vergleich mit J/100. Die Schranken sind deshalb gröber als im Lemma dort. Lean benutzt e^(−1) ≤ 1/2 und 1 − x ≤ e^(−x), und nur bei J = 1/5 e^(−1) ≥ 0,36.
- **J = 1/10000:** Die Schranke s_22 ≥ e^(−2021 J) folgt direkt aus der Formel für s_22.
- **R0** ist im Handbeweis der Grenzwert von ∫ H A für J → 0. Lean berechnet stattdessen den Spektralradius selbst, wie in der Arbeit definiert.

## 4. Prüfen

```sh
cd lean && lake exe cache get && scripts/check.sh
```

Lokal gelaufen am 25.12.2026: Bau von `SIRS.AgeStructure.Main`, `source_check.py`, Axiomprüfung und `leanchecker` für die sechs Dateien. Den vollen Lauf macht GitHub.
