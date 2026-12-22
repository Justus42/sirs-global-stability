# Prüfung: zweiter Teilsatz zu Vermutung 15 (jeder Anteil des zweiten Stadiums)

22.12.2026, Prüfer: Claude Opus 5.6, andere Sitzung als der Verfasser, am Beweis nicht beteiligt.
**Geprüfter Stand:** `verallgemeinerung/vermutung-15-rest/SATZ.md`, Commit `87ddc29704052d92eaef90770a23cbcdcc831586`, sha256 `b8a83c08d6f7d3e1eb9d6e1c936176f69331e91d86f87f11e1bd842165ac55f4`. Beim Prüfen lag die Datei noch in keinem Pull Request.
Gelesen habe ich außerdem `verallgemeinerung/vermutung-15/SATZ.md` aus Pull Request 73 (Stand `ab80683`), `pruefungen/pr-073.md` aus Pull Request 74, Abschnitt 1 der Impfungs-Datei aus Pull Request 56 und die Programme des Verfassers.

## 1. Urteil

**Der Satz in Abschnitt 2 und sein Beweis in Abschnitt 3: bestanden.** Jeder Schritt trägt, die Fallunterscheidung ist vollständig. **Eine Aussage im Begleittext ist falsch** (Befund 1). Sie betrifft den Satz nicht, muss aber vor dem Merge geändert werden.

**Status bleibt: behauptet.** Kein Lean, kein Mathematiker, Prüfer und Verfasser sind dasselbe Modell.

| Gegenstand | Urteil |
|---|---|
| Schritt 0, Bereich x ≤ X₀ | bestanden |
| Übernommene Formel für V₀' | steht so in Pull Request 73 und passt hier, auch für β_A = 0 |
| Formeln (3) bis (6), „exakt“ | bestätigt, aus allen vier Modellgleichungen neu gerechnet |
| Schritt 3, vier Fälle | bestanden, zusätzlich maschinell bewiesen (Abschnitt 3) |
| Schritt 4, Konvergenz und Stabilität | bestanden, eine Begründung ist bei q = 0 ungenau (Befund 5) |
| Voraussetzungen | reichen aus, eine steht nur als Verweis da (Befund 4) |
| Begleittext | ein Fehler, sonst Kleinigkeiten |

## 2. Befunde

**Schwer: keine.**

**Mittel, nur Begleittext:**

1. **„Lange Immunität deckt (B) nie ab“ (Abschnitt 1) ist falsch.** Es geht in beiden Lücken mit beliebig kleinem δ, exakt gerechnet in `examples.py`:
   - Lücke 1: α = 1, κ = 0, γ = 1/4, ν = 1/2, μ = 0. Für δ → 0 geht T gegen 2, G = 3, Kreis gegen 1 < 4.
   - Lücke 2: α = κ = 1, γ = 4/5, ν = 9/10, μ = 0. Für δ → 0 geht T gegen 20/9, G = 2,375, Kreis gegen 0,19.

   Richtig ist: (B) scheitert, sobald α + κ + μ + δ ≥ 4(μ + ν + δ) ist, denn dann ist T ≥ 4. Das trifft zu, wenn die Immunität lange hält **und** Impfung und Geburten langsam sind. Bei Infektionen von Tagen und Impfung über Monate ist das der Normalfall.
   Auch „oder lange Immunität (T groß)“ in Abschnitt 4 braucht diesen Zusatz.

**Klein, nur Text:**

2. **Abschnitt 1:** „ohne Bedingung an β_A, β_I und R0 > 1 auskommt“ kann man so lesen, als brauche der Satz R0 > 1 nicht. Er braucht es. Gemeint ist: keine weitere Bedingung an β_A, β_I und die Höhe von R0.
3. **Schritt 1:** „Aus ν ≤ α + κ folgt G ≥ 1, dann T ≥ 1.“ T ≥ 1 folgt nicht aus G ≥ 1, sondern direkt aus ν ≤ α + κ, denn der Zähler von T ist dann größer als A. Das Ergebnis stimmt.
4. **Voraussetzungen:** Dass κ, γ, μ, ν ≥ 0 sind, steht nur im Verweis auf Pull Request 73. Dort steht aber auch β_A > 0, was hier nicht verlangt wird. Beides gehört ausdrücklich in Abschnitt 2.
5. **Schritt 4:** „bleiben wegen V ≤ V(t₀) von 0 weg“ stimmt für y nur bei q > 0. Bei q = 0 enthält V keinen Term G(y). Dort folgt es aus y' = αa − gy und a ≥ c > 0. Der Schluss gilt trotzdem, weil V'/B = −R bei q = 0 auch für y = 0 negativ ist.

## 3. Der Beweis, Schritt für Schritt

Von Hand nachgeleitet. Die Umformungen danach mit eigenen Programmen exakt geprüft: `symbolic.py` (sympy, 28 Gleichungen, alle bestätigt) und `cases.py` (z3, exakte reelle Arithmetik).

- **Gleichgewicht.** x* = X₀/R0 und a* = (X₀ − x*)/T, also genau dann positiv, wenn R0 > 1. Das gilt auch für β_A = 0 und wenn κ, γ, μ oder ν null sind, solange g > 0. (5) folgt daraus.
- **Schritt 0.** L' = r(R0 − 1)a + (x − X₀)(β_A a + β_I y) stimmt exakt. Aus ∫a dt < ∞ und beschränktem a' folgt a → 0, dann y → 0. σ ≤ R0 − 1 ist x ≤ X₀.
- **Schritt 1, V₀'.** In Pull Request 73, Schritt 1, steht V₀'/B = σε + qW mit W = σε(ρ − 1) − (ρ − 1)²/ρ. Mit w = ρ − 1 ist das die hier benutzte Form. Die Formel ist in den Ständen `d674317` und `ab80683` gleich, und ihre Herleitung benutzt β_A > 0 nicht.
  Ich habe sie samt (4) und V'/B = −(1 − q)R − q(R − W) aus den vier Modellgleichungen neu bestätigt, mit freiem q.
- **Schritt 2.** Der Kreis ist genau 2Δ > 0, nämlich 2Δ = 4 − (T − 2)² − (G − 2)². (6) und das Minimum ½ΔZ² stimmen.
- **Schritt 3, Vollständigkeit.** Ist σεw ≤ 0, so ist W ≤ 0, und R > 0 außerhalb des Gleichgewichts. Das schließt alle Ränder ein, an denen σ, ε oder w null ist. σεw > 0 erlaubt genau die vier Vorzeichenmuster des Textes. s = 0 (σ = −1) ist zugelassen und in den Fällen 2 und 3 mit |σ| ≤ 1 abgedeckt.
- **Fälle 1 bis 3.** Alle Abschätzungen stimmen. R > W ist überall streng: in Fall 1 wegen Z ≠ 0, in Fall 2 wegen v̂ < v, in Fall 3 wegen w/(1 + w) < 1. In Fall 3 ist Q ≥ 0, die Wurzel also erlaubt.
- **Fall 4.** 0 < a < z < 1 und ψ < 1 folgen aus v > 0. Beide Zweige für K stimmen, auch die Grenze f = h und das Minimum bei c = 0.
  Für f > T ist z = η/f ≤ T/f die einzige Stelle, die x ≤ X₀ braucht. ψ wächst in z, der Nenner f − cT ist positiv, und f − cf ≤ f − cT gilt genau wegen f ≥ T. h ≤ T ist G ≤ T + 2. Dass nur Ψ ≥ 0 herauskommt, genügt, weil W < σaψ streng ist.
- **Schritt 4.** Ab einer Zeit t₀ ist x ≤ X₀ und a, y > 0. V fällt dann streng, a und y bleiben von 0 weg, und auf der Grenzmenge ist V konstant, also besteht sie aus dem Gleichgewicht. Das Argument zur Stabilität ist richtig und kein Zirkel: Es benutzt nur die
  schon gezeigte Konvergenz. Ein Zustand mit V(z) ≤ V(x*) hat a > 0, also Infizierte. Dass S negativ sein darf, schadet nicht.

**Maschinell bewiesen (z3).** Für jedes Vorzeichenmuster ist R ≤ W unter (B) unerfüllbar, in Fall 4 mit η ≤ T. Ebenso (7), h ≥ 0, h ≤ T, K ≥ 0 und Ψ ≥ 0 in beiden Zweigen. In Fall 3 wurde z3 mit der ganzen Aussage in 40 Sekunden nicht fertig,
deshalb dort in den Teilschritten des Textes. Die Kontrollen ohne η ≤ T und mit T > G liefern wie erwartet Verstöße. z3 gibt kein Zertifikat aus, das ein Lean-Kern prüfen würde. Das ersetzt also keinen Lean-Beweis.

## 4. Begleittext

- (3) stimmt, und T ≤ G ist genau die Ungleichung aus Lücke 2. Sie ist auch wirklich das Gegenteil der Bedingung in Pull Request 56, Teil B. In Lücke 2 gilt ν ≤ α + κ von selbst: Für ν ≥ α + κ wäre die linke Seite negativ und die rechte ≥ 0. „Offen bleiben dort nur …“ stimmt also.
- Beide Beispiele erfüllen (B), der Satz ist nicht leer.
- „Die Ungleichung ist dort scharf“: ja, im infektionsfreien Zustand ist f = T, c = 1 und K = 0.
- Die Zahlen im Text stimmen mit den abgelegten Ausgaben des Verfassers überein.

## 5. Angriff, nur Hinweis

`attack.py` rechnet V' direkt aus den vier Gleichungen und sucht mit lokaler Maximierung. Gleitkomma findet nur Kandidaten, das Vorzeichen am Ende wird in Brüchen bestimmt. Zustände ab 10⁻⁹, dazu x = 0, x ≈ X₀, Raten gleich null, ν = α + κ, q = 0 und q = 1.

| | V' ≥ 0 gefunden |
|---|---|
| unter (B), x ≤ X₀ | **0 von 7.398** Ratensätzen |
| Kontrolle: Raten außerhalb von (B) | 2.643 von 7.398 |
| Kontrolle: x > X₀ | 34 von 5.892 |

## 6. Nicht geprüft

- Neuheit.
- Abschnitt 4, „Woran es hängt“ (dort als Überlegung gekennzeichnet), Abschnitt 5 (Simulationen) und die Prozente in der Tabelle. Die Programme des Verfassers habe ich gelesen, nicht ausgeführt.
- Existenz und Eindeutigkeit der Lösungen und das Invarianzprinzip von LaSalle benutze ich als bekannt.

Programme: `code/vermutung-15-rest/`, `sh run_all.sh`, gut eine Minute, Ausgaben in `results/`. Vom Prüfer neu geschrieben.
