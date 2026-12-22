# Zwei Städte: Bedingung B und ausdrückliche Gewichte (Stufe 1, Runde 2)

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Der Lean-Beweis ist fertig, die Prüfung nach Abschnitt 4 des
Protokolls steht aus. Kein Mathematiker hat das gelesen.

## Kurz

Ja, es gibt eine Bedingung und eine Regel. Am einfachsten: **Verlieren in beiden Städten die Immunen ihren Schutz mindestens
drei Viertel so schnell, wie Infizierte genesen (δ_i ≥ ¾ γ_i), dann sinkt V, und zwar für jedes nichtnegative,
irreduzible W (beide Städte stecken sich gegenseitig an), zu dem es ein endemisches Gleichgewicht gibt.** Die allgemeinere
Bedingung B lässt auch deutlich langsameren Immunitätsverlust zu, hängt dann aber vom Gleichgewicht ab.

## Voraussetzungen

1. Zwei Städte, W nichtnegativ und irreduzibel (bei zwei Städten: W_12 > 0 und W_21 > 0), alle γ_i, δ_i > 0.
2. (x*, y*, z*) ist ein endemisches Gleichgewicht: zulässig, y* ≠ 0, stationär. Dass es bei R0 > 1 existiert und eindeutig ist,
   wird hier **nicht** bewiesen. R0 > 1 kommt im Satz nicht vor.
3. **Bedingung B:** Mit j als der anderen Stadt und

   ```
   Q_i = x_i* z_i* W_ij y_j* / ((γ_i + δ_i)(1 − z_i*) y_i*)
   ```

   gilt Q_1 + Q_2/4 ≤ 1 und Q_2 + Q_1/4 ≤ 1.

## Gewichte

```
c_1 = W_21 y_1* (1 − z_2*),   c_2 = W_12 y_2* (1 − z_1*),   a_i = c_i/x_i*,   b_i = c_i δ_i/(x_i* γ_i)
```

Neu gegenüber `ZIEL.md`, Punkt 2, ist nur c. Dort war c_i x_i* W_ij y_j* ausgeglichen, hier ist es c_i (1 − z_i*) W_ij y_j*.

## Aussagen

- **Satz 1:** Unter 1 bis 3 sind alle Gewichte positiv, und V' < 0 an jedem Zustand mit x, y, z ≥ 0, x + y + z = 1 und
  y_1, y_2 > 0, der nicht das Gleichgewicht ist. Am Gleichgewicht ist V' = 0, weil dort y' = z' = 0 ist. In Lean ist das
  kein eigener Satz, es steht nur im Beweis von `twoCity_nonincreasing`.
- **Satz 2:** Aus δ_i ≥ ¾ γ_i in beiden Städten folgt B. Dann gilt Satz 1 für jedes W aus Voraussetzung 1.
- **Zwischenstufe:** Q_i ≤ γ_i²/(δ_i (γ_i + δ_i)). Damit lässt sich B auch allein aus γ und δ prüfen.

**Nicht behauptet:** dass jeder Verlauf ins Gleichgewicht läuft. Dieser Schritt fehlt noch in Lean (`lean/MATHLIB.md`). Weil V'
strikt negativ ist, wird LaSalle dafür voraussichtlich nicht gebraucht. Zustände mit y_i = 0 sind ausgenommen, dort ist V unendlich.

## Beweisidee

Mit v_i = y_i/y_i*, t = v_2/v_1, g_i = (1 − z_i)/(1 − z_i*) und κ = W_12 W_21 y_1* y_2* (1 − z_1*)(1 − z_2*):

```
V' = κ [ g_1 (1 − t) + g_2 (1 − 1/t) − (1 − g_1)²/Q_1 − (1 − g_2)²/Q_2 ] − Σ_i (c_i/x_i*)(x_i − x_i*)² Σ_j W_ij y_j
```

1. Für jedes t > 0 ist g_1 (1 − t) + g_2 (1 − 1/t) ≤ (√g_1 − √g_2)².
2. Mit p = √g_1, q = √g_2 ≥ 0 ist (p − q)² ≤ (1 − p²)²/Q_1 + (1 − q²)²/Q_2. Liegen p und q auf derselben Seite von 1, reicht
   Q_i < 1. Bei p ≤ 1 ≤ q ist (1 − p²)² ≥ (1 − p)² und (1 − q²)² ≥ 4 (1 − q)², und Q_1 + Q_2/4 ≤ 1 genügt.
3. Gleichheit in 2 gibt es nur bei z = z*. Dann bleibt der letzte Term, und er ist nur bei x = x* null.

Der kritische Zustand aus `ZIEL.md`, Punkt 3 (y → 0, z = z*), stört nicht mehr: Dort ist g_1 = g_2 = 1, die Klammer also höchstens 0.

Die Formel gilt je Stadt für **beliebig viele** Städte (`cityTerm_eq` in Lean). Ob daraus eine Bedingung für n Städte folgt, ist offen.

## Beispiel mit zwei verschiedenen Städten

W = [[1, 2], [1, 4]], γ = (1, 3), δ = (1, 1). Gleichgewicht x* = (1/2, 1/2), y* = (1/4, 1/8), z* = (1/4, 3/8), R0 = 2,
Q = (1/12, 3/20). B gilt mit viel Reserve. In Lean stehen: das Gleichgewicht, beide Ungleichungen
von B, Determinante ≠ 0 und R0 > 1. Die genauen Werte R0 = 2 und Q = (1/12, 3/20) sind außerhalb von Lean gerechnet
(bestätigt in `pruefungen/pr-009.md`).

**Hinweis, kein Beleg für Neuheit:** Kein Fall aus `literatur/`, Abschnitt 3, scheint zuzutreffen: W hat nicht
Rang eins (Determinante 2), γ_1 ≠ γ_2, und Stadt 1 ist allein nicht endemisch (W_11 = γ_1). Auch Satz 2 greift nicht (δ_2 = γ_2/3), nur B selbst.
Vorbehalt wie dort: Yang, Draief und Yang 2017 konnte niemand lesen.

## Wie viel deckt B ab? (Numerik, nur Hinweis)

Dieselben 4 × 2.000 Zufallsfälle wie in `numerik/`. Alle Raten log-gleichverteilt, W voll besetzt, nur R0 > 1.

| Verteilung | W | γ | δ | δ_i ≥ ¾ γ_i | **B gilt** | irgendwelche Gewichte gefunden | nachweislich keine |
|---|---|---|---|---|---|---|---|
| moderate | 0,1–10 | 0,1–10 | 0,1–10 | 694 (35 %) | **1.616 (81 %)** | 1.998 | 2 |
| wide | 0,01–100 | 0,1–10 | 0,001–10 | 171 (9 %) | **831 (42 %)** | 1.684 | 315 |
| slow | 0,1–100 | 0,3–3 | 0,001–0,1 | 0 | **259 (13 %)** | 1.238 | 762 |
| extreme | 0,001–1000 | 0,01–100 | 0,0001–0,1 | 7 (0,4 %) | **616 (31 %)** | 1.548 | 427 |

- In keinem der 1.506 Fälle ohne passende Gewichte gilt B. Das muss so sein und wäre sonst ein Widerspruch.
- Für **diese** Gewichte ist B fast scharf: Eine Gitterrechnung fand nur 2 weitere von 8.000 Fällen, in denen sie tragen. Mehr
  Abdeckung braucht also andere Gewichte, nicht eine bessere Abschätzung.

## Eigener Widerlegungsversuch

`search.py` rechnet V' direkt aus der Definition, ohne die Formel oben. Erst die Kontrollen, dann die Suche.

| Lauf | Ergebnis |
|---|---|
| Kontrolle: alte Gewichte aus `ZIEL.md`, verschiedene Städte | 199 von 200 widerlegt |
| Kontrolle: neue Gewichte, wo sie laut Gitterrechnung versagen | 200 von 200 widerlegt |
| Kontrolle: Verletzung mit nur einer Stadt nahe y = 0 | gefunden |
| Zufällige Raten mit B | 0 von 1.000 widerlegt |
| Raten knapp innerhalb der Grenze von B | 0 von 1.000 widerlegt |

Die Suche übersah in den Kontrollen einen Fall („extreme“). Sie ist nur ein Hinweis, der Beleg ist Lean. Zusätzlich lief der
Gegenspieler aus `numerik/` einmal über 400 Fälle mit B, ohne Treffer (Programm nicht abgelegt).

## Lean

`lean/SIRS/TwoCity/Classical.lean` und `ClassicalExample.lean`. In Lean heißen die Städte 0 und 1.

| Hier | In Lean |
|---|---|
| Q_i, Bedingung B | `couplingRatio`, `ClassicalCondition` |
| Gewichte, positiv | `twoCityWeights`, `twoCityWeights_pos` |
| Formel für V' | `twoCity_Vdot`, je Stadt für jedes n: `cityTerm_eq` |
| Satz 1 | `twoCity_strictlyDecreasing`, dazu V' ≤ 0: `twoCity_nonincreasing` |
| Satz 2 | `classicalCondition_of_rates`, `twoCity_strictlyDecreasing_of_rates`; schwächer, nur V' ≤ 0: `twoCity_hasLyapunovWeights` |
| Zwischenstufe | `couplingRatio_le` |
| Beispiel | `mixed_condition`, `mixed_decreasing`, `mixed_one_lt_R0` |

## Wiederholen

`pip install -r ../../numerik/requirements.txt`, `OPENBLAS_NUM_THREADS=1` setzen, dann `python coverage.py` und
`python search.py` (zusammen unter einer Minute auf 4 Kernen). Ausgaben in `results/`.
