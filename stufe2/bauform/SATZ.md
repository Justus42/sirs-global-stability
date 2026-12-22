# Eine Funktion V für alle Raten und beliebig viele Städte

Stand 22.12.2026, Claude Opus 5.6. Status: **behauptet**. Beweis von Hand, **kein Lean**, kein Prüfer, kein Mathematiker.
Zwischenstand: Die Arbeit ist auf Bitte des Koordinators unterbrochen (Pull Request 23 enthält ein anderes Argument für dieselbe
Aussage). Ich habe Pull Request 23 nicht gelesen, dieser Weg ist davon unabhängig.

## Antwort auf die Auftragsfrage

Ja. Eine einzige Bauform mit Gewichten in Formeln deckt alle bekannten Ausnahmen ab, das Beispiel aus `ZIEL.md`, Punkt 4, eingeschlossen.
Stimmt der Beweis unten, dann gilt er ohne Bedingung an die Raten und für beliebig viele Städte, also für die ganze Vermutung.

## Voraussetzungen

Modell aus `ZIEL.md`: W nichtnegativ und irreduzibel, alle γ_i, δ_i > 0. (x*, y*, z*) ist ein endemisches Gleichgewicht, alle Anteile positiv.
Bei R0 > 1 gibt es eines (`lean/SIRS/Dynamics/Equilibrium.lean`, `exists_isEndemic`).

Sei β_ij = c_i x_i* W_ij y_j* und c > 0 so gewählt, dass für jedes i die Zeilensumme B_i = Σ_j β_ij gleich der Spaltensumme Σ_j β_ji ist.
So ein c gibt es nach Perron-Frobenius (`numerik/NOTIZ.md`, Punkt 2). Bei zwei Städten ist c_1 = W_21 x_2* y_1*, c_2 = W_12 x_1* y_2*.

## Die Funktion

```
V = Σ_i c_i [ (x_i − x_i* − x_i* ln(x_i/x_i*)) + (y_i − y_i* − y_i* ln(y_i/y_i*)) + y_i* (z_i ln(z_i/z_i*) − z_i + z_i*) ]
```

Gegenüber `ZIEL.md`, Punkt 1: Logarithmus auch in x statt eines Quadrats, und in z ein Entropieterm statt eines Quadrats.

## Satz

Mit h(a) = a − 1 − ln a ≥ 0, e(a) = a ln a − a + 1 ≥ 0, s_i = x_i/x_i*, u_i = z_i/z_i*, v_i = y_i/y_i* gilt überall, wo x_i, y_i, z_i > 0:

```
V' = − Σ_ij β_ij h(s_i v_j/v_i) − Σ_i B_i [ (1 − x_i) h(u_i/s_i) + (1 − x_i*) e(u_i) + x_i* e(s_i) ]
```

Alle Terme haben dasselbe Vorzeichen. Also ist V' < 0 außer im Gleichgewicht: V' = 0 verlangt e(s_i) = e(u_i) = 0, also x = x*, z = z* und damit y = y*.

## Beweis

**Schritt 1, x und y.** Mit c_i γ_i y_i* = c_i δ_i z_i* = B_i ergibt sich

```
c_i [ (1 − x_i*/x_i) x_i' + (1 − y_i*/y_i) y_i' ] = B_i [ u_i (1 − 1/s_i) + 1 ] + Σ_j β_ij (v_j − v_i − s_i v_j/v_i)
```

Σ_ij β_ij (v_j − v_i) = 0 wegen gleicher Zeilen- und Spaltensummen. Setze s_i v_j/v_i = h(s_i v_j/v_i) + 1 + ln s_i + ln v_j − ln v_i. Auch
Σ_ij β_ij (ln v_j − ln v_i) = 0. Es bleibt −Σ_ij β_ij h(s_i v_j/v_i) − Σ_i B_i [ ln s_i − u_i (1 − 1/s_i) ]. Der Rest zerfällt in einzelne Städte.

**Schritt 2, z.** Aus y_i = 1 − x_i − z_i folgt z_i' = −γ_i [ x_i* (s_i − 1) + (1 − x_i*)(u_i − 1) ]. (Benutzt: z_i* (γ_i + δ_i)/γ_i = z_i* + y_i* = 1 − x_i*.)
Der Entropieterm trägt also −B_i ln u_i [ x_i* (s_i − 1) + (1 − x_i*)(u_i − 1) ] bei.

**Schritt 3.** Für jede Stadt ist

```
ln s − u (1 − 1/s) + ln u [ x* (s − 1) + (1 − x*)(u − 1) ] = (1 − x* s) h(u/s) + (1 − x*) e(u) + x* e(s)
```

Beide Seiten sind gleich, wenn man ausmultipliziert und ln(u/s) = ln u − ln s benutzt. Wegen x* s = x ≤ 1 ist alles nichtnegativ. ∎

## Folgerung: jeder Verlauf läuft ins Gleichgewicht (Skizze)

1. Aus y(0) ≠ 0 folgt y_i(t) > 0 für alle t > 0 (`Positivity.lean`). Dann ist z_i > 0 wegen z_i' = γ_i y_i − δ_i z_i und danach x_i > 0 wegen
   x_i' = δ_i z_i − x_i Σ_j W_ij y_j. Starte bei t_0 > 0 neu, dort ist V endlich.
2. V fällt, alle Summanden von V sind ≥ 0. Also bleiben x_i und y_i über einer festen positiven Zahl ε.
3. V bleibt für z_i → 0 **endlich**, dort fehlt eine Schranke. Sie kommt aus z_i' ≥ γ_i ε − δ_i z_i, also z_i ≥ min(z_i(t_0), γ_i ε/δ_i).
4. Der Verlauf bleibt in einer kompakten Menge mit x, y, z > 0, dort ist V' < 0 außer im Gleichgewicht. `SIRS.tendsto_of_strictLyapunov` in
   `lean/SIRS/Dynamics/Convergence.lean` passt darauf, wenn G die Bedingung z_i ≥ m_i enthält. Die Fassung `Params.tendsto_of_strictLyapunov` passt
   **nicht** direkt, weil ihr G auch Zustände mit z_i = 0 enthalten muss.

Eindeutigkeit des Gleichgewichts folgt, weil jeder Verlauf gegen das gewählte läuft.

## Woran die alten Bauformen scheitern

Für δ → 0 bleibt E = Σ_i p_i (y_i + x_i − x_i* ln x_i) erhalten (p linker Eigenvektor zu diag(x*) W − diag(γ)). Die Energie des Ausbruchs enthält also
ln x, nicht (x − x*)². Ist x* klein (R0 groß), dann weicht x um ein Vielfaches von x* ab, und das Quadrat ist die falsche Form.

Numerischer Hinweis an 62 Ausnahmen (jede 25.), Gewichte per linearer Optimierung (`exceptions.py`), kein exakter Nachweis:

| Bauform | Ergebnis |
|---|---|
| ln y_1, ln y_2, ln x_1, ln x_2, Quadrate in z | bei allen 62 Gewichte gefunden |
| dieselbe mit Goh-Termen in z statt Quadraten | bei allen 62 |
| ln y_1, ln y_2, alle Quadrate und Kreuzterme in x, z, **ohne** ln x | bei vielen keine Gewichte |
| ln h (gekoppelt), ln x, alle Quadrate und Kreuzterme, **ohne** einzelne ln y_i | bei 38 keine Gewichte |

Die größere Familie aus allen Logarithmen, Quadraten und Termen in K_i = ln x_i + Σ_j W_ij z_j/γ_j fand bei 511 von 511 geprüften Ausnahmen Gewichte.

## Kontrollen

| Prüfung | Ergebnis |
|---|---|
| `identity.py`: Formel je Stadt symbolisch, Logarithmen als freie Symbole, 1 bis 4 Städte | Differenz 0, falsches Gewicht fällt auf |
| `entropy_check.py`: V' direkt aus dem Modell, 50 Stellen, 1.600 Zufallsnetze mit 1 bis 6 Städten, 96.000 Zustände (auch y nahe 0, Ecken, gerichteter Ring) | V' nie ≥ 0; falsche c fallen auf (rund 500 Treffer je Lauf) |
| `formula.py`: alle 1.532 nicht lösbaren oder unentschiedenen Zwei-Städte-Fälle aus `numerik/` und das Beispiel aus `ZIEL.md` | kein V' > 0; falsche Gewichte in 756 Fällen widerlegt |
| dasselbe mit einem zweiten Suchverfahren, 154 Fälle | kein V' > 0 |
| `selftest.py`: Bausteine gegen numerische Ableitung | stimmt |

Unterwegs korrigiert: Ein erster Lauf von `entropy_check.py` meldete V' > 0. Ursache war das Testprogramm, es erzeugte „Gleichgewichte“ mit x* < 0.

**Nicht gemacht:** Zeitumkehr und bekannte Fälle als Kontrolle der Optimierung in `search.py`, exakte Nachweise des Versagens, Literatursuche zu dieser V.
Die Tabelle der Bauformen ist deshalb nur ein Hinweis. Satz und Beweis hängen nicht von ihr ab.

## Weitermachen

1. Prüfer auf diesen Text ansetzen. Kritisch sind die Balance c, Schritt 3 und Punkt 3 der Folgerung.
2. Lean in `lean/SIRS/SlowWaning/`: Existenz von c für irreduzibles W, Formel für V', Schranke für z, Konvergenz. Noch nichts begonnen.
3. Literatur: Ist diese Funktion oder der Satz bekannt?

Wiederholen: Python 3 mit numpy, scipy, sympy, mpmath, `OPENBLAS_NUM_THREADS=1`. `python identity.py`, `python entropy_check.py 1` (bis 4), `python formula.py 10`
(30 s), `python exceptions.py logy+logx+cc 25`. Ausgaben in `results/`, die der Bauform-Tabelle wurden nicht abgelegt.
