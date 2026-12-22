# Gegenspieler, Runde 2: gekoppelter Logarithmus

Stand 22.12.2026, Claude Opus 5.6. Angegriffen: Pull Request 10, `stufe1/gekoppelt/SATZ.md`, Commit `af60f03`.
Kein Mathematiker hat das gelesen. Dieser Bericht ist kein Prüfurteil nach Abschnitt 4 des Protokolls.

| Behauptung | Ergebnis |
|---|---|
| Satz 1 (Bedingung B0) | **hält**, nicht widerlegt. Trifft aber nur eine sehr schmale Umgebung: 0 von 6.000 Zufallsraten |
| Satz 2 (Bedingung B) | **hält**, nicht widerlegt |
| Beispiele E1, E2 | bestätigt, exakt nachgerechnet |

Schwere Fehler: keine. Mittlere: drei, alle zur Reichweite, nicht zur Richtigkeit.

## 1. Ist die Aussage falsch?

Kein Treffer. `code/r2_coupled_attack.py` ist aus dem Text des Satzes geschrieben, ohne Code des Beweisers. V' kommt direkt aus den
Modellgleichungen. Bei festem y ist V' in z_1 und z_2 eine Summe zweier nach unten offener Parabeln. Der schlechteste
Immunanteil wird deshalb ausgerechnet, gesucht wird nur noch über y_1, y_2: Gitter mit beiden Städten oder genau einer Stadt
bei oder nahe y = 0, Umgebung des Gleichgewichts, große y, danach lokale Verfeinerung.

| Lauf (Startzahlen 2 und 3 zusammen) | Systeme | mit V' > 0 |
|---|---|---|
| **Kontrolle:** beliebige Gewichte | 21.000 | 19.787 |
| **Kontrolle:** nur (B1) | 15.000 | 6.003 |
| **Kontrolle:** nur (B2) | 18.000 | 509 |
| **Kontrolle:** μ = 0 außerhalb von Rang eins | 21.000 | 21.000 |
| **Kontrolle:** B0 mit 0,2 statt 18 und 24 | 21.000 | 1.051 |
| B ohne den Term c | 12.000 | 639 |
| **Satz 2**, davon 79.777 an den Rand von B geschoben | 136.567 | **0** |
| **Satz 1**, davon 39.009 höchstens 10 % vom Rand von B0 | 81.009 | **0** |

In jeder Kontrolle mit Treffern wurden 200 je Lauf mit exakten Brüchen bestätigt. Beide Teile von B und der Term c werden also gebraucht.
Der Faktor σ in L_i und die Zahlen 18 und 24 (Test mit 2 und 2) ließen sich dagegen ohne Treffer abschwächen. Das ist nur ein Hinweis auf Spielraum.

## 2. Geht die Herleitung auf?

Ja. Ich habe jeden Schritt von Hand nachvollzogen; `code/r2_coupled_exact.py` prüft die tragenden Rechnungen symbolisch:

- Gleichung (1) gilt für alle Parameter. Mit verfälschtem Vorzeichen fällt sie durch.
- Schritt 2: die drei Abschätzungen (untere Schranke, m-Terme, v²) gelten für jedes θ in [0, 1].
- Schritt 3: Auflösung nach a_i, Konkavität in w und in τ nach Abzug von c τ².
- E1 und E2 erfüllen B. Die Jacobi-Matrix ist dort nicht entartet, das Argument „offene Menge“ trägt.

Lücken in der Darstellung, alle **gering** und schließbar:

1. Schritt 2, v² für h ≥ 1/2: „aus der Formel für v“ reicht nicht. Mit v = θG − a_1 − ζ_1 allein kommt Faktor 3 statt 3/2 heraus.
   Man braucht das Mittel mit der zweiten Darstellung v = −(1 − θ)G + a_2 + ζ_2. Das ergibt 1 + (θ − 1/2)² ≤ 5/4.
2. Schritt 2 benutzt auch λ_i ≤ 1. Schritt 3 benutzt I_i + w m_i ≥ 0, sonst dürfte man h nicht durch η ersetzen. Beides stimmt, steht aber nicht da.
3. „Vier Unterdeterminanten“ meint die **führenden Hauptminoren der symmetrischen Matrix**. Eine 4×4-Matrix hat viel mehr Unterdeterminanten.

## 3. Leer oder überverkauft?

**Nicht leer**, und B geht über die in `literatur/`, Abschnitt 3 genannten Fälle hinaus. Reichweite (`code/r2_coverage.py`, je 2.000 Fälle, Raten
log-gleichverteilt, W voll besetzt, R0 > 1; B wird gesucht, die Zahlen sind also Untergrenzen):

| Verteilung (W; γ; δ) | B0 | B | B, aber nicht Bedingung aus Pull Request 9 | mindestens eine der beiden |
|---|---|---|---|---|
| moderate (0,1–10; 0,1–10; 0,1–10) | 0 | 775 (39 %) | 185 | 1.778 (89 %) |
| wide (0,01–100; 0,1–10; 0,001–10) | 0 | 267 (13 %) | 162 | 982 (49 %) |
| slow (0,1–100; 0,3–3; 0,001–0,1) | 0 | 12 (0,6 %) | 12 | 254 (13 %) |

Kontrolle: Rang eins mit gleichem γ wird in 900 von 900 Fällen gefunden. Die Quoten im Satztext (41, 14 und 1 von 120) passen dazu.

**Mittel:**

1. **Satz 1 ist fast nur ein Existenzsatz.** B0 galt in keinem von 6.000 Zufallsfällen. Startet man bei Rang eins mit gleichem γ und ändert alle Raten
   zufällig um bis zu 1 %, gilt B0 noch in 42 % (moderate), 10 % (wide) und 2 % (slow), B dagegen in 100 %, 87 % und 82 %.
   Der Satztext sagt das ehrlich („sie ist klein“).
2. **B schließt W_11 = 0 und W_22 = 0 aus, ohne es zu sagen.** Der Eintrag von F_i zu a_i² ist genau b_ii (η A_i + μ_i). Er ist null, wenn
   W_ii = 0 ist, dann ist (B1) unerfüllbar. Die Voraussetzungen erlauben W_ii = 0 aber. Es liegt am Beweisweg, nicht sicher an V: In 67 von 300
   solchen Fällen fand ein Gitter Gewichte ohne Verletzung (`code/r2_zero_and_b0.py`, Hinweis).
3. **„Ausdrücklich nachrechenbar“ gilt nur mit Zeugen.** Zu gegebenen μ_1, μ_2, η und Gleichgewicht sind es zwölf Zahlen. Wie man die drei Zahlen
   aus den Raten bekommt, sagt der Satz nicht. Ein erfolgloses Suchen beweist nicht, dass B verletzt ist.

**Gering:**

4. „B verliert also wenig“ ist zu freundlich. In den ersten 500 Fällen je Verteilung: B 208, 75 und 3, Bauform ohne B höchstens 279, 125 und 13
   (Gitter, also von oben geschätzt). Der Verlust liegt demnach bei bis zu 25 %, 40 % und 77 %.
5. **E1 wird schon von Pull Request 9 abgedeckt**, sogar von der einfachen Regel, denn dort ist δ_i = γ_i. E1 zeigt also nicht, wozu die neue Bauform
   nötig ist. Das zeigt nur E2: Gewichte a, b, c ≥ 0 sind dort unmöglich, mit eigenen Zuständen erneut exakt bestätigt.
6. Yang u. a. 2017 und Muroya und Kuniya 2014 sind weiter ungelesen (siehe `runde-02-klassisch.md`, Abschnitt 3).

## 4. Taugt V für die Folgerung?

Ja, und besser als die klassische Bauform.

- **Strenges Minimum:** ja, auf allen Zuständen mit h > 0, weil λ_i > 0 und h − 1 − ln h ≥ 0 ist.
- **y insgesamt gegen null:** V → ∞.
- **Nur eine Stadt bei y = 0:** V bleibt endlich, V' < 0 gilt trotzdem. Beide Beweisfälle in Schritt 3 enthalten y_1 = 0 und y_2 = 0.
- **Start in nur einer Stadt:** kein Sonderfall. Aus y(0) ≠ 0 folgt h > 0 für alle Zeiten, weil y_i höchstens mit Rate γ_i fällt.

Bis „jeder Verlauf läuft ins Gleichgewicht“ fehlen: Zustandsraum invariant, Lösung für alle Zeiten, und das Kompaktheitsargument auf
{V ≤ V(Start)}. LaSalle und Persistenz braucht man nicht. Dass bei R0 > 1 ein Gleichgewicht existiert, bleibt Voraussetzung.

## Wiederholen

Python 3 mit numpy, scipy, sympy, `OPENBLAS_NUM_THREADS=1`, in `code/`: `python r2_coupled_exact.py`, `python r2_coupled_attack.py 2 1.2`
(ebenso mit 3), `python r2_coverage.py moderate` (ebenso `wide`, `slow`), `python r2_zero_and_b0.py`. Je höchstens etwa zwei Minuten. Ausgaben in `results/`.
