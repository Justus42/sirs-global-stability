# Schneller Immunitätsverlust: Konvergenz für beliebig viele Städte (Runde 2, Vorgriff auf Stufe 4)

Stand 22.12.2026, Claude Opus 5.6. Prüfung nach Abschnitt 4 des Protokolls: siehe `pruefungen/pr-014.md`, maßgeblich für den Status ist
`STATUS.md`. Kein Mathematiker hat das gelesen.

## Kurz

Die Behauptung des Gegenspielers stimmt, und der Lean-Beweis kommt ohne geliehenen Baustein aus. **Verlieren in jeder Stadt die Immunen ihren
Schutz mindestens so schnell, wie Infizierte genesen (δ_i ≥ γ_i), dann läuft jeder Verlauf mit Infizierten ins endemische Gleichgewicht, für
jedes irreduzible Netz mit R0 > 1.** Der Satz schließt δ_i = γ_i ein und reicht etwas darunter. Die Persistenz wird nicht gebraucht.

Irreduzibel heißt: Von jeder Stadt kann die Infektion, auch über Umwege, in jede andere gelangen. Ohne diese Voraussetzung kann die Aussage falsch sein.

## Voraussetzungen

1. Beliebig viele Städte (endlich), W nichtnegativ und irreduzibel, alle γ_i, δ_i > 0. W_ii = 0 und einseitige Verbindungen sind erlaubt.
2. R0 > 1.
3. In jeder Stadt gilt **Bedingung S**, mit w_i = Σ_j W_ij:

   ```
   (γ_i² − δ_i²)(w_i + δ_i) < 2 γ_i δ_i²
   ```

   Ist δ_i ≥ γ_i, dann ist die linke Seite höchstens 0 und S gilt immer.

## Aussagen

- **Satz 1** (`globallyStable_of_waning`): Unter 1 bis 3 gibt es genau ein endemisches Gleichgewicht, und jede Lösung mit zulässigem Start
  und y(0) ≠ 0 läuft dorthin.
- **Satz 2** (`globallyStable_of_le`): Dasselbe unter 1, 2 und δ_i ≥ γ_i in jeder Stadt.

„Zulässig“ heißt x, y, z ≥ 0 und x + y + z = 1. Dass zu jedem zulässigen Start eine Lösung für alle Zeiten existiert, ist ein eigener Satz
(`Params.globalExistence`) aus dem Nachbarauftrag. Aus demselben Auftrag stammen: Lösungen bleiben zulässig, y_i(t) > 0 für t > 0, Existenz des
Gleichgewichts. Satz 1 und 2 setzen nichts davon voraus. **Eine offene Lücke im Beweis ist mir nicht bekannt.**

Wie weit S unter δ_i = γ_i reicht, hängt von w_i ab (nötiges δ_i/γ_i, aufgerundet):

| w_i/γ_i | 1,1 | 1,5 | 2 | 3 | 5 | 10 | 50 |
|---|---|---|---|---|---|---|---|
| δ_i/γ_i über | 0,687 | 0,726 | 0,762 | 0,810 | 0,864 | 0,920 | 0,981 |

## Prüfung des Arguments aus Pull Request 12, Abschnitt 3

Von Hand geprüft, nicht in Lean. Es **hält** für δ_i > γ_i:

- **Zeiten mit y_i → oberer Grenzwert und y_i' → 0** gibt es, weil y_i beschränkt und glatt ist. Sie dürfen für jede Stadt andere sein. Das
  stört nicht, weil für die übrigen Städte nur die Schranken u_j ≤ y_j ≤ Y_j benutzt werden, die auf Dauer zu jeder Zeit gelten.
- **Persistenz ohne Zusatzannahme:** Mit θ = δ_i/(γ_i + δ_i) und C = γ_i(γ_i + δ_i)/δ_i² ist z_i ≤ C y_i^θ + Rest, und der Rest klingt ab. In einer Stadt
  mit sehr wenig Infizierten sind also bald auch wenig Immune, und x_i ist nahe 1. Sei v > 0 mit W v = R0·diag(γ) v. Ist das kleinste
  y_i/v_i sehr klein, dann wächst es. Das braucht weder (H4) von Lin und So noch W_ii > 0, gilt also auch im gerichteten Ring.
- **δ_i = γ_i:** Dort liefert Schritt 5 nur 0 ≤ 0. Das Argument entscheidet diesen Fall nicht. Satz 2 tut es.

## Der Beweis in Lean geht anders und ist kürzer

Statt der Grenzwerte dient eine Funktion, die kleiner wird. Mit p_i = y_i/y_i* − 1 und q_i = z_i/z_i* − 1 ist

```
V = größter der Werte  |p_i|,  |q_i|/b_i,  |p_i − q_i|/m_i   über alle Städte,   b_i etwas über 1,  m_i etwas unter 1 + δ_i/γ_i
```

Mit k_i = Σ_j W_ij y_j und s_i, dem gewichteten Mittel der p_j (Gewichte W_ij y_j*), gilt

```
p_i' = γ_i (s_i − p_i) − k_i (p_i + (γ_i/δ_i) q_i),      q_i' = δ_i (p_i − q_i),      −V ≤ s_i ≤ V
```

1. **Jeder Term, der gerade der größte ist, fällt.** Ist p_i = V, dann ist q_i ≥ −(m_i − 1)V, also p_i + (γ_i/δ_i) q_i > 0 und p_i' < 0. Ist |q_i|/b_i der größte,
   zieht p_i ihn wegen b_i > 1 zurück. Ist |p_i − q_i|/m_i der größte, überwiegt δ_i(p_i − q_i). Genau hier wird S gebraucht, mit 0 ≤ k_i ≤ w_i.
   Der Fall p_i = −V braucht V < 1.
2. **V fällt unter 1.** Solange V ≥ 1 ist, kann −p_i nicht der größte Term sein, weil y_i > 0 ist. Also fällt V mit einer festen Mindestrate, bis V < 1 ist.
3. **V läuft gegen 0.** Danach bleibt V unter einem c < 1, also y_i ≥ (1 − c) y_i*. Auf dieser kompakten Menge gibt es für jede Schwelle ε > 0 eine feste Mindestrate,
   solange V ≥ ε ist.

Die Städte werden nicht aufsummiert. Deshalb braucht es keine Gewichte, die zum Netz passen, und die Zahl der Städte spielt keine Rolle.

## Beispiel mit drei Städten

Gerichteter Ring ohne Ansteckung in der eigenen Stadt: W_12 = 2, W_23 = 4, W_31 = 6, sonst 0, γ = (1, 2, 3), R0 > 1 (2 ist ein Eigenwert von diag(γ)^(-1) W).

- `ring`: δ = (2, 3, 4), überall schneller als die Genesung. Satz 2 gilt.
- `ringMixed`: δ = (2, 2, 5/2), also schneller, gleich schnell und **langsamer**. Satz 1 gilt.

## Kann die Schwelle weiter sinken?

S ist nicht scharf, k_i ≤ w_i ist grob geschätzt. Numerischer Hinweis (`linear_limit.py`, nur nahe am Gleichgewicht, nur dieser Beweisweg): Behandelt man jede Stadt
einzeln gegen den schlechtesten Einfluss der anderen, reicht das für alle getesteten y_i*/x_i* bis etwa **δ_i ≈ 0,16 γ_i**, darunter versagt es (bei 0,15).
Ein Satz „δ_i ≥ c γ_i für jedes Netz“ mit c deutlich unter 1 ist damit denkbar, aber nicht bewiesen. Fern vom Gleichgewicht schwankt k_i, das macht es
schwerer. Für zwei Städte deckt der klassische Satz (`stufe1/klassisch/SATZ.md`) δ_i ≥ ¾ γ_i schon ab.

## Neuheit: offen

Muroya und Kuniya 2014 (Appl. Math. Lett. 38, 73–78, doi 10.1016/j.aml.2014.07.005) geben laut Abstract eine Bedingung für große δ in einem Mehrgruppen-SIRS.
Der Volltext lag nicht vor. Bis das geklärt ist, heißt dieses Ergebnis nicht „neu“.

## Numerik (nur Hinweis)

`check_faces.py` prüft Schritt 1: 1.500 Zufallsnetze mit 1 bis 6 Städten, etwa die Hälfte reine Ringe, δ nur 2 % über der Grenze von S. In 299.701 Zuständen fiel jeder größte Term.
Kontrolle mit δ = 0,05 γ: 16.902 von 300.000 Zuständen, in denen er nicht fällt.

## Dateien

| Datei in `lean/SIRS/FastWaning/` | Inhalt |
|---|---|
| `Barrier.lean` | endlich viele Funktionen, deren größte fällt (allgemein, ohne Modell) |
| `Decrease.lean` | Bedingung S liefert b_i, m_i; Schritt 1 |
| `Main.lean` | Schritte 2 und 3, Satz 1 und 2 |
| `Example.lean` | die beiden Ringe |

Wiederholen: `python3 check_faces.py` (30 s), `python3 linear_limit.py` (6 s), nur `numpy` nötig. Ausgaben in `results/`.
