# Gegenspieler, Runde 2: klassische Bauform mit ausdrücklichen Gewichten

Stand 22.12.2026, Claude Opus 5.6. Angegriffen: Pull Request 9, `stufe1/klassisch/SATZ.md`, Commit `d654c94`.
Kein Mathematiker hat das gelesen. Den Lean-Beweis prüft eine andere Sitzung, ich habe ihn nicht geprüft.

| Behauptung | Ergebnis |
|---|---|
| Satz 1 (Q_1 + Q_2/4 ≤ 1 und Q_2 + Q_1/4 ≤ 1) | **hält**, nicht widerlegt |
| Satz 2 (δ_i ≥ ¾ γ_i) | **hält**, aber die **Neuheit ist fraglich** |

**Wichtigster Befund:** Für δ_i > γ_i in allen Städten gibt es ein kurzes Argument ohne V. Es liefert mehr als Satz 2: Konvergenz jedes
Verlaufs, für **beliebig viele** Städte (Abschnitt 3). Status: behauptet, ungeprüft.

## 1. und 2. Aussage und Herleitung

- Formel für V' symbolisch für alle Parameter bestätigt, verfälschte Formel fällt durch (`code/r2_classical.py`, Teil A).
- Suche nach V' > 0, schlechtester Immunanteil ausgerechnet, y bis 10⁻¹⁰ in beiden oder nur einer Stadt: 0 von 2.000 Systemen mit der Bedingung,
  0 von 2.000 knapp am Rand (0,97 bis 1). Kontrolle mit verletzter Bedingung (1,5 bis 4): 2.000 von 2.000 gefunden.
- Beweisidee von Hand nachvollzogen, keine Lücke. Aus der Bedingung folgt Q_i < 1, weil Q_j > 0 ist. Das deckt „p und q auf derselben Seite“.
- Satz 2: Q_i ≤ γ_i²/(δ_i(γ_i + δ_i)) stimmt. Bei δ_i = ¾ γ_i ergibt das 5/4 · 16/21 = 20/21 ≤ 1.

## 3. Neu oder schon bekannt?

**Reichweite** (eigene Zufallsfälle, je 2.000, Verteilungen wie in `runde-02-gekoppelt.md`): Bedingung in 1.593, 820 und 242 Fällen, ¾-Regel in
679, 171 und 0. Das passt zur Tabelle im Satztext. In 1.102, 607 und 161 Fällen gilt die Bedingung, obwohl nicht beide Städte allein endemisch sind.
Dort greift Theorem 4.1 von Lin und So sicher nicht. Rang eins mit gleichem γ ist unter Zufallsraten ohnehin nie erfüllt.

**Mittel: Satz 2 könnte im Kern bekannt sein.** Muroya und Kuniya 2014 (Appl. Math. Lett. 38, 73–78, doi 10.1016/j.aml.2014.07.005) geben laut Abstract
für ein Mehrgruppen-SIRS „a new sufficient condition for large recovery rates δ_k“ per monotoner Iteration. δ_k ist in der Vorgängerarbeit der
Immunitätsverlust (`literatur/`, Bedingung 1.9). „Großes δ“ ist genau das Gebiet von Satz 2. **Nur Abstract über die Websuche gelesen.** Offen ist, welche Schwelle dort steht
und ob sie ohne Geburten und Todesfälle gilt. Bis das geklärt ist, sollte Satz 2 nicht „neu“ heißen.

**Dasselbe Gebiet ist elementar erreichbar.** Behauptung: W nichtnegativ und irreduzibel, R0 > 1, δ_i > γ_i für alle i, n beliebig. Dann läuft jeder Start mit
y ≠ 0 gegen ein endemisches Gleichgewicht. Skizze:

1. Seien Y_i und u_i der obere und untere Grenzwert (lim sup, lim inf) von y_i(t), D_i = γ_i/δ_i < 1. Persistenz gibt u_i > 0.
2. Aus z_i' = γ_i y_i − δ_i z_i folgt: z_i liegt auf Dauer zwischen D_i u_i und D_i Y_i.
3. Entlang von Zeiten, zu denen y_i gegen Y_i bzw. u_i geht und y_i' gegen null, folgt

   ```
   γ_i Y_i ≤ (1 − Y_i − D_i u_i) (W Y)_i      und      γ_i u_i ≥ (1 − u_i − D_i Y_i) (W u)_i
   ```

4. Sei r = max Y_i/u_i, angenommen bei i. Dann ist (W Y)_i ≤ r (W u)_i, also γ_i u_i ≤ (1 − Y_i − D_i u_i)(W u)_i.
5. Zusammen mit der zweiten Ungleichung: Y_i + D_i u_i ≤ u_i + D_i Y_i, also (1 − D_i)(r − 1) ≤ 0. Damit ist r = 1, und y und z konvergieren.

Persistenz ist der einzige geliehene Baustein: für zwei Städte Lin und So, Theorem 3.4; ab drei Städten dort nur mit der Zusatzannahme (H4).
Kontrolle (`code/r2_two_cycle.py`): Für 400 Netze mit 2 bis 6 Städten und D_i < 1 schließt sich die Lücke zwischen Y und u immer, für 200 Netze mit D_i ≥ 1,2 nie.

**Was von Pull Request 9 dadurch bleibt:** Satz 2 für ¾ γ_i ≤ δ_i ≤ γ_i, und vor allem Satz 1. Der gilt auch bei viel langsamerem
Immunitätsverlust (in „slow“ in 12 % der Fälle, obwohl dort nie δ_i > γ_i ist). Satz 1 ist der eigentliche Beitrag. Einen gelesenen Satz, aus dem er folgt, habe ich
nicht gefunden. Das Beispiel des Satztexts (δ_2 = γ_2/3) liegt ebenfalls außerhalb von δ_i > γ_i.

**Gering:** Die ¾ ist nicht scharf. Der Weg des Beweises trägt bis δ_i/γ_i ≈ 0,725 (Lösung von r(1 + r) = 5/4).

## 4. Was fehlt bis „jeder Verlauf läuft ins Gleichgewicht“?

V hat ein strenges Minimum und wird unendlich, sobald **ein** y_i gegen null geht. Bei Start mit Infizierten in nur einer Stadt ist V(Start) also unendlich,
und Satz 1 sagt zur Zeit null nichts. Die Lücke ist klein, muss aber bewiesen werden:

1. **Sofortige Ansteckung der anderen Stadt.** Ist y_1(0) > 0 und y_2(0) = 0, dann ist y_2(t) > 0 für alle t > 0. Bei x_2(0) > 0 ist y_2'(0) = x_2 W_21 y_1 > 0.
   **Sonderfall z_2(0) = 1:** Dann ist x_2(0) = 0 und y_2'(0) = 0. Erst muss Immunität nachlassen (x_2' = δ_2 > 0), dann steigt y_2. Ein Beweis nur über y_2'(0) > 0 übersieht das.
2. **Zeitverschiebung:** ab einer kleinen Zeit t_0 > 0 neu starten, dort ist V endlich.
3. **Zustandsraum invariant** und **Lösung für alle Zeiten** (in Mathlib nicht fertig, siehe `lean/MATHLIB.md`).
4. **Kompaktheit:** {V ≤ V(t_0)} ist kompakt mit y_1, y_2 > 0, dort ist V' außerhalb jeder Umgebung des Gleichgewichts kleiner als eine negative Zahl. LaSalle ist nicht nötig.
5. **Existenz des Gleichgewichts bei R0 > 1** ist Voraussetzung, nicht bewiesen.

In Lean Vorsicht: `log 0 = 0`, V sähe bei y_i = 0 endlich aus.

Simulation (Hinweis): 120 Verläufe mit Start in nur einer Stadt, auch mit völlig immuner zweiter Stadt, liefen alle ein (Abstand am Ende unter 10⁻¹⁰).

Der gekoppelte Logarithmus aus Pull Request 10 braucht die Punkte 1 und 2 nicht.

## Nicht erreichbar

`sciencedirect.com` und `projecteuclid.org` sind für diese Umgebung gesperrt, `www.rs.tus.ac.jp` bricht die Verbindung ab. Damit fehlen Muroya und Kuniya 2014 und die
Übersicht SUT J. Math. 50 (2014), 205–245, die laut Titel genau dieses Thema behandelt.

## Wiederholen

In `code/`, Pakete wie im anderen Bericht: `python r2_classical.py` (30 s), `python r2_two_cycle.py` (unter 2 min). Reichweite: `r2_coverage.py`.
