# Von „V sinkt“ zu „jeder Verlauf läuft ins Gleichgewicht“ (Stufe 1, Runde 2)

Stand 22.12.2026, Claude Opus 5.6. Status: **geprüft** nach Abschnitt 4 des Protokolls
(`pruefungen/pr-013.md`). Kein Mathematiker hat das gelesen.

## Kurz

Ja, die Folgerung gelingt in Lean, ohne versteckte Annahme. **Zwei Städte, W nichtnegativ und irreduzibel, R0 > 1, und in beiden
Städten δ_i ≥ ¾ γ_i: Dann gibt es genau ein endemisches Gleichgewicht, und jeder zulässige Start mit y ≠ 0 läuft dorthin.** Es genügt, wenn
anfangs nur eine Stadt infiziert ist. Dass es zu jedem zulässigen Start eine Lösung für alle Zeiten gibt, ist mitbewiesen.

Das ist die Aussage der Vermutung für diese Raten, nicht für alle. Die Sätze 1 bis 5 gelten für beliebig viele Städte. Nur für zwei Städte
bewiesen ist, dass aus der Bedingung an die Raten V' < 0 folgt.

## Begriffe

- **Gültige Raten:** W nichtnegativ und irreduzibel, alle γ_i > 0 und δ_i > 0. Bei einer einzigen Stadt heißt irreduzibel hier W_11 > 0.
- **R0:** Spektralradius von diag(γ)^(-1) W, also der größte Betrag eines komplexen Eigenwerts.
- **Zulässig:** x_i, y_i, z_i ≥ 0 in jeder Stadt; x_i ist als 1 − y_i − z_i definiert.
- **Lösung:** erfüllt die Modellgleichungen zu jeder Zeit t ≥ 0 (bei t = 0 einseitig abgeleitet). Zulässig zu bleiben gehört **nicht** zum
  Begriff, sondern ist Satz 1.
- **Endemisches Gleichgewicht:** zulässig, stationär, y* ≠ 0.

## Bausteine für beliebig viele Städte

- **Satz 1 (Lösungen).** Sind alle W_ij, γ_i, δ_i ≥ 0, dann gibt es zu jedem zulässigen Start eine Lösung für alle t ≥ 0. Zwei Lösungen mit
  demselben Start stimmen für alle t ≥ 0 überein. Jede Lösung mit zulässigem Start bleibt zulässig.
- **Satz 2 (Infektion).** Der Start sei zulässig.
  - Sind alle Raten ≥ 0 und ist y_i zu einer Zeit positiv, dann auch zu jeder späteren.
  - Sind die Raten gültig und ist y(0) ≠ 0, dann sind für **jedes** t > 0 **alle** y_i(t) > 0. Das gilt auch, wenn nur eine Stadt infiziert startet und
    die anderen völlig immun sind (z_i(0) = 1).
- **Satz 3 (Gleichgewicht).** Bei gültigen Raten und R0 > 1 gibt es ein endemisches Gleichgewicht.
- **Satz 4 (allgemeine Folgerung).** Gültige Raten, e ein Gleichgewicht, G eine Menge von Zuständen, die e und alle zulässigen Zustände mit
  y_i > 0 in jeder Stadt enthält. L und D seien stetige Funktionen auf G mit:
  1. L hat auf G ein strenges Minimum in e.
  2. Für jede Zahl c liegen die Zustände aus G mit L ≤ c in einer kompakten Teilmenge von G. Das heißt „L wird am Rand passend groß“.
  3. D ist die Ableitung von L entlang jeder Lösung, solange sie in G ist.
  4. D < 0 auf G außer in e.

  Dann läuft jede Lösung mit zulässigem Start und y(0) ≠ 0 gegen e. Der Start muss nicht in G liegen.
- **Satz 5 (klassisches V).** Gültige Raten, e ein endemisches Gleichgewicht, positive Gewichte a, b, c, und V' < 0 an jedem zulässigen
  Zustand mit allen y_i > 0 außer e. Dann läuft jede Lösung mit zulässigem Start und y(0) ≠ 0 gegen e, und e ist das einzige endemische Gleichgewicht.

G ist in Satz 4 frei wählbar. Für das klassische V sind es die zulässigen Zustände mit allen y_i > 0. Für eine Funktion, die nur bei y = 0
unendlich wird, wie beim gekoppelten Logarithmus, passt „zulässig und y ≠ 0“. Darauf angewendet ist der Satz hier noch nicht.

## Ergebnis für zwei Städte

- **Satz 6.** Gültige Raten, e ein endemisches Gleichgewicht, und für die Q_i aus `../klassisch/SATZ.md` gilt Q_1 + Q_2/4 ≤ 1 und Q_2 + Q_1/4 ≤ 1. Dann
  ist e das einzige endemische Gleichgewicht, und jede Lösung mit zulässigem Start und y(0) ≠ 0 läuft gegen e. R0 kommt nicht vor. Dafür ist e
  gegeben, weil die Q_i von e abhängen.
- **Satz 7.** Gültige Raten, R0 > 1, δ_i ≥ ¾ γ_i in beiden Städten. Dann gilt dasselbe, und über Gleichgewicht und Lösungen wird **nichts**
  vorausgesetzt: Beide existieren nach Satz 1 und 3.

**Beispiele, beide in Lean, je zwei verschiedene Städte:**

- Satz 6: W = [[1, 2], [1, 4]], γ = (1, 3), δ = (1, 1). Satz 7 greift dort nicht, weil δ_2 < ¾ γ_2 ist.
- Satz 7: W = [[1, 2], [3, 1]], γ = δ = (3/2, 2).

**Kontrolle:** Für eine Stadt folgt auf demselben Weg die Vermutung vollständig. Dieser Fall ist bekannt.

## Beweisideen

1. **Lösungen.** Auf der rechten Seite werden y_i und z_i durch ihre auf [0, 1] gekappten Werte ersetzt. Diese rechte Seite ist beschränkt, also gibt
   Picard-Lindelöf Lösungen auf jedem [0, T]. Die Summe φ der Quadrate aller negativen Anteile von x_i, y_i, z_i erfüllt φ' ≤ K φ und φ(0) = 0, also φ = 0. Die
   Lösung bleibt zulässig, dort ändert das Kappen nichts. Wegen der Eindeutigkeit gilt das für jede Lösung.
2. **Infektion.** Es ist y_i' ≥ −γ_i y_i, also wächst y_i e^(γ_i t). Wäre y_i(t) = 0 für ein t > 0, dann y_i = 0 auf ganz (0, t), also dort
   x_i Σ_j W_ij y_j = 0. x_i kann zu keiner inneren Zeit null sein: Dort wäre es minimal, seine Ableitung aber δ_i > 0. Also ist y_j = 0 auf (0, t) für jede
   Stadt j mit W_ij > 0, über die Verbindungen dann für alle Städte. Das widerspricht y(0) ≠ 0.
3. **Gleichgewicht.** Zu einem komplexen Eigenwert k von diag(γ)^(-1) W mit |k| > 1 und Eigenvektor w setze v_i = |w_i|. Dann ist
   Σ_j W_ij v_j ≥ |k| γ_i v_i. Gleichgewichte sind Fixpunkte der monotonen Abbildung y_i ↦ F_i/(γ_i + (1 + γ_i/δ_i) F_i) mit F_i = Σ_j W_ij y_j. Sie bildet die
   Zustände zwischen ε v und 1/(1 + γ_i/δ_i) in sich ab. Knaster-Tarski liefert einen Fixpunkt ≥ ε v, also y* ≠ 0. Perron-Frobenius und Brouwer
   werden nicht gebraucht.
4. **Folgerung.** Ab t = 1 liegt die Lösung in G. L fällt, also bleibt sie in einer kompakten Teilmenge von G. Bliebe L über einer Zahl
   c > L(e), dann wäre D dort höchstens eine feste negative Zahl, und L fiele unter jede Schranke. Also kommt L beliebig nah an L(e). Außerhalb jeder
   Umgebung von e ist L aber um einen festen Betrag größer. LaSalle und ein Fluss werden nicht gebraucht.
5. **Klassisches V.** Aus V ≤ c folgt y_i ≥ y_i* exp(−c/(c_i y_i*) − 1) > 0 (c_i sind die Gewichte). Das gibt die kompakte Menge.
   In Lean ist `log 0 = 0`; Zustände mit y_i = 0 gehören deshalb ausdrücklich nicht zu G.

## Verbleibende Lücken

- **Raten außerhalb der Bedingungen:** hier nichts bewiesen. Der Satz ohne Bedingung an die Raten steht in `stufe4/vermutung/LEAN.md`.
- **Eindeutigkeit des Gleichgewichts** folgt hier nur dort, wo Konvergenz bewiesen ist. Für alle gültigen Raten mit R0 > 1 folgt sie aus `stufe4/vermutung/LEAN.md`.
- **Neuheit ungeprüft.** Für schnellen Immunitätsverlust gibt es möglicherweise Vorläufer, siehe Bericht des Gegenspielers zu Runde 2 (Pull Request 12).
- Der Fall R0 ≤ 1 ist nicht behandelt, dazu wird hier nichts behauptet. Er gehört nicht zur Vermutung.

## Lean

In Lean heißen die Städte 0 und 1. Alle Namen in `SIRS`.

| Hier | In Lean | Datei in `lean/SIRS/` |
|---|---|---|
| Satz 1 | `Params.globalExistence`, `Params.IsSolution.eq_of_eq`, `Params.IsSolution.admissible` | `Dynamics/Existence.lean` |
| Satz 2 | `Params.IsSolution.y_pos_of_le`, `Params.IsSolution.y_pos` | `Dynamics/Positivity.lean` |
| Satz 3 | `exists_isEndemic` | `Dynamics/Equilibrium.lean` |
| Satz 4 | `Params.tendsto_of_strictLyapunov`, ohne Modell: `tendsto_of_strictLyapunov` | `Dynamics/Convergence.lean` |
| Satz 5 | `tendsto_of_VStrictlyDecreasing`, `globallyStable_of_VStrictlyDecreasing` | `Dynamics/ClassicalV.lean` |
| Satz 6 | `twoCity_tendsto`, `twoCity_globallyStable` | `TwoCity/ClassicalConvergence.lean` |
| Satz 7 | `twoCity_globallyStable_of_rates` | `TwoCity/ClassicalConvergence.lean` |
| Beispiele, Kontrolle | `Examples.mixed_globallyStable`, `Examples.fast_globallyStable`, `oneCity_conjecture` | `TwoCity/ClassicalConvergence.lean` |

„Gültig“ ist `Params.Valid`, „alle Raten ≥ 0“ ist `Params.Nonneg`. `GloballyStable` (in `Model.lean`) heißt: genau ein endemisches Gleichgewicht, und jede
Lösung mit zulässigem Start und y(0) ≠ 0 läuft dorthin. `GlobalExistence` heißt: Zu jedem zulässigen Start gibt es eine Lösung für alle Zeiten, die zulässig bleibt.
