# Zwei Varianten in drei Städten, wie es in Lean steht

Stand 24.12.2026, Claude Opus 5.6 (KI). Lean nimmt den Beweis an. Eine andere Sitzung desselben KI-Modells, die nicht mitgeschrieben hat, hat die Aussage und danach den Beweis (Commit 55d934a) geprüft, ohne Befund am Beweis. **Die GitHub-Prüfungen stehen noch aus, bis dahin ist der Status: behauptet.** Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Zur Neuheit wird nichts behauptet: Eine Suche hat ein Sicherheitsfilter gestoppt. Die zwei zuvor ungelesenen Arbeiten sind inzwischen gelesen und enthalten das Beispiel nicht ([Chen und Wu](../../literatur/2026-12-25_chen-wu-volltext.md), Qiu u. a. in `../zwei-varianten-beide-bleiben/HERLEITUNGEN.md`).

Grundlage: Beispiel D in `verallgemeinerung/zwei-varianten/HERLEITUNGEN.md`, geprüft in `pruefungen/pr-206.md`.

## 1. Was bewiesen ist

Aussage: `ThreeCityStatement` in `lean/SIRS/TwoVariants/Statement.lean`. Beweis: `threeCityTheorem` in `Main.lean` im selben Ordner.

**Modell.** Je Stadt i: Empfängliche x, Infizierte u (Variante 1) und v (Variante 2), Immune p (nach Variante 1) und q (nach Variante 2), Summe 1.

```
u_i' = x_i Σ_j W_ij u_j − γ1_i u_i     p_i' = γ1_i u_i − δ1_i p_i
v_i' = x_i Σ_j M_ij v_j − γ2_i v_i     q_i' = γ2_i v_i − δ2_i q_i
```

W_ij und M_ij sind die Ansteckung **von** Stadt j **in** Stadt i. Wer genesen ist, ist gegen beide Varianten immun, bis die Immunität nachlässt. Niemand hat beide zugleich, keine Geburten, keine Todesfälle. **Zulässig** heißt: alle fünf Anteile sind in jeder Stadt ≥ 0.

**Beispiel.** γ = 1 und δ = 1/100 für beide Varianten in jeder Stadt,

```
W = [[3,1,1],[0,2,4],[3,0,1]]     M = [[2,6,0],[0,5,2],[1,0,0]]
```

> **`threeCityTheorem`.**
> 1. Zu jedem zulässigen Start gibt es für alle t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
> 2. Der Zustand x = (1/6, 1/6, 1/3), u = (4, 6, 6)/1212, v = (6, 4, 2)/1212, p = 100u, q = 100v ist ein Gleichgewicht. Er ist das einzige zulässige Gleichgewicht, in dem beide Varianten vorkommen. Er ist **nicht stabil**: Es gibt einen festen Abstand, sodass beliebig nahe am Gleichgewicht zulässige Verläufe starten, die sich irgendwann mindestens so weit entfernen.
> 3. Es gibt genau ein Gleichgewicht e1 nur mit Variante 1. Jeder zulässige Verlauf, der mit Variante 1 und ohne Infizierte mit Variante 2 startet, läuft dorthin. Unter den Zuständen ohne Infizierte mit Variante 2 ist e1 stabil. Am Anfang dürfen noch Menschen von früher gegen Variante 2 immun sein. Dasselbe gilt mit vertauschten Rollen für Variante 2 und e2.
> 4. Variante 2 kann in e1 eindringen und Variante 1 in e2. Beide Eindringzahlen sind größer als 1.

Abstand ist immer der größte Unterschied in einem der zwölf Anteile u, v, p, q.

## 2. Was „eindringen“ heißt

**Definition** (`Invades₂`, spiegelbildlich `Invades₁`). Variante 2 kann in e eindringen, wenn es feste Gewichte w_i > 0, eine Rate k > 0 und einen Abstand ε > 0 gibt, sodass für jeden zulässigen Verlauf und jede Zeit T gilt:

> Bleibt der Verlauf von 0 bis T näher als ε an e, dann ist die gewichtete Summe Σ w_i v_i zur Zeit T mindestens e^(kT)-mal so groß wie am Anfang.

w, k und ε sind für alle Verläufe dieselben, egal wie wenige Infizierte mit Variante 2 es am Anfang gibt.

**Was das sagt**
- Eine noch so kleine eingeschleppte Menge wächst, **gewichtet gezählt**, mindestens exponentiell, solange der Zustand noch fast der alte ist. Die einfache Gesamtzahl kann zuerst fallen. Solange der Verlauf nahe bei e bleibt, ist sie aber mindestens c·e^(kT)-mal so groß wie am Anfang, mit einem festen c > 0 (kleinstes durch größtes Gewicht).
- Es ist eine Aussage über das volle nichtlineare Modell, nicht nur über die Linearisierung.
- Folgerung, in Lean bewiesen (`leaves₁`, `leaves₂`): Kommt die fehlende Variante am Anfang irgendwo vor, dann gibt es nach jedem Zeitpunkt einen späteren mit Abstand mindestens ε von e. Der Verlauf läuft also nicht gegen e.
- Die Definition schließt wirklich etwas aus (`Invades₂.not_stable`): Gibt es beliebig nahe an e zulässige Zustände mit Variante 2, dann kann sie nur eindringen, wenn e nicht stabil ist.

**Was das nicht sagt**
- Nichts über die Zeit, nachdem der Verlauf die Umgebung verlassen hat: nicht, dass die Variante dauerhaft bleibt, und nicht, dass sie die andere verdrängt.
- Nichts über einzelne Städte und nichts über einen sofortigen Anstieg der ungewichteten Gesamtzahl. Schleppt man Variante 2 nur in Stadt 1 ein, fällt die Gesamtzahl nach der Rechnung des Prüfers (linearisiert, Gleitkomma) erst auf 38 % und liegt nach rund 34 Infektionsdauern wieder über dem Anfang.
- Kein Zufall: Das Modell rechnet mit Anteilen, nicht mit einzelnen Eingeschleppten.
- k und ε stehen nicht als Zahl in der Aussage.

**Eindringzahl** (`invasionNumber₂`): der Spektralradius von diag(γ2)⁻¹ diag(x) M mit den Empfänglichen x aus e, wie in der Literatur üblich.

## 3. Jede Variante allein: Deckt der vorhandene Hauptsatz die Raten ab?

Ja, in Lean nachgewiesen (`single₁_valid`, `single₂_valid`, `one_lt_R0₁`, `one_lt_R0₂`). `thresholdBehaviour` (`SIRS/Threshold/Main.lean`) verlangt nur W ≥ 0, γ > 0, δ > 0 und dass jede Stadt jede über einen Weg anstecken kann. Nullen sind erlaubt.
- Beide Matrizen haben den Ring W_12, W_23, W_31 > 0 beziehungsweise M_12, M_23, M_31 > 0. Angesteckt wird darin von 2 nach 1, von 3 nach 2 und von 1 nach 3.
- R0 > 1, weil alle Spaltensummen größer als 1 sind: W (6, 3, 6), M (3, 11, 2).

Der Schritt vom Modell mit zwei Varianten zum Hauptsatz benutzt, dass beide Varianten dieselbe Verlustrate haben: Ohne v erfüllen u und p + q genau das Modell mit einer Variante, und q klingt ab.

## 4. Was nicht enthalten ist

- **Keine Dauerwelle.** Der regelmäßige Wechsel der Varianten ist nur simuliert. In keiner Lean-Aussage kommt er vor.
- Nicht, dass beide Varianten auf Dauer bleiben, und nicht, wie viele Verläufe gegen das gemeinsame Gleichgewicht laufen.
- Nur dieses Zahlenbeispiel. Beispiel C mit zwei Städten steht nicht in Lean.

## 5. Weg des Beweises

| Datei in `lean/SIRS/TwoVariants/` | Inhalt |
|---|---|
| `Statement` | Modell, Definitionen, Aussage |
| `Dynamics` | genau eine Lösung zu jedem Start; Vertauschen der Varianten |
| `Alone` | eine Variante allein, aus dem Hauptsatz |
| `Invasion` | Kriterium für das Eindringen, Folgerungen |
| `Coexistence` | das einzige gemeinsame Gleichgewicht |
| `Instability` | es ist nicht stabil |
| `Main` | Zahlen zum Eindringen, Zusammensetzen |

- **Genau ein gemeinsames Gleichgewicht.** Mit a, b, c = 1/x_1, 1/x_2, 1/x_3 bleiben die Gleichungen (a−3)(c−1)(b−2) = 3(b+2), (a−2)(b−5)c = 12 und eine dritte. Eliminiert man a und c, bleibt (b−6)·h(b) = 0 mit einem Polynom h vom Grad 8. Weil alle Anteile positiv sind, ist 5 < b < 8, und dort ist h > 0. Also b = 6.
- **Nicht stabil.** Mit r = p + q hat das System neun Unbekannte. Für eine quadratische Form L in den neun Abweichungen mit ganzzahligen Koeffizienten gilt nahe am Gleichgewicht L' ≥ L/500. Ist L am Anfang positiv, dann wächst L also mindestens wie e^(t/500), solange der Verlauf nahe bleibt. Beliebig nahe gibt es Starts mit L > 0. Dann greift der vorhandene Satz `not_stableIn_of_growth`. Die Koeffizienten sind numerisch gefunden, die Ungleichung prüft Lean exakt.
- **Eindringen.** e1 und e2 sind nicht rational. Es genügen untere Schranken für die Empfänglichen: x ≥ (0,199, 0,174, 0,239) in e1 und x ≥ (0,12, 0,16, 0,53) in e2. Damit wächst Σ w_i v_i mit w = (10, 77, 26) und Σ w_i u_i mit w = (12, 2, 5).

## 6. Wo ein Prüfer zuerst hinsehen sollte

1. Stimmen Modell und Matrizen in `Statement.lean`, und trägt `Invades₂` das Wort „eindringen“?
2. `#print axioms SIRS.TwoVariants.threeCityTheorem`: Es dürfen nur `propext`, `Classical.choice` und `Quot.sound` erscheinen.
3. Geht dieser Text irgendwo über die Lean-Aussage hinaus?
