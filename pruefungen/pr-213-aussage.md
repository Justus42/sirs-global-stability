# Zu Pull Request 213: Lesung der Lean-Aussage zu Beispiel D, vor dem Beweis

24.12.2026, Prüfer: Claude Opus 5.6 (KI), andere Sitzung als der Verfasser, an Aussage und Beweis nicht beteiligt. Das Zahlenbeispiel selbst habe ich vorher geprüft (`pr-206.md`).
**Geprüfter Stand (sha256):**
- `AUSSAGE.md` `06247cb86e1a3b2e9c5d6a6decb97d29b7bab8d86fadb7a8e2a4cf1a42887711`
- `TwoVariants/Statement.lean` `eef07ad48c5619beb2f9aebf2324d2f49b1b142a1a135beff696358018669291`
- dazu `main` bei `0e57a8533576bac869c8d93d7074acd1bea5f89e`

**Dies ist der Stand vor dem Beweis.** Die Befunde sind in Pull Request 213 behoben, siehe `pr-213.md`. `AUSSAGE.md` ist dort in `BEWEIS.md` aufgegangen.
Geprüft ist **nur die Aussage**, kein Beweis. Prüfer und Verfasser sind dasselbe KI-Modell, kein Mathematiker hat das gelesen.

## 1. Urteil

**Die Lean-Aussage ist in Ordnung und kann so bewiesen werden. Am Klartext ist ein Satz zu berichtigen (Befund 1).**

| Frage | Antwort |
|---|---|
| 1. Sagt Lean genau den Klartext? Modell, Zahlen, Startbereich, Quantoren | **Ja** |
| 2. Etwas leer oder trivial wahr? | **Nein** |
| 3. Trägt „eindringen“ den Sinn der Epidemiologie? | **Ja, für das Anwachsen am Anfang.** Die Grenzen nennt der Klartext, bis auf Befund 1 |
| 4. Behauptet der Klartext zu viel? | **An einer Stelle** (Befund 1). Dauerwelle und Neuheit sind richtig ausgenommen |
| 5. Reicht der Hauptsatz auf `main` für jede Variante allein, samt Nullen? | **Ja**, in Lean nachgewiesen |

## 2. Befunde

**Schwer: keine. An der Lean-Datei ist nichts zu ändern, außer wahlweise Befund 4.**

1. **Mittel, nur Klartext: „Eine noch so kleine eingeschleppte Menge wächst mindestens exponentiell“ stimmt für die einfache Zahl der Infizierten nicht.** Bewiesen werden soll es nur für die gewichtete Summe. Der Unterschied ist in diesem Beispiel groß (linearisiert, Gleitkomma):

   | Eingeschleppt wird | nur in Stadt | Gesamtzahl fällt bis auf | wieder über dem Anfang nach |
   |---|---|---|---|
   | Variante 2 in e1 | 1 | **38 %** | 34 Infektionsdauern |
   | Variante 2 in e1 | 3 | 70 % | 6 |
   | Variante 1 in e2 | 2 | 53 % | 11 |

   In den übrigen drei Fällen fällt sie nicht unter den Anfangswert. Dass die Gesamtzahl in den drei Fällen der Tabelle zuerst fällt, folgt auch exakt aus den Spaltensummen von diag(x)M und diag(x)W (kleiner als 1). Der Klartext nennt das nur für einzelne Städte, nicht für die Gesamtzahl.
   *Vorschlag:* „Eine noch so kleine eingeschleppte Menge wächst, gewichtet gezählt, mindestens exponentiell, solange der Zustand noch fast der alte ist. Die einfache Gesamtzahl kann zuerst fallen. Sie bleibt aber immer mindestens c·e^(kT)-mal so groß wie am Anfang, mit einem festen c > 0 (kleinstes durch größtes Gewicht).“
   Unter „Was das nicht sagt“ entsprechend: „Nichts über einzelne Städte **und nichts über die ungewichtete Gesamtzahl am Anfang**“.
2. **Klein: Pfeilrichtung.** „1 → 2 → 3 → 1 über W_12, W_23, W_31“ folgt der Schreibweise von Mathlib. Angesteckt wird umgekehrt, denn W_12 ist die Ansteckung **von** Stadt 2 **in** Stadt 1. Am Ergebnis ändert das nichts. Ein Halbsatz genügt.
3. **Klein: „Die Datei enthält nur Definitionen“.** Sie enthält auch einen kleinen bewiesenen Satz, `dx_eq` (Kontrolle der Gleichung für x). Dasselbe gilt für „Only definitions and one statement“ in der Lean-Datei.
4. **Klein: Der Kopf der Lean-Datei** nennt `threeCityTheorem` in `Main.lean` als vorhandenen Beweis. Den gibt es noch nicht. Bis dahin sollte die Datei nicht allein weitergegeben werden. Außerdem werden `single₁` und `single₂` in der Aussage selbst nicht benutzt, nur für den Beweis.
5. **Klein: „Kann die Bedingung leer erfüllt sein? Nein“** ist richtig, steht aber nicht in Lean. Mein kurzer Satz `not_invades₂` (Abschnitt 4) deckt die Gegenrichtung ab und könnte übernommen werden.

## 3. Vergleich Wort für Wort

- **Modell.** Alle vier Gleichungen stimmen, x ist als 1 − u − v − p − q definiert. Matrizen: `W i j` ist Zeile i, Spalte j, also von j nach i, wie im Klartext. Ich habe die Gleichungen für die drei Städte ausgeschrieben und in Lean mit der Definition verglichen (`equations`).
- **Zahlen.** `coexistence` ist zulässig, enthält beide Varianten, ist ein Gleichgewicht und hat x = (1/6, 1/6, 1/3) (`isCoexistence`, `x_coexistence`).
- **Teil 1.** Existenz, Verbleib im zulässigen Bereich und Eindeutigkeit für t ≥ 0, auch gegenüber Lösungen, die nicht als zulässig vorausgesetzt sind. Wie im Klartext.
- **Teil 2.** „Beide kommen vor“ heißt: jede in mindestens einer Stadt. Die Eindeutigkeit gilt unter allen zulässigen Gleichgewichten. Die Verneinung von `StableIn` ist genau der Satz im Klartext: fester Abstand, beliebig nahe zulässige Starts, irgendwann mindestens so weit weg.
- **Teil 3.** Eindeutigkeit, Stabilität unter den Zuständen mit v = 0 und Konvergenz stehen so da, Restimmunität q ist erlaubt. e₁ und e₂ sind durch die Eindeutigkeit festgelegt, das „es gibt“ lässt also keinen Spielraum. Dieselben e₁, e₂ stehen in Teil 4.
- **Teil 4.** w, k und ε stehen vor dem Verlauf, sind also für alle dieselben. Die Eindringzahl ist der Spektralradius von diag(γ)⁻¹ diag(x) M beziehungsweise W mit x aus dem Gleichgewicht der anderen Variante.
- **Abstand** ist der größte Unterschied in einem der zwölf Anteile u, v, p, q. Das könnte der Klartext dazusagen.

## 4. Ist etwas leer?

- **Lösungen** gibt es zu jedem zulässigen Start (Teil 1). Alle Sätze über „jede Lösung“ reden also über etwas.
- **`Solves`** ist die übliche Definition mit einseitiger Ableitung bei 0, **`StableIn`** die übliche Stabilität nach Ljapunow.
- **`Invades₂` schließt wirklich etwas aus.** In Lean bewiesen (`not_invades₂`): Gibt es beliebig nahe an e zulässige Verläufe mit Variante 2, die für immer nahe bleiben, dann ist `Invades₂` falsch. Bei einem stabilen Gleichgewicht, in dem Variante 2 abklingt, ist sie also falsch.
- **`Invades₂` ist auch nicht dadurch wahr, dass alle Verläufe sofort weglaufen.** e₁ ist ein Gleichgewicht mit x > 0. Daher gibt es zu jeder Zeit T Verläufe mit etwas Variante 2, die bis T näher als ε bleiben (stetige Abhängigkeit vom Start, von Hand, nicht in Lean). An einem Zustand, der **kein** Gleichgewicht ist, könnte die Bedingung wenig sagen. Darauf weist die Lean-Datei mit „meant for an equilibrium“ hin, und in der Aussage wird sie nur auf Gleichgewichte angewandt.

## 5. Trägt das Wort „eindringen“?

In der Epidemiologie heißt „kann eindringen“: Wird eine Variante selten in das Gleichgewicht der anderen eingeschleppt, nimmt sie zu. Gemessen wird das mit einer Eindringzahl über 1. Beides steht in der Aussage.

- Der Zusammenhang ist eng: Mit einem positiven linken Eigenvektor von diag(x)M als Gewicht folgt `Invades₂` aus einer Eindringzahl über 1 (von Hand, bei irreduziblem M). Die eigene Definition verlangt also nichts Ungewöhnliches, nutzt aber das volle Modell.
- Nicht enthalten sind dauerhaftes Bleiben, Verdrängen und der Zufall bei wenigen Eingeschleppten. Das sagt der Klartext richtig.
- Es fehlt der Hinweis zur Gesamtzahl (Befund 1). Er ist wichtig, weil man sonst erwartet, die Fallzahl steige sofort.

## 6. Hauptsatz für jede Variante allein

Ja. In Lean nachgewiesen mit `SIRS.thresholdTheorem` auf `main`, ohne `sorry`, nur mit den drei üblichen Axiomen:
- `valid₁`, `valid₂`: beide Matrizen erfüllen die Voraussetzungen, samt der Nullen.
- `R0₁`, `R0₂`: R0 > 1 für beide.
- `alone₁`, `alone₂`: genau ein Gleichgewicht mit Infektion, stabil, und jeder Verlauf mit Infektion läuft dorthin.
- `reduction`: Bleibt v = 0, dann erfüllen u und p + q das Modell mit einer Variante, wenn δ für beide Varianten gleich ist. Das ist hier der Fall. Für verschiedene δ ginge dieser Schritt nicht.

Für den Beweis bleibt noch der Rückweg: v bleibt 0, q klingt ab, p folgt aus p + q. Die Spaltensummen im Klartext, W (6, 3, 6) und M (3, 11, 2), stimmen.

## 7. Dateien und Grenzen

Alle in `code/pr-213/`: `Check.lean` (übersetzt mit Lean 4.37.1 gegen `main`, Datei neben `Statement.lean` in `lean/SIRS/TwoVariants/` legen), `total.py` und `total.txt` (Befund 1; braucht `exact.py` aus `pruefungen/code/pr-206/`, Ordner als Argument).
Nicht geprüft: ein Beweis, die geplante Folgerung in Lean, Literatur und Neuheit.
