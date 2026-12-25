# Beide Varianten bleiben, wie es in Lean steht

Stand 24.12.2026, Claude Opus 5.6 (KI). **Status: behauptet.** Lean nimmt den Beweis im Container an, ohne Lücke und nur mit den drei üblichen Axiomen. Eine andere Sitzung hat die Aussage vorab gelesen. Die Befunde betrafen den Text und eine Lücke im Handbeweis, die in Lean geschlossen ist (Abschnitt 4). Auch der Beweis ist von einer anderen Sitzung gelesen, ohne Befund an Beweis und Lean-Aussage (`pruefungen/pr-230.md`). Die GitHub-Prüfungen stehen noch aus. Den gültigen Status führt `STATUS.md`. Kein Mathematiker hat das gelesen. Zur Neuheit wird nichts behauptet. Chen und Wu 2026 (10.1007/s00285-026-02397-z) enthält ein Gegenstück für zwei Orte mit lebenslanger Immunität, siehe [Vergleich](../../literatur/2026-12-25_chen-wu-volltext.md).

Grundlage: Sätze 1 und 2 in `../zwei-varianten-beide-bleiben/HERLEITUNGEN.md`, gegengelesen in `pruefungen/pr-218.md`.

## 1. Was bewiesen ist

Aussagen: `PersistenceStatement` und `ThreeCityPersistence` in `lean/SIRS/TwoVariants/PersistenceStatement.lean`. Beweise: `persistenceTheorem` und `threeCityPersistence` in `Persistence.lean` im selben Ordner. Das Modell ist das aus `../zwei-varianten-lean/BEWEIS.md`, Abschnitt 1.

**Voraussetzungen.** Beliebig viele Städte. Alle Ansteckungsraten sind ≥ 0, und für jede Variante kann jede Stadt jede über Umwege anstecken. Alle Genesungsraten und alle Raten des Immunitätsverlusts sind > 0. Alle Raten dürfen je Stadt und je Variante verschieden sein. Jede Variante hat für sich allein R0 > 1.

> **`persistenceTheorem`.**
> 1. Zu jedem zulässigen Start gibt es für alle t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
> 2. Es gibt genau ein Gleichgewicht e1 nur mit Variante 1. Jeder zulässige Verlauf, der mit Variante 1 und ohne Infizierte mit Variante 2 startet, läuft dorthin. Unter den Zuständen ohne Infizierte mit Variante 2 ist e1 stabil. Am Anfang dürfen noch Menschen von früher gegen Variante 2 immun sein. Ebenso e2 mit vertauschten Rollen.
> 3. Ist die Eindringzahl einer Variante im Gleichgewicht der anderen größer als 1, dann kann sie dort eindringen.
> 4. **Kann jede Variante in das Gleichgewicht der anderen eindringen, dann bleiben beide:** Es gibt eine Zahl η > 0, die von den Raten abhängt, aber nicht vom Verlauf. Zu jedem zulässigen Verlauf, bei dem am Anfang für jede Variante in mindestens einer Stadt jemand infiziert ist (Immune allein zählen nicht), gibt es eine Zeit T, ab der in jeder Stadt alle fünf Anteile (Empfängliche, Infizierte mit 1 und mit 2, Immune nach 1 und nach 2) mindestens η sind.
>
> **`threeCityPersistence`.** Im Drei-Städte-Beispiel bleiben beide Varianten in diesem Sinn, ohne weitere Voraussetzung.

Bei einer einzigen Stadt sagt Punkt 4 nichts, denn dort ist das Produkt der beiden Eindringzahlen 1 (von Hand gerechnet, nicht in Lean).

„Eindringen“ ist wie bisher definiert (`Invades₁`, `Invades₂`): Solange der Verlauf nahe am Gleichgewicht ist, wächst die gewichtete Zahl der Infizierten mindestens exponentiell.

## 2. Was nicht enthalten ist

- **Keine Zahl für η.** Die Schranke kann winzig sein. In einem gerechneten Netz fällt eine Variante in jeder Welle auf etwa 10⁻²⁹. In Wirklichkeit wäre sie dann ausgestorben, denn das Modell rechnet mit Anteilen, nicht mit einzelnen Menschen.
- T hängt vom Start ab und ist nicht beziffert.
- Ob Verläufe sich einpendeln oder schwanken. Die regelmäßige Welle im Beispiel ist weiter **nur simuliert**.
- Das gemeinsame Gleichgewicht im allgemeinen Netz (Satz 3 des Handbeweises) und die Umkehrung (Eindringzahl unter 1). Beide sind nur Handbeweise.

## 3. Deckt der Hauptsatz für eine Variante die Raten ab?

Ja. `thresholdBehaviour` (`SIRS/Threshold/Main.lean`) verlangt genau die Voraussetzungen oben. Der bisherige Übergang vom Modell mit zwei Varianten dorthin (`settlesAlone₁` in `Alone.lean`) setzte aber voraus, dass beide Immunitäten gleich lange halten. `settlesAlone₁_of_valid` in `AloneResidual.lean` kommt ohne diese Annahme aus.

## 4. Weg des Beweises

| Datei in `lean/SIRS/TwoVariants/` | Inhalt |
|---|---|
| `PersistenceStatement` | die beiden Aussagen |
| `Semiflow` | allgemein, ohne Modell: Kriterium für Dauer, Übertragung der Stabilität, Konvergenz |
| `Presence` | jede Variante erreicht sofort jede Stadt; Eindringzahl > 1 reicht zum Eindringen; eine Variante bleibt, wenn sie überall am Rand eindringen kann |
| `AloneResidual` | eine Variante allein, auch bei verschieden langer Immunität |
| `Persistence` | Zusammensetzen, Beispiel |

- **Kriterium für Dauer** (`Semiflow.persist`). Eine Größe h ≥ 0 falle höchstens exponentiell. Verdoppelt sie sich nahe jedem Zustand mit h = 0 innerhalb einer gewissen Zeit, dann bleibt sie auf Dauer über einer festen Schranke. Das ist Lemma 5 des Handbeweises.
- **Einfacher als der Handbeweis:** Dort wird die linearisierte Gleichung für die seltene Variante gebraucht. Hier genügen echte Verläufe. Startet einer nahe an einem Randzustand s, dann bleibt er eine Zeit lang nahe am Verlauf von s, also irgendwann nahe am Gleichgewicht, und dort greift die Definition von „eindringen“.
- **Restimmunität.** Ohne Infizierte mit Variante 2 klingt q ab. Die Stabilität von e1 überträgt sich, weil der Abstand zu q = 0 nie wächst (`stable_of_retract`). Der Handbeweis zeigt bei verschieden langer Immunität nur die Konvergenz, die Stabilität ist hier ergänzt. Die Konvergenz folgt, weil Variante 1 im Grenzzustand nicht verschwindet.
- **Gewichte zum Eindringen** (`exists_left_vector`). Sie kommen aus dem Gleichgewicht mit Infektion und dem vorhandenen Satz `exists_balancing_weights`, ohne den Satz von Perron und Frobenius.

## 5. Was der nächste Schritt in Lean kosten würde (Schätzung, nicht erprobt)

Gemeint ist Satz 4 für das Drei-Städte-Beispiel: Fast jeder Start schwankt für immer, mit einer Mindestgröße.

| Teil | Stand | geschätzte Zeilen |
|---|---|---|
| Ungleichung für die Differenz zweier Verläufe nahe am Gleichgewicht | Die quadratische Form steht in `Instability.lean` (`linear_part`), mit etwas Spielraum. Neu wäre die Fassung für zwei Verläufe | 150 bis 250 |
| Die Starts, die nahe am Gleichgewicht bleiben, haben Volumen null | Mathlib hat dafür `addHaar_eq_zero_of_disjoint_translates` | 50 bis 100 |
| Ebenso die Starts, die erst später dort landen | Der Fluss muss rückwärts Lipschitz-stetig sein, dann gibt es fertige Sätze über Bilder von Nullmengen | 100 bis 250 |
| Mindestgröße der Schwankung (Grenzübergang für ganze Verläufe) | Werkzeuge in `Semiflow` vorhanden, der Rest ist neu | 200 bis 350 |

Zusammen rund 500 bis 950 Zeilen. Zum Vergleich: Die neuen Dateien hier haben rund 1.100. Ohne Mindestgröße, also nur „fast kein Start pendelt sich ein“, fällt der letzte Teil weitgehend weg. Der Satz für beliebige Netze braucht zusätzlich die quadratische Form aus einem Eigenwert mit positivem Realteil, das ist nicht mitgeschätzt. Die regelmäßige Welle bliebe auch danach Simulation.

## 6. Wo ein Prüfer zuerst hinsehen sollte

1. `BothPersist`: η steht vor dem Verlauf, T danach.
2. Punkt 4 setzt `Invades₁` und `Invades₂` voraus. Trägt die Definition, und schließt Punkt 3 die Lücke zur üblichen Eindringzahl?
3. `#print axioms` für beide Sätze: nur `propext`, `Classical.choice`, `Quot.sound`.
4. Geht dieser Text irgendwo über die Lean-Aussage hinaus?
