# Prüfbericht: Lean-Aussage „SIRS mit beliebigem Ansteckungsverlauf, eine Bevölkerung“

27.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Handbeweis nicht beteiligt.
Geprüfter Commit: **`494d717`** (Zweig `claude/project-thread-b9mhpz`), `lean/SIRS/InfectionAge/Statement.lean` (sha256 beginnt mit `989d6fd5`) und `verallgemeinerung/schutzverlauf-sirs-lean/AUSSAGE.md` (`24c6f9ac`). Reihenfolge: zuerst nur die Lean-Datei, dann `AUSSAGE.md`, zuletzt `verallgemeinerung/schutzverlauf-sirs/SATZ.md` und `verallgemeinerung/schutzverlauf-klasse/SATZ.md`, Abschnitte 1 bis 6.
Es gibt noch keinen Lean-Beweis. Die Aussage bleibt „behauptet“.

## Urteil

**So beweisen. Am Lean-Code ist nichts zu ändern.** Modell, R0, Gleichgewicht und Startbedingungen sind richtig gefasst, und Lean sagt, was `AUSSAGE.md` sagt. Einen Randfall, in dem die Aussage falsch oder aus banalem Grund wahr wäre, habe ich nicht gefunden.

Zwei Dinge sollte der Verfasser vorher wissen:

1. **Der Handbeweis deckt die Lean-Aussage an zwei Stellen nicht wörtlich** (Abschnitt 4). Beide Lücken lassen sich nach meiner Rechnung schließen.
2. **`F₀` lässt mehr Starts zu, als das Modell hat** (Abschnitt 3). Das macht den Satz stärker. Ein Satz dazu gehört in die Texte.

Kennzeichnung: **(L)** in Lean bewiesen, `code/PrueferCheck.lean.txt`, nur die drei üblichen Axiome. **(H)** selbst von Hand nachgerechnet. **(R)** selbst gerechnet, `code/sim.py`, ohne Fehlerschranken, nur ein Hinweis. **(G)** nur gelesen. Zeilen beziehen sich auf die Namen in `Statement.lean`.

## 1. Was die Lean-Datei sagt, in eigenen Worten

Eine Bevölkerung der Größe 1. Wer sich ansteckt, ist zuerst eine exponentiell verteilte Zeit mit Rate c, dann eine zweite mit Rate d geschützt, danach sofort wieder voll empfänglich. Alle sterben mit derselben Rate m ≥ 0 und werden durch empfängliche Neugeborene ersetzt. Wie ansteckend jemand a Zeiteinheiten nach der Ansteckung im Mittel ist, gibt eine fast beliebige Funktion `lam` an. Sie muss nur messbar, nicht negativ und durch ein Vielfaches der Wahrscheinlichkeit beschränkt sein, noch geschützt zu sein.

Zu jedem Start (Anteile in den beiden Abschnitten und künftige Ansteckungskraft `F₀` der früher Angesteckten) gibt es genau einen Verlauf für alle Zeiten, und kein Anteil wird negativ. Ist R0 > 1, gibt es genau ein Gleichgewicht mit Infektion. Jeder Verlauf, dessen `F₀` nicht fast überall null ist, läuft dorthin: beide Anteile, die Empfänglichen und die Ansteckungskraft. Vier weitere Aussagen sind Kontrollen der Definitionen.

## 2. Modell, R0, Gleichgewicht (Frage 1)

| Fundstelle | Befund | Art |
|---|---|---|
| `IsCourse.y_eq`, `z_eq` | richtig. Mit S = 1 − y − z folgt S' = −S·F + m(y+z) + d·z, die Neugeborenen und der Schutzverlust stehen richtig | H |
| `IsCourse.F_eq`, `kernel` | richtig. Tote zählen über e^(−ma) nicht mehr mit, und `lam` ist das Mittel unter den Lebenden | H |
| `stillProtected` | richtig, beginnt bei 1 | H, L (Startwert) |
| `Valid.lam_le` | bedeutet genau: Wer geschützt ist, hat eine beschränkte Ansteckungskraft, alle anderen keine. Beide Richtungen gelten | L, `lam_le_iff` |
| gewöhnliches SIRS | enthalten: `lam a = β·e^(−ca)` ist zulässig. y sind dann die Infizierten, z die Immunen | L, `classical_valid`, Deutung H |
| `R0` | richtig und immer endlich, weil `stillProtected` exponentiell abfällt. Der Lean-Ersatzwert 0 für nicht existierende Integrale kommt nicht vor | H |
| `duration` | richtig, 1/(c+m) + c/((c+m)(d+m)) | H |
| `IsEquilibrium`, `EndemicLevel` | richtig. **`EndemicLevel` ist schon vollständig bewiesen und darf übernommen werden** | L, `endemicLevel` |
| `ProtectedFraction`, `ConstantCourse`, `MeanDuration` | wahr | H |

**Messbarkeit.** `lam` und `F₀` sind nur messbar. Das reicht für alle Integrale, weil beide beschränkt sind. `F` ist durch `F_eq` an jeder Zeit t ≥ 0 festgelegt, nicht nur an fast jeder. Deshalb ist die Eindeutigkeit von `F` an jeder Stelle richtig, und auch `F → endemicF` stimmt punktweise. Die Faltung ist stetig, und `F₀` geht überall gegen 0. (H)

**`F_bounded` schließt keinen Verlauf aus.** Bei beschränktem `lam` und `F₀` und S zwischen 0 und 1 ist jedes integrierbare F von selbst beschränkt. (H)

**Sterberate m = 0 und m > 0** laufen mit denselben Formeln. Bei m = 0 wird nirgends durch m geteilt. (H)

## 3. Start und `F₀` (Fragen 3 und 4)

- **Kein echter Start fehlt.** Wer im ersten Abschnitt ist, ist nach der Zeit t höchstens mit Wahrscheinlichkeit P(t) = `stillProtected t` noch geschützt, wer im zweiten ist, mit e^(−dt). Ist C die größte Ansteckungskraft eines Menschen, dann gilt F₀(t) ≤ C·e^(−mt)·(y₀·P(t) + z₀·e^(−dt)). Also ist `F₀` beschränkt, integrierbar und geht gegen 0, auch bei beliebiger Vorgeschichte. (H)
- **Es sind mehr Starts erlaubt, als es im Modell gibt.** Zulässig ist zum Beispiel y₀ = z₀ = 0 mit `F₀` > 0: Niemand war infiziert, und trotzdem kommt Ansteckung (L, `outside_start`). Erlaubt ist auch ein `F₀`, das langsamer abfällt als jeder Schutz. Das entspricht einem vorübergehenden Eintrag von außen. Der Satz wird dadurch stärker, und er bleibt nach meiner Überlegung richtig, weil im Beweis nur zählt, dass `F₀` verschwindet (H, R).
- **`Infected` ist richtig gewählt.** Ist `F₀` fast überall 0, steckt sich nie jemand an. Sind anfangs alle geschützt (y₀ + z₀ = 1), wird sofort wieder jemand empfänglich, und ein später Beitrag von `F₀` genügt. (H, R)
- **Voraussetzungen vereinbar.** `ExampleTheorem` ist wahr, mit lam = K·P ab der Zeit τ. Es zeigt zu allen Raten und jedem R0 > 1 ein zulässiges Beispiel. (H)
- **Nicht banal wahr.** Mit 20 gleichen Schutzabschnitten statt zwei liefert dieselbe Rechnung bei passendem Ansteckungsgipfel eine dauerhafte Welle, mit zwei Abschnitten läuft derselbe Fall ins Gleichgewicht. Acht weitere Fälle, auch mit schmalen Gipfeln, R0 = 1,1 und 15 und den beiden ungewöhnlichen Starts oben, laufen ein. Die Restabweichung unter 0,3 Prozent ist mit dem Zeitschritt vereinbar. (R)

## 4. Vergleich mit `AUSSAGE.md` und Handbeweis (Frage 2)

`AUSSAGE.md` und Lean sagen dasselbe. Existenz, Eindeutigkeit und Einpendeln für jeden Start mit Infektion stehen da, nichts davon ist zu stark.

**Der Handbeweis ist an zwei Stellen enger als die Lean-Aussage:**

1. **Ansteckungsverlauf auf einem Intervall positiv.** `schutzverlauf-klasse/SATZ.md`, Abschnitt 4, und `schutzverlauf-sirs/SATZ.md`, Abschnitt 6, Voraussetzung 3, verlangen das. Lean verlangt nur Messbarkeit, `lam` darf also auf einer Menge ohne jedes Intervall positiv sein. In `AUSSAGE.md` steht nur, dass beschränkte Variation entfällt. *Schließen lässt sich das so (H):* Ist A die Menge mit `lam` > 0, dann hat A bei R0 > 0 positives Maß. Die Faltung der Anzeigefunktion von A mit sich selbst ist stetig und nicht null, also enthält A + A ein Intervall. Im Schritt (ii) genügt es dann, zwei Ansteckungen auf einmal zu betrachten.
2. **Alle anfangs geschützt bei m = 0.** Folgerung 2 verlangt S(0) > 0, und Folgerung 3 begründet S(0) = 0 nur für Sterberaten über 0. *Schließen lässt sich das so (H):* Bei y₀ + z₀ = 1 ist z(t) > 0 für alle t > 0, und aus S' ≥ −F·S + d·z folgt S(t) > 0 für alle t > 0.

Zum übrigen Beweis: Die Bedingung (C) habe ich für zwei Abschnitte mit Sterberate selbst nachgerechnet. Die Funktion in (1) ist dort (z + c + d + m)/(m·z + (c+m)(d+m)), ihre Ableitung hat das Vorzeichen von c·d > 0, sie ist also eine Bernstein-Funktion (H). Lemma 1 bis auf Schritt (ii), Lemma 2 und der Schluss auf alle Verläufe sind **nur gelesen** (G). Das Urteil „so beweisen“ gilt der Aussage und ersetzt keine Prüfung des Handbeweises.

## 5. Empfohlene Textergänzungen, nicht nötig für den Beweisbeginn

1. **Dateikopf und `AUSSAGE.md`, Start:** „`F₀` darf auch von außen kommen. Zugelassen sind mehr Starts, als eine Vorgeschichte im Modell erzeugen kann, zum Beispiel y₀ = z₀ = 0 mit F₀ > 0.“
2. **`AUSSAGE.md`, Unterschiede zum Handbeweis:** die beiden Punkte aus Abschnitt 4.
3. **`AUSSAGE.md`, Nicht enthalten:** lebenslanger Schutz mit Geburten (d = 0, m > 0). Der Handbeweis enthält ihn, Lean verlangt d > 0.
4. **Kommentar zu `ExampleTheorem`:** „jumps there“ streichen. Die Aussage verlangt nur, dass `lam` bis τ null ist, keinen Sprung.
