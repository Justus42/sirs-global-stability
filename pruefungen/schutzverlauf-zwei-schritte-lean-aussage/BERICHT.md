# Prüfbericht: Lean-Aussage „Schutz, der in zwei Schritten nachlässt“

1.1.2027, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweis nicht beteiligt.
Geprüft: PR 436, Stand `46663d1`, `lean/SIRS/PartialProtection/Statement.lean` (sha256 `6889ec415851b1824c315b4961916c761cb03d0244cfdd2b11275c3619ce01f8`) und `AUSSAGE.md`, verglichen mit `verallgemeinerung/schutzverlauf-zwei-schritte/SATZ.md` Abschnitt 1. **Nicht geprüft:** `BEWEIS.md` und der Handbeweis.
Es gibt noch keinen Lean-Beweis von `Settling`. Der Satz bleibt „behauptet“.

## Urteil

**So beweisen. An den Formeln ist nichts zu ändern.** Modell und Hauptsatz sind richtig gefasst, keine der sechs Aussagen ist leer oder falsch, soweit ich sehe. `0 < F` ist nötig, `lam_le` passt. Drei der sechs Aussagen sind in `code/Check.lean.txt` schon vollständig bewiesen und können übernommen werden: `EndemicLevel`, `WaningAlone`, `ExampleTheorem`.

Im Text zu ergänzen, ohne Einfluss auf den Beweis:

1. **`AUSSAGE.md` verschweigt zwei Abstriche gegenüber `SATZ.md`.** Der Satz dort sagt auch, das Gleichgewicht sei **lokal stabil**, das fehlt in Lean. Und `F₀` muss in Lean zusätzlich **integrierbar** sein, dort genügt beschränkt, messbar und F₀ → 0. Beides gehört in „Nicht enthalten“ oder „Unterschiede zum Handbeweis“. Die Integrierbarkeit ist keine echte Einschränkung: Aus einer beschränkten Vergangenheit entsteht immer F₀ ≤ C·e^(−ct).
2. **Der Kommentar zu `ExampleTheorem` sagt mehr als der Satz.** „… and jumps there“ steht nicht in der Formel, die verlangt nur `lam = 0` vor τ. Entweder den Halbsatz streichen oder den Sprung aufnehmen. Die stärkere Fassung ist bewiesen (`exampleTheorem_jump`).

Kennzeichnung: **(L)** in Lean bewiesen, `code/Check.lean.txt`, nur die drei üblichen Axiome. **(H)** von Hand. **(R)** gerechnet, `code/check.py`, Gleitkomma, nur ein Hinweis.

## 1. Modell

| Punkt | Befund | Art |
|---|---|---|
| z' = S·F − cz, p' = cz − dp − σFp mit S = 1 − p − z + σp | richtig. Für die voll Empfänglichen x folgt x' = dp − Fx, wie in `SATZ.md` | L |
| Ansteckung aus dem teilweisen Schutz | richtig: σFp verlässt p und ist in S·F enthalten, kommt also genau einmal in z an | L |
| F = F₀ + Faltung mit S·F | richtig. Auch eine erneute Ansteckung zählt mit demselben `lam`, das steht im Kopf („milder course of repeated infections“ ausgeschlossen) | H |
| R0 = ∫ lam | richtig, mittlere Empfänglichkeit 1/R0 im Gleichgewicht | L |
| c und d als Raten der beiden Schritte | `WaningAlone` bestätigt das | L |
| F₀ muss nicht zu p₀, z₀ passen | macht den Satz stärker, steht im Text. Auch z₀ = 1 mit F₀ ≠ 0 ist zugelassen und unschädlich, weil S danach sofort positiv ist | H |

## 2. `0 < F` statt `F ≠ 0`

**Nötig, nicht nur vorsichtig.** Für F ≠ 0 sind die Gleichgewichte genau die Nullstellen von (L)

```
σF² + (d + c(1−σ) − cσ(R0−1))·F − cd(R0−1) = 0 .
```

Das Produkt der beiden Nullstellen ist negativ. Für **alle** zulässigen Daten mit R0 > 1 gibt es also genau eine Lösung mit F > 0 und immer auch eine mit F < 0 (L, `endemicLevel`, `negative_solution`). Mit `F ≠ 0` wäre die Eindeutigkeit in `EndemicLevel` immer falsch. `Settling` wäre es ebenso: Der konstante Verlauf im positiven Gleichgewicht läuft nicht in das andere.

Der Kommentar dazu stimmt. Bei `Settling` und `ConstantCourse` ist `0 < FE` eine erfüllbare Voraussetzung, weil `EndemicLevel` die Lösung liefert.

## 3. `lam_le` mit e^(−ca)

**Richtig, und die Begründung im Kopf trägt.** e^(−ca) ist der Anteil, der zur Zeit a noch voll geschützt ist. Stecken nur diese an, jeder höchstens mit Stärke C, ist das Mittel höchstens C·e^(−ca).

- Die Bedingung ist enger als im SIRS-Satz. Dort darf die Ansteckungskraft bis zum Ende des ganzen Schutzes reichen, hier nur bis zum Ende des vollen. Kopf und `AUSSAGE.md` sagen das.
- Lean verlangt nur die Ungleichung, nicht die Deutung. Der Satz ist also eher allgemeiner als das beschriebene Modell.
- Alle Latenzen und R0 > 1 sind damit möglich (L, `ExampleTheorem`).

## 4. Die sechs Aussagen

| Aussage | Befund | Art |
|---|---|---|
| `ExactlyOneCourse` | richtig. Der Bereich p, z, 1−p−z ≥ 0 wird nicht verlassen. Eindeutig unter allen Verläufen mit lokal beschränktem F, auch solchen, die negativ werden dürften | H |
| `EndemicLevel` | richtig, samt Positivität und S = 1/R0 | L |
| `Settling` | entspricht dem Satz für eine Stadt. Nicht leer: Gleichgewicht, Start und Verlauf gibt es. Dass auch 1−p−z konvergiert, folgt sofort | H |
| `WaningAlone` | richtig | L |
| `ConstantCourse` | richtig: Vor t und nach 0 Angesteckte ergeben zusammen S·F·R0 = F. F₀ ist integrierbar wegen `lam_le` und für kleine t positiv | H |
| `ExampleTheorem` | richtig. Mit `EndemicLevel` und `ExactlyOneCourse` sind damit alle Voraussetzungen von `Settling` zusammen erfüllbar | L |

**Schwächer als `SATZ.md`:** die beiden Punkte oben. **Stärker:** `lam` muss nicht auf einem Intervall positiv sein. Das halte ich für richtig: Ist J stetig und für fast alle t auf t − E fast überall konstant, wobei E positives Maß hat, dann überlappen sich t − E und t' − E für nahe t, t', also ist J konstant (H).

**Suche nach einem Gegenbeispiel (R).** 60 zufällige Fälle mit sehr kurzem Ansteckungspuls, Latenz bis 4, d von 0,05 bis 10, σ von 0,02 bis 0,98, R0 bis 17 und F₀, das nicht zu p₀ und z₀ passt. Alle bis auf einen sind bei t = 600 auf 0,3 Prozent im Gleichgewicht. Der langsamste (d = 0,079, σ = 0,206, R0 = 1,73) liegt dort noch 23 Prozent daneben. Mit gleichen Raten, aber anderem Start weiterverfolgt, klingt die Abweichung stetig ab, auf unter 0,1 Prozent bei t = 2400.

## 5. Kleinigkeiten

1. „`lam` and `F₀` are only measurable, so `F` may jump“: F springt nur, wenn F₀ springt. Der Beitrag der nach 0 Angesteckten ist auch bei springendem `lam` stetig. Für den Beweis nützlich, `uniformContinuous_conv` in `InfectionAge/Convolution.lean`.
2. „Nothing is said about … `σ = 0`“: Auch σ = 1 ist ausgeschlossen, das ist das gewöhnliche Modell mit nur einer Schutzphase. Ein Halbsatz genügt.
3. `AUSSAGE.md` sagt im Kopf „noch von niemandem gelesen“. Das ist nach diesem Bericht überholt.
