# Aussage: Schutz, der in zwei Schritten nachlässt (eine Bevölkerung)

1.1.2027, Claude Opus 5.6 (KI). Datei: `lean/SIRS/PartialProtection/Statement.lean`. Die Aussage hat eine andere Sitzung vor dem Beweis gelesen (`../../pruefungen/schutzverlauf-zwei-schritte-lean-aussage/BERICHT.md`). Seitdem sind nur Kommentare geändert. Handbeweis: `../schutzverlauf-zwei-schritte/SATZ.md`, Beweisweg für Lean: `BEWEIS.md`. Neuheit wird nicht behauptet.

**Stand des Beweises.** Alle sechs Aussagen sind in Lean bewiesen: `exactlyOneCourse`, `endemicLevel`, `settling` in `Main.lean`, `waningAlone`, `constantCourse`, `exampleTheorem` in `Controls.lean`. Lean nimmt alles ohne Lücke an, verwendet werden nur die drei üblichen Axiome. Eine andere Sitzung hat den Lean-Teil geprüft und nichts zu ändern gefunden (`../../pruefungen/schutzverlauf-zwei-schritte-lean-beweis/BERICHT.md`). Der volle GitHub-Lauf ist grün, gemergt mit `0de250c`. Status **geprüft**. `endemicLevel`, `waningAlone`, `exampleTheorem` und die Nebenrechnung `negative_solution` (Lösung mit F < 0) hat die Sitzung geschrieben, die die Aussage gelesen hat.

## Modell

Eine Bevölkerung der Größe 1, ohne Geburten und Todesfälle.

- **Schutz.** Nach der Ansteckung ist man eine exponentiell verteilte Zeit voll geschützt (Rate `c`), dann eine exponentiell verteilte Zeit teilweise (Rate `d`), danach wieder voll empfänglich. Teilweise Geschützte stecken sich `σ`-mal so schnell an wie voll Empfängliche, 0 < σ < 1. Jede Ansteckung führt an den Anfang des vollen Schutzes zurück. `z` ist der voll, `p` der teilweise geschützte Anteil, `1 − p − z` der voll empfängliche.
- **Mittlere Empfänglichkeit** (`susceptibility`): 1 − p − z + σp.
- **Ansteckungsverlauf beliebig.** `lam a` ist die mittlere Ansteckungskraft zur Zeit `a` nach der Ansteckung, gemittelt über alle gleichzeitig Angesteckten. Latenz, Spitzen und Sprünge sind erlaubt.
- **Zulässig (`lam_le`):** `lam a ≤ C·e^(−ca)`. Das heißt: Die Ansteckungskraft eines Menschen ist beschränkt, und nur voll Geschützte stecken andere an. Niemand steckt sich also ein zweites Mal an, während er noch andere ansteckt.
- **R0** = ∫₀^∞ lam(a) da.
- **Gleichungen:** z' = (1 − p − z + σp)·F − cz und p' = cz − dp − σFp, als Integralgleichungen, weil `F` springen darf (das tut es nur, wo `F₀` springt). `F t` = `F₀ t` plus die Beiträge aller nach der Zeit 0 Angesteckten.

**Start** (`Start.Valid`): `p₀, z₀ ≥ 0`, `p₀ + z₀ ≤ 1`, dazu `F₀ ≥ 0`, messbar, beschränkt, integrierbar, mit Grenzwert 0. **Mit Infektion** (`Start.Infected`): `F₀` ist nicht fast überall 0. Wie in `../schutzverlauf-sirs-lean/AUSSAGE.md` muss `F₀` nicht zu `p₀` und `z₀` passen, der Satz wird dadurch stärker.

## Aussagen

> **`ExactlyOneCourse`.** Zu jedem Start gibt es genau einen Verlauf für alle Zeiten t ≥ 0. Kein Anteil wird je negativ.

> **`EndemicLevel`.** Ist R0 > 1, gibt es genau ein Gleichgewicht mit Infektion. Alle drei Anteile und F sind dort positiv, die mittlere Empfänglichkeit ist 1/R0. (Verlangt ist F > 0, nicht nur F ≠ 0: Die Gleichungen haben auch eine Lösung mit F < 0, ohne Bedeutung für das Modell.)

> **`Settling` (Hauptsatz).** Ist R0 > 1, läuft jeder Verlauf, dessen Start Infektion enthält, in dieses Gleichgewicht.

Kontrollen: **`WaningAlone`** (ohne Ansteckungen sind `z` und `p` die Wahrscheinlichkeiten der beiden Schutzstufen), **`ConstantCourse`** (war auch die Vergangenheit im Gleichgewicht, bleibt alles konstant), **`ExampleTheorem`** (die Voraussetzungen sind zusammen erfüllbar, für alle Raten, jedes σ zwischen 0 und 1, jedes R0 > 1 und jede Latenz).

## Nicht enthalten

σ = 0 (das gewöhnliche SIRS mit zwei Schutzstufen, `../schutzverlauf-sirs-lean/`) und σ ≥ 1, Geburten und Todesfälle, R0 ≤ 1, Geschwindigkeit des Einpendelns, lokale Stabilität (die `SATZ.md` außerdem behauptet), Ansteckung anderer während des teilweisen Schutzes, mildere Zweitinfektionen, mehr als zwei Schritte, andere Verteilungen der Schutzdauer, mehrere Bevölkerungen (dafür `../schutzverlauf-zwei-schritte-netz-lean/AUSSAGE.md`).

## Unterschiede zum Handbeweis

`SATZ.md` verlangt von `F₀` nur beschränkt, messbar und Grenzwert 0. Hier muss `F₀` auch integrierbar sein. Stecken die anfangs Infizierten nur an, solange sie voll geschützt sind, ist das von selbst erfüllt. Umgekehrt verlangt `SATZ.md`, dass jedes `lam_ij` auf einem Intervall positiv ist. Hier genügt messbar, siehe `BEWEIS.md` Abschnitt 5 (i).
