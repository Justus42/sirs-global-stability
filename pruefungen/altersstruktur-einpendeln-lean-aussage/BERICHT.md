# Prüfbericht: Lean-Aussage „SIRS mit Altersstruktur, jeder Verlauf pendelt sich ein“

25.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweis nicht beteiligt.
Gegenstand: `../aussage-einpendeln/ConvergenceStatement.lean` (sha256 beginnt mit `b1b54ea6`) und `AUSSAGE.md` (`59c94d75`), auf Pull Request 273 (Stand `1b4dbfc`). Verglichen mit `verallgemeinerung/altersstruktur-eindeutig/BEWEIS.md` auf `main` (`65b7e20`), Satz A und Zusatz, und mit dem Verlags-PDF von Okuwa, Inaba, Kuniya 2019 (Abschnitt 2, Annahme 3.3, Abschnitt 5 bis Theorem 5.5).
Geprüft ist nur die Aussage. `ConvergenceTheorem` bleibt „behauptet“.

**Stand nach der zweiten Fassung: bestanden, keine nötige Änderung offen.** Siehe „Nachtrag: zweite Fassung“ am Ende. Alles bis dorthin betrifft die erste Fassung.

## Urteil (erste Fassung)

**Noch nicht bestanden, eine nötige Änderung (N1).** Der Begriff „Verlauf“ verlangt zu jeder Zeit t > 0 Stetigkeit im Alter. Damit fallen die meisten Startzustände der Arbeit heraus, auch einfache wie „in jedem Alter ist 1 % infiziert“. Weder der Klartext noch der Kommentar in der Datei sagt das.
Alles andere ist in Ordnung: Die Datei baut, Aussterben und gleichmäßige Konvergenz sind richtig gefasst, die Aussage ist weder leer noch trivial. Einen Fehler, der sie falsch macht, habe ich nicht gefunden.

## Nötige Änderung

**N1. `IsSolutionAE.continuous` schließt übliche Verläufe aus.**
- *Was die Arbeit zulässt.* Zustandsraum ist C in (2.9): alle integrierbaren Anteile i, r ≥ 0 mit i + r ≤ 1. Proposition 2.2 gibt zu jedem solchen Start genau eine „mild solution“. Stetigkeit im Alter wird nicht verlangt.
- *Was Lean zulässt.* Nur Starts, bei denen die Anteile i und r stetig im Alter sind und bei Alter 0 mit 0 beginnen. Sonst springt der Verlauf zur Zeit t beim Alter a = t, also zwischen den zuletzt vor und den zuerst nach Beginn Geborenen. Nach der Zeit ω ist der Sprung herausgewachsen.
- *In Lean bewiesen* (`excluded` in `code/PrueferCheck.lean`): Mit den Raten aus `ExampleTheorem` gibt es zum Start „in jedem Alter ist die Hälfte immun, niemand infiziert“ Funktionen S, I, R, die jede Forderung außer der Stetigkeit erfüllen, messbar sind und trotzdem kein `IsSolutionAE` sind. Mit Infizierten ist es genauso (Überlegung). In der Rechnung springt der Anteil beim Start „alle infiziert“ zur Zeit 1 um rund 0,15.
- *Folge.* Die Lean-Aussage ist schwächer als Satz A Punkt 2 mit Zusatz, der für jeden Start gilt. Der Verweis auf Proposition 2.2 im Klartext und im Dateikopf passt nicht, denn deren Lösungen sind im Allgemeinen keine `IsSolutionAE`.

Abhilfe, bevorzugt (a):
- (a) Für t > 0 nur Messbarkeit im Alter verlangen (zum Beispiel `AEMeasurable` auf (0, ω) für S, I, R), Stetigkeit auf [0, ω] erst für t ≥ ω oder gar nicht. Ab ω folgt sie aus den übrigen Forderungen, weil dann alle Lebenden nach Beginn geboren sind (Überlegung, vergleiche (5.23) der Arbeit). Ganz ohne Messbarkeit ginge es nicht, sonst setzt Lean das Integral in der Ansteckungskraft auf 0. Mit „stetig für t ≥ ω“ bleibt `isEquilibriumAE_iff` ohne `Valid` richtig. Ohne jede Stetigkeitsforderung bräuchte es `Valid`.
- (b) Oder die Einschränkung in Klartext und Dateikopf nennen und den Verweis auf Proposition 2.2 einschränken. Dann bleibt der Satz schwächer als der Handbeweis.

Dass die Aussage unter (a) wahr bleibt, ist zu erwarten: J(t) ist auch ohne Stetigkeit im Alter stetig in t > 0, weil I entlang der Jahrgänge stetig und beschränkt ist und Verschieben in L¹ stetig ist. Ab der Zeit ω sind beide Begriffe gleich.

## Vorschläge

**V1 (dringend empfohlen). Der Fall „ausgestorben“ ist in diesem Modell nur der Fall „es war nie jemand infiziert“.** Annahme 3.3.1 steckt in `Valid`: Die Ältesten stecken Menschen jedes Alters an. Ist zu irgendeiner Zeit t > 0 in irgendeinem Alter unter ω jemand infiziert, dann:
1. Ein Teil dieses Jahrgangs erreicht infiziert das ansteckende Alter (ω − d, ω), denn I fällt höchstens exponentiell.
2. Dann ist J > 0 auf einem Zeitintervall. Wer in dieser Zeit geboren wird, ist empfänglich und wird angesteckt, denn β₁ > 0 in jedem Alter.
3. Diese Jahrgänge werden wieder alt, und J bleibt von da an immer positiv.

Das passt zu Lemma 5.2 und 5.3 der Arbeit und zur Rechnung (`code/check.txt`): Selbst wenn nur 0,1 % der Menschen in den letzten 0,3 Lebensjahren infiziert und alle anderen immun sind, läuft der Verlauf gegen J*.
`DiesOut` ist also richtig, aber schwächer als nötig, und „entweder stirbt die Infektion aus oder …“ klingt, als könnte eine vorhandene Infektion verschwinden. Stärker und klarer wäre: *Ist zu irgendeiner Zeit jemand infiziert, läuft der Verlauf gegen das Gleichgewicht.* Bei Lösung (a) muss „jemand“ heißen: ∫ I(t,a) da > 0, denn ein einzelner infizierter Jahrgang ist eine Nullmenge. Bleibt `DiesOut`, sollte wenigstens der Klartext den Punkt nennen.

**V2.** Der Klartext sagt, es sei nicht enthalten, dass jedes `IsSolution` aus Pull Request 271 ein `IsSolutionAE` ist. Das stimmt, es gilt aber unter `Valid` (Überlegung, nicht formalisiert): Aus der Stetigkeit zu fester Zeit und der gleichmäßigen Änderung entlang der Jahrgänge folgt, dass auch in den endlich vielen Ausnahmealtern und beim Alter 0 kein Jahrgang springt. Ein Lemma wie `IsEquilibrium.ae` würde die Lücke zwischen den beiden Begriffen schließen.

**V3.** Im Klartext ergänzen: Der Anfangszustand kommt in Lean nur als Grenzwert für t → 0 entlang der Jahrgänge vor, und der Satz setzt einen Verlauf voraus, der für alle Zeiten t > 0 existiert. Das Zweite steht dort sinngemäß schon.

## 1. Lean, Klartext und Handbeweis

Baut ohne Fehler und Warnung (Lean 4.37.1). `isEquilibriumAE_iff` benutzt nur `propext`, `Classical.choice`, `Quot.sound`.

| Punkt | Lean | Klartext | Handbeweis |
|---|---|---|---|
| Voraussetzungen | `Valid`, `Separable`, `SlowRecovery`, R0 > 1 | gleich | g ≤ 2w, R0 > 1. `Valid` ist enger, siehe V1 |
| Verlauf | mit Stetigkeit im Alter | **Stetigkeit fehlt (N1)** | jeder Start |
| Gleichgewicht | eines für alle Verläufe (`∃` vor `∀`) | gleich | J*, gleich |
| Fall 1 | I = R = 0 für t ≥ 2ω, alle Alter in [0, ω] | gleich | Zusatz, gleich |
| Fall 2 | S, I, R gleichmäßig auf [0, ω] | gleich | i gleichmäßig, r und s ebenso |
| Größen | Dichten | Dichten | Anteile, S = s·N |

M(t), Geschwindigkeit und R0 ≤ 1 fehlen in Lean, und der Klartext sagt das.

## 2. Der Begriff „Verlauf“ im Übrigen

- **Lebenslinien.** x ↦ S(c+x, x) folgt dem Jahrgang c, seine Ableitung ist (∂t + ∂a)S. Das ist (2.1) in integrierter Form. Gewöhnliche partielle Ableitungen zu verlangen wäre falsch, die gibt es bei sprunghaften Raten nicht.
- **„Für jedes c fast jedes a“** ist richtig herum. Die Ausnahmemenge darf vom Jahrgang abhängen. Eine milde Lösung lässt sich auf jedem Jahrgang so wählen, dass die Gleichung dort gilt.
- **Absolutstetigkeit** schließt Sprünge und Cantor-artiges Wachsen aus, also zusätzliche Ansteckungen ohne Ursache. Verlangt wird sie nur für Alter unter ω und Zeiten über 0. Dort sind alle Raten integrierbar, sie schließt also nichts Echtes aus.
- **Rand.** S(t,0) = B, I(t,0) = R(t,0) = 0 für t > 0. Für c > 0 reicht die Absolutstetigkeit bis zum Alter 0, die Randwerte sind also wirklich angeschlossen.
- **Zu weit?** Nein, sofern die Messbarkeit im Alter gesichert ist (heute durch die Stetigkeit, unter N1 (a) ausdrücklich). Zu jedem Start gibt es höchstens einen Verlauf.
- **Existenz** wird nicht behauptet und steht als „nicht enthalten“ im Klartext. Der Verweis auf Proposition 2.2 ist wegen N1 zu berichtigen.

## 3. Aussterben, Konvergenz, Höchstalter

- `DiesOut` verlangt I = 0 und R = 0 in jedem Alter und ab der festen Zeit 2ω. Wer bei t = ω lebt, ist bei 2ω tot. Das passt zum Zusatz.
- `TendstoUniformlyOn … atTop (Icc 0 ω)` ist die gleichmäßige Konvergenz für t → ∞, für alle drei Größen gegen dieselben S', I', R'.
- Bei a = ω sind alle Dichten 0, weil die Bevölkerungsdichte dort 0 ist und alle drei ≥ 0 sind. Nahe ω ist jede Differenz höchstens N(a), das gegen 0 geht. Gemeint sind Dichten, nicht Anteile. Bei a = ω sagt der Satz deshalb nichts über den Anteil der Infizierten.
- Die beiden Fälle schließen sich aus (`exclusive`, in Lean bewiesen).

## 4. Weder leer noch trivial

In Lean bewiesen (`code/PrueferCheck.lean`, nur die drei üblichen Axiome, Ausgabe in `PrueferCheck.txt`):

| Satz | Inhalt |
|---|---|
| `time_dependent` | Mit den Raten aus `ExampleTheorem` gibt es ein `IsSolutionAE`, das sich mit der Zeit ändert (nachlassende Immunität, niemand infiziert) |
| `not_diesOut` | Jedes Gleichgewicht mit Infektion ist ein `IsSolutionAE` und nicht `DiesOut`. Beide Fälle kommen also vor |
| `Conclusion.unique` | Aus der Folgerung ergibt sich die Eindeutigkeit des Gleichgewichts. Sie ist also stark |
| `slow_needed` | Ohne γ ≤ 2δ ist die Aussage falsch (Gegenbeispiel aus Pull Request 271) |
| `excluded` | siehe N1 |

- Alle Voraussetzungen an die Raten sind zugleich erfüllbar (`example_unique` aus Pull Request 273, R0 ≈ 10).
- *Zeitabhängige Verläufe mit Infektion* gibt es ebenfalls: Zu stetigen Anteilen mit i = r = 0 bei Alter 0 liefert Proposition 2.2 einen, und er ist stetig im Alter. Das ist eine Überlegung, kein Lean.
- *Numerik, nur ein Hinweis* (`code/check.py`): zwei Ratensätze (R0 ≈ 10,03 und 1,17), je fünf Starts. Mit Infizierten endet jeder Verlauf bei J*, ohne Infizierte bleibt J = 0. Die Restabweichung im zweiten Satz (0,0018 und 0,0009) halbiert sich mit der Schrittweite, kommt also vom Gitter.

## 5. Antworten auf die Fragen in AUSSAGE.md

1. **Steht in Lean genau das, was oben steht?** Bis auf N1 ja. Die Stetigkeit im Alter steht in Lean, aber nicht im Klartext, und macht die Aussage schwächer, als er klingt.
2. **Ist `IsSolutionAE` der richtige Begriff?** Er passt zu (2.1), aber nicht zu den Lösungen aus Proposition 2.2. Die Stetigkeit schließt echte Lösungen aus (N1). Die übrigen Forderungen tun das nicht.
3. **Stimmt die Fallunterscheidung?** Ja. Den genannten Sonderfall gibt es hier nicht: Wegen Annahme 3.3.1 steckt jeder infizierte Jahrgang später noch jemanden an (V1). Die Fassung ist richtig, aber schwächer als möglich.
4. **Sind die auf 0 gesetzten Integrale und Ableitungen unschädlich?** Ja.
   - `HasDerivAt` verlangt, dass die Ableitung existiert. Der Ersatzwert 0 kommt nicht vor.
   - Ansteckungskraft und Geburten: beschränkte messbare Rate mal beschränkte messbare Dichte, also integrierbar. Unter N1 (a) gilt das nur, wenn die Messbarkeit dasteht.
   - a = 0: β ist dort beliebig, die Gleichungen gelten aber nur auf (0, ω).
   - a = ω: Die Gleichungen reichen bis unter ω, dort ist μ integrierbar. Bei ω selbst legt `total` alle Werte auf 0 fest.
   - t nahe 0: Alle Forderungen beginnen bei t > 0. Für c ≤ 0 existiert der Grenzwert bei t → 0, weil die Raten dort integrierbar sind.

## Nachtrag: zweite Fassung

Gegenstand: `../aussage-einpendeln/fassung-2/ConvergenceStatement.lean` (sha256 beginnt mit `2f2eded4`) und `AUSSAGE.md` (`ea2fc774`). Nur die Aussage ist gelesen, nicht der Beweis.

**Urteil: Bestanden. Keine nötige Änderung.** Die Datei baut ohne Fehler und Warnung. Lean und Klartext sagen dasselbe, und es ist mehr als in der ersten Fassung.

**N1 ist erledigt.** Für t > 0 wird nur Messbarkeit im Alter verlangt, Stetigkeit auf [0, ω] erst für t ≥ ω. Der Start „in jedem Alter ist die Hälfte immun“, der vorher herausfiel, ist jetzt ein `IsSolutionAE`, obwohl er zur Zeit 1 springt (`admitted`, in Lean bewiesen). Die Stetigkeit ab t = ω schließt nichts aus, sie folgt aus dem Übrigen (Überlegung). Damit passt der Begriff zu den Lösungen aus Proposition 2.2, wenn man sie entlang jedes Jahrgangs passend auf Nullmengen festlegt. `isEquilibriumAE_iff` gilt weiter ohne `Valid`.

**V1 ist als stärkere Aussage übernommen, V3 im Klartext.** V2 steht als nicht formalisierter Hinweis im Klartext, das ist richtig wiedergegeben.

### Warum der Fall „stirbt aus“ entfallen darf

Der Handbeweis lässt b und h beliebig. Dort gibt es Starts, bei denen nur Menschen infiziert sind, die niemanden mehr anstecken. Im Lean-Modell gibt es sie nicht:

- **Ausgeschlossen werden sie durch `Valid.oldest_infect`** (Annahme 3.3.1 der Arbeit): Alle Infizierten zwischen ω − d und ω stecken Menschen jedes Alters mit Rate mindestens c > 0 an. In Lean bewiesen ist die Folge daraus (`oldest_force`): Ihre Ansteckungskraft ist in jedem Alter mindestens c mal die Zahl der Infizierten in diesen Altern.
- **Jeder infizierte Jahrgang kommt dort an.** Bis zu jedem Alter unter ω überlebt ein Teil, und die Genesungsrate ist beschränkt. Also ist ein Teil noch infiziert.
- **Die Kette reißt nicht ab.** Wer in dieser Zeit geboren wird, ist empfänglich, wird angesteckt und kommt später selbst in das ansteckende Alter. Von da an ist J immer positiv. Diese beiden Schritte sind Überlegung, passend zu Lemma 5.2 und 5.3 der Arbeit.
- *Numerik, nur ein Hinweis* (`code/check2.py`): Anfangs sind nur Menschen über 7,5 bei Höchstalter 10 infiziert, R0 = 1,5. Sind die Alter 7 bis 10 ansteckend, pendelt sich J bei 0,33 ein. Sind nur die Alter 5 bis 7 ansteckend, was Annahme 3.3.1 verletzt, bleibt J = 0. Die Annahme ist also wirklich nötig.

Der Klartext sagt das: „Eine vorhandene Infektion verschwindet unter diesen Voraussetzungen also nie. Das liegt an Annahme 3.3.1 der Arbeit“. Ein Widerspruch zum Handbeweis besteht nicht, dessen Zusatz deckt den allgemeineren Fall ab.

### Was „jemand ist infiziert“ in Lean heißt

`∃ t > 0, 0 < ∫ a in 0..ω, I t a`. Zu irgendeiner Zeit nach Beginn ist die Zahl der Infizierten positiv.

- **Nullmengen zählen nicht.** Die Bedingung gilt genau dann, wenn die Alter mit I(t,a) > 0 keine Nullmenge bilden (`infected_iff`, in Lean bewiesen). Ist I nur auf einer Nullmenge positiv, etwa in einem einzigen Jahrgang, sagt der Satz nichts über diesen Verlauf. Das ist richtig so: Solche Infizierten haben die Gesamtzahl 0 und üben keine Ansteckungskraft aus (`force_null`).
- **Kein Ersatzwert 0.** I(t,·) ist unter `Valid` zu jeder Zeit t > 0 integrierbar (`infected_integrable`), das Integral ist also echt.
- **Infizierte am Anfang genügen.** Ist der Grenzzustand für t → 0 auf einer Menge positiven Maßes infiziert, dann auch I(t,·) für kleine t > 0 (Überlegung).

### Weder leer noch trivial

In Lean bewiesen (`code/PrueferCheck2.lean`, nur die drei üblichen Axiome):

| Satz | Inhalt |
|---|---|
| `endemic_infected` | Jedes Gleichgewicht mit Infektion erfüllt beide Voraussetzungen an den Verlauf |
| `infected_needed` | Ohne „jemand ist infiziert“ wäre die Aussage falsch |
| `Conclusion.unique` | Die Folgerung enthält die Eindeutigkeit des Gleichgewichts |
| `slow_needed` | Ohne γ ≤ 2δ ist die Aussage falsch |

### Vorschlag

**V4.** Im Klartext nach „größer als 0“ ergänzen: „Eine Dichte, die nur auf einer Nullmenge von Altern positiv ist, zählt nicht.“ Nicht nötig.

Dateien im Ordner `code/`: `PrueferCheck.lean` und `check.py` gehören zur ersten Fassung, `PrueferCheck2.lean` und `check2.py` zur zweiten. `PrueferCheck.lean` baut mit der zweiten Fassung nicht mehr, weil `DiesOut` entfallen ist.
