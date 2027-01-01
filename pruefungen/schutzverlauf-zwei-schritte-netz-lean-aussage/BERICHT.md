# Prüfbericht: Lean-Aussage „Schutz, der in zwei Schritten nachlässt“, mehrere Städte

1.1.2027, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Hauptbeweis nicht beteiligt. Dieselbe Sitzung hat die Aussage für eine Bevölkerung gelesen (`../schutzverlauf-zwei-schritte-lean-aussage/BERICHT.md`).
Geprüft: `Statement.lean` (sha256 `8460facc2c419b9fa5d13f770c2e3378bb8cbf6f60b506d37004d402a2f918b2`, noch nicht im Repo), übersetzt auf PR 436, Kopf `bfc29ab`. Verglichen mit `lean/SIRS/PartialProtection/Statement.lean` dort, `lean/SIRS/InfectionNetwork/Statement.lean` und `verallgemeinerung/schutzverlauf-zwei-schritte/SATZ.md` Abschnitt 1. **Nicht geprüft:** ein Beweisweg.
Es gibt noch keinen Lean-Beweis von `Settling` für das Netz. Der Satz bleibt „behauptet“.

## Urteil

**So beweisen. An den Formeln ist nichts zu ändern.** Das Modell passt zu dem für eine Bevölkerung und zu `SATZ.md`. Keine der sechs Aussagen ist falsch, leer oder ungewollt stark, soweit ich sehe. `OnePopulation` und `ExampleTheorem` sind in `code/Check.lean.txt` schon bewiesen und können übernommen werden.

Zwei Dinge für den Begleittext, sobald es ihn gibt, wie bei einer Bevölkerung: Gegenüber `SATZ.md` **fehlt die lokale Stabilität**, und `F₀` muss **zusätzlich integrierbar** sein. Im Kopf der Lean-Datei sollte „about local stability“ in die Liste „Nothing is said“.

Kennzeichnung: **(L)** in Lean bewiesen, `code/Check.lean.txt`, nur die drei üblichen Axiome. **(H)** von Hand. **(R)** gerechnet, `code/check.py`, Gleitkomma, nur ein Hinweis.

## 1. Modell

| Punkt | Befund | Art |
|---|---|---|
| Gleichungen je Stadt | dieselben wie für eine Bevölkerung, mit c_i, d_i, σ_i. Für eine Stadt sind Voraussetzungen, R0 und Verläufe genau die alten | L |
| F_i = F₀_i + Σ_j lam_ij ∗ (S_j F_j) | richtig. Index wie in `SATZ.md`: i steckt sich an, j steckt an. S_j enthält σ_j, also die Empfänglichkeit der Stadt, in der angesteckt wurde | H |
| Schranke lam_ij ≤ C·e^(−c_j a) | richtig mit der Rate von j, denn der Ansteckende lebt in j. C darf von i und j abhängen | H |
| `nextGen`, Text zu verschiedenen Stadtgrößen | richtig: Der Eintrag ist die Zahl der Angesteckten mal Größe von j durch Größe von i. Das ändert den Spektralradius nicht | H |
| `R0` als Spektralradius, für eine Stadt R0 | richtig | L |
| Start je Stadt, F₀ unabhängig von p₀, z₀ | wie bei einer Bevölkerung, macht den Satz stärker | H |

## 2. Gleichgewicht: `F ≠ 0` statt `0 < F`

Anders als bei einer Bevölkerung verlangt `IsEndemic` nur `F ≠ 0`, dafür aber p, z ≥ 0 und p + z ≤ 1. **Das genügt** (L): Aus c_i z_i = S_i F_i ≥ 0 und der Gleichung für F folgt F_i ≥ 0 in jeder Stadt. Die Lösung mit F < 0 ist damit ausgeschlossen, denn sie hätte z < 0. Für eine Stadt ist `IsEndemic` genau `IsEquilibrium` mit 0 < F (L).

Ist F_i > 0, sind in Stadt i alle drei Anteile positiv, auch ohne Irreduzibilität (L, `IsEndemic.pos`). Für `EndemicLevel` bleibt damit nur F_i > 0 in jeder Stadt, Existenz und Eindeutigkeit.

## 3. Die sechs Aussagen

| Aussage | Befund | Art |
|---|---|---|
| `ExactlyOneCourse` | richtig, zu Recht ohne Irreduzibilität | H |
| `EndemicLevel` | richtig. Die Eindeutigkeit gilt unter allen Zuständen mit F ≠ 0, auch solchen, die in einer Stadt F_i = 0 zulassen. Irreduzibilität schließt diese aus | H, R |
| `Settling` | entspricht dem Satz in `SATZ.md`. Es genügt, dass die Infektion eine Stadt erreicht | H, R |
| `OnePopulation` | richtig. Der letzte Teil gilt für **jedes** R0, die Voraussetzung `1 < P.R0` ist dort entbehrlich, aber harmlos | L |
| `ConstantCourse` | richtig, zu Recht ohne Irreduzibilität und ohne R0 > 1. Eine Stadt mit F_i > 0 hat auch F₀_i > 0 für kleine t | H |
| `ExampleTheorem` | richtig. Da jede nichtnegative Matrix vorkommt, sind auch irreduzible mit R0 > 1 dabei, die Voraussetzungen von `Settling` sind also zusammen erfüllbar | L |

**Kein Problem bei null Städten:** Dort ist der Spektralradius 0, `EndemicLevel` und `Settling` sagen nichts. `ExampleTheorem` verlangt für den Start eigens 0 < n.

**Gegen `SATZ.md`.** Weiter: Kein `lam i j` muss auf einem Intervall positiv sein. Enger: F₀ integrierbar, keine lokale Stabilität. Beides steht schon so bei einer Bevölkerung.

**Suche nach einem Gegenbeispiel (R).** 30 zufällige irreduzible Netze mit 2 bis 4 Städten, sehr verschiedenen Raten, kurzen Ansteckungspulsen mit eigener Latenz je Paar und Infektion anfangs nur in einer Stadt. Alle waren bei t = 300 in allen Städten auf 0,02 Prozent im Gleichgewicht. Die Gleichung für das Gleichgewicht führte von zwei weit auseinanderliegenden Startwerten zur selben Lösung.
