# Prüfbericht: Lean-Aussage „SIRS mit gemischten Schutzdauern, lebenslangem Schutz und Krankheitstoten“

1.1.2027, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Handbeweis nicht beteiligt.
Geprüft: `Statement.lean` (sha256 `cbc93b31200f42c9bdd7fa9924fe44ab44fc8732a9db81f0dc6708ddbf1f1f2a`, vorgesehen für `lean/SIRS/MixedProtection/`, noch nicht im Repo), übersetzt auf `6ed8af3`. Verglichen mit `verallgemeinerung/schutzverlauf-mischungen/ERWEITERUNG.md` (Satz 4) und `SATZ.md` Abschnitt 1. Der Handbeweis selbst ist hier nicht geprüft, das hat `pr-427.md` getan.
Es gibt noch keinen Lean-Beweis von `Settling`. Der Satz bleibt „behauptet“.

## Urteil

**Modell und Hauptsatz sind richtig gefasst und können so bewiesen werden.** Keine Aussage ist falsch oder leer, soweit ich sehe. Die Deutung der Krankheitstoten stimmt, `OrdinaryEquations` und `MeanDurations` stimmen als Formeln. Vor dem Beweis zu ändern:

1. **Ein Kommentar ist falsch (muss).** Kopf, Punkt `MeanDurations`, und der Kommentar vor `MeanDurations` sagen, `groupDuration` sei das Integral der Wahrscheinlichkeit, noch geschützt zu sein. Das gilt nur für `duration`. Bei Typ i steht im Satz richtig 1/(c+m) + **c/(c+m)**·1/(γ_i+m), und das ist für m > 0 immer kleiner als `groupDuration` (L).
2. **`ShareSuffices` ist unnötig schwach (sollte).** Es zählt nur **einen** Typ k. Sind lebenslang Geschützte und Krankheitstote zwei Typen mit γ = 0, zählen sie nicht zusammen, obwohl `SATZ.md` das ausdrücklich so sagt. Die stärkere Fassung ist bewiesen und kann übernommen werden (Abschnitt 3).
3. **`OrdinaryEquations` legt y und z nicht fest (sollte).** Der Kommentar spricht von „the number of those in the infectious stage“, der Satz sagt nur, dass es **irgendwelche** y, z mit diesen Gleichungen gibt (Abschnitt 4).

Der Rest sind Kleinigkeiten in Kommentaren (Abschnitt 6).

Kennzeichnung: **(L)** in Lean bewiesen, `code/Check.lean.txt`, nur die drei üblichen Axiome. **(H)** von Hand. **(R)** gerechnet, `code/check.py`, Gleitkomma, nur ein Hinweis.

## 1. Modell und Hauptsatz

| Punkt | Befund | Art |
|---|---|---|
| `stillProtected` | richtig: ansteckende Phase mit Rate c+m, danach Zufluss c·w_i, Abfluss γ_i+m. Wert 1 bei a = 0 | L |
| `groupDuration`, `duration` gegen den Handbeweis | gleich τ_max in (1) von `SATZ.md`. `duration` ist das Mittel der Typdauern mit den Anteilen c·w_i/(c+m), der Rest hat 1/(c+m) | L |
| `LongestBounded` | gleich (Λ'). Die Gruppe ohne Schutz fehlt zu Recht, ihre Dauer ist nie länger als T | H |
| Typen mit w_i = 0 | stören nicht, nur `Valid.ends` gilt auch für sie. Harmlos | H |
| n = 0 (kein Schutz nach der Phase) | zulässig, Bedingung leer erfüllt, T = 1/(c+m). Sinnvoller Sonderfall | H |
| n = 1, w = 1, m = 0 (gewöhnliches SIRS) | Bedingung gilt immer, also enthalten, aber nur bis R0 = 10 | L |
| Grenzwerte 1/R0 und (R0−1)/T | richtig, und die Rechnung in `OneEquilibrium` stimmt in beide Richtungen | L |
| zulässige Vergangenheit, `Infected`, konstanter Verlauf in `OneEquilibrium` | richtig. Geschützt sind im Gleichgewicht 1 − 1/R0 ≤ 1 | H |
| `ExactlyOneCourse` | richtig. 0 ≤ S folgt, weil `stillProtected` fällt: Nach einer Nullstelle von S kann S nicht kleiner werden | H |
| Suche nach einem Gegenbeispiel | 40 zufällige Mischungen mit Bedingung zwischen 3 und 9 und sehr kurzem Ansteckungspuls: alle Schwankungen klingen ab | R |

**Gegen den Handbeweis.** `Settling` ist Satz 4 samt Folgerung 3. Zwei Unterschiede:

- **Weiter:** `lam` muss nur messbar sein. `SATZ.md` verlangt „von beschränkter Schwankung“. In `GammaProtection` und `InfectionAge` ging es schon ohne, aber der Beweis darf sich an dieser Stelle nicht auf den Text stützen.
- **Enger:** Satz 1 ist an seinen vier Stellen stärker, zum Beispiel 5 statt 10 Prozent Mindestanteil bei R0 = 2. Das fehlt in Lean. Eine vertretbare Wahl.

## 2. Krankheitstote

**Die Deutung stimmt.** Mit D Todesfällen durch die Krankheit je Zeit gilt für die Lebenden (1−M)' = m − m(1−M) − D, also M' = D − m·M (L). Das ist die Gleichung eines Typs mit γ = 0. Die fehlenden M werden ersetzt, weil weiter m geboren werden, aber nur noch m(1−M) natürlich sterben.

Drei Dinge gehören in den Kommentar:

- Das geht **nur mit m > 0** (`Valid.ends`). Krankheitstote ohne Geburten sind nicht erfasst.
- Der Tod kommt am Ende der ansteckenden Phase. Das ist keine Einschränkung: Genesung mit Rate r und Krankheitstod mit Rate α während der Phase ist dasselbe mit c = r + α und w = α/(r + α). Dieser Satz hilft Lesern, die das übliche Modell kennen.
- Die Geburten hängen nicht von der Zahl der Lebenden ab. Das steht im Abschnitt „Births and deaths“, ist hier aber die entscheidende Annahme.

„Infection then is by numbers“ steht richtig da.

## 3. `ShareSuffices`

Der Satz ist richtig (L). Die Zahlen im Kopf stimmen: eine Hälfte bei R = 10, ein Zehntel bei R = 2.

Er gilt auch, wenn **alle Typen mit der kleinsten Rate zusammenzählen** und die Rate nur mit vorkommenden Typen verglichen wird (L, `shareSuffices_grouped`):

```lean
∀ k, (∀ i, 0 < P.w i → P.γ k ≤ P.γ i) →
  (R - 1) / (R + 8) ≤ ∑ i with P.γ i = P.γ k, P.c / (P.c + P.m) * P.w i → P.LongestBounded R
```

Beispiel (L): 6 Prozent sterben, 6 Prozent sind lebenslang geschützt, 88 Prozent ein Jahr lang, R = 2. Die jetzige Fassung greift nicht, die stärkere schon. Der Beweis in `Check.lean.txt` kann übernommen werden, ebenso der von `ExampleInNumbers`.

`example₁` stimmt (L). Die Bedingung hält dort rechnerisch bis etwa R = 5,68, bei R = 6 nicht mehr (L). Sie ist also nicht leer.

## 4. `OrdinaryEquations`

**Die Gleichungen stimmen.**

- Die für z_i folgt aus der Ableitung des Schutzanteils nach der ansteckenden Phase (L), die für S aus den übrigen und S = 1 − y − Σz (L).
- **Ableitung an jeder Stelle t > 0:** Das verlangt, dass F stetig ist, obwohl `lam` springen darf. Es stimmt (H): F ist eine Faltung einer integrierbaren mit einer beschränkten Funktion. Im Repo steht dafür `uniformContinuous_conv` in `InfectionAge/Convolution.lean`.
- Probe mit springendem `lam`, drei Typen, einer davon Krankheitstod: Der Fehler der Gleichungen halbiert sich mit der Schrittweite, wie er soll (R).

**Zu schwach:** Haben zwei Typen dieselbe Rate, etwa Tod und lebenslanger Schutz, kann man zum einen z eine abklingende Lösung δ·e^{−(γ+m)t} hinzuzählen und sie beim anderen abziehen. Beide Gleichungen und die Summe bleiben richtig (L). Solange z_i ≥ 0 bleibt, bestimmt der Satz also nicht, wie viele tot und wie viele immun sind. Auch ein Bezug zur Vergangenheit bei t = 0 fehlt.

**Vorschlag:** y und z ausdrücklich angeben statt „es gibt“, zum Beispiel

```
y t   = ∫ u in Iio 0, exp (-(c + m) * (t - u)) * J₀ u + ∫ s in 0..t, exp (-(c + m) * (t - s)) * (S s * F s)
z i t = dasselbe mit w i * exp (-m * a) * ∫ s in 0..a, c * exp (-c * s) * exp (-γ i * (a - s)),  a = t - u  bzw.  t - s
```

Im Beweis braucht man diese Formeln ohnehin. Wer mag, bekommt damit auch eine gute Kontrolle des ganzen Modells: Für lam a = β·e^{−(c+m)a} ist F = β·y, also das übliche SIRS-Modell mit Krankheitstoten. Das ist nicht nötig.

## 5. `MeanDurations`

Alle fünf Teile stimmen (H, die Integrale auch R). Die Werte der Integrale sind positiv, also ist auch die Integrierbarkeit bei den einzelnen Typen mitgesagt.

`groupDuration` selbst kommt im Satz aber nicht vor und ist nur in Worten begründet. Passend zu „mean time“ wäre ein weiterer Teil (L, `duration_eq_mean`):

```lean
P.duration = (1 - ∑ i, P.c / (P.c + P.m) * P.w i) * (1 / (P.c + P.m)) + ∑ i, P.c / (P.c + P.m) * P.w i * P.groupDuration i
```

Textvorschlag für beide Kommentare: „`duration` is the integral of the probability of being still protected. For type `i` the integral counts also those who die of natural causes in the infectious stage; `groupDuration` does not. `duration` is the mean of `groupDuration` over all fates of an infection.“

## 6. Kleinigkeiten in Kommentaren

1. **`groupDuration`:** „somebody who survives the infectious stage“ und „both ended early by natural death“ widersprechen sich. Gemeint ist: Wer die Phase übersteht, hatte sie im Mittel 1/(c+m) lang und nicht 1/c, weil lange Phasen seltener überstanden werden. Die Formel stimmt.
2. **„infectious stage“** ist nur ein Name. `lam` darf auch null sein, solange die Phase dauert, und positiv danach, solange der Schutz anhält. Ein Halbsatz im Kopf genügt, sonst liest man die Annahme enger, als sie ist.
3. **Mindestanteil im Kopf:** „share of all infections“ heißt c/(c+m)·w_k, nicht w_k. Der Unterschied ist winzig, sollte aber dastehen.
4. **`ExampleTheorem`** enthält die Bedingung `LongestBounded` nicht. Dass alles zusammen erfüllbar ist, folgt erst mit `ExampleInNumbers`. Der Kopf nennt beide zusammen, das genügt.

## 7. Was nicht geprüft ist

Der Handbeweis von Satz 4, `SATZ.md` ab Abschnitt 2, die Neuheit und ob das Modell zu einer bestimmten Krankheit passt.

## 8. Nachtrag: zweite Fassung

1.1.2027, dieselbe Sitzung. Gelesen wurde nur der Unterschied zur ersten Fassung: `Statement.lean`, sha256 `f544596945f39256f1e246ae383e684658ff3a8e40cc2c8f7a325363aff59615`, übersetzt auf main nach PR 430. Lean-Proben: `code/Check2.lean.txt`, nur die drei üblichen Axiome.

**Urteil: So beweisen. Nichts mehr zu ändern.** Alle Punkte aus Abschnitt 1 bis 6 sind richtig übernommen. `Params`, `Valid`, `groupProtected`, `stillProtected`, `groupDuration`, `duration`, `LongestBounded`, `ExactlyOneCourse`, `Settling`, `OneEquilibrium`, `example₁`, `ExampleInNumbers` und `ExampleTheorem` sind in den Formeln unverändert.

| Neu | Befund | Art |
|---|---|---|
| `ShareSuffices`, alle Typen mit der kleinsten Rate zusammen | richtig, genau die in Abschnitt 3 bewiesene Fassung | L |
| `MeanDurations`, `duration` als Mittel | richtig, auch der Text über die vorher natürlich Gestorbenen: Ihre mittlere Dauer ist ebenfalls 1/(c+m) | L, Text H |
| `laterProtected` | richtig. `stillProtected` = e^{−(c+m)a} + Σ w_i·`laterProtected i`, die Ableitung passt zur Gleichung für z_i | L |
| `sumOver` | richtig: Mit ihm sind S = 1 − `sumOver stillProtected` und F = `sumOver lam` genau die Gleichungen von `IsCourse` | L |
| `OrdinaryEquations`, y und z als Formeln | richtig und jetzt eindeutig. y und z_i hängen nur noch von Vergangenheit und Verlauf ab. Die Integrale über die Vergangenheit sind endlich, weil J₀ beschränkt ist und c+m, γ_i+m > 0 sind | H |
| Kommentar zu Krankheitstoten, c = r + α, w = α/(r + α) | richtig | L |

## 9. Nachtrag: `SettlingAlways`, jedes R0 und jede Mischung

Geprüft: `StatementAll.lean` (sha256 `7b432b720a5ad6534b79bfd616eef494d5df998a640a5c6fc591f597df7ad4ec`, noch nicht im Repo), zusammen mit `Statement.lean` (sha256 `f544596945f39256f1e246ae383e684658ff3a8e40cc2c8f7a325363aff59615`, die Fassung aus Abschnitt 8), übersetzt auf `83ea6b2`. Einen Lean-Beweis habe ich nicht gesehen, der Satz bleibt „behauptet“.

**Die Definition sagt genau das Gewollte und kann so bewiesen werden.** (L) heißt: in Lean bewiesen, `code/CheckAll.lean.txt`, nur propext, Classical.choice, Quot.sound.

- **Unterschied zu `Settling`:** Zeile für Zeile verglichen, es fehlen nur `R0 ≤ 10` und `LongestBounded`. `SettlingAlways → Settling` (L).
- **Nicht leer:** Aus `ExactlyOneCourse` und `ExampleTheorem` folgt für alle zulässigen Parameter und jedes R > 1, dass alle Annahmen zugleich erfüllbar sind (L).
- **n = 0 oder alle w = 0:** Das ist das gewöhnliche Modell mit einer Phase der Rate c+m. Der Satz gilt dort, abgeleitet aus dem schon vorhandenen Lean-Satz `GammaProtection.settling` (L).
- **m = 0:** `Valid` verlangt dann γ_i > 0 für jeden Typ, auch für Typen mit w_i = 0. Alle Dauern sind endlich. Für einen Typ mit w = 1 und γ = c (zwei gleiche Stufen) gilt der Satz (L).
- **Sehr seltene, sehr lange Art:** Ein Beispiel mit 1 Promille lebenslangem Schutz ist zulässig und verletzt `LongestBounded` mit R = 2 (L). Der neue Satz sagt dort also wirklich mehr.
- **Zahlenprobe** (`code/check_all.py`, Gleitkomma, nur ein Hinweis): 24 zufällige Mischungen mit 1 bis 3 Arten, R0 von 2,2 bis 54, Ansteckung als kurzer Puls. In 18 davon ist R0 > 10 oder (τ/T−1)(R0−1) > 9, der größte Wert ist 1605. Alle klingen ab, im letzten Zehntel schwankt R0·S noch um höchstens 1,5·10⁻⁷. Die Endwerte von R0·S liegen zwischen 1,0007 und 1,051 statt bei 1. Das kommt von der Schrittweite: Sie stimmen auf 2,5·10⁻⁷ mit dem Gleichgewicht des Rechenschemas überein, und mit gröberer Schrittweite (überall 0,05) lagen sie bis 2,58.

**Kopftext:** stimmt, auch jeder Punkt der Liste. Zwei kleine Ergänzungen, beide kein Muss:

1. Nach „speed of convergence“ noch „or about local stability“. Der Satz sagt nur, dass jeder Verlauf ankommt, nicht, dass kleine Störungen klein bleiben.
2. „about infinitely many types“ ist eine Grenze der Lean-Fassung. Der Handbeweis behandelt nach `schutzverlauf-mischungen-alle.md` auch unendlich viele Raten. Im Text zum Eintrag sollte nur die Lean-Fassung „in Lean bewiesen“ heißen.

Nicht geprüft: der Handbeweis und der Lean-Beweis.
