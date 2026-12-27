# Prüfbericht: Lean-Aussage „Dauerwellen bei fester Schutzdauer“

27.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweisskizze nicht beteiligt. Dieselbe Sitzung hat die Aussagen zum SIRS-Satz geprüft (`../schutzverlauf-sirs-lean-aussage/`, `../schutzverlauf-sirs-netz-lean-aussage/`).
Geprüft: `Statement.lean` (sha256 beginnt mit `dd2047ad`, vorgesehen für `lean/SIRS/FixedProtection/`), `AUSSAGE.md` (`169952d4`) und `BEWEIS.md` (`2f722ac3`), noch nicht im Repo, übersetzt auf Stand `9d7c0cc` (PR 371). Reihenfolge: zuerst nur die Lean-Datei, dann die beiden Texte. Die dort genannten Programme des Verfassers lagen nicht bei, ich habe eigene geschrieben.
Es gibt noch keinen Lean-Beweis. Die Aussagen bleiben „behauptet“.

## Urteil

**So beweisen. Am Lean-Code ist nichts zu ändern.** Die Welle ist ein zulässiger Verlauf, die Formel stimmt, und der Beweisweg trägt. Aus einem banalen Grund wahr ist nichts.

**Vier Erklärungstexte sollten vorher genauer werden.** Der erste ist wichtig, weil sonst mehr behauptet wird, als dasteht:

1. **„Alles gleich, nur die Verteilung der Schutzdauer anders“ gilt nur für den mittleren Ansteckungsverlauf.** „Everybody is infectious for exactly one unit of time, at the constant rate“ trifft bei fester Schutzdauer zu, im Vergleichsmodell nicht. Dort endet der Schutz bei manchen schon vor der Zeit 1, bei r = 2,3 bei 22 %. Weil niemand über den eigenen Schutz hinaus ansteckt, müssen die übrigen im Mittel entsprechend stärker anstecken. Vorschlag: „the same **mean** infectivity at every time since the infection; who infects how much necessarily changes with the protection“. Betroffen sind der Kopf der Datei, der Kommentar zu `OnlyTheDistributionMatters` und `AUSSAGE.md`.
2. **„Gleiche Vergangenheit“ heißt: gleich viele Ansteckungen zu jeder früheren Zeit.** Der Anteil der Empfänglichen am Anfang ist nicht gleich, weil dieselben Ansteckungen anders lange schützen (im Beispiel 40 % gegen 56 %). Die Ansteckungskraft am Anfang ist gleich. Außerdem ist die Vergangenheit vor der Zeit −r abgeschnitten. Für die Welle ist das ohne Wirkung, im Vergleichsmodell würden ältere Ansteckungen noch etwas schützen. Am Ergebnis ändert das nichts.
3. **`AUSSAGE.md` zu `OrdinaryCase` sagt zu viel.** „Jeder Verlauf des SIRS-Satzes erfüllt genau diese Gleichungen“ stimmt nur für Starts, die aus einer Vergangenheit `J₀` stammen. Der SIRS-Satz lässt mehr zu, etwa Infektion von außen, wenn noch niemand geschützt ist (L, `start_without_past`). Die Lean-Datei sagt es bei `OrdinaryCase` richtig, im Kopf („every course in the sense of `SIRS.InfectionAge`“) ebenso ungenau.
4. **„Repeats itself exactly `n` times“** sagt etwas mehr als Lean. Dort steht, dass (r+1)/n eine Periode ist, nicht dass es die kleinste ist.

Kennzeichnung: **(L)** in Lean bewiesen, `code/PrueferCheck.lean.txt`, nur die drei üblichen Axiome. **(H)** selbst von Hand nachgerechnet. **(R)** selbst gerechnet, ohne Fehlerschranken, nur ein Hinweis. **(G)** nur gelesen.

## 1. Was die Lean-Datei sagt, in eigenen Worten

Eine Bevölkerung der Größe 1 ohne Geburten und Todesfälle. Wer sich ansteckt, steckt eine Zeiteinheit lang mit fester Stärke R an und ist insgesamt genau die Zeit r geschützt, danach sofort wieder voll empfänglich. Vorgegeben ist, wie viele sich vor der Zeit 0 wann angesteckt haben. Daraus folgen Empfängliche S und Ansteckungskraft F.

Behauptet wird: Zu jedem n ≥ 1 und jedem q gibt es ein r > 2n − 1, ein R > 1 und eine zulässige Vergangenheit, nach der S und F für immer periodisch mit Periode (r+1)/n sind. Beide bleiben positiv, S unter 1, der größte Wert ist mindestens q-mal der kleinste, und keine der beiden Größen hat einen Grenzwert. Eine solche Welle gibt es auch mit r in [2,2; 2,4], R in [3,2; 3,6] und q = 1,5. Ersetzt man in irgendeiner solchen Welle die feste Schutzdauer durch zwei exponentielle Abschnitte mit demselben Mittel r, bei gleicher Vergangenheit und gleichem mittleren Ansteckungsverlauf, gibt es einen Verlauf, und jeder läuft gegen S = 1/R, F = (R−1)/r. Zwei weitere Aussagen sind Kontrollen.

`AUSSAGE.md` sagt dasselbe, bis auf die Punkte oben.

## 2. Ist es dasselbe Modell wie beim SIRS-Satz? (Frage 2)

| Prüfpunkt | Befund | Art |
|---|---|---|
| Gleichung für S | richtig, S + Geschützte = 1. Mit Q = `stillProtected` sind es die Gleichungen des SIRS-Satzes mit m = 0 | H |
| Gleichung für F | gleich, `kernel` ist bei m = 0 genau `lam` | H |
| `startOf`, `OrdinaryCase` | richtig: y₀, z₀ und `F₀` sind die Beiträge der Vergangenheit, und der Start ist immer zulässig | H |
| `P.Valid`, `P.R0 = R`, `P.duration = r`, Mittel von `fixedTime r` gleich r | stimmt. Beide Schutzdauern zählen ab der Ansteckung, die ansteckende Zeit eingeschlossen | L (`same_numbers`) |
| `OnlyTheDistributionMatters` | folgt aus `UniqueCourse`, `OrdinaryCase` und dem SIRS-Satz, samt zulässiger Vergangenheit und Infektion am Anfang | L (`only_of_controls`) |
| `UniqueCourse` | richtig. Gronwall genügt, weil Q, `lam` beschränkt und F auf beschränkten Zeiten beschränkt ist. Über `J₀` muss nichts vorausgesetzt werden | H |

## 3. Zulässig, positiv, kein Gleichgewicht, Randfälle (Frage 3)

- **Zulässig:** `IsPast` verlangt messbar, nicht negativ, beschränkt und höchstens alle geschützt. Die Vergangenheit der Welle erfüllt das, denn ∫J₀ = 1 − S(0) < 1 (H).
- **Positiv und unter 1:** steht für alle t ≥ 0 in `IsWave`. Der Anteil der Immunen ist von selbst nicht negativ, weil r > 1 ist (H).
- **Kein Gleichgewicht:** `S_no_limit` und `F_no_limit` schließen jeden Grenzwert aus, nicht nur das Gleichgewicht. Das gilt auch für q ≤ 1, wo die Bedingung an den Ausschlag leer ist: Eine Konstante ist nie eine Welle (L, `wave_not_constant`).
- **Einzige Fortsetzung:** Nach `UniqueCourse` ist die Welle der einzige Verlauf zu ihrer Vergangenheit. Sie ist also nicht durch eine Lücke in den Gleichungen entstanden.
- **Randfälle:** n = 0 ist ausgeschlossen. r > 2n − 1 ≥ 1 sichert, dass die Ansteckung vor dem Schutz endet. In `OnlyTheDistributionMatters` steht r > 1 als Voraussetzung, und nach `WavesExist` ist die Aussage nicht leer.
- **Werte außerhalb der Bedeutung:** `fixedTime` und `oneUnit` sind für negative a nicht 0, werden dort aber nie benutzt (H).

## 4. Formel und Beweisskizze (Frage 4)

**Alles nachgerechnet (H), ohne Fehler im Ergebnis:**

- *Abschnitt 1:* Aus (1) folgen beide Modellgleichungen, S < 1, r > 2n − 1 und R0 > 1.
- *Abschnitt 2:* sn β(t+½) und sn β(t−3/2) sind die beiden Nullstellen von Y²(1−ms²x²) − 2cd·xY + x² − s² = 0. Summe und Produkt geben sofort U(t)U(t−1) = α² − β²mx². Und U' = −β²m(y²−x²) folgt direkt aus (2). Beides ist für Lean ein kurzer Weg. (3) stimmt.
- *Abschnitt 3:* beide Vorzeichen stimmen, auch C = w − w² bei m = 1.
- *Abschnitt 4:* Quotient und Grenzübergang stimmen.

**Zwei Hinweise für den Lean-Beweis:**

- **d ≤ 4c folgt nicht allein aus c ≤ d und β ≥ 1.** Damit bekommt man nur (d−c)² ≤ 3cd, also d ≤ 4,8c. Die Behauptung selbst stimmt: Lässt man in der Schranke s stehen und benutzt β ≥ φ, steht dort c² + d² ≤ (2s(1+1/φ) + c)·cd mit einem Faktor von höchstens 3,91, also d ≤ 3,7c. Einfacher ist, überall 5c statt 4c zu nehmen. Das reicht für den Grenzübergang ebenso.
- **Abschnitt 5 ist knapp.** Mit m zwischen 0,5 und 0,65 liegt r zwischen 2,246 und 2,398 und R0 zwischen 3,226 und 3,518. Das passt in die behaupteten Bereiche, oben aber nur mit 0,002 Abstand. Ein engerer Bereich um m ≈ 0,576 macht die Schranken leichter.

**Numerische Probe (R).**

| Probe | Ergebnis |
|---|---|
| `formula.py`, 40 Stellen, sechs Werte von φ | (1), U' und beide Modellgleichungen stimmen bis 10⁻³⁵. φ = π/3: r = 2,3139, R0 = 3,3711, S von 0,210 bis 0,406. Der Quotient wächst bis 19257 bei φ = 1,56, dort ist R0 = 10,4 |
| `runs.py` B, Simulation nur aus den beiden Integralgleichungen, Start aus der Formel, r = 2,314 | folgt der Formel 100 Perioden lang, Abweichung in S 3·10⁻⁵, bei halbem Zeitschritt 8·10⁻⁶ |
| dieselbe Simulation, Start **nicht** aus der Formel | läuft in dieselbe Welle: S 0,2163 bis 0,3976 (Formel 0,2162 bis 0,3977), Periode 3,314 |
| Beispiel auf r = 2,3 und R0 = 3,37 gerundet | ebenfalls Dauerwelle, etwas flacher (S 0,238 bis 0,365), Periode 3,285 |
| gewöhnliches SIRS mit derselben Vergangenheit | läuft ins Gleichgewicht, S = 0,2974, F = 1,0211 |
| Kontrolle: feste Schutzdauer mit R0 = 1,3 | läuft ins Gleichgewicht, die Simulation erfindet also keine Wellen |

Das Beispiel stimmt also: 10 Tage ansteckend, 13 Tage immun, R0 = 3,37, Periode 33 Tage, empfänglich 21 % bis 41 %, im Gleichgewicht 30 %. Rundet man r auf 2,3, werden die Ausschläge schon merklich kleiner. In einem Text sollten deshalb r ≈ 2,314 und R0 ≈ 3,371 stehen.

## 5. Grenzen dieser Prüfung

- `WavesExist`, `WaveInNumbers`, `UniqueCourse` und `OrdinaryCase` sind nicht in Lean bewiesen.
- `only_of_controls` setzt `UniqueCourse`, `OrdinaryCase` und die Messbarkeit von `stillProtected` voraus und benutzt den SIRS-Satz aus PR 371.
- Übernimmt der Verfasser diese Lean-Proben oder den Weg zu d ≤ 4c, muss das eine andere Sitzung prüfen.
- Nicht geprüft: die Literaturangabe von 1981, die Aussagen zur Instabilität bei n = 2 und 3 und die R0-Werte bei n ≥ 2 (G).

## 6. Nachrechnen

Stand `9d7c0cc`, `Statement.lean` nach `lean/SIRS/FixedProtection/`. In `lean/`: `lake build SIRS.FixedProtection.Statement SIRS.InfectionAge.Main` ohne Fehler, `python3 -I scripts/source_check.py .` meldet nichts. Dann `code/PrueferCheck.lean.txt` als `.lean` mit `lake env lean`. In `code/`: `python formula.py` (braucht mpmath) und `python runs.py .` (braucht numpy und scipy), Ausgaben in `formula.txt` und `runs.txt`.
