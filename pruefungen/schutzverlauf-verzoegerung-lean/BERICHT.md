# Prüfbericht: Lean-Beweis „SIRS mit fester Verzögerung und Sättigung“, Fassung 1 und 2

27.12.2026, Claude Opus 5.6 (KI): nicht der Verfasser und nicht der Leser der Aussagen (`../schutzverlauf-verzoegerung-lean-aussage/`). Den Lean-Beweis des Satzes zur Vorsicht, auf dem Fassung 1 aufbaut, habe ich vorher geprüft (`../schutzverlauf-vorsicht-lean/`).

**Geprüft:** Commit `e08f851`, aus `verzoegerung.bundle` im Ordner `schutzverlauf-verzoegerung-lean-fassung2/`, noch nicht im Repo. Seine Dateien sind Byte für Byte die des Ordners, `SHA256SUMS` stimmt. Fassung 1 (Größe B/μ am Start) sind `Statement`, `Reduction` und `Main`, unverändert gegenüber dem ersten Ordner. Fassung 2 (beliebige Größe, dazu Nahebleiben) sind die übrigen fünf. Geändert habe ich nichts.

| Datei in `lean/SIRS/InfectionDelay/` | sha256, Anfang | Datei | sha256, Anfang |
|---|---|---|---|
| `Statement.lean` | `e418028667885eb9` | `Existence.lean` | `76f8cdd54fa39132` |
| `Reduction.lean` | `a83a24a1566733de` | `Convergence.lean` | `9f9fbdf920593cb2` |
| `Main.lean` | `d0bcc9c095dbdc4e` | `Stability.lean` | `bdbd9fa26da05017` |
| `AnySize.lean` | `9c75e179de97d497` | `AUSSAGE.md` | `e6c0290b6148464b` |
| `Core.lean` | `66b44a30e0ac19b3` | `BEWEIS.md` | `6a66f95ccd31ed0d` |

## 1. Urteil

**Bestanden, beide Fassungen. Alle acht Sätze sind bewiesen, und es sind genau die Aussagen aus `Statement.lean` und `AnySize.lean`. Am Lean-Code ist nichts zu ändern.**

| Frage | Ergebnis | Abschnitt |
|---|---|---|
| Ganze Bibliothek gebaut, Axiome, `leanchecker` | **hält**, ohne Fehler, nur die drei üblichen Axiome | 2 |
| Sätze sind wörtlich die Aussagen, keine Abkürzungen | **hält** | 3 |
| Fassung 1: Einsetzen samt Vorgeschichte auf [0, h] | **vollständig bewiesen** | 4 |
| Fassung 2: der abklingende Fehler im Kernsatz | **überall abgeschätzt**, er entsteht nur an einer Stelle | 5 |
| Fassung 2: genau ein Verlauf für alle Starts, auch S(0) = 0 und R(0) = 0 | **ja**, sogar wenn zur Zeit 0 alle drei Werte 0 sind | 6 |
| Fassung 2: Nahebleiben | **weder leer noch schwächer** als üblich, Reihenfolge der Quantoren richtig | 7 |
| `BEWEIS.md` gegen den Code | **richtig**, eine Stelle ungenau | 8 |
| 39 Gegenproben | **alle wie erwartet** | 9 |

**Offen bis zum Status „geprüft“:** PR 410 auf `main` und ein grüner Bau in GitHub Actions mit diesem Zweig. `e08f851` baut auf einem älteren `main` auf und muss den heutigen Stand noch aufnehmen. Danach sind die Prüfsummen der acht Lean-Dateien mit der Tabelle oben zu vergleichen.

**Kleine Textänderungen, nicht dringend:**

- `BEWEIS.md`, Abschnitt 7: Die Ungleichung für V verlangt mehr als Infektion auf [−h, 0], siehe Abschnitt 8.
- `AUSSAGE.md`: „Diese Aussage hat noch niemand anderes gelesen“ ist seit PR 412 überholt.

## 2. Bau, Axiome, Kernprüfung

Lean und Mathlib 4.37.1, Mathlib aus dem Zwischenspeicher.

- Fassung 1 auf dem Stand von `main` mit `InfectionResponse/`: `scripts/check.sh build` in einem Verzeichnis ohne Baudateien des Repos, ohne Fehler, 14 Minuten.
- Der ganze Zweig `e08f851`: `scripts/check.sh build` ohne Fehler, aufbauend auf diesen Baudateien. In den acht Dateien keine Warnung.
- `scripts/check.sh verify` auf demselben Stand: Quellprüfung samt ihren Kontrollen ohne Beanstandung. Axiom-Audit über alle Module: nur `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` hat alle 451 Module einzeln angenommen, darunter die acht neuen. Auch die absichtlich falschen Beweise des Repos wurden alle erkannt, das Skript endet mit „ALL CHECKS PASSED“ (50 Minuten, Auszug in `code/verify-auszug.txt`).
- `check.sh compare` lief nicht, weil `bwrap` im Container fehlt. Es vergleicht nur die Palomar-Einträge, und die sind hier nicht berührt.

## 3. Sind es wirklich die Aussagen?

- **Ja.** Alle acht Sätze haben als Typ genau die gleichnamige Definition, ohne zusätzliche Voraussetzung (Anfang von `code/Check.lean.txt` und `code/CheckAnySize.lean.txt`).
- **Ohne die Definitionen des Repos ausgeschrieben:** System (6.1) mit gewöhnlichen Zahlen und Funktionen, alle Bedingungen einzeln. `written_out` für Fassung 1, `existence_written_out` und `stable_written_out` für Fassung 2. In den Definitionen ist also nichts versteckt.
- **Nicht leer** (`not_empty`): Es gibt Werte, bei denen (6.2) und (6.3) für jede Wahl der Konstanten verletzt sind, dazu Start und Verlauf, und der läuft ins Gleichgewicht.
- **Fassung 1 folgt aus Fassung 2** (`settling_again`). Die beiden Beweise der Konvergenz gehen verschiedene Wege, der eine durch Einsetzen, der andere direkt.
- **Suche nach Abkürzungen** in allen acht Dateien: kein `sorry`, `axiom`, `native_decide`, `opaque`, `unsafe`, `set_option`, Makro, keine eigene Notation oder Instanz, kein Attribut außer der vorgeschriebenen Kopfzeile. `Regular` und `state_tendsto` haben viele Voraussetzungen, sie werden in `exists_regular` und `Regular.state` alle bewiesen und tauchen in keinem der acht Sätze auf.

## 4. Fassung 1: das Einsetzen, samt Vorgeschichte

**Vollständig bewiesen.** N = B/μ, a = μ + γ.

**Die Daten passen in das Modell mit Reaktion.** Alle Bedingungen an Kern, Reaktion und Start werden bewiesen, keine wird angenommen. Der Sprung des Kerns bei h ist erlaubt, verlangt ist nur Messbarkeit. Mit ∫k = 1/a und Steigung βN ist die Schwelle genau R0.

**Die Vorgeschichte** (`Start.age`, `exists_course`, Schritt `force`):

- **0 ≤ t < h:** Der Kern ist im ganzen Integral 0. Es bleibt F(t) = I₀(t−h)/N, die vorgegebene Vorgeschichte.
- **t ≥ h:** Das Integral läuft nur bis t − h. Zusammen mit dem Rest aus dem Start, (I₀(0)/N)·e^{−a(t−h)}, ist es genau y(t−h).
- **Bei t = h** stimmen beide Formeln überein, weil y(0) = I₀(0)/N ist. Daher ist I über 0 hinweg stetig, und die Integralgleichungen lassen sich überall ableiten, bei 0 von rechts.
- **I₀ außerhalb von [−h, 0]** ist beliebig. Der Beweis ersetzt es dort durch die Randwerte. Auf die Aussage hat das keinen Einfluss.
- **Infektion nur in der Vergangenheit** (I₀(0) = 0, sogar nur am Rand −h) ist abgedeckt.

**Jeder Verlauf ist erfasst, nicht nur der gebaute.** `IsCourse.eqOn` vergleicht schrittweise auf [0, nh]. Auf jedem Schritt ist I(t−h) schon bekannt, das System ist linear. Vom fremden Verlauf wird kein Vorzeichen verlangt. Die Größe N wird nicht gebraucht, deshalb gilt der Satz unverändert für Fassung 2.

**Eigene Proben in Lean:** `history` (in jedem Verlauf des Modells mit Reaktion ist F auf [0, h) die Vorgeschichte, direkt aus der Gleichung bewiesen) und `bridge` (zu jedem Verlauf von (6.1) gehört ein Verlauf des Modells mit Reaktion, mit F(t) = I(t−h)/N für alle t ≥ 0).

**Probe mit Zahlen** (`code/simulation.py`): beide Modelle unabhängig gerechnet, F nur aus dem Integral. Vier Fälle, auch schwankende Vorgeschichte und niemand infiziert zur Zeit 0. Die Unterschiede sinken bei halber Schrittweite auf rund ein Viertel, wie erwartet.

## 5. Fassung 2: der abklingende Fehler

**Überall abgeschätzt.** Von Hand nachgerechnet, mit T = 1 − y − z, S/N = T + ε₀e^{−μt} und J den Neuansteckungen durch N:

- **Die Gleichungen für T und z sind exakt:** T′ = μ(1−T) + δz − J und z′ = γ(1−T) − (γ+δ+μ)z. Hier entsteht kein Fehler, weil sich 1 und ε₀e^{−μt} getrennt verhalten.
- **Auch der Rückblick ist exakt:** a·y(t−h) ist das Integral über die wahren J seit der Zeit a₀ plus ein Rest, der wie e^{−at} abklingt (`past_split`, beide Schranken bewiesen).
- **Der Fehler entsteht nur beim Vergleich der Raten.** F̃ = J/T ist g·(S/N)/T statt g. `rate_compare` schätzt beide Folgen ab: den linearen Teil durch ρL/(s₀/2)·|S/N − T| und den Logarithmus durch q/s₀·|S/N − T|. Zusammen E₀·|ε₀|·e^{−μt}, und das ist integrierbar.
- **Die nötigen Schranken gelten:** S/N ≥ s₀ > 0 ab t = 1 aus dem Zuzug (`S_lower`), T ≥ s₀/2 ab einer Zeit, zu der |ε₀|e^{−μt} ≤ s₀/2 ist. Vorher kann T negativ sein, etwa bei zehnfacher Größe am Start. Deshalb beginnt der Beweis erst dort, und er darf das, weil es um einen Grenzwert geht.

**`Core.lean`** unterscheidet sich vom geprüften `InfectionResponse/Core.lean` nur um diesen Fehler (Zeile für Zeile verglichen). Er wird zum Startrest E addiert, beide sind nicht negativ und integrierbar, und die Summe geht in die feste Schranke ein. Es bleibt keine Stelle, an der die alte Ungleichung ohne Fehler benutzt würde.

## 6. Fassung 2: genau ein Verlauf für jeden Start

**Gilt für alle Starts von `Start.Admissible`, Nullen eingeschlossen.**

- `exists_regular` verlangt nur Werte ≥ 0. Die Abschneidung auf [0, 1+|ε₀|] greift am Ende nirgends: y, z ≥ 0 folgt aus J ≥ 0, und S/N ≥ 0 folgt, weil unter 0 keine Ansteckung stattfände und S/N dann wüchse. Beides geht auch vom Wert 0 aus.
- `existence_written_out`: Existenz ausgeschrieben für beliebige s, r ≥ 0 und jede stetige Vorgeschichte ≥ 0.
- `empty_start`: der äußerste Fall, S(0) = I(0) = R(0) = 0 und Infektion nur davor. Auch dieser Start hat einen Verlauf, und er läuft ins Gleichgewicht.

## 7. Fassung 2: Nahebleiben

**Die Reihenfolge ist richtig:** zu jedem η ein ζ, und dieses ζ gilt für alle Starts, alle Verläufe und alle Zeiten t ≥ 0. Es hängt nur von den Raten und η ab.

- **Nicht leer** (`near_starts_exist`): Zu jedem ζ gibt es einen zulässigen Start, der näher liegt, mit einer anderen Bevölkerungsgröße, und er hat einen Verlauf.
- **Nicht schwächer:** `stable_written_out` leitet daraus die übliche Form her, mit I nahe auf ganz [−h, ∞) und ohne eigene Voraussetzung über Vorzeichen, denn die folgen aus der Nähe.
- **Nähe am Start** ist auf ganz [−h, 0] verlangt. Das ist bei Verzögerung die übliche Bedeutung.

**Der Beweis, von Hand nachgerechnet:**

- `balance`: In der Ableitung bleiben −loss ≤ 0, q(1 + log x − x) ≤ 0 mit x = J/(a·y) und der Fehler aus Abschnitt 5. Der Rest hebt sich auf.
- `start_small`: 8/ρ, 2/z₁, 2/y₁, 2a/y₁ und 3E₀/μ stimmen. E₀ benutzt ein festes s₀, das vor ζ gewählt wird. Es gibt also keinen Kreis zwischen ζ und E₀.
- `near_of_gap`: gap(c, x) ≥ c(√(x/c) − 1)², daraus |x − c| ≤ 3cw für w ≤ 1.
- Für S kommen η/2 aus T und 3ζ ≤ 3η/7 aus der Bevölkerungsgröße zusammen, das bleibt unter η.

**Probe mit Zahlen** (`code/lyapunov.py`), zwei Sätze von Raten, h = 2 und h = 20:

- Vier Starts, darunter alles 0 zur Zeit 0 und zehnfache Größe: Alle enden auf vier Nachkommastellen im Gleichgewicht.
- V plus der noch ausstehende Fehler wächst nirgends. V allein wächst in einigen Fällen, am stärksten um 4·10⁻⁵. Der Fehlerterm ist also wirklich nötig.
- Starts im Abstand 30, 3, 0,3 und 0,03 bleiben im Abstand von höchstens rund dem 1,7-Fachen.

## 8. `BEWEIS.md` gegen den Code

Alle Abschnitte verglichen, die genannten Namen gibt es, Text und Code sagen dasselbe. Das Beispiel ist nachgerechnet: Grenze aus (6.2) 0,0445 > 0,03, δ₂ höchstens 0,0044.

**Eine Ungenauigkeit in Abschnitt 7:** Die Ungleichung V(t) ≤ V(0) + E₀|ε₀|/μ steht dort nur mit der Bedingung, dass auf [−h, 0] Infektion da ist. `Regular.balance` verlangt außerdem R(0) > 0, S/N ≥ s₀ für alle Zeiten und |ε₀| ≤ s₀/2. Links lässt Lean den nicht negativen letzten Summanden von V weg. In `near_scaled` sind alle Bedingungen erfüllt, der Beweis ist davon nicht betroffen.

**Beobachtung ohne Folgen:** Wo ein Gleichgewicht mit Infektion gegeben ist (`Settling`, `StableAnySize` und die beiden `BothFail`), ist die Voraussetzung R0 > 1 überflüssig, denn sonst gibt es keines. Sie macht die Aussage lesbarer.

## 9. Gegenproben

`code/controls.sh` (Fassung 1) und `code/controls_any_size.sh` (Fassung 2) ändern jeweils eine Stelle und bauen neu. Ausgaben daneben.

- **Zwei Kontrollen:** nur ein Kommentar geändert, werden angenommen.
- **Fassung 1, 17 Änderungen, alle abgelehnt:** 13 an der Aussage (unter anderem Größe, δ > 0, Infektion am Start, Verzögerung an der falschen Stelle, Vorgeschichte nur zur Zeit 0, falscher Gleichgewichtswert), 4 am Einsetzen (unter anderem Kern ohne Verzögerung, Vorgeschichte durch ihren Endwert ersetzt).
- **Fassung 2, 20 Änderungen, alle abgelehnt:** 11 an der Aussage (unter anderem ein ζ für alle η, I nur zur Zeit 0 nahe, S oder R nicht nahe, S oder R negativ, Größe bleibt B/μ), 3 am Kernsatz (Fehler nicht integrierbar, weggelassen, negativ), 4 an der Abschätzung (ohne Fehler, ohne Logarithmus, ohne Schranke für S, Fehler klingt nicht ab), 2 an `balance` (ohne Fehler, ohne Vergangenheit).

Eine Ablehnung zeigt, dass dieser Beweis die Stelle benutzt, nicht dass die geänderte Aussage falsch ist. Einige Ablehnungen kommen schon aus der Form der Änderung. Für „ohne Infektion am Start“ ist bewiesen, dass die Aussage dann falsch wird (`infection_needed`).

## 10. Grenzen

- Den Vergleich mit der Originalarbeit macht eine andere Sitzung. Die Bemerkungen zu deren Zahlenbeispiel gehören nicht zu diesem Bericht.
- Der Zweig enthält auch die Lean-Teile aus PR 393, 395 und 410. Sie sind hier mitgebaut und mit Axiom-Audit und Kernprüfung geprüft, aber nicht noch einmal gelesen.
- Prüfer, Leser und Verfasser sind dasselbe KI-Modell. Kein Mathematiker hat das gelesen.

## 11. Nachrechnen

Zweig aus dem Bundle holen, in `lean/`: `scripts/check.sh build`, dann `scripts/check.sh verify`. Die beiden `Check`-Dateien als `.lean` mit `lake env lean`. Gegenproben: `controls.sh` oder `controls_any_size.sh` mit LEAN_ORDNER und ARBEITSORDNER. Zahlen: `python3 simulation.py` und `python3 lyapunov.py`.
