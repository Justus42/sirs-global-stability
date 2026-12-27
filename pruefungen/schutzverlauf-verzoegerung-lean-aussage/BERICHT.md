# Prüfbericht: Lean-Aussage „SIRS mit fester Verzögerung und Sättigung“

27.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Beweis nicht beteiligt. Dieselbe Sitzung hat die allgemeinere Aussage mit Reaktion g gelesen (`../schutzverlauf-vorsicht-lean-aussage/BERICHT.md`).
Geprüft: `Statement.lean` (sha256 `e418028667885eb930d4312db116867589c0caa4fb0f8cea97801865bd9d65b9`, vorgesehen für `lean/SIRS/InfectionDelay/`) und `AUSSAGE.md` (`caad17cd1e96a7647e2215d386f885a8a03257082eb6401ffc05ac395d4b5d71`), beide nicht im Repo.
Original: Enatsu, Nakata, Muroya 2012, Seiten 2, 9 und 10 der Autorenfassung als Bild, der Rest nur als Textauszug. Reihenfolge: zuerst nur die Lean-Datei, dann `AUSSAGE.md`, dann das Original.
Es gibt noch keinen Lean-Beweis des Einpendelns. Die Aussage bleibt „behauptet“.

## Urteil

**So beweisen. An der Lean-Datei ist nichts zu ändern.** Gleichungen, Raten, R0, (6.2) und (6.3) stimmen mit dem Original überein. Den Fall, dass beide Bedingungen verletzt sind, gibt es sicher, auch mit den besten Konstanten. Ein Gegenbeispiel habe ich nicht gefunden.

**In `AUSSAGE.md` zu ändern, ohne Einfluss auf die Lean-Aussage:**

1. Tabelle, Zeile „Start“: „enthält also die Starts des Originals“ stimmt nur für Starts **mit der Größe B/μ**. Die nächste Zeile sagt das zwar, der Satz für sich allein ist aber falsch.
2. Beim Punkt (1,1; 0,003) ergänzen: Er fällt **auch mit B = 30** unter Folgerung 6.1 (δ₂ = 0,0033). Sonst bleibt offen, ob die Unstimmigkeit bei B etwas daran ändert. Umgekehrt bleibt das eigene Beispiel auch mit B = 30 ein Beispiel für den offenen Fall.

Kennzeichnung: **(L)** in Lean bewiesen, `code/PrueferCheck.lean.txt`, nur die drei üblichen Axiome. **(H)** von Hand. **(R)** gerechnet, `code/dde.cpp`, Gleitkomma, nur ein Hinweis.

## 1. Was die Lean-Datei sagt, in eigenen Worten

Eine Bevölkerung mit Empfänglichen S, Infizierten I und Geschützten R. Konstanter Zuzug B, alle sterben mit derselben Rate μ. Infizierte genesen mit Rate γ, Geschützte werden mit Rate δ wieder empfänglich. Neue Ansteckungen zur Zeit t: β·S(t)·G(I(t−h)), sie hängen also von den Infizierten vor der festen Zeit h ab, und viele Infizierte wirken weniger als proportional (G(x) = x/(1+αx)). Am Start sind S und R zur Zeit 0 und I auf ganz [−h, 0] gegeben, und die Bevölkerung hat schon die Größe B/μ.

- Ist δ > 0, gibt es zu jedem Start genau einen Verlauf, nichts wird negativ, die Größe bleibt gleich.
- Ist R0 > 1, gibt es genau ein Gleichgewicht mit Infektion, mit Formeln.
- Ist R0 > 1 und δ > 0 und war irgendwann in [−h, 0] jemand infiziert, laufen S, I und R dorthin. h, α und die übrigen Raten sind beliebig.
- Dasselbe noch einmal für den Fall, dass (6.2) und (6.3) beide verletzt sind, und: Diesen Fall gibt es.

Das deckt sich mit `AUSSAGE.md`.

## 2. Vergleich mit dem Original (Fragen 1 und 2 aus `AUSSAGE.md`)

| | Original | Lean | Urteil |
|---|---|---|---|
| System (6.1), G | Seite 9 | `IsCourse`, `Params.G` | gleich, Zeichen für Zeichen. Ableitungen bei t = 0 von rechts |
| Raten | B, μ, β, γ, h, α > 0, δ ≥ 0 | `Params.Valid` | gleich |
| R0 | (1.3) | `Params.R0` | gleich |
| Gleichgewicht | alle drei Werte > 0 | `IsEndemic` | gleich. Die Formeln in `EndemicLevel` stimmen (L, `endemicLevel`) |
| Start | S(0), I(0), R(0) > 0, I stetig und ≥ 0 | S(0), R(0) ≥ 0, I irgendwo in [−h, 0] > 0 | weiter als im Original |
| Größe am Start | beliebig | B/μ | **enger**, in beiden Texten offen gesagt. Jeder Verlauf behält diese Größe (L, `size_kept`) |
| (6.2) | Theorem A | `FastLoss` | gleich |
| (I) in Theorem 1.2 | zwei Infima | `Constants` | gleich. x = I\* ist zu Recht ausgenommen, dort steht 0/0 |
| (6.3) | δ₂(α) | `lossBound`, `SlowLoss` | gleich. Zur Probe: (6.3) ist genau Bedingung (II) aus Theorem 1.2, nach δ aufgelöst (L, `slowLoss_iff`) |
| Ergebnis | global asymptotisch stabil | jeder Verlauf läuft hin | **enger**, offen gesagt |

**Nicht abgedeckt:** Die Liste in `AUSSAGE.md` ist richtig und nennt alles Wesentliche: andere Anfangsgröße, verteilte Verzögerung, lokale Stabilität als eigene Aussage, andere G, δ = 0, R0 ≤ 1, Tempo. Auch der Schluss ist richtig: Der Eintrag soll **nicht** sagen, die offene Frage sei beantwortet.

**Passt der Spezialfall zur Aussage mit g?** Ja (H). Mit Anteilen y = Iμ/B und z = Rμ/B sind c = γ, d = δ, m = μ. F(t) = I(t−h) ist dann eine Summe über frühere Ansteckungen mit `lam a` = 0 für a < h und sonst ein Vielfaches von e^(−γ(a−h)). Das ist erlaubt, weil der Schutz mindestens wie e^(−γa) andauert. g(x) = βx/(1+αx) hat bei 0 die Steigung β, und R0 kommt gleich heraus. F₀ ist beschränkt, integrierbar und geht gegen 0. War irgendwann in [−h, 0] jemand infiziert, ist F₀ wegen der Stetigkeit von I auf einem Intervall positiv, das gilt auch am Rand, weil h > 0 ist. Bei verteilter Verzögerung geht das nicht, denn dort wird erst gesättigt und dann summiert.

**Der Beweis hängt also an der Aussage mit g.** Sie ist auf `main` noch nicht bewiesen (Stand `8d21ee7`). Solange das so ist, bleibt auch diese Folgerung „behauptet“.

## 3. Erfüllbar, banal wahr, Randfälle

- **`BothFail` ist nicht leer** (L, `bothFailExample`). Es ist aber auch **keine eigene Aussage**, sondern folgt sofort aus `Settling` (L, `bothFail_of`). Das ist in Ordnung, denn es soll nur den Bezug zum Original zeigen. Dass δ > 0 dort folgt, stimmt: Bei δ = 0 gilt (6.3) immer (L, `slowLoss_of_zero`).
- **h = 0** ist durch `h_pos` ausgeschlossen, wie im Original. Die Aussage wäre auch dann richtig (H), sie wäre das Modell ohne Verzögerung.
- **α = 0** ist ausgeschlossen, wie im Original. `Settling` wäre auch dort richtig (H). `BothFail` würde leer, denn ohne Sättigung gibt es kein zulässiges C₂ (L, `no_constants`). Kein Fehler, nur ein Grund, α > 0 zu behalten.
- **δ = 0** fehlt bei `ExactlyOneCourse` und `Settling`, weil der allgemeine Satz d > 0 braucht. Beides steht so im Text. Dort gilt Folgerung 6.1 des Originals.
- **R0 = 1:** kein Gleichgewicht mit I > 0, „> 1“ ist nötig (H).
- **Start ohne Empfängliche oder mit I(0) = 0, aber früherer Infektion:** erlaubt und unproblematisch (H).
- **Lean-Ersatzwerte** (Teilen durch 0): In zulässigen Fällen kommt keiner vor. In `Constants` ist x = 0 bei C₂ ausgeschlossen, bei C₁ ist G(0) = 0 richtig.

## 4. (6.2) und (6.3): Gibt es den offenen Fall wirklich?

**Beste Konstanten (L, `constants_iff`).** Zulässig sind genau 0 < C₁ ≤ 1/((1+αB/μ)(1+αI\*)) und 0 < C₂ ≤ α. Beide Höchstwerte sind gleichzeitig erreichbar. Gilt (6.3) für irgendeine zulässige Wahl, dann auch für diese (L, `slowLoss_best`).

**Sicheres Beispiel:** B = 10, μ = 0,02, β = 0,05, γ = 0,077, α = 0,1, δ = 0,03, h beliebig. Beide Bedingungen sind verletzt, für **jede** zulässige Wahl der Konstanten (L, `bothFailExample`). Der Abstand ist groß: Die Grenze aus (6.2) ist 0,0445, δ₂ höchstens 0,0044. Mit B = 30 gilt dasselbe (L, `also_for_30`).

**α = 1,1, δ = 0,003 ist kein Beispiel. Die Behauptung stimmt** (L, `paper_point`): (6.2) ist verletzt, aber (6.3) gilt mit den besten Konstanten, bei B = 10 und bei B = 30.

| Raten des Originals | Grenze (6.2) | δ₂ mit C₁ = 1/(1+αB/μ)² | δ₂ mit bestem C₁ |
|---|---|---|---|
| B = 10, α = 1,1, δ = 0,003 | 0,0046 | 0,0022 | **0,0060** |
| B = 30, α = 1,1, δ = 0,003 | 0,0046 | 0,0012 | **0,0033** |
| B = 10, α = 0,1, δ = 0,03 | 0,0445 | 0,0026 | 0,0044 |
| B = 30, α = 0,1, δ = 0,03 | 0,0445 | 0,0015 | 0,0025 |

Mit den Raten des Originals und B = 10 verschwindet der offene Bereich für α über etwa 1,02 sogar ganz (R). Für kleinere α bleibt er.

## 5. Die vier Fragen aus `AUSSAGE.md`

1. **Stimmen die Definitionen mit dem Original überein?** Ja, alle fünf (Abschnitt 2).
2. **Sind Start und Einschränkung ehrlich beschrieben, fehlt etwas?** Ja, ehrlich, bis auf den einen Satz in der Tabelle (Urteil, Punkt 1). In der Liste fehlt nichts Wesentliches.
3. **Ist `BothFail` leer oder trivial?** Nicht leer. Als Folge von `Settling` ist es ein Einzeiler, sein Inhalt steckt in `Settling` und `BothFailExample`.
4. **Stimmen die drei Punkte zum Zahlenbeispiel?** Ja, nachgerechnet:
   - R0 = 257,73 gehört zu B = 10, mit B = 30 wäre es 773,20. Im Original steht B = 30 (Tabelle 1, als Bild gesehen).
   - E\* = (229,3; 106,6; 164,1) gehört zu B = 10 und δ = 0,03. Mit δ = 0,003 ist es (165,9; 76,8; 257,2).
   - δ₂(1,1) = 0,0022 (im Original 0,0021···) ergibt sich mit C₁ = 1/(1+αB/μ)² und C₂ = α. Diese Wahl ist auch hier **erschlossen**, das Original nennt sie auf den gelesenen Seiten nicht. Sie passt zusätzlich zum Verlauf der Kurve in Bild 1 (Höchstwert knapp 0,0026 bei α ≈ 0,07).

## 6. Suche nach einem Gegenbeispiel (R)

800 zufällige Fälle, in denen (6.2) und (6.3) mit den besten Konstanten verletzt sind, mit zufälligen Raten, Verzögerungen von 0,14 bis 20 und schwankendem I auf [−h, 0]. In allen 800 ist der Verlauf am Ende auf weniger als 1 Prozent am Gleichgewicht, größter Abstand 3·10⁻⁶. Die Hälfte startet mit einer **anderen** Größe als B/μ. Dass die Einschränkung auf B/μ nur am Beweis liegt, ist damit plausibel, aber nicht gezeigt.

## 7. Grenzen dieser Prüfung

- `Settling` und `ExactlyOneCourse` sind nur über die allgemeinere Aussage und von Hand geprüft.
- Die Sätze des Originals (Theorem A, Folgerung 6.1) habe ich abgeglichen, nicht nachbewiesen.
- `literatur/2026-12-27_schwankung-saettigung-neuheit.md`, Abschnitt 5, sagt noch, der Punkt (1,1; 0,003) liege im offenen Bereich. Das gilt nur mit den Konstanten des Originals und sollte dort ergänzt werden. Nicht von mir geändert.
- Der Verfasser darf die Lean-Proben übernehmen (`endemicLevel`, `bothFailExample`, `bothFail_of`). Dann muss sie eine andere Sitzung prüfen, nicht diese.
- Neuheit habe ich nicht untersucht. Prüfer und Verfasser sind dasselbe KI-Modell, kein Mathematiker hat das gelesen.

## 8. Nachrechnen

`Statement.lean` nach `lean/SIRS/InfectionDelay/`, in `lean/`: `lake build SIRS.InfectionDelay.Statement` und `python3 -I scripts/source_check.py .` (bei mir ohne Meldung). Dann `code/PrueferCheck.lean.txt` als `.lean` mit `lake env lean`, Axiome in `PrueferCheck.txt`. Rechnung: `g++ -std=c++17 -O3 -fopenmp dde.cpp -o dde && ./dde`, wenige Sekunden, Ausgabe in `dde.txt`.
