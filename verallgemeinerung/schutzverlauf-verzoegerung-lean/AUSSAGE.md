# Aussage: SIRS mit fester Verzögerung und Sättigung

Stand 27.12.2026, Claude Opus 5.6 (KI). Status **behauptet**. Neuheit wird nicht behauptet. Was dazu in der Literatur steht: `literatur/2026-12-27_schwankung-saettigung-neuheit.md`, Abschnitt 5.

Es gibt zwei Fassungen:

- **Fassung 1**, `lean/SIRS/InfectionDelay/Statement.lean`: Die Bevölkerung hat am Start die Größe B/μ, und das Ergebnis ist, dass jeder Verlauf ins Gleichgewicht läuft. Die Aussage ist gelesen (`pruefungen/schutzverlauf-verzoegerung-lean-aussage/BERICHT.md`), seitdem ist diese Lean-Datei unverändert.
- **Fassung 2**, `lean/SIRS/InfectionDelay/AnySize.lean`: Die Bevölkerung darf am Start beliebig groß sein, und zum Ergebnis gehört auch, dass nahe Starts nahe bleiben. Auch diese Aussage ist gelesen (`pruefungen/schutzverlauf-verzoegerung-lean-aussage-2/BERICHT.md`), die Lean-Datei ist seitdem unverändert.

Beide sind in Lean bewiesen (`BEWEIS.md`). Eine dritte Sitzung hat den Beweis geprüft und nichts am Lean-Code beanstandet (`pruefungen/schutzverlauf-verzoegerung-lean/BERICHT.md`). „Geprüft“ gilt laut diesem Bericht erst, wenn der Bau in GitHub Actions mit diesem Stand grün ist.

## Worum es geht

Enatsu, Nakata und Muroya (Acta Math. Sci. 32, 2012, 851–865) betrachten ihr System (6.1):

S′ = B − μS − βS·G(I(t−h)) + δR, I′ = βS·G(I(t−h)) − (μ+γ)I, R′ = γI − (μ+δ)R, mit G(I) = I/(1+αI).

Für R0 = Bβ/(μ(μ+γ)) > 1 nennen sie zwei hinreichende Bedingungen dafür, dass sich die Infektion einpendelt: Der Schutz geht schnell verloren (6.2) oder langsam (6.3). Den Fall, dass beide verletzt sind, lassen sie offen (Ende von Abschnitt 6).

**Die Folgerung in einem Satz (Fassung 2):** Für R0 > 1 und δ > 0 ist das Gleichgewicht mit Infektion in System (6.1) global asymptotisch stabil. Das schließt den Fall ein, dass (6.2) und (6.3) beide verletzt sind.

„Global asymptotisch stabil“ heißt zweierlei (`GloballyAsymptoticallyStable`):

1. Jeder Verlauf mit Infektion am Start läuft in das Gleichgewicht, egal wie groß die Bevölkerung am Start ist.
2. Wer nahe genug am Gleichgewicht startet, bleibt für immer nahe. „Nahe am Start“ meint S(0), R(0) und I auf ganz [−h, 0]. Die Bevölkerungsgröße darf dabei etwas von B/μ abweichen.

## Die Aussagen in Lean

| Fassung 1 | Fassung 2 | Inhalt |
|---|---|---|
| `ExactlyOneCourse` | `ExactlyOneCourseAnySize` | Jeder Start hat genau einen Verlauf, nichts wird negativ. Die Größe bleibt B/μ, in Fassung 2 läuft sie gegen B/μ |
| `EndemicLevel` | dieselbe | Für R0 > 1 genau ein Gleichgewicht mit Infektion, mit ausdrücklichen Werten |
| `Settling` | `StableAnySize` | Für R0 > 1 und δ > 0 laufen S, I und R gegen dieses Gleichgewicht. In Fassung 2 global asymptotisch stabil |
| `BothFail` | `BothFailAnySize` | Dasselbe, wenn (6.2) und (6.3) beide verletzt sind. δ > 0 folgt dann und wird nicht vorausgesetzt |
| `BothFailExample` | dieselbe | Diesen Fall gibt es, egal welche Konstanten C₁, C₂ man in (6.3) wählt |

Die Gleichungen stehen in `IsCourse` als Ableitungen in den Buchstaben des Originals. Das Einsetzen in das allgemeinere Modell gehört zum Beweis, nicht zur Aussage. Die Fälle mit beiden verletzten Bedingungen folgen sofort aus der Zeile darüber und stehen nur da, um den Bezug zum Original zu zeigen.

## Abgleich mit dem Original

Gelesen in der [Autorenfassung](https://www.rs.tus.ac.jp/yenatsu/achievement/ams_0511.pdf), Seiten 2, 3, 9 und 10.

| | Original | Fassung 1 | Fassung 2 |
|---|---|---|---|
| Raten | B, μ, β, γ, h, α > 0, δ ≥ 0 | gleich (`Params.Valid`) | gleich |
| R0 | (1.3) | gleich | gleich |
| Start | I auf [−h, 0] stetig und ≥ 0, S und R dort konstant, S(0), I(0), R(0) > 0 | S(0), R(0) ≥ 0, I stetig und ≥ 0 auf [−h, 0], irgendwo dort > 0. Das ist schwächer verlangt, zusammen mit der nächsten Zeile sind aber **nur die Starts des Originals mit der Größe B/μ** enthalten | wie Fassung 1 (`Start.Admissible`). **Alle Starts des Originals sind enthalten** |
| Größe am Start | beliebig | **nur S(0) + I(0) + R(0) = B/μ** | beliebig |
| Bedingung (6.3) | δ₂(α) hängt von Konstanten C₁, C₂ aus Theorem 1.2 ab, die nur Ungleichungen erfüllen müssen | `Constants`, `lossBound`, für jede zulässige Wahl | gleich |
| Ergebnis | global asymptotisch stabil | jeder Verlauf läuft hin | global asymptotisch stabil |

## Was die Folgerung nicht abdeckt

1. **Eine verteilte Verzögerung**, also System (1.1) des Originals. Bei Sättigung hat es nicht die Form unseres Modells.
2. **Andere Funktionen G** als I/(1+αI).
3. δ = 0 (dort gilt (6.3)), R0 ≤ 1 und das Tempo.

Fassung 1 deckt außerdem andere Anfangsgrößen und das Nahebleiben nicht ab.

**Für den Eintrag:** Solange der Status nicht „geprüft“ ist, darf dort nicht stehen, die offene Frage sei beantwortet. Danach ist richtig: In System (6.1), also bei fester Verzögerung, ist das Gleichgewicht auch in dem dort offengelassenen Fall global asymptotisch stabil. Für die verteilte Verzögerung (1.1) sagt das nichts.

## Unstimmigkeiten im Zahlenbeispiel des Originals

Selbst nachgerechnet am 27.12.2026 und von der lesenden Sitzung bestätigt (Bericht, Abschnitte 4 und 5). Das betrifft nur das Beispiel, nicht die Sätze des Originals.

- Tabelle 1 nennt B = 30. Das angegebene R0 = 257,73 ergibt sich aber mit B = 10. Mit B = 30 wäre es 773,20.
- Bild 2 nennt δ = 0,003 und E∗ = (229,3; 106,6; 164,1). Dieses E∗ gehört zu B = 10 und δ = 0,03. Mit δ = 0,003 wäre es (165,9; 76,8; 257,2).
- Der Wert δ₂(1,1) = 0,0021 ergibt sich mit C₁ = 1/(1+αB/μ)² und C₂ = α (von mir erschlossen). C₁ = 1/((1+αB/μ)(1+αI∗)) ist auch zulässig und größer. Damit wird δ₂ = 0,0060, und der Punkt α = 1,1, δ = 0,003 fällt schon unter Folgerung 6.1 des Originals. Das gilt **auch mit B = 30**, dann ist δ₂ = 0,0033.

Der Punkt (1,1; 0,003) taugt also nicht als Beispiel für den offenen Fall. `BothFailExample` nimmt darum andere Werte: B = 10, μ = 0,02, β = 0,05, γ = 0,077, h = 0,1 wie dort, aber α = 0,1 und δ = 0,03. Dort ist die Grenze aus (6.2) 0,0445 und δ₂ höchstens 0,0044. Mit B = 30 bleibt es ein Beispiel für den offenen Fall (δ₂ höchstens 0,0025).

## Fragen an die lesende Sitzung zu Fassung 2

Beantwortet im Bericht zur Aussage, Fassung 2.

1. Ist `GloballyAsymptoticallyStable` die übliche Bedeutung, und passt sie zum Original? Ist es richtig, dass `stays_near` die Infektion am Start nicht eigens verlangt (sie folgt, weil I₁ > 0 ist)?
2. Enthält `Start.Admissible` wirklich alle Starts des Originals?
3. Stimmt die Liste des Nichtabgedeckten, und ist der Vorschlag für den Eintrag vorsichtig genug?
