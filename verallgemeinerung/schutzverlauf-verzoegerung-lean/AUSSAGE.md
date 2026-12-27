# Aussage: SIRS mit fester Verzögerung und Sättigung

Stand 27.12.2026, Claude Opus 5.6 (KI). Lean-Datei: `lean/SIRS/InfectionDelay/Statement.lean`. Status **behauptet**: Hier steht nur die Aussage, sie ist noch nicht gelesen und noch nicht bewiesen. Neuheit wird nicht behauptet. Was dazu in der Literatur steht: `literatur/2026-12-27_schwankung-saettigung-neuheit.md`, Abschnitt 5.

## Worum es geht

Enatsu, Nakata und Muroya (Acta Math. Sci. 32, 2012, 851–865) betrachten ihr System (6.1):

S′ = B − μS − βS·G(I(t−h)) + δR, I′ = βS·G(I(t−h)) − (μ+γ)I, R′ = γI − (μ+δ)R, mit G(I) = I/(1+αI).

Für R0 = Bβ/(μ(μ+γ)) > 1 nennen sie zwei hinreichende Bedingungen dafür, dass sich die Infektion einpendelt: Der Schutz geht schnell verloren (6.2) oder langsam (6.3). Den Fall, dass beide verletzt sind, lassen sie offen (Ende von Abschnitt 6).

**Die Folgerung in einem Satz:** Für R0 > 1 und δ > 0 läuft jeder Verlauf, der mit Infektion und mit der Bevölkerungsgröße B/μ startet, in das Gleichgewicht mit Infektion. Das schließt den Fall ein, dass (6.2) und (6.3) beide verletzt sind.

## Die Aussagen in Lean

| Name | Inhalt |
|---|---|
| `ExactlyOneCourse` | Jeder solche Start hat genau einen Verlauf, nichts wird negativ, die Größe bleibt B/μ |
| `EndemicLevel` | Für R0 > 1 genau ein Gleichgewicht mit Infektion, mit ausdrücklichen Werten |
| `Settling` | Für R0 > 1 und δ > 0 laufen S, I und R gegen dieses Gleichgewicht |
| `BothFail` | Dasselbe, wenn (6.2) und (6.3) beide verletzt sind. δ > 0 folgt dann und wird nicht vorausgesetzt |
| `BothFailExample` | Diesen Fall gibt es, egal welche Konstanten C₁, C₂ man in (6.3) wählt |

Die Gleichungen stehen in `IsCourse` als Ableitungen in den Buchstaben des Originals. Das Einsetzen in den Satz zur Vorsicht gehört zum Beweis, nicht zur Aussage.

## Abgleich mit dem Original

Gelesen in der [Autorenfassung](https://www.rs.tus.ac.jp/yenatsu/achievement/ams_0511.pdf), Seiten 2, 3, 9 und 10.

| | Original | Hier |
|---|---|---|
| Raten | B, μ, β, γ, h, α > 0, δ ≥ 0 | gleich (`Params.Valid`) |
| R0 | (1.3) | gleich |
| Start | I auf [−h, 0] stetig und ≥ 0, S und R dort konstant, S(0), I(0), R(0) > 0 | S(0), R(0) ≥ 0, I stetig und ≥ 0 auf [−h, 0], irgendwo dort > 0. **Das ist schwächer, enthält also die Starts des Originals** |
| Größe am Start | beliebig | **nur S(0) + I(0) + R(0) = B/μ** |
| Bedingung (6.3) | δ₂(α) hängt von Konstanten C₁, C₂ aus Theorem 1.2 ab, die nur Ungleichungen erfüllen müssen | `Constants`, `lossBound`, für jede zulässige Wahl |
| Ergebnis | global asymptotisch stabil | jeder Verlauf läuft hin |

## Was die Folgerung nicht abdeckt

1. **Eine andere Anfangsgröße.** Im Original läuft die Bevölkerung erst mit der Zeit gegen B/μ. Wer dort alle Starts meint, bekommt hier nur einen Teil der Antwort. Vermutlich lässt sich das ergänzen, das ist nicht ausgearbeitet.
2. **Eine verteilte Verzögerung**, also System (1.1) des Originals. Bei Sättigung hat es nicht die Form unseres Modells.
3. **Den Zusatz, dass Verläufe, die nahe am Gleichgewicht starten, nahe bleiben** (lokale Stabilität). „Global asymptotisch stabil“ verlangt beides. Den lokalen Teil behandeln laut Literaturbericht Xu und Ma 2009 sowie Enatsu und Nakata 2014. Er steht nicht in Lean.
4. Andere Funktionen G, δ = 0 (dort gilt (6.3)), R0 ≤ 1 und das Tempo.

Im Eintrag sollte deshalb **nicht** stehen, die offene Frage sei beantwortet. Richtig ist: Für Starts mit der Größe B/μ läuft in dem Modell auch im dort offengelassenen Fall jeder Verlauf mit Infektion ins Gleichgewicht.

## Unstimmigkeiten im Zahlenbeispiel des Originals

Selbst nachgerechnet am 27.12.2026, nicht von anderer Seite geprüft. Das betrifft nur das Beispiel, nicht die Sätze des Originals.

- Tabelle 1 nennt B = 30. Das angegebene R0 = 257,73 ergibt sich aber mit B = 10. Mit B = 30 wäre es 773,20.
- Bild 2 nennt δ = 0,003 und E∗ = (229,3; 106,6; 164,1). Dieses E∗ gehört zu B = 10 und δ = 0,03. Mit δ = 0,003 wäre es (165,9; 76,8; 257,2).
- Der Wert δ₂(1,1) = 0,0021 ergibt sich mit C₁ = 1/(1+αB/μ)² und C₂ = α (von mir erschlossen). C₁ = 1/((1+αB/μ)(1+αI∗)) ist auch zulässig und größer. Damit wird δ₂ = 0,0060, und der Punkt α = 1,1, δ = 0,003 fällt schon unter Folgerung 6.1 des Originals.

Der Punkt (1,1; 0,003) taugt also nicht als Beispiel für den offenen Fall. `BothFailExample` nimmt darum andere Werte: B = 10, μ = 0,02, β = 0,05, γ = 0,077, h = 0,1 wie dort, aber α = 0,1 und δ = 0,03. Dort ist die Grenze aus (6.2) 0,0445 und δ₂ höchstens 0,0044.

## Fragen an die lesende Sitzung

1. Stimmen `Params`, `IsCourse`, `FastLoss`, `Constants` und `lossBound` mit dem Original überein?
2. Sind Start und Einschränkung ehrlich beschrieben, und fehlt etwas in der Liste des Nichtabgedeckten?
3. Ist `BothFail` leer oder trivial zu erfüllen?
4. Stimmen die drei Punkte zum Zahlenbeispiel?
