# Prüfung: Netzsatz mit geimpften Neugeborenen, Einschleppung, Pendlern, beliebigen Netzen, Umzug (Handbeweis)

24.12.2026, Prüfer: Claude Opus 5.6 (KI), eigene Sitzung, am Beweis nicht beteiligt. Verfasser und Prüfer sind dasselbe Modell. Kein Mathematiker hat das gelesen.
**Geprüfter Stand:** `verallgemeinerung/netzsatz-reisende/SATZ.md`, Commit `6ca4ae3` (sha256 `71a012d2…46c5`), dazu die Änderungen bis `bb2ffe9` (Abschnitt 6). Der Text ist noch nicht auf GitHub, er liegt im Projektordner. `TODESFAELLE.md` im selben Ordner kam während der Prüfung dazu und ist **nicht** geprüft.
Programme und Ausgaben: `code/netzsatz-reisende/`, `sh run_all.sh`, einige Minuten auf vier Kernen.
Abschnitt 1 bis 5 beschreiben die erste Fassung. **Alle Befunde sind inzwischen eingearbeitet und nachgelesen (Abschnitt 6).**

## 1. Urteil

| Aussage | Urteil |
|---|---|
| **1. Geimpfte Neugeborene** (Satz A) | **bestanden**, nur Anmerkung 2 in Abschnitt 6 |
| **2. Pendler** (Abschnitt 3) | **bestanden**, mit den Bedingungen aus Befund 7 |
| **3. Einschleppung** (Sätze B und C) | **bestanden.** Eine kleine Beweislücke, hier geschlossen (Befund 1) |
| **4. Beliebige Netze** (Satz D) | **Aussage bestanden, ein Beweisschritt ist so falsch**, Reparatur in Befund 2 |
| **5. Umzug** (Abschnitt 6) | **Gegenbeispiel mit fünf Städten bestätigt**, exakt und mit unabhängig geschriebenem Programm |

**Was das nicht heißt:** 1 bis 4 bleiben **behauptet**, nichts davon steht in Lean. Für 5 liegen jetzt zwei unabhängig geschriebene Programme mit strengem Nachweis vor, wie es Abschnitt 4 des Protokolls für Gegenbeispiele verlangt. Den Status setzt der Koordinator.
Ein Gegenbeispiel zu 1 bis 4 habe ich gesucht und nicht gefunden.

## 2. Befunde, nach Schwere

**Schwer: keine.**

### Mittel

1. **Satz B, Schritt 4: „dort V endlich und konstant“ ist nicht begründet.** V fällt nach den Handbeweisen nur auf der Grenzmenge Ω, nicht auf dem Verlauf selbst (dort kann x > X sein, und bei Städten nach [N] (a) fehlt die Vergangenheit). Dann folgt nicht sofort, dass V auf Ω konstant ist.
   *Reparatur:* Nimm einen Verlauf in Ω. Seine Grenzmenge für t → −∞ liegt in Ω, dort ist V konstant, also ist sie {E}. V startet also bei V(E) = 0, fällt und ist ≥ 0. Also ist V = 0 auf dem ganzen Verlauf, und Ω = {E}.
2. **Satz D, Fall R0(C) > 1: „jeder Block stabil“ stimmt nicht immer.** Hat ein früherer Teil genau R0 = 1, hat sein Block den Eigenwert 0. War ein früherer Teil mit R0 > 1 nie infiziert, ist sein Block sogar instabil. Die Linearisierung des Ganzen gibt dann keine Stabilität.
   *Reparatur:* Die früheren Teile konvergieren schon. Also löst C das Modell mit einer Kraft, die gegen 0 geht. E_C ist für das Grenzmodell exponentiell stabil. Ein Verlauf, der E_C zu beliebig späten Zeiten beliebig nahe kommt, läuft deshalb hinein. Die früheren Blöcke werden nicht gebraucht.
3. **Wortlaut zu Aussage 3.** „Keine Schwelle, ohne Bedingung an die Raten“ gilt nur mit (Q): Die Einschleppung muss jede Stadt erreichen können. Und mit (3): Es müssen neue Empfängliche entstehen. Die Sätze B und C nennen beides, die Tabelle in Abschnitt 1 nicht.
   Beispiel: Kommen nur Infizierte in einem Stadium an, das niemanden ansteckt, bleibt die Schwelle.

### Leicht

4. **Satz B, Schritt 4:** Dass die Rechengröße z ab Zeit 1 positiv ist, stimmt für [A] und [K], nicht für Städte nach [I], Teil B. Dort ist z = 1 − x − a − y (nach Teilen durch X) bei einem Start mit x > X anfangs negativ. Auf Ω ist sie positiv, das reicht.
5. **Satz D:** Nach der Umrechnung können ã und ỹ anfangs negativ sein. Für das Argument mit L fehlt der Satz, warum L trotzdem ≥ 0 ist: Bei h^∞ = 0 ist in C a_m = 0, und y_m > 0 kommt nur in Städten vor, deren zweites Stadium in C niemanden ansteckt.
6. **Abschnitt 6:** Gerechnet ist SIRS mit einem Stadium, der Netzsatz hat zwei. Es fehlt der Satz, dass das Beispiel überträgt: Bei κ = γ und W^A = W^I erfüllt a + y genau das SIRS-Modell.
7. **Pendler:** Der Zeitanteil muss auch zeitlich fest und in beiden Stadien gleich sein, und das Netz muss zusammenhängen (sonst Satz D). Im Text steht das verteilt, für den Klartext gehört es in einen Satz.
8. `simulate_import.py` hat h > 0 in jeder Stadt und keine Kontrolle, `lyapunov_import.py` nur κ = γ. Meine Programme decken Einschleppung in eine einzige Stadt und κ ≠ γ mit ab.

## 3. Was ich nachgeprüft habe

- **Satz A:** (2) exakt nachgerechnet, dazu X, die mittleren Dauern und das infektionsfreie Gleichgewicht. Gilt auch für p = 1, solange δ > 0 ist. Alle Voraussetzungen von `EveryNetworkTheorem` (`Params.Basic`) bleiben erfüllt. Weil dieser Satz in Lean steht, hängt Aussage 1 nur an der Umrechnung.
- **Satz B, Schritt 1 bis 3:** Existenz, Spektralradius < 1, Gewichte und die Formel für V' von Hand und mit sympy nachgeleitet. Die Summe über die Städte geht auf.
- **Die schwache Stelle 1 des Verfassers** (gilt die Ungleichung je Stadt für beliebige Ansteckung?): **Ja, und dafür braucht man die Handbeweise nicht.** In Lean hat jede Stadt ein Zertifikat (`Cert`, in `LateCert`, `PermanentCert`, `EarlyCert`, `RestCert`), dessen Funktion nur von dieser Stadt abhängt.
  Setze die Stadt mit ihren Raten und ihrem Gleichgewicht in ein Netz aus zwei Städten, in dem sie nur von der anderen angesteckt wird und diese δ = 0, μ > 0 hat. Dann nimmt die Kraft auf sie jeden positiven Wert an, und `Cert.le` ist genau die geschweifte Klammer ≤ 0.
  R0 kommt in diesen vier Dateien nicht vor. Das ist ein Argument auf Papier, kein neuer Lean-Beweis. Es deckt auch Städte nach [N] (a) und [I] Teil B ab.
- **Stabilität:** Re H > 0 nachgerechnet, auch für δ = 0. Die Schranke J_i* − x_i*h_i ≤ r a_i* stimmt.
- **Satz C:** Umrechnung exakt nachgerechnet. (3) ist genau „δ + μ(1 − p) > 0“ für das umgerechnete Modell. Der Schluss von K̃ auf alle Starts ist vollständig.
- **Pendler:** Formel für W von Hand hergeleitet. Bichara und Iggidr im Volltext nachgesehen (1703.04554v2, Abschnitt 5 und 6): Eindeutigkeit für (7) bewiesen, globale Stabilität „still under investigation“. Die Angabe im Text stimmt.
- **Umzug:** eigenes Programm mit S, I, R in absoluten Zahlen (15 Unbekannte statt 10), anderes Verfahren.
- **Nicht geprüft:** die übrige Literatur in Abschnitt 8, die Suche nach 2 bis 4 Städten, die Schätzungen zum Lean-Aufwand.

## 4. Eigene Rechnungen (Gleitkomma ist Hinweis, kein Beleg)

| Programm | Prüft | Ergebnis | Kontrolle |
|---|---|---|---|
| `exact.py` | Umrechnungen, V', Re H, exakt | stimmt | falsche Umrechnung fällt auf |
| `lyap.py` | V' ≤ 0 mit Einschleppung, κ ≤ γ, δ = 0 und κ > γ mit (0), h bis 10^(−12), oft nur in einer Stadt, auch R0 nahe 1. 800 Netze, 1,48 Millionen Zustände | nie > 0 | Gewichte 1/J*: 29 von 400. Ohne S: 120. Ohne 1 + θβ: 5 von 400, **schwach** |
| `sim.py` | alle Neugeborenen geimpft, Einschleppung in eine Stadt (10^(−2), 10^(−8)), infizierte Zuwanderer, nur infizierte Zuwanderer, R0 = 1 mit h = 10^(−6). 216 Netze, je 5 Starts | alle am Gleichgewicht, Abstand < 10^(−9) | Gleichgewicht von unten und von oben berechnet, gleich |
| `localsearch.py` | Suche nach instabilem Gleichgewicht, 1 bis 3 Städte, 148.000 Netze (die Zahl hängt vom Rechner ab, Suche auf Zeit) | keines | keine eigene |
| `reducible.py` | Ketten, auch R0 genau 1 und nie infizierte Teile, 8 Fälle | immer das vorhergesagte Gleichgewicht, bei R0 = 1 erwartungsgemäß langsam | keine |
| `movement.py` | 5 Städte: exakte Brüche, Kreisscheibe um eine Nullstelle und Sturm-Kette | **0,00072192 ± 0,03365737 i, sicher instabil, genau 2 Eigenwerte mit Re > 0** | gleiche Städte: 0. Zählverfahren an 9 bekannten Polynomen getestet |
| `movement.py` | 20 Städte: Kreisscheibe mit Ballarithmetik | 0,00995282 ± 0,04661902 i, sicher instabil. Zahl der instabilen Eigenwerte nicht nachgezählt | |
| `movement_sim.py` | 5 Städte, zwei Stadien, dazu kleine Ansteckung zwischen allen Städten | aus 1 % Abweichung werden dauerhafte Wellen, in Stadt 4 zwischen dem 0,016- und 4,7-Fachen des Gleichgewichts | ohne Umzug und mit 70-mal schnellerem Umzug: läuft ins Gleichgewicht |

Städte nach [N] (a) und [I] Teil B sind in `lyap.py` nicht enthalten, für sie steht das Lean-Argument in Abschnitt 3.
Bei `lyap.py` meldete der erste Lauf 36 Netze. Die näher angesehenen Fälle waren sämtlich das Gleichgewicht selbst, Rundung bei 10^(−23) bis 10^(−32). Zustände mit weniger als 0,1 % Abweichung sind seither ausgenommen, danach gab es keinen Treffer mehr.

## 5. Vorschlag für den Klartext

- **1:** Wird in jeder Stadt ein fester Anteil der Neugeborenen geimpft, gilt der Satz unverändert, solange neue Empfängliche entstehen.
- **3:** Wird die Infektion ständig von außen eingeschleppt, kann sie von dort jede Stadt erreichen und entstehen in jeder Stadt neue Empfängliche, gibt es genau ein Gleichgewicht, mit Infizierten in jeder Stadt, und jeder Verlauf läuft dorthin.
- **5:** Ziehen Menschen zwischen den Städten um, kann das Gleichgewicht instabil sein.

## 6. Nachtrag: Nachlesen der neuen Fassung

**Nachgelesen:** `SATZ.md`, sha256 `e05e14c3…15b7`, Commit `c0c9484` im Bundle, nur der Unterschied zu `6ca4ae3` (= geprüfter Stand `71a012d2…`). `TODESFAELLE.md` und die Programme dazu nicht.

**Urteil: Alle acht Befunde sind sachlich richtig eingearbeitet, nichts Mittleres oder Schweres ist offen.** Damit ist auch Satz D in dieser Fassung bestanden. Status weiter **behauptet**. Die Reparaturen zu Befund 1 und 2 stammen von mir und wurden vom Verfasser übernommen. Eine dritte Sitzung hat sie nicht gelesen.

- Der neue Satz des Verfassers in Satz D (Kraft aus früheren Teilen insgesamt ≥ 0) stimmt: Zusammengezählt ist es die wirkliche Kraft Σ W a mit a, y ≥ 0. Sie vergrößert L' nur.
- `simulate_import.py SEED one` selbst laufen lassen, gleiche Zahlen (0 von 180 verschieden, Kontrolle 59). Die zwei langsamen Netze haben R0 = 1,0026 und 1,0068 ohne Einschleppung.

**Zwei leichte Anmerkungen, ohne Einfluss auf den Beweis:**
1. Satz B, Schritt 4: Die Begründung in der Klammer („(γ + μ)y“) passt nicht zu Städten nach [I], Teil B. Dort ist z' = (κ − ν)a + (γ − ν)y − Az mit κ, γ > ν, also auf Ω ebenfalls z > 0.
2. Tabelle, Fall 1, „ohne neue Bedingung“: Aus δ + μ > 0 wird δ + μ(1 − p) > 0. Ausgeschlossen ist neu nur der Fall p = 1 mit δ = 0. Das steht in Satz A, fehlt aber in der Tabelle. Bei der ersten Prüfung hatte ich das übersehen.

**Heutiger Stand:** Commit `bb2ffe9`, sha256 `e5dae56c…9d15`. Gegenüber `c0c9484` sind in `SATZ.md` nur der Kopf und diese zwei Stellen geändert, beide wie angemerkt. Offen ist nichts mehr.
