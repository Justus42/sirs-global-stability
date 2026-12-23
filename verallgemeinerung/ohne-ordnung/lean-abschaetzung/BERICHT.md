# Wie weit ist der Weg, das Gegenbeispiel in Lean zu beweisen?

23.12.2026, Claude Opus 5.6. Gegenstand: Satz G aus Pull Request 135 (`../gegenbeispiel/SATZ.md`, gelesen am Stand `956282d`), Bezeichnungen von dort. Für die Abschätzung nehme ich den Handbeweis als richtig an. Eine Lücke ist mir nicht aufgefallen, gesucht habe ich nicht danach.

## 1. Ergebnis

**Machbar mit großem Aufwand.** Keine der beiden genannten Hürden bleibt bestehen, wenn man den Beweis umbaut:

- **Der Satz von Schauder wird nicht gebraucht.** Der Fixpunktsatz von Banach genügt, und der steht in Mathlib.
- **Statt 4.200 Zeilen hat die Matrix 401.** Die Prüfung mit den echten Zahlen der Welle dauert in Lean rund 8 Sekunden, ohne `native_decide`.

Was bleibt, ist gewöhnliche Beweisarbeit. Geschätzt sind es 2.500 bis 4.500 Zeilen Lean und 5 bis 7 MB erzeugte Zahlen. Das unsicherste Stück ist der Schritt vom Grenzmodell zum echten Modell (Abschnitt 5, Teil D).

Die Formalisierung selbst ist **nicht** begonnen. In Lean bewiesen sind nur die Probestücke in Abschnitt 4.

## 2. Was die Lean-Aussage enthalten muss

`Endgame.lean.txt`, `Counterexample`: Es gibt eine Zahl von Städten und gültige Raten (`Unordered.Valid`, also irreduzibles Netz und beliebige positive Sterberaten), ohne Impfung und ohne Sättigung, mit R0 > 1. Dazu gibt es **einen** Verlauf mit zulässigem Start und Infektion, der gegen **keinen** Zustand konvergiert.

- **Ein einziger Verlauf genügt.** Die offene Aussage lautet „jeder Verlauf mit Infektion läuft ins Gleichgewicht“. Dass der Verlauf periodisch ist, muss die Aussage nicht enthalten.
- **Instabilität des Gleichgewichts scheidet aus.** Das Gleichgewicht ist für alle diese Raten stabil, das steht schon in Lean (`Unordered/Main.lean`, `stable_endemic`).
- **Ein Einschlussgebiet um die Welle scheidet sehr wahrscheinlich aus.** Die Welle ist nach Numerik instabil. Im Grenzmodell wachsen Abweichungen je Umlauf auf das 4,49-fache, dazu kommt ein Paar mit 1,257. Pull Request 138 fand unabhängig dieselben Zahlen. Man muss die Welle also genau treffen und braucht einen Fixpunktsatz.
- **Feste Zahlen für die Raten sind nicht nötig.** „Es gibt Raten“ widerlegt die Aussage „für alle Raten“. Das spart viel Buchhaltung, weil ε nur „klein genug“ sein muss. Ein Satz mit ε = 10⁻²⁰ oder einem anderen festen Wert ginge auch, kostet aber mehr.
- **R0 > 1 fällt nebenbei ab:** Bei R0 ≤ 1 stirbt die Infektion aus, auch das steht schon in Lean.

## 3. Der beste Weg

Pull Request 135 sucht die Welle als periodische Funktion, das sind unendlich viele Unbekannte. Einfacher ist es, den Ring selbst zu benutzen:

> Lässt man alle Städte nur ein Zweihundertstel der Periode laufen, sieht der Ring aus wie vorher, nur um ein Paar weitergedreht.

Die Welle ist damit ein Fixpunkt einer Abbildung in **endlich vielen** Zahlen: im Grenzmodell zwei je Paar und die Periode, zusammen 401. Die Rechnung läuft nur über eine kurze Zeit. Jede Stadt spürt darin nur wenige Vorgängerinnen, deshalb ist die Ableitung fast überall null (höchstens 25 Einträge je Spalte über 10⁻⁹).

Ablauf: Näherung der Bahn, Ableitung der Abbildung, genäherte Inverse, dann Banach (Newton-Kantorowitsch). Das echte Modell mit kleinem ε behandelt man gleich mit. Seine schnellen Größen vergessen ihren Startwert, die Abbildung bleibt eine Kontraktion.

`ring_map.py` prüft den Weg mit Gleitkommazahlen (**Hinweis, kein Beweis**):

| Größe | Wert |
|---|---|
| Restfehler der Fixpunktgleichung | 7·10⁻¹² |
| Norm der Inversen | 2.980 |
| Verstärkung von Fehlern über den Schritt (Grönwall) | 4,6 |
| Änderung der Ableitung je Abstand: Stichprobe / grobe Schranke | 2,3 / 150 |

Verlangt ist eine Kontraktionszahl unter 1. Überschlag auf einer Kugel mit Radius 3·10⁻⁷: Matrix 0,20 (tatsächlich 0,016), Ableitung 0,05, Krümmung 0,13, zusammen **etwa 0,4**.
Die Bahn selbst braucht einige Stellen mehr als die hier benutzte doppelte Genauigkeit: Mit Fehlern um 10⁻¹² verfehlt der Überschlag die Kugel knapp. Das kostet nur längere Zahlen, ausprobiert ist es nicht.

**Zum echten Modell** (`full_model.py`, numerisch): Abstand zur Grenzabbildung etwa 1.400·ε, Abweichung der Ableitung in drei zufälligen Richtungen 1.100·ε bis 2.600·ε bei ε = 10⁻⁶. Beides geht gegen null, wie der Weg es braucht. Ich habe dabei in den Städten C die Rate e = 1/ε statt 1 gewählt, dann ist auch dort die dritte Größe schnell.

## 4. Was ausprobiert ist

Vier Prozessorkerne, 15 GB Speicher, Lean 4.37.1 mit dem Mathlib des Repos. Ausgaben in `results/`, alles neu mit `run_all.sh`.

**Große Rechnungen, mit den echten Zahlen der Welle** (nur `decide +kernel`, Axiome nur `propext` und `Classical.choice`):

| Prüfung | Lean | nanoda | con-ron |
|---|---|---|---|
| Matrix 401 × 401: Zeilensummen von \|1 − A·D\| höchstens 0,2 | 8 s, 0,7 GB | 0,7 s | 0,6 s |
| Ableitung längs der Bahn, vier Teile, zusammen 26.678 Polynomgleichungen | je 10 bis 14 s, 1,6 bis 2,1 GB | je 11 bis 14 s | je 6 bis 9 s |

- nanoda und con-ron sind die beiden zusätzlichen Prüfprogramme, die Palomar verlangt.
- Kontrolle: Mit je einer verfälschten Ziffer lehnt Lean beide Rechnungen ab.
- Der Trick: Eine ganze Spalte wird als eine einzige lange Zahl gespeichert, und Lean rechnet mit langen Zahlen schnell. Ziffer für Ziffer gerechnet brauchten 560 der Gleichungen 29 s und 4,5 GB, hochgerechnet auf alle also etwa 20 Minuten.
- Die Zahlendateien sind 2,2 MB und zusammen 3,8 MB groß und liegen nicht im Repo. `gen_matrix.py` und `gen_variation.py` erzeugen sie.

**In Lean bewiesen** (`sorry`-frei, nur die drei üblichen Axiome):

| Datei | Inhalt |
|---|---|
| `Endgame.lean.txt` | die Aussage, und der letzte Schritt für das echte Modell: Ist ein Verlauf nach einer Zeit T > 0 seine eigene Drehung und kein Gleichgewicht, dann konvergiert er nicht, und R0 > 1 |
| `MatrixSound.lean.txt` | Die Matrixprüfung ist richtig: Was der Kern ausrechnet, beschränkt wirklich jeden Eintrag. Der Prüfer dort ist geringfügig anders geschrieben als in `gen_matrix.py` |
| `FastVariable.lean.txt` | die Schranke für schnelle Größen, dazu Gleichung (4) und die Gleichung für y aus `SATZ.md` als exakte Umformungen |

**Nachgesehen:**

- Mathlib (Fassung des Repos) enthält weder Brouwer noch Schauder. Vorhanden sind Banach (`ContractingWith`), Grönwall und die Existenz von Lösungen.
- Entgegen der bisherigen Annahme gibt es Schauder öffentlich: [vltanh/lean4-fixed-point](https://github.com/vltanh/lean4-fixed-point), Stand `5f650f0`, 3.205 Zeilen, laut Projektseite Apache-2.0 und ohne `sorry`. Im Quelltext der Bibliothek fand ich kein `sorry`, kein `native_decide` und kein `axiom`.
  **Selbst gebaut habe ich es nicht:** Die Sicherheitsprüfung meiner Umgebung hat den Bau dieses fremden Codes abgelehnt. Es ist für Mathlib v4.36.0-rc2 geschrieben, nicht für unsere Fassung. Für den Weg oben wird es nicht gebraucht, es ist nur eine Reserve.
- Eine fertige Lean-Bibliothek für bewiesene Bahnen von Differentialgleichungen oder für Newton-Kantorowitsch habe ich in einer kurzen Suche nicht gefunden.

## 5. Was geschätzt ist

| Teil | Zeilen Lean | Risiko | Grundlage |
|---|---|---|---|
| A. Raten, Ring, Umrechnung auf p, v, u, letzter Schritt | 500 bis 800 | gering | letzter Schritt bewiesen |
| B. Rechenprüfungen und ihre Richtigkeit (Matrix, Bahn, Ableitung) | 500 bis 900 | gering | beide großen Rechnungen gelaufen, Richtigkeit für die Matrix bewiesen, für die Polynome nicht |
| C. Von den geprüften Zahlen zur Abbildung des Grenzmodells (Grönwall für Bahn und Ableitung) | 400 bis 800 | mittel | Numerik |
| **D. Schritt zum echten Modell mit kleinem ε** | **900 bis 1.600** | **am höchsten** | Numerik, ein Hilfssatz und zwei Umformungen bewiesen |
| E. Zusammensetzen mit Banach | 200 bis 400 | gering | Mathlib |

Zusammen 2.500 bis 4.500 Zeilen. Zum Vergleich: `lean/SIRS/Unordered` hat 6.723 Zeilen, `lean/SIRS/Unified` 2.974.

**Zeit:** Ich rechne mit 8 bis 20 Stunden Arbeit von Threads, verteilt auf drei bis fünf Aufträge, dazu die unabhängige Prüfung. Das ist grob: Die Probestücke hier brauchten zusammen etwa eine halbe Stunde, sie waren aber die gut abgegrenzten Teile.

## 6. Verbleibende Risiken

1. **Teil D.** Vier Arten schneller Größen hängen voneinander ab, mit Raten 1/ε und 1/ε². Ich habe die Reihenfolge der Abschätzungen nur überschlagen: u − ζ und y zuerst, dann v der Städte C, die Rückwirkung ist jeweils um den Faktor ε kleiner. Ausgeschrieben ist das nicht.
2. **Genauigkeit.** Der Kern hat bei der Ableitung eine einheitliche Schranke je Koeffizient geprüft (1,5·10⁻⁸). Für den Beweis braucht man Schranken je Zeile. Die Zahlen geben das her (Zeilensummen höchstens 6·10⁻⁷, in Python mit ganzen Zahlen gerechnet), in Lean lief es so noch nicht. Die Bahn selbst habe ich im Kern gar nicht geprüft, ebenso wenig die Übergänge zwischen den vier Teilschritten.
3. **Überschlag statt Schranke.** Die Zahl 0,4 beruht auf Gleitkommarechnung. Reserve gibt es reichlich.
4. **GitHub-Prüfung.** Die Rechnungen brauchen je Datei bis 2,1 GB. Das ist für die Rechner dort vermutlich unkritisch, gelaufen ist es dort nicht.

## 7. Empfehlung für den Fall, dass Justus sich dafür entscheidet

1. **Zuerst Teil D**, mit dem Grenzmodell als Annahme. Scheitert er, ist nichts anderes verloren. Abbruch nach zwei Runden ohne Fortschritt.
2. Danach B und C nebeneinander, A und E am Schluss.
3. Der umgebaute Beweis ist ein **anderer** als der geprüfte in Pull Request 135. Er ersetzt Fourier-Reihen, Schauder und Abschnitt 5 durch die Drehung des Rings. Für den Beweis in Lean ist das unerheblich, die Texte müssten es aber sagen.

Lean würde zeigen, dass es solche Raten und **einen** solchen Verlauf gibt. Ob fast alle Verläufe trotzdem ins Gleichgewicht laufen, bliebe offen.

Die Einschätzung in `versuche/gegenbeispiel-einfacher.md` (Pull Request 135), die Matrixrechnung sei im Lean-Kern nicht machbar, gilt für den Weg über Fourier-Reihen. Für den Weg hier ist sie überholt.
