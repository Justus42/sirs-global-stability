# Status

Eine Bildschirmseite. Führt der Koordinator. Stand 22.12.2026.

- **Hauptergebnis: Das ganze Schwellenverhalten ist in Lean bewiesen und nach Abschnitt 4 geprüft**, im Grundmodell, mit Geburten und mit Latenzzeit. Die Vermutung
  von Gatti und Como ist darin enthalten.
- **Stufen:** Die Kriterien aller Stufen bis 4 sind seit Runde 3 erfüllt. **Runden verbraucht:** 4 von 12, Runde 5 läuft.

## Geprüfte Hauptsätze

| Modell | Lean, Ordner `lean/SIRS/` | Klartext | Prüfung |
|---|---|---|---|
| Grundmodell (SIRS) | `Threshold/`, `SIRS.thresholdTheorem` | `stufe4/schwellensatz/LEAN.md` | `pr-034` |
| Mit Geburten und Todesfällen | `Demography/`, `SIRS.Demography.thresholdTheorem` | `erweiterung/LEAN.md`, Teil A | `pr-037` |
| Mit Latenzzeit (SEIRS), mit oder ohne Geburten | `Latency/`, `SIRS.Latency.thresholdTheorem` | `erweiterung/LEAN.md`, Teil B | `pr-037-latenzzeit` |

**Voraussetzungen:** beliebig viele Städte (endlich), W nichtnegativ und irreduzibel, alle Raten positiv (Geburtenrate auch 0), je Stadt frei wählbar.
**Aussage:** Zu jedem zulässigen Start gibt es genau eine Lösung. Bei R0 ≤ 1 stirbt die Infektion aus. Bei R0 > 1 gibt es genau ein Gleichgewicht mit Infektion, und jede Lösung,
die mit Infektion startet, läuft dorthin. Der jeweilige Endzustand ist stabil: Kleine Störungen bleiben klein.
Zu jedem Modell gibt es außerdem einen geprüften Satz über eine Funktion V, die außerhalb des Gleichgewichts ständig fällt.

**Was man dazu wissen muss:**

- Beweis, Prüfung und Texte stammen von KI (Claude Opus 5.6). **Kein Mathematiker hat das gelesen.** Verfasser und Prüfer sind dasselbe Modell und können dieselben
  blinden Flecken haben. Ein fremdes Prüfprogramm (`nanoda`) hat den Satz zum Grundmodell beim Prüfer angenommen. Bei den
  beiden Erweiterungen ließ kein Prüfer ein fremdes Programm laufen. Laut Verfasser des Palomar-Entwurfs nahmen `con-ron` und `nanoda` in einer umgebauten Kopie alle
  Sätze an. Das zählt nicht als Prüfung.
- **Neuheit nicht belegt.** Im Grundmodell steht fast alles schon bei Gatti und Como, nur die Konvergenz für jeden Start war dort Vermutung. Zwei Arbeiten könnten Teile
  enthalten und sind **ungelesen**: Fan u. a. 2018 (Latenzzeit) und Muroya u. a. 2015. MathSciNet, zbMATH und Google Scholar sind nicht durchsucht.

## Weitere geprüfte Sätze

Die Vermutung allein (`pr-026`) sowie Sonderfälle und Bausteine: `pr-002`, `pr-009`, `pr-010`, `pr-013`, `pr-014`, `pr-019`.

## Behauptet

- **Handbeweis für drei Erweiterungen** (`erweiterung/SATZ.md`, `pr-035`). A (Geburten) und B (Latenzzeit) sind inzwischen in Lean. **Modell C**, Ansteckung schon im ersten Stadium,
  gibt es nur von Hand. Die Konvergenz gilt dort nur unter Bedingung (K), sonst ist sie offen.
- **Zwei Handbeweise der Vermutung** (`pr-023`, `pr-024`) und die **Numerik** (`numerik/NOTIZ.md`).

## Offen

- **Runde 5, beides offen:** beliebige Infektionsverläufe und mehrere Immunstufen. Justus will größere Ziele prüfen, bevor eingereicht wird.
- **Palomar:** Entwurf in Pull Request 36, der technische Umbau pausiert. Einreichen kann nur Justus.
- Davor liest ein Modell einer anderen Familie Aussage und Beweis gegen (Protokoll, Abschnitt 8). Die Rückmeldung von Gemini betraf nur die Kurzfassung und ersetzt das nicht.
- Gegenlesen durch einen Mathematiker, Neuheit.
