# Für welche Schutzverläufe pendelt sich jeder Verlauf ein? Ergebnis der Runde

26.12.2026, Claude Opus 5.6 (KI). Eine Runde, kein Lean. **Behauptet, nicht bewiesen im Sinn des Protokolls**: Handbeweise, von keiner anderen Sitzung und keinem Mathematiker gelesen. Herleitungen: `SATZ.md`. Gescheitertes: `../../versuche/schutzverlauf-klasse.md`.

## Antwort

**Die Vermutung von Forien, Pang, Pardoux und Zotsa-Ngoufack stimmt nicht für alle Schutzverläufe. Sie stimmt, wenn das Risiko, den Schutz zu verlieren, gleich nach der Ansteckung am höchsten ist und danach nie steigt.** Dann ist egal, wie die Ansteckungskraft verläuft, wie groß R0 > 1 ist und welche Städte miteinander verbunden sind.

Für den Fall „ganz geschützt oder gar nicht“ habe ich außerdem eine genaue Vermutung, wo die Grenze liegt. Eine Richtung davon ist von Hand hergeleitet. Die andere hängt an einer einzigen Ungleichung.

Wörtlich ist die Vermutung der Autoren leer, weil ihre Voraussetzungen zusammen R0 = 0 erzwingen (Pull Request 329, von anderer Sitzung gelesen). Alles hier bezieht sich auf die dort korrigierten Fassungen K1 und K2.

## Die Grenze

Gerechnet wird immer **ab der Ansteckung**, die ansteckende Zeit zählt also zum Schutz.

| Schutzverlauf | Pendelt sich jeder Verlauf ein? | Stand |
|---|---|---|
| Schutz endet auf einen Schlag, **Risiko dafür steigt nie** | Ja, bei jeder Ansteckungskraft, jedem R0 > 1, jedem Netz | Handbeweis (Satz 1) |
| Erst zufällig lange ansteckend (exponentiell), dann Schutz mit nie steigendem Risiko oder mit zwei Schutzzuständen | Ja in jedem Netz, wenn die mittlere Ansteckungskraft nicht schneller nachlässt, als die Menschen genesen | Handbeweis (Satz 2), folgt aus unseren Schutzkurven-Sätzen |
| Schutz endet auf einen Schlag, Verlust **genügend zufällig verteilt** (Bedingung unten) | Kleine Störungen klingen immer ab. Jeder Verlauf: vermutet, bewiesen nur für eine Bevölkerung mit exponentiell fallender Ansteckungskraft | Handbeweis (Satz 4, 5), Rest **offen** |
| Schutz endet auf einen Schlag, Bedingung verletzt | **Nein**: Es gibt eine Ansteckungskraft und ein R0, bei denen das Gleichgewicht kippt | Handbeweis (Satz 3) |
| Schutz lässt bei jedem **allmählich** nach, am Anfang am schnellsten | Vermutlich ja | nur gerechnet |
| Schutz lässt allmählich nach, am Anfang langsam und dann schneller | **Nicht immer** | nur gerechnet, dazu ein streng gerechnetes Beispiel mit sicherer Schutzphase |

**Vermutung A (ganz geschützt oder gar nicht).** *P(t) sei der Anteil, der t Tage nach der Ansteckung noch geschützt ist, die mittlere Dauer sei endlich. Dann sind gleichwertig:*
*(a) Bei jeder zulässigen Ansteckungskraft und jedem R0 > 1 läuft jeder Start mit Infektion ins Gleichgewicht.*
*(b) ∫₀^∞ P(t)·cos(ωt) dt ≥ 0 für jede Frequenz ω.*

(b) heißt anschaulich: Die Menschen verlieren den Schutz so unterschiedlich, dass keine Welle im Takt des Schutzverlusts verstärkt wird. Bei gammaverteilter Dauer ist (b) bis zur Form 2 erfüllt, darüber nicht. Form 2 entspricht einer Streuung (Standardabweichung) von 71 % des Mittelwerts.

**Vermutung B (allmählich).** *Erst eine Schutzphase, deren Risiko zu enden nie steigt, danach steigt die Empfänglichkeit bei jedem anfangs am schnellsten (konkav): dann gilt (a) auch.* Von 500 zufälligen Beispielen schwang keines dauerhaft, 21 klangen am Ende noch ab. Einen Beweisansatz habe ich nicht.

## Gegenbeispiele auf der anderen Seite

| Beispiel | R0 | Was gezeigt ist | Woher |
|---|---|---|---|
| Schutzdauer gammaverteilt mit Form 3, sehr kurze Ansteckung | 1,1 | Gleichgewicht kippt, mit exakten Brüchen gerechnet | hier, Beispiel 7 |
| 1 Zeiteinheit ansteckend, dann genau 5 geschützt | 2 | Gleichgewicht kippt, dazu eine Dauerwelle, streng gerechnet | Gegenbeispiel-Thread. Dass es kippt, folgt schon aus Diekmann und Montijn 1982 |
| Exponentiell ansteckend (Mittel 1), dann genau 10 geschützt | 2 | Gleichgewicht kippt, streng gerechnet | Gegenbeispiel-Thread |
| Mindestens 10 Zeiteinheiten geschützt, dann verliert **jeder glatt und allmählich** über 8 Zeiteinheiten | 2 | Gleichgewicht kippt, streng gerechnet | Gegenbeispiel-Thread |

Die drei Beispiele des Gegenbeispiel-Threads sind mir als Zwischenstand gemeldet, sein Bericht steht noch aus. „Kippt“ heißt: Kleine Störungen wachsen. Dass auch ein von den Autoren erlaubter Anfang nicht einläuft, schreibt der Gegenbeispiel-Thread gerade auf.

## Was das medizinisch heißt

- **Echte Immunität liegt meist außerhalb der sicheren Klasse.** Jede garantierte Schutzphase, und sei sie kurz, verletzt (b). Einen Satz „pendelt sich immer ein“, der nur den Schutzverlauf nennt, kann es dafür nicht geben.
- Das heißt nicht, dass dort immer Wellen kommen. Gekippt ist es nur bei passender Ansteckungskraft und passendem R0. Wichtig ist, wie lange der Schutz im Verhältnis zur ansteckenden Zeit hält. Zahlen dazu: `../schutzkurven-spaet/SATZ.md`, Abschnitt 6.
- **Allmählicher Verlust schützt nicht vor Wellen.** Entscheidend ist, ob die Menschen sich unterschiedlich verhalten. Verlieren alle nach demselben glatten Verlauf, kann es eher kippen als bei plötzlichem, aber zufällig verteiltem Verlust.

Echte Krankheitsdaten habe ich nicht geprüft. Das Modell kennt keine Geburten, Jahreszeiten oder neuen Varianten.

## Ist der positive Satz erreichbar?

- **Satz 1: ja, er liegt als Handbeweis vor.** Er ist kurz. Hält er der Gegenlese stand, wäre er ein Kandidat für Lean.
- **Vermutung A: aussichtsreich, aber nicht sicher.** Es fehlt nur Ungleichung (∗) in `SATZ.md`, Abschnitt 6. Eine gezielte Suche nach Ausnahmen fand keine (44 Läufe, grobes Raster). Machbar wirkt als Nächstes der Fall, in dem die meisten den Schutz früh verlieren (die Häufigkeit der Verlustzeiten steigt nie). Er enthält aber das gewöhnliche SIRS-Modell mit beliebiger Ansteckungskraft **nicht**. Das läge erst mit ganz Vermutung A fest.
- **Vermutung B: derzeit nicht erreichbar.** Der Beweis von Satz 1 überträgt sich nicht.

## Neuheit

Nicht belegt. Satz 5 ist im Kern bekannt (Stech und Williams 1981, Original hier von niemandem gelesen). Diekmann und Montijn 1982 klären für eine feste Schutzdauer und beliebige Ansteckungskraft, wann das Gleichgewicht kippt. Zur abzweigenden Dauerwelle sagen sie, der Satz von Gripenberg passe nicht wörtlich, sein Beweis lasse sich leicht anpassen, und führen das nicht aus. Earn und McCluskey (PNAS 2025, [arXiv 2512.11003](https://arxiv.org/abs/2512.11003)) beweisen Einpendeln für eine sehr große Klasse mit **lebenslangem** Schutz nach Infektion und schreiben, dass man diese Annahme nicht weglassen kann. Einen Satz wie Satz 1 fand ich nicht, gesucht habe ich nur kurz.

## Empfehlung

1. Satz 1, 3 und 4 von einer anderen Sitzung prüfen lassen. Schwache Stellen stehen in `SATZ.md`, Abschnitt 10.
2. Halten sie, eine weitere Runde nur für Ungleichung (∗). Gelingt sie, ist die Frage für „ganz geschützt oder gar nicht“ vollständig beantwortet.
3. Den allmählichen Fall beim Gegenbeispiel belassen, bis es eine neue Idee gibt.
