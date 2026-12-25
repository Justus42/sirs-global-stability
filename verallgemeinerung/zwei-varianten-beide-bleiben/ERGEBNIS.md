# Bleiben zwei Varianten dauerhaft nebeneinander?

Stand 24.12.2026, eine Runde. **Status: behauptet.** Von Hand bewiesen. Nachtrag: Dass beide Varianten bleiben, steht inzwischen in Lean und ist geprüft (`../zwei-varianten-beide-bleiben-lean/BEWEIS.md`, `pruefungen/pr-230.md`), der Rest nicht. Eine andere Sitzung desselben KI-Modells hat den Beweis gelesen und keinen falschen Schritt gefunden, was sie gelesen hat, steht in `pruefungen/pr-218.md` (Pull Request 221). Verfasser ist ein KI-Modell (Claude Opus 5.6), kein Mathematiker hat es gesehen.

## Antwort
**Ja, im Modell bleiben beide, in jeder Stadt.** Kann jede Variante in eine Bevölkerung eindringen, in der sich die andere eingependelt hat, dann fällt auf Dauer keine mehr unter eine feste Untergrenze. Die Grenze hängt nur von den Raten ab, nicht davon, wie es angefangen hat.

**In der Wirklichkeit heißt das nicht immer „bleibt“.** Die Untergrenze kann winzig sein. In einem gerechneten Netz mit sehr langer Immunität fällt eine Variante in jeder Welle auf einen Anteil von etwa 10⁻²⁹, also weit unter einen einzigen Menschen auf der Welt. Im Modell kommt sie trotzdem zurück, in Wirklichkeit wäre sie ausgestorben. In unserem Drei-Städte-Beispiel ist es harmlos: Der seltenste Wert auf Dauer ist etwa 7 von 100.000 (beides nur gerechnet).

## Der Satz
Städte mit festen Kontakten, jede kann jede über Umwege anstecken. Wer genesen ist, ist eine Zeit lang gegen beide Varianten immun. Raten dürfen je Stadt und Variante verschieden sein.

1. **Beide bleiben** unter der Bedingung oben, von jedem Start aus, bei dem beide vorkommen. Auch Menschen, die am Anfang noch von früher immun sind, stören nicht.
2. **Ein gemeinsames Gleichgewicht** gibt es dann mindestens einmal.
3. **Gibt es genau eines und ist es instabil, dann pendelt sich fast kein Start ein.** Instabil heißt hier genauer: Kleine Abweichungen wachsen dort exponentiell (die Jacobi-Matrix hat einen Eigenwert mit positivem Realteil). Mindestens eine Infiziertenzahl in mindestens einer Stadt schwankt dann für immer um mehr als einen festen Betrag. Wie groß er ist, ist nicht bewiesen, er kann winzig sein.

**„Fast kein Start“ in Punkt 3** heißt: Zieht man alle Anteile zufällig, auch die der Immunen, ist die Wahrscheinlichkeit für eine Ausnahme null. Für einen bestimmten Start folgt daraus nichts, auch nicht für die Starts, bei denen noch niemand immun ist. Punkt 1 gilt dagegen für jeden Start.

Kann eine Variante nicht eindringen (Eindringzahl unter 1), gibt es Starts, bei denen sie verschwindet. Die Bedingung in Punkt 1 ist also bis auf den Grenzfall genau richtig (ebenfalls Handbeweis).

Der Beweis nutzt unseren Hauptsatz für eine Variante: Man muss wissen, was jede allein tut. Seine Voraussetzungen sind erfüllt. Eine Lücke der alten Skizze ist geschlossen: Halten die Immunitäten verschieden lange, gilt der Hauptsatz nicht direkt, dafür gibt es jetzt einen eigenen Schritt.

## Der Angriff
400 Zufallsnetze mit je fünf ungünstigen Starts, auch mit sehr langer Immunität und fast unverbundenen Städten: Keine Variante verschwand. In 33 der 2.000 Läufe war eine am Ende noch sehr selten, nahm aber zu. Die Kontrolle funktionierte: In 24 Netzen, in denen eine Variante nicht eindringen kann, verschwand sie in allen 120 Läufen. Das ist ein Hinweis, kein Beleg.

## Das Drei-Städte-Beispiel

| Aussage | Stand |
|---|---|
| Jede kann eindringen, genau ein gemeinsames Gleichgewicht, es ist nicht stabil | in Lean bewiesen |
| Beide bleiben in allen drei Städten, von jedem Start mit beiden Varianten | in Lean bewiesen (`threeCityPersistence`, `pr-230`) |
| Fast jeder Start schwankt für immer (Mindestgröße unbekannt) | Handbeweis, gegengelesen, kein Lean. Dazu geht eine exakte Programmrechnung ein (Eigenwert mit positivem Realteil) |
| Es ist eine regelmäßige Welle, Periode rund 355 Infektionsdauern | **nur Simulation** |

## Was bekannt ist
- **Das Prinzip ist bekannt.** Aus gegenseitigem Eindringen folgt Dauer, wenn man weiß, was am Rand passiert, also wenn eine Art fehlt (allgemeiner Satz von Hofbauer und Schreiber, 2010).
- **Ohne Immunität ist der Satz in einem verwandten Modell seit 2013 bewiesen** (Qiu u. a.): zwei Varianten, beliebig viele Orte, Übertragung durch Mücken, Genesene sind sofort wieder empfänglich. Auch dort bleiben beide überall, mit einer Grenze unabhängig vom Start, wenn anfangs schon überall Infizierte beider Varianten da sind. Der Beweis geht mit nachlassender Immunität nicht mehr durch. Dauerhaftes Schwanken wird dort nicht behandelt; für zwei Orte laufen unter Zusatzbedingungen fast alle Verläufe in ein Gleichgewicht.
- Eine Arbeit vom 26.11.2026 (Avram, arXiv 2611.35346) zeigt „beide bleiben“ für zwei Bevölkerungsgruppen ohne Immunität, aber nur, wenn zwei Raten des Modells gleich sind. Der allgemeine Fall steht dort als offene Frage. Mit Immunität setzt sie das Verhalten am Rand voraus, statt es zu beweisen.
- **Für Städtenetze mit nachlassender Immunität** habe ich keinen solchen Satz gefunden, auch keinen wie Punkt 3. „Nicht gefunden“ heißt nicht „neu“.
- **Chen und Wu 2026** (gelesen am 25.12.2026, [Vergleich](../../literatur/2026-12-25_chen-wu-volltext.md)): „beide bleiben“ für zwei Orte mit Wanderung, Geburten und lebenslanger Immunität. Was jede Variante allein tut, wird dort vorausgesetzt. Schwanken kommt nicht vor.
- **Lücke:** Eine Suche hat der Sicherheitsfilter gestoppt.

## Lohnt sich Lean?
*Stand vor dem Lean-Beweis. „Beide bleiben“ ist inzwischen in Lean bewiesen.*

**Ja, für „beide bleiben“.** Der Beweis kommt ohne fremde Theorie aus, das war bisher das Hindernis. Vieles steht schon im Repo, etwa der Hauptsatz und das Eindringen. Der Satz macht aus dem Drei-Städte-Beispiel eine runde Aussage. Punkt 3 wäre ein zweiter, schwererer Schritt. Der Aufwand ist geschätzt, nicht erprobt.

Als eigenen Beitrag würde ich nur die nachlassende Immunität und das dauerhafte Schwanken nennen, nicht das Prinzip und nicht die Methode.

Beweise, Zahlen, Quellen: [HERLEITUNGEN.md](HERLEITUNGEN.md). Programme: `code/`.
