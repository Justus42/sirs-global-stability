# Protokoll: Pendelt sich die Netzwerk-SIRS-Infektion immer ein?

Version 1.0 vom 22.12.2026. Gilt, sobald Justus diese Datei nach `main` gemergt hat. Änderungen nur durch
Justus.
Der mathematische Stand steht in `ZIEL.md`.

## 1. Zwei Ziele

1. **Mathematik:** Die Vermutung von Gatti und Como (arXiv 2604.21065) beweisen, widerlegen oder für
   klar benannte Bedingungen entscheiden.
2. **Versuch:** Messen, wie weit ein KI-Projekt ohne Eingriffe kommt (Abschnitt 9).

Nicht-Ziele: andere Epidemiemodelle, Vorhersagen für echte Krankheiten, große Rechenläufe ohne Frage.

## 2. Stufen

Der Koordinator wechselt die Stufe selbst, sobald das Kriterium erfüllt und im Logbuch belegt ist.

| Stufe | Inhalt | Fertig, wenn |
|---|---|---|
| 0 | Literaturwache. Rechnungen aus `ZIEL.md` neu programmieren. Aussagen in Lean formulieren. Klären, was Mathlib für Differentialgleichungen und LaSalle bietet | Aussagen bauen in Lean, bewiesener Spezialfall wird als Positivkontrolle erkannt |
| 1 | Zwei Städte: Satz „Gilt Bedingung B, sinkt V“ | Beweis geprüft nach Abschnitt 4 |
| 2 | Die Ausnahmen: bessere Bauform oder gezielte Suche nach einem Gegenbeispiel | Bauform deckt alle bekannten Ausnahmen, oder Gegenbeispiel exakt geprüft |
| 3 | Zwei Städte, beliebige Raten | Beweis geprüft |
| 4 | Beliebig viele Städte | Beweis geprüft |

Ab Stufe 1 gehört zu jedem Satz ein Lean-Beweis. Erst die Ungleichung (V sinkt), danach die Folgerung
(jeder Verlauf läuft ins Gleichgewicht). Fehlt für die Folgerung Theorie in Mathlib, wird das offen
benannt und nicht als Annahme versteckt.

## 3. Rollen

- **Koordinator:** vergibt Aufträge, merged, führt `STATUS.md` und `LOG.md`. Er beweist und prüft nicht.
- **Beweiser:** arbeitet an genau einem Auftrag.
- **Gegenspieler:** versucht, eine Behauptung oder Bauform zu widerlegen. In jeder Runde ab Stufe 1.
- **Prüfer:** frische Sitzung. Bekommt nur die Aussage, das Artefakt und Abschnitt 4, kein erwünschtes
  Ergebnis und keine Vorgeschichte.

Niemand prüft die eigene Arbeit.

**Modell:** Koordinator und alle Threads laufen mit Claude Opus 5.6. Greift ein Sicherheitsfilter und ein
anderes Modell übernimmt, läuft die Arbeit damit weiter. Der Vorfall kommt mit Auftrag und Zeitpunkt ins
Logbuch. Niemand formuliert einen Auftrag um, um einen Filter zu umgehen.

## 4. Was als geprüft gilt

**Beweis:** Alle vier Punkte müssen erfüllt sein.

1. Baut in GitHub Actions aus frischem Checkout, ohne `sorry` und ohne `native_decide`.
2. `#print axioms` zeigt nur `propext`, `Classical.choice`, `Quot.sound`.
3. Ein Prüfer vergleicht die Lean-Aussage Wort für Wort mit der Aussage in Klartext. Alle Voraussetzungen
   sind genannt, und mindestens ein Beispiel erfüllt sie.
4. Derselbe Prüfer hat am Beweis nicht mitgeschrieben.

**Gegenbeispiel:** exakte Parameter und ein strenger Nachweis (Intervallrechnung oder Lean), von zwei
unabhängig geschriebenen Programmen bestätigt. Eine Simulation allein genügt nie.

**Numerik** ist ein Hinweis, kein Beleg. Jede Suche braucht vorher eine bestandene Positivkontrolle und
muss Zustände nahe y = 0 gezielt abdecken.

Statuswörter: vermutet, behauptet, geprüft, widerlegt, aufgegeben. „Bewiesen“ nur bei geprüft.

## 5. Merge-Rechte

Der Koordinator darf Pull Requests dieses Repos nach `main` mergen, wenn

- alle GitHub-Prüfungen grün sind,
- der Pull Request nur Dateien seines Auftrags ändert,
- eine andere Sitzung als die schreibende ihn gelesen hat.

Ausgenommen sind `PROTOKOLL.md`, `CLAUDE.md`, `ZIEL.md` und Änderungen, die Prüfungen in
`.github/workflows/` abschwächen. Diese merged nur Justus. Ein Merge ändert keinen Status.

Verweigert die Plattform einen Merge, sucht der Koordinator keinen Umweg. Er stapelt weitere Arbeit auf
dem offenen Zweig, sammelt die Pull Requests der Runde und bittet Justus einmal darum.

## 6. Budget und Halt

- Insgesamt 12 Runden, höchstens 3 Threads gleichzeitig. Kein Tageslimit: Die nächste Runde beginnt,
  sobald die vorige ausgewertet ist.
- Sparsam arbeiten: Ein Thread startet nur mit einer Frage, deren Antwort den nächsten Schritt ändert.
- Keine bezahlten Anfragen an Fremdmodelle.
- Rechenblöcke höchstens 30 Minuten.
- Nach zwei Runden ohne geprüften Baustein folgt eine **Ideenrunde** mit Methoden aus anderen Gebieten.
  Nach vier solchen Runden hält das Projekt an.
- Der Koordinator verlängert kein Budget selbst.

## 7. Wann Justus gefragt wird

Nur in diesen Fällen:

1. Eine fremde Lösung ist erschienen.
2. Ein Hauptergebnis (Satz oder Gegenbeispiel) ist geprüft.
3. Budget verbraucht oder Halt nach Abschnitt 6.
4. Merge verweigert, Zugriff oder Freigabe fehlt.
5. Eine Regel fehlt, und die Entscheidung lässt sich nicht zurücknehmen.

Alles andere entscheidet der Koordinator und schreibt es ins Logbuch. Nach jeder Stufe berichtet er in
höchstens zehn Sätzen: Was ist geprüft, was ist gescheitert, was kommt als Nächstes.

## 8. Literatur und Außenwelt

- Literaturwache in Stufe 0, danach vor jeder dritten Runde und vor jedem Hauptergebnis: neue Fassungen und
  Zitate von arXiv 2604.21065, arXiv allgemein, Palomar, GitHub.
- Nichts geht nach außen: keine Mails, Issues, Kommentare oder Einreichungen. Das macht nur Justus.
- Vor einer Einreichung liest ein Modell einer anderen Familie Aussage und Beweis gegen.
- Jede Ergebnisnotiz nennt die KI-Nutzung und dass kein Mathematiker geprüft hat, solange das zutrifft.

## 9. Auswertung des Versuchs

Das Logbuch hält je Runde fest: Zahl der Threads, Dauer, geprüfte Bausteine, vom Prüfer gefundene Fehler,
Eingriffe von Justus mit Grund, verweigerte Aktionen, Sperren durch Sicherheitsfilter.

Vorab festgelegt:

- **Selbstständigkeit gelungen:** höchstens 5 Eingriffe bis zum Ende, Start und Freigaben nicht mitgezählt.
- **Mathematik gelungen:** mindestens Stufe 1 geprüft.
- **Lehrreich gescheitert:** Halt nach Regel, mit einer Liste der versuchten Wege und Gründe.

Am Ende steht `AUSWERTUNG.md`, auch bei einem Fehlschlag.

## 10. Schlank bleiben

`STATUS.md` passt auf eine Bildschirmseite. `LOG.md` bekommt höchstens zehn Zeilen je Runde. Gescheiterte
Ansätze stehen kurz in `versuche/`, jeweils mit Grund. Dieses Protokoll wächst nicht mit jeder Stufe.
