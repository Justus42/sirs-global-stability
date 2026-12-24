# Wie verschieden dürfen die Sterberaten sein?

24.12.2026, erarbeitet von Claude Opus 5.6 (KI). Eine zweite Sitzung desselben KI-Modells hat es geprüft und bestätigt, ihre Korrekturen sind eingearbeitet. Von keinem Mathematiker gelesen, nicht in Lean. Ob es das schon gibt, ist unbekannt.

## Ergebnis

Entscheidend ist **eine Zahl k je Stadt**: Wie viel schneller sterben Menschen, wenn es keine Infektion gibt, als wenn sich alle ständig neu anstecken? In gewöhnlichen Modellen ist k höchstens 1. Größer wird k nur, wenn Gesunde schneller sterben als Kranke, oder wenn Geimpfte und Genesene viel schneller sterben als Kranke.

| k | Was wir wissen |
|---|---|
| bis 1, im Hauptsatz ohne Impfung bis 2 | Es pendelt sich ein. Das war schon bekannt (beim Netzsatz mit Todesfällen unter weiteren Bedingungen) |
| bis 22 | Es gibt keine Dauerwelle, wenn Sterben viel langsamer ist als Krankheit und Immunitätsverlust. Beweis von Hand, die Zahl 22 ist gerechnet |
| 23 bis rund 3.700 | **Offen.** Unsere bisherige Beweismethode reicht dort nachweislich nicht in jeder Stadt, eine Welle kennen wir aber nicht |
| rund 3.700 | Im genannten Grenzfall gibt es ein Netz, in dem eine Welle ewig umläuft. Nur gerechnet |
| 6.000 und 12.000 | Dasselbe mit festen, echten Raten. Nur gerechnet |

**Was dazugekommen ist:** Die Bedingung lässt sich auf 22 abschwächen, allerdings nur im genannten Grenzfall. Und die Gegenbeispiele brauchen viel weniger extreme Raten als gedacht: Bisher lag das mildeste gerechnete bei rund 2,3 Millionen, jetzt bei 6.000 mit festen Zahlen und 1.500 Städten, oder 12.000 mit 800 Städten.

## Was das praktisch heißt

- **Für wirkliche Krankheiten nichts Beunruhigendes.** Gesunde müssten mehr als zwanzigmal so schnell sterben wie Kranke und Immune, oder Immune entsprechend schneller als Kranke.
- Beim Netzsatz mit Todesfällen gilt im selben Grenzfall eine einfache Regel: Hält die Immunität wenigstens ein Zwanzigstel so lange wie die Infektion, dann gibt es keine Dauerwelle, egal wer woran stirbt und wie geimpft wird.
- Die Beispiele bleiben sinnlos. In einem davon sterben Gesunde nach 1,6 Jahren und Kranke erst nach 19.000 Jahren, wenn die Infektion eine Woche dauert.
- Die gefundenen Wellen sind instabil. Im Beispiel mit 800 Städten ließ 1 % Störung die Welle nach etwa zwei Umläufen zerfallen, je nach Störung auch erst nach vier bis fünf.

## Wie sicher ist das?

- **Keine Welle bis k = 22:** kurzer Handbeweis für ein vereinfachtes Modell, von der zweiten Sitzung bestätigt. Die Zahl kommt auf zwei verschiedenen Rechenwegen heraus (22,57 und 22,58).
- **Die Beispiele:** Gleitkommarechnung mit zwei getrennt geschriebenen Programmen im ursprünglichen Modell, von der zweiten Sitzung mit eigenen Programmen bestätigt. Kein strenger Beweis. Eine Kontrolle mit gleichen Sterberaten pendelte sich ein, wie sie muss.

## Folge für den Palomar-Eintrag

**Keine.** Der Satz, für Netze ohne eine Stadt mit Impfung und zusätzlichen Todesfällen bei Immunen sei kein Gegenbeispiel bekannt, bleibt richtig. Das neue Beispiel zum Netzsatz hat genau solche Städte.

## Empfehlung

**Hier aufhören.** Die Lücke zwischen 23 und 3.700 ist mathematisch reizvoll, aber praktisch ohne Nutzen, und für den Bereich haben wir keine Idee. Ein Lean-Beweis lohnt sich aus demselben Grund nicht.
