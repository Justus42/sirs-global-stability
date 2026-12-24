# Todesfälle im Netzsatz: Was gilt in den drei offenen Fällen?

24.12.2026, erarbeitet von Claude Opus 5.6 (KI). **Alles hier ist „behauptet“:** Eine zweite Sitzung desselben KI-Modells hat es geprüft und keine Lücke gefunden (Pull Request 223). Kein Mathematiker hat es gelesen, und bei Abgabe stand nichts davon in Lean. Nachtrag: Ein Gegenbeispiel dieser Art mit festen Raten ist inzwischen in Lean bewiesen und geprüft (`../todesfaelle-gegenbeispiel-lean/BEWEIS.md`, `pruefungen/pr-232.md`). Ob es das schon gibt, wurde nicht gesucht.

## Ergebnis

Der Netzsatz sagt: Liegt R0 über 1, pendelt sich die Infektion in allen Städten auf feste Werte ein. Mit Todesfällen und nachlassender Immunität waren drei Fälle offen.

„Nicht häufiger als Kranke“ heißt hier: weder häufiger als Kranke im ersten noch als Kranke im zweiten Stadium.

| Offener Fall | Was ich gefunden habe |
|---|---|
| **1.** Es wird nach der Geburt geimpft, und Immune sterben häufiger als Gesunde | **Geteilt.** Sterben Immune nicht häufiger als Kranke, dann gilt der Satz so weit wie bisher für Immune ohne Übersterblichkeit. Ohne diese Bedingung ist er im Allgemeinen **falsch**: Es gibt Netze, in denen eine Welle ewig von Stadt zu Stadt läuft |
| **2.** Es wird nach der Geburt geimpft, und das erste Stadium und die Immunität sind beide deutlich kürzer als das zweite Stadium | **Teilweise.** Der Satz gilt, wenn schnell genug geimpft wird **und** Immune nicht häufiger sterben als Kranke. Die Schwelle für das Impfen lässt sich ausrechnen. Offen bleibt langsames Impfen |
| **3.** Aus dem zweiten Stadium genest niemand | **Ja,** wenn nach der Geburt nicht geimpft wird oder Immune nicht häufiger sterben als Kranke im ersten Stadium |

**Die Fälle überschneiden sich.** In einer Stadt können auch zwei davon zugleich zutreffen. Ein Gegenbeispiel gibt es deshalb in allen drei Fällen, aber immer nur mit Impfung nach der Geburt und mit Immunen, die häufiger sterben als Kranke in mindestens einem der beiden Stadien.

Im ersten Fall ist unter derselben Bedingung auch geklärt, dass die Infektion bei R0 höchstens 1 verschwindet.

## Was das praktisch heißt

Der Satz gilt jetzt ohne Lücke, wenn in jeder Stadt drei Dinge zutreffen:

- Immune sterben nicht häufiger als Kranke, weder im ersten noch im zweiten Stadium.
- Aus dem zweiten Stadium kann man genesen.
- Die Immunität hält im Mittel mindestens so lange, wie es im zweiten Stadium bis zur Genesung dauert. Todesfälle zählen dabei nicht mit: Endet das Stadium oft durch Tod statt durch Genesung, ist diese Zeit länger als das Stadium selbst.

Bei wirklichen Krankheiten dürfte das meist so sein. (Das ist meine Einschätzung, keine Auswertung von Daten.)

**Das Gegenbeispiel ist rein mathematisch.** In der Hälfte der Städte sind die Raten extrem: Dauert die Infektion eine Woche, dann hält die Immunität dort etwa eine halbe Sekunde, und jeder Empfängliche wird im Schnitt nach zehn Sekunden wieder geimpft. In der anderen Hälfte hält die Immunität lebenslang, und niemand wird geimpft. Der Grund für die Welle: In den extremen Städten sterben Immune viel häufiger als alle anderen. Viele Kranke bedeuten dort wenige Immune, also wächst die Stadt gerade dann, wenn die Infektion stark ist.

## Wie sicher ist das?

- **Fall 1, positiver Teil:** am sichersten. Es ist nur ein Wechsel der Maßeinheiten, danach greift der Satz, der schon in Lean steht.
- **Fall 2 und 3:** Handbeweise, die auf früheren aufbauen. Rund 550 zufällige Städte nachgerechnet, kein Verstoß. Absichtlich falsche Fassungen fielen auf.
- **Gegenbeispiel:** Ein Handbeweis zeigt, dass es solche Netze gibt, nennt aber keine Zahlen. Dazu habe ich ein Beispiel mit 600 Städten und festen Zahlen ausgerechnet, mit zwei getrennt geschriebenen Programmen. Die Prüfsitzung hat die Welle mit einem eigenen Programm bestätigt. Das ist eine Rechnung mit gerundeten Zahlen und **kein strenger Nachweis**. Die Welle ist außerdem instabil: Kleine Störungen wachsen um rund 3 % je Schritt, auch das nur gerechnet.

## Folge für den Palomar-Eintrag zum Netzsatz

Kein bewiesener Satz darin ist betroffen. Der Begleitsatz, wir kennten kein Gegenbeispiel, stimmt aber nicht mehr. Er steht an vier Stellen:

1. `palomar-netzsatz/formalization.yaml`, Zeile 18
2. `palomar-netzsatz/EXPLAINER.md`, Zeile 54
3. `palomar-netzsatz/KURZFASSUNG.md`, Zeile 16
4. `lean/ChallengeNetworkSAIRS.lean`, Zeile 61 bis 62 (Kommentar)

Ich habe daran nichts geändert. Weiter kein Gegenbeispiel kennen wir für Netze, in denen Immune nirgends häufiger sterben als Kranke. Dasselbe gilt, wenn nach der Geburt nicht geimpft wird.

## Fremder Beweis (Bakeas, Ross-Macdonald)

Gelesen, nicht nachgeprüft. Die Idee dort: Genest niemand, dann entstehen keine neuen Immunen, und ihr Einfluss klingt ab. Auf unseren dritten Fall passt das nicht, weil bei uns Menschen schon aus dem ersten Stadium genesen und später wieder ansteckbar werden. Ich habe nichts davon übernommen.

## Empfehlung

1. **Den Begleitsatz vor der Einreichung an allen vier Stellen ändern.** Den Wortlaut gibst du frei.
2. **Die restliche Lücke ruhen lassen** (langsames Impfen, wenn das erste Stadium und die Immunität sehr kurz sind). Praktisch bringt sie nichts, und mehrere Beweisversuche sind gescheitert.
