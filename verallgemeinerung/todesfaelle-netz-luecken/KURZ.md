# Todesfälle im Netzsatz: Was gilt in den drei offenen Fällen?

24.12.2026, erarbeitet von Claude Opus 5.6 (KI). **Alles hier ist „behauptet“:** Noch keine andere Sitzung hat es geprüft, kein Mathematiker hat es gelesen. Ob es das schon gibt, wurde nicht gesucht.

## Ergebnis

Der Netzsatz sagt: Liegt R0 über 1, pendelt sich die Infektion in allen Städten auf feste Werte ein. Mit Todesfällen und nachlassender Immunität waren drei Fälle offen.

| Offener Fall | Was ich gefunden habe |
|---|---|
| **1.** Es wird nach der Geburt geimpft, und Immune sterben häufiger als Gesunde | **Geteilt.** Sterben Immune nicht häufiger als Kranke, dann gilt der Satz so weit wie bisher für Immune ohne Übersterblichkeit. Ohne diese Bedingung ist er im Allgemeinen **falsch**: Es gibt Netze, in denen eine Welle ewig von Stadt zu Stadt läuft |
| **2.** Es wird nach der Geburt geimpft, und das erste Stadium und die Immunität sind beide deutlich kürzer als das zweite Stadium | **Großteils ja.** Der Satz gilt, wenn schnell genug geimpft wird. Die Schwelle dafür lässt sich ausrechnen. Offen bleibt langsames Impfen |
| **3.** Aus dem zweiten Stadium genest niemand | **Ja,** wenn nach der Geburt nicht geimpft wird oder Immune nicht häufiger sterben als Kranke im ersten Stadium |

Im ersten Fall ist unter derselben Bedingung auch geklärt, dass die Infektion bei R0 höchstens 1 verschwindet.

## Was das praktisch heißt

Bei wirklichen Krankheiten hält die Immunität meist länger als die Krankheit, und Immune sterben nicht häufiger als Kranke. Dann würde der Satz jetzt ohne Lücke gelten. (Das ist meine Einschätzung, keine Auswertung von Daten.)

**Das Gegenbeispiel ist rein mathematisch.** Dauert die Infektion darin eine Woche, dann hält die Immunität etwa eine halbe Sekunde, und jeder Empfängliche wird im Schnitt nach zehn Sekunden wieder geimpft. Der Grund für die Welle: Es sterben nur Immune. Viele Kranke bedeuten dort wenige Immune, also wächst die Stadt gerade dann, wenn die Infektion stark ist.

## Wie sicher ist das?

- **Fall 1, positiver Teil:** am sichersten. Es ist nur ein Wechsel der Maßeinheiten, danach greift der Satz, der schon in Lean steht.
- **Fall 2 und 3:** Handbeweise, die auf früheren aufbauen. Rund 550 zufällige Städte nachgerechnet, kein Verstoß. Absichtlich falsche Fassungen fielen auf.
- **Gegenbeispiel:** Ein Handbeweis zeigt, dass es solche Netze gibt, nennt aber keine Zahlen. Dazu habe ich ein Beispiel mit 600 Städten und festen Zahlen ausgerechnet, mit zwei getrennt geschriebenen Programmen. Das ist eine Rechnung mit gerundeten Zahlen und **kein strenger Nachweis**.

## Folge für den Palomar-Eintrag zum Netzsatz

Kein Satz darin ist betroffen. Der Begleitsatz „we know of no counterexample“ (in `formalization.yaml` und ähnlich in `EXPLAINER.md`) würde aber nicht mehr stimmen. Ich habe daran nichts geändert.

## Fremder Beweis (Bakeas, Ross-Macdonald)

Gelesen, nicht nachgeprüft. Die Idee dort: Genest niemand, dann entstehen keine neuen Immunen, und ihr Einfluss klingt ab. Auf unseren dritten Fall passt das nicht, weil bei uns Menschen schon aus dem ersten Stadium genesen und später wieder ansteckbar werden. Ich habe nichts davon übernommen.

## Empfehlung

1. **Eine frische Sitzung prüfen lassen**, zuerst das Gegenbeispiel (Abschnitt 7 in `SATZ.md`) und den Einheitenwechsel (Abschnitt 3), danach Fall 2 und 3.
2. **Den Begleitsatz vor der Einreichung ändern**, falls das Gegenbeispiel die Prüfung besteht. Den Wortlaut gibst du frei.
3. **Die restliche Lücke ruhen lassen** (langsames Impfen bei sehr kurzer Immunität). Praktisch bringt sie nichts, und mehrere Beweisversuche sind gescheitert.
