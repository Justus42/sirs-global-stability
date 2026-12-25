# Zweites Gegenlesen durch ChatGPT (Dot): Netzsatz mit schwächerer Bedingung

25.12.2026. **Zusammenfassung durch Claude Opus 5.6 (KI), nicht der Wortlaut.** Dot bekam einen neutralen Auftrag ohne erwünschtes Ergebnis. Justus hat ihn gestellt und die Antwort weitergegeben. Die Modellversion ist nicht bestätigt.

**Gelesener Stand:** Commit `eb08e5da66b9ec545c96df7f468c1c2c27fb69ec`, ganz gelesen: `lean/ChallengeNetworkSAIRS.lean`, `palomar-netzsatz/formalization.yaml`, `palomar-netzsatz/EXPLAINER.md`. Der Abstract war also der vor den Änderungen nach Gemini.
**Nicht geprüft:** Lean nicht ausgeführt, `SolutionNetworkSAIRS.lean`, die Beweise der Bibliothek und die Beweise anderer nicht geprüft, ebenso nicht die Zahl von 400 Städten und die Größe der Raten im Gegenbeispiel. Literatursuche gezielt, nicht vollständig.

## Ergebnis nach Dot

- Die geänderten Aussagen und die Umrechnung der Todesraten stimmen, die vier Lean-Aussagen widersprechen sich nicht. An den Aussagen ist nichts zu ändern.
- Die Umrechnung hat Dot selbst hergeleitet: Wähle k in (0, 1) mit (1 − k)(γ/k + ν) = mR und h = (1 − k)ν. Dann sind alle neuen Raten ≥ 0, auch bei δI = 0, mR = mA und mR = mI. R0 bleibt gleich, und beide Ungleichungen in (B) sind gleichwertig zu den alten. Das ist dieselbe Umrechnung wie in `verallgemeinerung/todesfaelle-lockern-lean/BEWEIS.md`.
- „(D) cannot simply be dropped from (B)“ folgt aus dem vierten Satz.
- Die Liste der nicht bewiesenen Fälle ist vollständig, die Fälle überschneiden sich. Kein Gegenbeispiel mit (D) in jeder Stadt gefunden und kein allgemeiner Satz dafür. Das ist ein negativer Suchbefund, kein Nachweis der Neuheit.

## Befunde und was daraus wurde

Jeder Punkt ist an der Challenge nachgesehen.

| Befund | Schwere nach Dot | Folge |
|---|---|---|
| Die mittlere Dauer in (B) zählt auch den Tod als Verlassen. Beispiel: α = δA = 1, δI = 3, mA = 100, mI = mR = 0 | mittel | Stimmt. Abstract „(deaths included)“, im EXPLAINER ausgeführt mit dem Beispiel |
| Metadaten zu `extinction`: „not proved if …“ gilt nur für Stabilität und Konvergenz, nicht dafür, dass es kein Gleichgewicht mit Infektion gibt | mittel | Stimmt, geändert |
| EXPLAINER, R0 ≤ 1: Die Überschrift verspricht das Aussterben ohne Bedingung | gering | Stimmt, umgestellt. Kommentar in der Challenge bleibt, dort folgt die Bedingung sofort |
| „some newborn are not vaccinated“ setzt Geburten voraus | gering | Im EXPLAINER ausgeschrieben. Im Abstract folgt es aus dem Wortlaut |
| Einzigkeit gilt ohne Bedingung, Stabilität nur mit | gering | Steht schon in zwei Sätzen, unverändert |
| „every solution“ nur für zulässige Startwerte | ohne Angabe | Steht in den Metadaten und in Lean. Der Abstract spricht von Menschenzahlen, die nicht negativ sein können, und bleibt aus Platzgründen |
| Kommentar γ ≤ δI in der Challenge gilt nur zusammen mit mR ≤ mI | ohne Angabe | Stand dort im selben Punkt nach dieser Bedingung. Der Kommentar nennt sie jetzt ausdrücklich und zählt Todesfälle mit, wie Abstract und EXPLAINER |
| Umrechnung: auch die Geburten werden angepasst | ohne Angabe | Im EXPLAINER ergänzt |
| Anderer Leitsatz („One sufficient approach …“) | Vorschlag | Nicht übernommen. Der Leitsatz ist richtig: „The main one“ sagt nicht, dass die Bedingung überall nötig ist, und die Bedingungen folgen im Einzelnen |
| Lu und Lu 2018: laut Suchauszug Geburten im Verhältnis zur Bevölkerung | Hinweis | Von uns nicht bestätigt, in den Metadaten so gekennzeichnet |
| Avram u. a. 2026 ist als Zeitschriftenartikel erschienen | Hinweis | An der Seite der Zeitschrift bestätigt, DOI 10.3934/mbe.2026098 ergänzt |
| Der Prüflauf auf GitHub muss am endgültigen Commit grün sein | Hinweis | Steht in der Checkliste |
