# Vermutung 15: Ist sie inzwischen gelöst? Zweite Suche

Stand 23.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Ergänzt `2026-12-22_vermutung-15.md`. Gemeint ist Vermutung 15 aus Ottaviano, Sensi, Sottile, arXiv 2109.05122.

Zeichen: [V] Volltext, [T] Teile, [A] nur Abstract oder Suchauszug, [Z] aus zweiter Hand, [E] eigene, ungeprüfte Überlegung.

## 1. Antwort

- **Keine Lösung und keine Widerlegung gefunden.**
- **Bester Beleg, dass sie noch offen ist:** Eine Arbeit vom 7. Dezember 2026 nennt den allgemeinen Fall für R0 > 1 weiter offen und zitiert dafür Ottaviano u. a. (Abschnitt 2).
- **Neu und wichtig: Ein fremdes, öffentliches Lean-Projekt bearbeitet dieselbe Arbeit**, seit Dezember 2026 (Abschnitt 3). Die Vermutung selbst wird dort nach dem, was wir sehen konnten, nicht behauptet. Dass jemand dort an ihr arbeitet, ist nicht belegt, aber auch nicht ausgeschlossen.
- **Größte Lücke:** Essak und Boukanjime 2023 ist weiter nicht im Volltext gelesen (Abschnitt 5).

## 2. Was sich seit der ersten Suche ergeben hat

| Gesucht | Ergebnis |
|---|---|
| Spätere Fassung von 2109.05122 | **Keine.** arXiv führt nur v1 vom 10.09.2021. Die Vermutung ist dort nicht geändert. Ob die Druckfassung (doi 10.1016/j.nonrwa.2021.103501) sie anders fasst, ist hier nicht verglichen |
| Arbeiten, die sie zitieren | 69 bei Semantic Scholar, dieselbe Zahl wie gestern. Nach Titel und hinterlegter Zitatstelle durchgesehen: keine sagt, die Vermutung sei gelöst. Viele Einträge haben keine Zitatstelle |
| Neuere Arbeiten von Ottaviano, Sensi, Sottile | Die neuesten Treffer der arXiv-Autorensuche durchgesehen, nur nach Titel: nach 2202.02993 nichts zur Vermutung. Sensi arbeitet weiter an SIRS, aber zu schnellen und langsamen Vorgängen und zu räumlichen Wellen (zum Beispiel 2608.04594) |
| Gruppe um Avram | Zwei Arbeiten vom Mai 2026, 2605.24629 und 2605.01755 [T]. Keine behandelt die Vermutung. In 2605.24629 heißt es, dass globale Stabilität bei Rückfluss zu den Empfänglichen nicht mehr von selbst folgt (Theorem 8) |

**Die Arbeit vom Dezember 2026 [T]:** El Bechir, Mohamed, Didi, „Stability and Bifurcation of a SAIR Model with Case-Driven Behavior“, Mathematics 14 (2026), 4516, [doi 10.3390/math14234516](https://doi.org/10.3390/math14234516).
Das Modell hat weder Impfung noch Immunitätsverlust. In Abschnitt 4.4 stellen die Autoren für ihr eigenes Modell eine ähnliche Vermutung auf. Zu Ottaviano u. a. schreiben sie, bewiesen seien Sonderfälle und der Fall β_A < δ_I, allgemein sei die Frage „open in full generality“.
[E] Das zeigt, dass diese Autoren keine Lösung kennen. Es beweist nicht, dass es keine gibt.

**Weitere Treffer, alle ohne Lösung:**

| Arbeit | Warum nicht |
|---|---|
| Bouziane, Baldemir 2026, doi 10.32323/ujma.1991397 [T] | Impfung mit nachlassendem Schutz, mehrere Klassen Infizierter. Nur lokale Stabilität, und die nur numerisch. Genesene bleiben immun |
| Hoang 2024, doi 10.1515/jaa-2024-0019 [A] | SEIRS, globale Stabilität „completely established“. Der Abstract nennt keine Impfung von Empfänglichen und keine Ansteckung aus dem ersten Stadium. **Wäre für den Fall ν = 0, β_A = 0 zu vergleichen** |
| Oba, Ogbiyele 2026, doi 10.55630/j.biomath.2026.12.044 [A] | Pflanzenkrankheit mit Reservoir und nachlassendem Schutz, global stabil. Der Abstract nennt keinen Rückfluss von Genesenen |
| Saidi, Radid 2025, doi 10.1016/j.sciaf.2025.e02825 | SEIRS mit Impfung, gebrochene Ableitungen. Nur Titel gesehen, frei zugänglich |
| Ouyang, Zhang, Xu 2025, J. Appl. Math. Comput. 71, 573–604 [Z] | SAIR mit Impfung und Behandlung, nur aus dem Literaturverzeichnis der Dezember-Arbeit bekannt |

## 3. Ein fremdes Lean-Projekt an derselben Arbeit

Öffentliches Repo `facebookresearch/atlas-lean`. Dort werden viele Ergebnisse aus der Epidemiologie in Lean formuliert, teils mit Beweis, teils als offene Ziele („Wanted“).

**Lesestand:** Ich kenne die Seiten nur aus Suchauszügen [A]. Der Koordinator hat 33137 und 41738 geöffnet, aber nur über eine automatische Zusammenfassung gelesen. Niemand von uns hat den Lean-Code gesehen. Es wurde dort nichts kommentiert oder eröffnet.

| Pull Request dort | Inhalt | Quelle der Angabe |
|---|---|---|
| [33137](https://github.com/facebookresearch/atlas-lean/pull/33137), Konto akiezun, offen, Commits ab 10.12.2026 | Modell aus 2109.05122 mit Impfung: Invarianz, R0, Gleichgewichte. **Theorem 11, 12 und 14 stehen als offene Ziele da. Vermutung 15 wird ausdrücklich nicht behauptet** | Koordinator, Zusammenfassung. Der letzte Punkt auch im Suchauszug |
| [41738](https://github.com/facebookresearch/atlas-lean/pull/41738), Konto neelsomani, offen, Commits vom 11.12.2026 | Mehrgruppen-Arbeit 2202.02993, nur Aussagen ohne Beweis | Koordinator, Zusammenfassung |
| [58530](https://github.com/facebookresearch/atlas-lean/pull/58530), akiezun | Satz von Guo, Li und Shuai (SIR mit mehreren Gruppen), laut Auszug mit Beweis | Suchauszug |
| [20155](https://github.com/facebookresearch/atlas-lean/pull/20155), Anuj-meta | SIS mit mehreren Gruppen: Eindeutigkeit und Aussterben. Der endemische Teil bleibt offenes Ziel | Suchauszug |
| [52579](https://github.com/facebookresearch/atlas-lean/pull/52579) und [60196](https://github.com/facebookresearch/atlas-lean/pull/60196), akiezun | **lokale** Stabilität von SIRS und SEIRS mit konkaver Ansteckung, in Teilen | Suchauszug |

**Zu Gatti und Como (2604.21065) und zu SIRS auf Netzen** hat die Websuche in diesem Projekt nichts gefunden. Das ist schwach: Eine Websuche erfasst ein Repo mit zehntausenden Pull Requests nur zum Teil.

**Folgen [E]:**

- Dort steht Theorem 14 (β_A < δ_I) als Beweisziel. Nach `pruefungen/pr-073.md` hat der gedruckte Beweis eine Lücke. Wer dieses Ziel ernsthaft angeht, kann darauf stoßen und nach einem anderen Beweis suchen. Das wäre Arbeit nah an unserer.
- Der Satz von Guo, Li und Shuai in Lean ist verwandt mit unserem Netzargument. Falls unsere Texte sagen, solche Sätze seien erstmals formalisiert, muss das geprüft werden.
- Vor einer Einreichung, die Vermutung 15 enthält, sollten 33137 und 41738 noch einmal angesehen werden.

## 4. Was das für unseren Text heißt

- Zulässig: „Wir haben bis zum 23.12.2026 keine Lösung gefunden. Eine Arbeit vom Dezember 2026 führt die Frage als offen.“
- Nicht zulässig: „erste Lösung“ oder „neu“ ohne Einschränkung.
- El Bechir u. a. 2026 gehört als Beleg für „offen“ zitiert.

## 5. Volltexte, die nur über Justus gehen

1. **Essak, Boukanjime 2023:** https://www.sciencedirect.com/science/article/abs/pii/S1468121823000573. Zu klären: der Wortlaut der Bedingungen im Satz über das endemische Gleichgewicht. Nach der eigenen Zusammenfassung gilt er nur „under certain conditions“, löst die Vermutung also nicht. Er könnte aber Teilfälle vorwegnehmen.
2. **Li, Chen, Zhang 2024:** https://www.sciencedirect.com/science/article/abs/pii/S0022247X24004864. Algebraisches Verfahren für globale Stabilität, zitiert 2109.05122. Zu klären: Ist SAIRS ein Beispiel? Im Suchauszug ist nur ein SIR-Modell mit zwei Gruppen zu sehen.
3. **Hoang 2024:** https://doi.org/10.1515/jaa-2024-0019. Zu klären: Welches SEIRS-Modell genau, und ohne Zusatzbedingung?
4. **Kadyrov, Aitzhanov, Muminov 2025:** https://doi.org/10.1134/S199508022560027X. Zu klären: Gibt es Immunitätsverlust im Modell?

## 6. Suchweg und Lücken

- arXiv (Fassungen, Autorensuche), Semantic Scholar (Zitate zu 2109.05122, 2202.02993, Essak und Boukanjime, Earn und McCluskey), alphaXiv, erweiterte Websuche.
- **zbMATH antwortete heute nicht** (Proxy-Fehler). Es gilt der Stand von gestern: 7 Treffer zu „SAIRS“, keine Lösung.
- Nicht durchsucht: MathSciNet, Google Scholar, chinesische Datenbanken. Eine Lösung, die 2109.05122 nicht zitiert und andere Wörter benutzt, kann mir entgangen sein.
