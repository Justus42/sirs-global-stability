# Vermutung 15: Ist sie inzwischen gelöst? Zweite Suche

Stand 23.12.2026, Claude Opus 5.6. Kein Prüfurteil. „Nicht gefunden“ heißt nicht „neu“.
Ergänzt `2026-12-22_vermutung-15.md`. Gemeint ist Vermutung 15 aus Ottaviano, Sensi, Sottile, arXiv 2109.05122.

Zeichen: [V] Volltext, [T] Teile, [A] nur Abstract oder Suchauszug, [Z] aus zweiter Hand, [E] eigene, ungeprüfte Überlegung.

## 1. Antwort

- **Keine Lösung und keine Widerlegung gefunden.**
- **Bester Beleg, dass sie noch offen ist:** Eine Arbeit vom 7. Dezember 2026 nennt den allgemeinen Fall für R0 > 1 weiter offen und zitiert dafür Ottaviano u. a. (Abschnitt 2).
- **Neu und wichtig: Ein fremdes, öffentliches Lean-Projekt bearbeitet dieselbe Arbeit**, seit Dezember 2026 (Abschnitt 3). Die Vermutung selbst wird dort nach dem, was wir sehen konnten, nicht behauptet. Dass jemand dort an ihr arbeitet, ist nicht belegt, aber auch nicht ausgeschlossen.
- **Größte Lücke:** Li, Chen und Zhang 2024 zitieren die Arbeit und behandeln zwei Epidemiemodelle, die wir nicht kennen. Essak und Boukanjime 2023 lösen die Vermutung nach eigener Zusammenfassung nicht. Beide sind nur in Auszügen gelesen (Abschnitt 5).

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

## 5. Ungelesene Volltexte

**Zu 1 und 2 hat Justus am 23.12.2026 keinen Zugang bekommen. Bitte nicht erneut darum bitten.** Er hat eingefügt, was die Verlagsseiten frei zeigen: Abstract, Einleitung, kurze Auszüge je Abschnitt, Teile der Literaturliste.
**Alles in 5.1 und 5.2 stammt nur aus diesen Auszügen, kein Satz über das endemische Gleichgewicht ist im Wortlaut gelesen.**

### 5.1 Essak, Boukanjime 2023: löst die Vermutung nach eigener Aussage nicht

doi 10.1016/j.nonrwa.2023.103887

- **Belegt:** Der Abstract sagt für R0 > 1, das endemische Gleichgewicht sei global stabil „under certain conditions“. Ohne Bedingung nennt er es nur für den Sonderfall ohne Immunitätsverlust. Die Vermutung verlangt keine Bedingung.
- **Belegt:** Die Einleitung stellt die Arbeit als Erweiterung von Ottaviano u. a. dar (veränderliche Bevölkerung, Impfung von Neugeborenen, Todesfälle durch die Krankheit, Behandlung). Die Vermutung erwähnt sie im eingefügten Text nicht.
- **Vergleich der Modelle [E]:** Ohne Todesfälle durch die Krankheit und ohne Impfung von Neugeborenen ist ihr Modell bei konstanter Bevölkerung genau das der Vermutung. Ihre Raten γ_I (Genesung) und η (Behandlung) entsprechen zusammen δ_I.
- **Die Bedingung ist weiter nicht belegt.** Nur der Auszug zur Simulation nennt eine: β_A < γ_I. Falls das die Bedingung des Satzes ist [E], reicht sie im gemeinsamen Modell nicht über Theorem 14 (β_A < δ_I) hinaus, denn γ_I ≤ γ_I + η = δ_I.
- **Offen:** ob der Satz weitere oder andere Bedingungen hat, und ob der Beweis dieselbe Lücke hat wie Theorem 14. Ein Teilfall kann dort also bewiesen sein, den wir nicht kennen.

### 5.2 Li, Chen, Zhang 2024: kein Hinweis auf eine Lösung, aber nicht ausgeschlossen

doi 10.1016/j.jmaa.2024.128564

- **Belegt:** Die Arbeit beschreibt ein Verfahren, um Gewichte für eine Lyapunov-Funktion aus logarithmischen Bausteinen (Volterra-Typ) zu finden. Abschnitt 2 behandelt ein SIR-Modell mit zwei Gruppen, Abschnitt 4 zwei weitere Epidemiemodelle. Ottaviano u. a. 2022 steht in der Literaturliste.
- **Belegt:** Weder Abstract noch eingefügte Einleitung nennen SAIRS, Impfung mit Immunitätsverlust oder eine gelöste Vermutung.
- **Nicht geklärt: welche zwei Modelle Abschnitt 4 behandelt.** Gesucht habe ich in den 10 Arbeiten, die sie laut Semantic Scholar zitieren (nur Titel und hinterlegte Zitatstellen), und mit drei Websuchen. Keine Quelle nennt die Modelle. Semantic Scholar hat auch keine Zitatstelle zu Ottaviano u. a.
- **[E] SAIRS kann eines der Modelle sein**, denn die Arbeit zitiert Ottaviano u. a. Ob dann ohne Bedingung, mit Bedingung oder nur für γ = 0, ist unbekannt.
- **[E] Lässt sich das Verfahren für Vermutung 15 von vornherein ausschließen? Nein, nicht auf dem versuchten Weg.** Eine Zufallssuche in Gleitkomma nach Raten, bei denen schon nahe am Gleichgewicht keine Wahl der Gewichte funktioniert, fand keine. Das ist kein Beleg, dass das Verfahren für die Vermutung reicht.
- **Dagegen spricht [E]:** Die Arbeit vom 7.12.2026 (Abschnitt 2) nennt den allgemeinen Fall zwei Jahre später noch offen. Ob ihre Autoren Li, Chen und Zhang kannten, weiß ich nicht.

**Folge für unseren Text:** Beide Arbeiten zitieren, bei Li, Chen und Zhang offen sagen, dass nur Auszüge gelesen sind. Dieser Rest an Unsicherheit gehört zur Aussage „keine Lösung gefunden“ dazu.

### 5.3 Cai, Sun 2024: nimmt die Vermutung nicht vorweg

Cai Junru, Sun Fuqin, „Qualitative Analysis of the SAIRS Infectious Disease Model with Saturated Incidence“, Pure Mathematics (Hans) 14(5) (2024), 92–103, doi 10.12677/pm.2024.145165, chinesisch.

**Lesestand [V]:** Justus hat das PDF geliefert. Zwei Sitzungen haben es gelesen, diese hier alle zwölf Seiten im chinesischen Original. Der Beweis von Satz 3 ist verfolgt, aber nicht Zeile für Zeile nachgerechnet.

- **Modell (2):** das von Ottaviano u. a., mit Impfung ν und Immunitätsverlust γ. Die Ansteckung ist gesättigt: S(β_A A/(1 + cA) + β_I I/(1 + cI)) mit c > 0. Die Schwelle R0 für dieses Modell ist wie im Original.
- **Satz 2:** Für R0 < 1 ist das krankheitsfreie Gleichgewicht global stabil, auch mit γ > 0.
- **Satz 3:** Für R0 > 1 ist das endemische Gleichgewicht global stabil. **Behandelt wird nur γ = 0** (Abschnitt 4.2: zur Vereinfachung, lebenslange Immunität, System (7)).
- **Gibt es irgendwo eine Aussage zur globalen Stabilität des endemischen Gleichgewichts für γ > 0? Keine begründete, aber der Wortlaut ist an drei Stellen missverständlich:**
  - Satz 3 spricht von „Modell (3)“. Die Nummer (3) tragen im Text die rechten Seiten des Modells **mit** γ. Wörtlich genommen wäre das eine Behauptung für γ > 0. Wir lesen es als falsche Nummer [E]: Der Satz steht direkt hinter System (7), der Beweis benutzt nur (7), und der Schluss des Beweises nennt wieder eine andere Nummer, (8), unter der gar kein Modell steht.
  - Abstract und Einleitung von Abschnitt 4 kündigen die Stabilität beider Gleichgewichte an, ohne γ = 0 zu nennen.
  - Das Schlusswort (Abschnitt 5) stellt es klar: Global stabil sei das endemische Gleichgewicht „für das vereinfachte Modell“ (übersetzt).
- **Für γ > 0 und R0 > 1** steht dort nur, dass ein endemisches Gleichgewicht existiert (Lemma 2 in Abschnitt 3). Eigene Bemerkungen dazu, offene Fragen oder Numerik enthält die Arbeit nicht. Ottaviano u. a. zitiert sie nur für die Vektorschreibweise des Modells, die Vermutung erwähnt sie nicht.
- **Einordnung:** Der offene Fall γ > 0 bleibt unberührt. Mit c = 0 hätte Satz 3 die Aussage von Theorem 11 bei Ottaviano u. a.
- **Zum Beweis von Satz 3 (S. 100–103) [E], ungeprüfte Lesart zweier Sitzungen:** Zwei Schritte wirken lückenhaft. Die Gewichte der Lyapunov-Funktion werden beim Ableiten als fest behandelt, danach aber abhängig von I/I* gewählt. Außerdem wird im Nenner y durch g(y) = y − 1 − ln y ersetzt, obwohl g(y) ≤ y für kleine y nicht gilt und der Vorfaktor kein festes Vorzeichen hat. Für c = 0 entfallen beide Punkte.
  Die lokale Stabilität, auf die sich der Schluss beruft, wird nicht gezeigt. In der Formel für R0 bei γ = 0 fehlt für ν > 0 der Faktor μ/(μ + ν). Widerlegt ist der Satz damit nicht, und wir benutzen ihn nicht.

**Folge für unseren Text:** Zitieren und dazusagen, dass Satz 3 nur für γ = 0 bewiesen wird. Nicht schreiben, die Arbeit enthalte „keine Aussage“ für γ > 0, ohne die falsche Modellnummer zu erwähnen.

### 5.4 Weitere, nachrangig

1. **Hoang 2024:** https://doi.org/10.1515/jaa-2024-0019. Zu klären: Welches SEIRS-Modell genau, und ohne Zusatzbedingung?
2. **Kadyrov, Aitzhanov, Muminov 2025:** https://doi.org/10.1134/S199508022560027X. Zu klären: Gibt es Immunitätsverlust im Modell?

## 6. Suchweg und Lücken

- arXiv (Fassungen, Autorensuche), Semantic Scholar (Zitate zu 2109.05122, 2202.02993, Essak und Boukanjime, Earn und McCluskey), alphaXiv, erweiterte Websuche.
- **zbMATH antwortete heute nicht** (Serverfehler 502, auch beim zweiten Versuch). Es gilt der Stand von gestern: 7 Treffer zu „SAIRS“, keine Lösung.
- Nicht durchsucht: MathSciNet, Google Scholar, chinesische Datenbanken. Eine Lösung, die 2109.05122 nicht zitiert und andere Wörter benutzt, kann mir entgangen sein.
