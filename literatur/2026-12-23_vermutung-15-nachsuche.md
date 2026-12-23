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
| Spätere Fassung von 2109.05122 | **Keine.** arXiv führt nur v1 vom 10.09.2021. Die Vermutung ist dort nicht geändert. Die Druckfassung (doi 10.1016/j.nonrwa.2021.103501) hat sie im selben Wortlaut, ohne Zusatzbedingung, und nennt sie im Schluss offen (Abschnitt 6) |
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

**Lesestand [V]:** Justus hat das PDF geliefert. Zwei Sitzungen haben es gelesen, diese hier alle zwölf Seiten im chinesischen Original. Vom Beweis von Satz 3 sind die Schlussschritte nachgerechnet, nicht jede Umformung.

- **Modell (2):** das von Ottaviano u. a., mit Impfung ν und Immunitätsverlust γ. Die Ansteckung ist gesättigt: S(β_A A/(1 + cA) + β_I I/(1 + cI)) mit c > 0. Die Schwelle R0 für dieses Modell ist wie im Original.
- **Satz 2:** Für R0 < 1 ist das krankheitsfreie Gleichgewicht global stabil, auch mit γ > 0.
- **Satz 3:** Für R0 > 1 ist das endemische Gleichgewicht global stabil. **Behandelt wird nur γ = 0** (Abschnitt 4.2: zur Vereinfachung, lebenslange Immunität, System (7)).
- **Gibt es irgendwo eine Aussage zur globalen Stabilität des endemischen Gleichgewichts für γ > 0? Keine begründete, aber der Wortlaut ist an drei Stellen missverständlich:**
  - Satz 3 spricht von „Modell (3)“. Die Nummer (3) tragen im Text die rechten Seiten des Modells **mit** γ. Wörtlich genommen wäre das eine Behauptung für γ > 0. Wir lesen es als falsche Nummer [E]: Der Satz steht direkt hinter System (7), der Beweis benutzt nur (7), und der Schluss des Beweises nennt wieder eine andere Nummer, (8), unter der gar kein Modell steht.
  - Abstract und Einleitung von Abschnitt 4 kündigen die Stabilität beider Gleichgewichte an, ohne γ = 0 zu nennen.
  - Das Schlusswort (Abschnitt 5) stellt es klar: Global stabil sei das endemische Gleichgewicht „für das vereinfachte Modell“ (übersetzt).
- **Für γ > 0 und R0 > 1** steht dort nur, dass ein endemisches Gleichgewicht existiert (Lemma 2 in Abschnitt 3). Eigene Bemerkungen dazu, offene Fragen oder Numerik enthält die Arbeit nicht. Ottaviano u. a. zitiert sie nur für die Vektorschreibweise des Modells, die Vermutung erwähnt sie nicht.
- **Einordnung:** Der offene Fall γ > 0 bleibt unberührt. Mit c = 0 hätte Satz 3 die Aussage von Theorem 11 bei Ottaviano u. a.
- **Die gedruckte Schwelle ist falsch, und damit Satz 3 in der gedruckten Form.** Gefunden von einem fremden Modell (Gegenlese „Dot“, 23.12.2026), hier am Original und von Hand nachgerechnet:
  - Die R0-Formel vor Satz 3 (S. 99) lautet (β_A(δ_I + μ) + αβ_I)/((δ_I + μ)(α + δ_A + μ)). Es fehlt der Faktor μ/(μ + ν), der Anteil der Empfänglichen ohne Krankheit. In Lemma 1 (S. 94) steht er richtig: Mit γ = 0 folgt er dort.
  - Beispiel: μ = α = δ_A = δ_I = 1/10, ν = 3/10, β_A = β_I = 2/5, c = 1. Gedruckt ergibt sich R0 = 2, richtig ist 1/2. Ein endemisches Gleichgewicht gibt es nicht: I = A/2 und A' = 0 verlangen S ≥ 1/2, S' = 0 verlangt S ≤ μ/(μ + ν) = 1/4.
  - Für ν = 0 stimmen beide Formeln überein. Mit der richtigen Schwelle ist Satz 3 durch dieses Beispiel nicht widerlegt.
- **Der gedruckte Beweis von Satz 3 (S. 100–102) trägt für c > 0 nicht.** Zwei Stellen, beide am Original gesehen:
  - Das Gewicht c₁ = c₂ = αA*(1 + c·g(z)I*)/(I*S*β_I) mit z = I/I* hängt vom Zustand ab. Abgeleitet wurde V aber mit festen Gewichten, der Term aus der Ableitung des Gewichts fehlt.
  - Im Nenner wird y durch g(y) = y − 1 − ln y ersetzt, ebenso 1 und z. Die behauptete Abschätzung gilt nicht allgemein. In Zufallsproben in Gleitkomma mit c = 1 ist die Schlussungleichung je nach Raten verschieden oft verletzt, mit c = 0 nie.
  - In unserer Probe nahm V immer ab. Bei anderen Raten wächst V aber an manchen Zuständen (Beispiel in `pruefungen/pr-134.md`, hier nachgerechnet). Die gedruckte Funktion ist also im Allgemeinen keine Lyapunov-Funktion. Eine Widerlegung des Satzes mit richtiger Schwelle haben wir nicht.
  - Die lokale Stabilität, auf die sich der Schluss beruft, wird nicht gezeigt.

**Folge für unseren Text:** Die Arbeit behauptet Stabilität im Modell mit lebenslanger Immunität (γ = 0), Schwelle und Beweis im Druck brauchen Korrekturen. Nicht schreiben, sie „beweise“ den Fall γ = 0 mit Sättigung. Die falsche Modellnummer in Satz 3 erwähnen, wenn gesagt wird, dass sie zu γ > 0 nichts begründet. Vermutung 15 nimmt sie nicht vorweg.

### 5.4 Weitere, nachrangig

1. **Hoang 2024:** https://doi.org/10.1515/jaa-2024-0019. Zu klären: Welches SEIRS-Modell genau, und ohne Zusatzbedingung?
2. **Kadyrov, Aitzhanov, Muminov 2025:** https://doi.org/10.1134/S199508022560027X. Zu klären: Gibt es Immunitätsverlust im Modell?

## 6. Theorem 14 von Ottaviano u. a.: Was genau fehlt

Anlass ist dieselbe Gegenlese. **Lesestand:** Die Druckfassung (Nonlinear Anal. RWA 65 (2022) 103501, frei bei der TU Delft) und arXiv 2109.05122v1 sind hier selbst nachgelesen, und zwar Abschnitt 4.1.3, Anhang A.2 und Schluss [T].
Lu und Lu 2017 haben wir **nicht** gelesen. Die Gegenlese hat in einer Volltextkopie nach eigener Angabe die Teile zum Kriterium gelesen [Z].

- **Nach der Gegenlese [Z]:** Lu und Lu fordern die Bedingung je Zeile, mit einem gemeinsamen C(t) für alle Startpunkte. Die Frage „Steht das Kriterium im Original genauso?“ aus `2026-12-22_vermutung-15.md` wäre damit mit Ja beantwortet, aber nur aus zweiter Hand.
- **In der Druckfassung und in arXiv v1 gleich [T]:** (H4) verlangt wörtlich **ein** C(t), das für alle t ≥ T₁ und **alle** x(0) in K gilt. Der Beweis von Theorem 14 setzt für C(t) dagegen Schranken ein, die vom einzelnen Verlauf abhängen (Glieder wie S'/S + R'/R), und zeigt nur ihre einzelnen Zeitmittel. Ein gemeinsames C(t) zeigt er nicht. Die Druckfassung behebt das nicht.
- **Kleinere Fehler im Druck (S. 13–15) [T]:** In (32) steht δ_I I zweimal, einmal muss es δ_A A heißen. In der Schranke der zweiten Zeile steht c·I'/I, richtig ist I'/I. Die Wahl von c < 1 braucht εβ_I + ν > 0. Die ersten beiden ändern am Ergebnis nichts, die dritte schließt nur den Randfall β_I = ν = 0 aus.
- **Zwei Lesarten von (H4) [E], von einer zweiten Sitzung nachvollzogen (`pruefungen/pr-134.md`):**
  - *C darf vom Startpunkt abhängen:* Dann reicht das Kriterium nicht. Dagegen richten sich die Gegenbeispiele in `pruefungen/pr-073.md`, Abschnitt 3.
  - *Ein C für alle Startpunkte, wie es wörtlich dasteht:* Dann treffen diese Gegenbeispiele nicht. Auf der größten kompakten invarianten Teilmenge von K ist jeder Punkt zu jeder Zeit t ≥ T₁ von einem ihrer Punkte aus erreicht. Die Zeilensumme dort ist also überall höchstens das kleinste c_i(t), und damit höchstens h_i < 0. Alle Zeilen sind dann gleichzeitig negativ. Diese Bedingung ist viel stärker, und der Beweis von Theorem 14 weist sie nicht nach.
- **Folge:** Die Lücke in Theorem 14 bleibt in beiden Lesarten. Falsch wäre aber die pauschale Aussage, das zitierte Kriterium sei widerlegt. Das gilt nur für die erste Lesart. Widerlegt ist Theorem 14 nicht.

**Übrige Angaben der Gegenlese zur Literatur:** Zu Essak und Boukanjime, Li, Chen und Zhang, Earn und McCluskey sowie El Bechir u. a. steht dort nichts, was unseren Notizen widerspricht.

## 7. Suchweg und Lücken

- arXiv (Fassungen, Autorensuche), Semantic Scholar (Zitate zu 2109.05122, 2202.02993, Essak und Boukanjime, Earn und McCluskey), alphaXiv, erweiterte Websuche.
- **zbMATH antwortete heute nicht** (Serverfehler 502, auch beim zweiten Versuch). Es gilt der Stand von gestern: 7 Treffer zu „SAIRS“, keine Lösung.
- Nicht durchsucht: MathSciNet, Google Scholar, chinesische Datenbanken. Eine Lösung, die 2109.05122 nicht zitiert und andere Wörter benutzt, kann mir entgangen sein.
