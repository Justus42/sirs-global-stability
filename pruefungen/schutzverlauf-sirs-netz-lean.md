# Prüfung des Lean-Beweises „gewöhnliches SIRS mit beliebigem Ansteckungsverlauf im Netz von Städten“

27.12.2026, Prüfer: Claude Opus 5.6 (KI), andere Sitzung als der Verfasser, der Leser der Aussage (PR 375) und der Prüfer für eine Bevölkerung (PR 381), an Aussage und Beweis nicht beteiligt.
**Geprüfter Stand:** `netz.patch` mit `git am` auf Commit `9d7c0cc5dd8a08220b6849413795e4f60ac7abfc` (Kopf von PR 371). Einen eigenen Pull Request gab es noch nicht. Das Urteil hängt deshalb an diesen Prüfsummen (ungekürzt auch in `code/schutzverlauf-sirs-netz-lean/results/sha256.txt`):

| Datei | sha256 |
|---|---|
| `Statement.lean` | `4b4b871dd07bcc2a3e42e68e7683acf27aecf9e55033f9975000e812cb7152a4` |
| `Existence.lean` | `36dcb89ff8dcdf87e399e2b702d46287355181e79e47f483b429dd12540618c2` |
| `Spread.lean` | `cbb73ceb719adc70c15724afe94d04bdf540b7a16c7cef50d7571dee877e2472` |
| `Core.lean` | `e2929a8e47184a68f1c9975ca880e11cb6fad81058fa18ff6d32e314189ea919` |
| `Convergence.lean` | `fc7471871899f6a67a2cb504895d50f62a44da683ed679b05e7f6b8596e049c4` |
| `Main.lean` | `e1e1d4cdb9cc845c8262632d54ebaf45928f67c81f24fab10a090472245a7f78` |
| `Controls.lean` | `09d852409fda4179662410b57d86c94e30a8eb31098bd718c609e38ac29ea43e` |
| `AUSSAGE.md` | `568db9529bbf5c12a017a3cb05d205e5eb0dfe1fe2848ab9adb802c4dd198d92` |
| `BEWEIS.md` | `ea080812d9b90e2234f8e514f8b95ce531b6b4ad61b7789b411f0e91675f3a55` |
| `netz.patch` | `00c2686966bfafd0c45e77984fa010ca2376c0fcae1fa5e35b2fd76ab081913a` |

Die Dateien aus dem Patch sind bytegleich mit den einzeln abgelegten. Gelesen in dieser Reihenfolge: `Statement.lean` für das Netz und für eine Bevölkerung, dann `AUSSAGE.md`, `BEWEIS.md`, die übrigen sechs Lean-Dateien, zuletzt die Berichte aus PR 375 und PR 381. Eigene Dateien: `code/schutzverlauf-sirs-netz-lean/`.

## 1. Urteil

**Bestanden. Lean beweist den Klartext, und `BEWEIS.md` stimmt von Hand mit einer kleinen Lücke im Text (Abschnitt 5). Am Lean-Code ist nichts zu ändern. Drei Textvorschläge (Abschnitt 7) halten den Merge nicht auf. Offen ist der GitHub-Lauf.**

| Punkt | Ergebnis |
|---|---|
| Definitionen und Sätze sagen den Klartext, auch in Randfällen | **hält**, Abschnitt 2 |
| Eigene Fassung in einfachen Begriffen folgt aus den Sätzen | **hält**, Abschnitt 3 |
| Bau im Container (`Main` und `Controls` mit allem, was sie brauchen) | **hält**, ohne Fehler |
| Bau der ganzen Bibliothek im Container | **hält**, ohne Fehler. Die einzige Warnung kommt aus einer alten Datei (`CertificateData/Variation.lean`) |
| Bau in GitHub Actions (Protokoll, Abschnitt 4, Punkt 1) | **offen**, es gibt noch keinen Pull Request |
| Kein `sorry`, kein `native_decide`, nur die drei üblichen Axiome | **hält**, über alle 40 benutzten Dateien |
| `source_check.py`, `leanchecker` für alle sieben Dateien | **hält** |
| Gegenproben fallen auf | **hält**, Abschnitt 6 |
| `endemicLevel`, `onePopulation`, `exampleTheorem` | **hält**, Abschnitt 4 |
| `BEWEIS.md` gleich Lean und von Hand richtig | **hält**, Abschnitt 5 |
| Herkunft, Grenzen, keine Neuheit behauptet | **hält**, Abschnitt 7 |

Der Satz setzt auf PR 371 auf. Dessen Teile habe ich nur so weit gelesen, wie die Aussage und die Rechnung hier sie brauchen, geprüft hat sie PR 381. Bis die GitHub-Läufe grün sind, bleibt der Status „behauptet“. Prüfer und Verfasser sind dasselbe KI-Modell. Kein Mathematiker hat das gelesen. Neuheit habe ich nicht untersucht.

**Umfang:** Neu sind sieben Lean-Dateien, `AUSSAGE.md` und `BEWEIS.md`, dazu je eine Zeile in `lean/SIRS.lean` und `lean/README.md`. Lean und Mathlib sind unverändert. Keine Datei von Eintrag 3 ist berührt. Alle Lean-Dateien unter `lean/` beginnen mit `module`. In den sieben Dateien gibt es kein `axiom`, `set_option`, Makro, keine eigene Notation und keine Instanz. Der Patch lässt sich mit dem heutigen `main` (`18d4700`) ohne Konflikt zusammenführen.

## 2. Aussage gegen Klartext

| Klartext | Lean | Urteil |
|---|---|---|
| gewöhnliches SIRS, jede Stadt mit eigenen Raten | zwei Schutzabschnitte mit `c i`, `d i` > 0 | gleich |
| Geburten und Todesfälle mit gleicher Sterberate je Stadt möglich | `m i ≥ 0`, für alle in der Stadt dieselbe. Städte mit und ohne dürfen gemischt sein | gleich |
| jedes Städtepaar mit eigenem Verlauf der Ansteckungsfähigkeit | `lam i j`, messbar, ≥ 0, höchstens ein Vielfaches des Schutzes in Stadt j | gleich. Der Klartext muss „beschränkt und spätestens mit dem eigenen Schutz zu Ende“ dazusagen, `AUSSAGE.md` tut das |
| R0 als Spektralradius | größter Betrag aller Eigenwerte, auch der komplexen, von `nextGen` = ∫ e^(−m_j·a)·lam i j a da | gleich |
| zu jedem zulässigen Start genau ein Verlauf | `ExactlyOneCourse`, für jede Zeit t ≥ 0, ohne Bedingung an Netz und R0 | gleich |
| zusammenhängendes Netz | Wege über positive Einträge von jeder Stadt in jede, in **beide** Richtungen | gleich, „irreduzibel“ gehört dazu |
| irgendwo eine Infektion | in mindestens einer Stadt ist `F₀` nicht fast überall 0 | gleich, wenn man es so liest wie `AUSSAGE.md`: Die anfangs Infizierten müssen noch jemanden erreichen |
| jede Stadt pendelt sich auf dasselbe Gleichgewicht ein, egal wie es begann | `EndemicLevel` und `Settling` zusammen | gleich. „Dasselbe“ heißt: unabhängig vom Start. Die Werte können von Stadt zu Stadt verschieden sein |

**Indizes:** `link i j` nimmt Raten und Sterblichkeit von Stadt j, der Quelle, und die Wirkung auf Stadt i. In `F_eq` und `nextGen` steht dieselbe Reihenfolge. Das ist richtig, und eine Vertauschung fällt auf (Abschnitt 6).

**Randfälle, von Hand:**

- **Keine Stadt:** R0 = 0, die Sätze sagen dann nichts. **Eine Stadt:** irreduzibel nur, wenn sie sich selbst anstecken kann. Das folgt aus R0 > 1.
- **Start ohne Empfängliche, Stadt ohne eigene Ansteckung, c = d, m = 0 in einem Teil der Städte:** alles enthalten.
- **`F₀` und y₀, z₀ müssen nicht zusammenpassen.** Das macht den Satz stärker.
- **Die Voraussetzungen sind nötig.** Ohne irreduzibel: zwei getrennte Städte, Infektion nur in einer. Ohne Infektion: Alles bleibt bei F = 0. Bei R0 = 1 gibt es kein Gleichgewicht mit Infektion.
- **Werte zu negativen Zeiten** spielen keine Rolle.
- **Seit der Vorablesung** (`fbc3cea7…`) haben sich in `Statement.lean` nur Kommentare geändert, wie `AUSSAGE.md` sagt.

## 3. Eigene Fassung

`Plain.lean.txt` schreibt das Modell ohne einen Begriff des Repos auf und leitet es aus den Sätzen her, nur mit den drei üblichen Axiomen. Anders gefasst als im Original sind:

- Die Empfänglichen S sind eine eigene Unbekannte, Geburten sind m·(S+y+z), alle sterben mit m. Dass die Summe 1 bleibt, wird bewiesen.
- Die Ansteckungskraft ist eine Summe über das **Alter** der Infektion statt über den Zeitpunkt.
- Die Wahrscheinlichkeit, noch geschützt zu sein, steht als Formel da, getrennt für c = d und c ≠ d.
- Zusammenhängend heißt: endliche Ketten mit positivem Eintrag. R0 > 1 heißt: K hat einen Eigenwert vom Betrag über 1 (gleichwertig zur Fassung im Repo, `supercritical_iff`).
- Infektion am Start heißt ∫F₀ > 0 in mindestens einer Stadt.

| Satz | Inhalt |
|---|---|
| `one_course` | zu jedem zulässigen Start genau ein Verlauf, nichts negativ, Summe 1 |
| `settles` | genau ein Gleichgewicht mit Infektion, alles darin positiv, und S, y, z, F laufen von jedem Start mit Infektion dorthin |
| `ordinary` | **das Lehrbuchmodell mit konstanten Raten, als gewöhnliche Differentialgleichungen mit Ableitungen**, ist enthalten: y_i' = S_i Σ β_ij y_j − (c_i+m_i)y_i, z_i' = c_i y_i − (d_i+m_i)z_i, K_ij = β_ij/(c_j+m_j) |
| `two_cities` (`Extra.lean.txt`) | ein Beispiel mit Zahlen: zwei Städte, verschiedene Raten, Geburten nur in der zweiten, keine steckt sich selbst an, R0 = 2. Alle Voraussetzungen sind erfüllt |

## 4. Die drei Beweise, die nicht vom Verfasser stammen

Der Code ist bis auf eine Schreibweise in `classical_valid` wortgleich mit dem aus PR 375. Die Angabe zur Herkunft in den Dateien stimmt.

- **`endemicLevel`: richtig.** Das Gleichgewicht wird in das des klassischen Netzes übersetzt, mit W_ij = K_ij(c_j+m_j), γ_i = c_i+m_i, δ_i = (c_i+m_i)(d_i+m_i)/c_i. Beide Richtungen von Hand nachgerechnet: γ_i y_i = δ_i z_i ist dasselbe wie c_i y_i = (d_i+m_i)z_i, und W_ij y_j = K_ij·(Neuinfektionen in j). R0 bleibt gleich, weil W_ij/γ_j = K_ij ist. **Die Eindeutigkeit habe ich zusätzlich ohne den Netzsatz in Lean bewiesen** (`rest_unique`): Mit q = S·F ist q_i = (1−T_i q_i) Σ_j K_ij q_j, und man vergleicht zwei Lösungen an der Stadt mit dem größten Verhältnis. Die Existenz stützt sich auf den vorhandenen Satz `globallyStable`.
- **`onePopulation`: richtig.** Alle fünf Teile sagen, was der Text sagt. Bei einer Stadt ist die Matrix eine Zahl, und der Spektralradius ist ihr Betrag. Für zulässige Daten ist R0 ≥ 0, der Betrag stört also nicht.
- **`exampleTheorem`: richtig.** Das Beispiel für eine Bevölkerung mit R0 = 2 wird für jedes Paar mit K_ij/2 malgenommen. Raten und Sterblichkeit sind dabei die der Quellstadt j. Den Start gibt es, sobald es eine Stadt gibt.

`constantCourse` (vom Verfasser) habe ich auch gelesen: richtig, irreduzibel wird dort nicht gebraucht.

**Hinweis aus Gleitkomma, kein Beleg** (`netz.py`, 300 zufällige Netze mit 1 bis 5 Städten): drei verschiedene Startwerte geben dasselbe Gleichgewicht, und es erfüllt die klassischen Gleichungen bis auf Rundung.

## 5. `BEWEIS.md`

Alles von Hand nachgerechnet:

- **(1)** gilt, denn (c+m)(d+m) = m(c+d+m) + cd. **(2)** folgt aus den Gewichten, weil Σ_j ρ_iK_ij q_j = q_i.
- **(3)** ist Lemma B der einen Bevölkerung. Dort kommt nur 0 < ρ < 1 vor, nicht ρ = 1/R0, also darf jede Stadt ihr eigenes ρ_i haben. In Lean ist es genau so benutzt.
- **(4)** stimmt. Die rechte Seite minus die linke ist mindestens (q_i−θ_i)(|L|+L) + q_i e_i/N_i ≥ 0 mit L = ln(N_i/q_i).
- **(5)** stimmt: Nach dem Vertauschen der Integrale fehlt vom Kern nur der exponentiell kleine Rest, und h_j ≥ −H_j.
- **Summe:** Nach (2) bekommt ∫h_j in beiden Summen das Gewicht v_j und fällt heraus. Übrig bleiben nur Größen ≥ 0. Daraus folgt der Schluss für jede Stadt einzeln.
- **Abschnitt 4:** „Speist“ ist transitiv, weil die Faltung zweier beschränkter integrierbarer Kerne wieder einer ist, mit dem Produkt der Integrale. Jede Stadt liegt auf einem Rundweg, eine eigene Ansteckung ist nicht nötig.
- **Abschnitt 5** siehe oben. **Abschnitt 6:** Die Zuordnung zu den Lean-Dateien stimmt, alle genannten Sätze gibt es dort. **Abschnitt 7:** Die Prüfläufe konnte ich wiederholen.

**Eine kleine Lücke im Text, nicht in Lean:** Abschnitt 4 wählt erst τ > 0 und findet danach „zu einer Zeit“ A_i > 0. „Speist“ sieht aber nur Zeiten nach τ. τ muss also **vor** dieser Zeit liegen. Das geht immer, weil man τ nachträglich klein genug wählen kann. Lean macht es richtig (`Regular.spread`: erst die Zeit p, dann τ = p/2).

Auch die Lean-Dateien habe ich gegen diesen Weg gelesen. `state_tendsto` verlangt nichts, was `Regular.state` nicht liefert, sonst ließe es sich nicht übersetzen. Beim Verlauf wird das Abschneiden in `exists_regular` am Ende als unwirksam gezeigt.

## 6. Gegenproben

`gegenproben.sh` ändert je eine Stelle und übersetzt neu, zuletzt auch meine eigene Fassung. Unverändert läuft alles durch. Ein eingebautes `sorry` in `store_bound` wird übersetzt, erscheint aber als `sorryAx` in der Axiomliste. **Alle 16 falschen oder geänderten Fassungen scheitern:**

| Geändert | Scheitert in |
|---|---|
| ohne irreduzibel, ohne Infektion am Start, R0 ≥ 1 statt > 1, falscher Grenzwert, F immer > 0, F = 0 als Gleichgewicht erlaubt | `Main` |
| Ansteckungsrichtung vertauscht, Sterblichkeit im Kern weggelassen, Sterblichkeit in der Gleichung für y vergessen, c durch d ersetzt in der für z | `Existence` |
| Gleichgewicht ohne Sterblichkeit | `Convergence` |
| Gewichte vertauscht, Speicherterm halbiert | `Core` |
| Raten der angesteckten statt der ansteckenden Stadt, Matrix mit negativen Einträgen, anderes R0 bei einer Stadt | `Controls` |

„Scheitert“ heißt: Der vorhandene Beweis passt nicht mehr. Ob die geänderte Aussage falsch ist, zeigt das für sich allein nicht. Für die ersten drei steht der Grund in Abschnitt 2. Die Raten der falschen Stadt fallen erst in den Kontrollen auf, denn der Hauptsatz gilt für beliebige Kerne. Deshalb sind Abschnitt 2 und 3 hier wichtig.

## 7. Texte, Herkunft, Grenzen

**Stimmen:** README-Zeile, Kommentare im Code, `AUSSAGE.md` und `BEWEIS.md`. Die Umrechnung bei verschieden großen Städten (Größe von j durch Größe von i) ist richtig. Der Vergleich mit dem Handbeweis passt zu `SATZ.md`, Folgerungen 2 und 3, auch der Hinweis, dass die Mischung von Städten mit und ohne Geburten dort nicht ausdrücklich steht. **Neuheit wird nirgends behauptet.**

**Vorschläge:**

1. **Grenzen:** In `AUSSAGE.md` unter „Nicht enthalten“ SEIRS ergänzen, also Modelle, in denen die Genesung erst nach der Latenz beginnt. Der Text spricht von „beliebig langer Latenz“, und das lässt sich missverstehen. Denselben Vorschlag macht PR 381 für eine Bevölkerung.
2. **`BEWEIS.md`, Abschnitt 4:** einen Halbsatz zur Wahl von τ (Abschnitt 5 oben).
3. **Status:** „Den Beweis hat noch niemand geprüft“, „ungelesen“ und „muss deshalb eine dritte Sitzung lesen“ sind mit diesem Bericht überholt.

**Neue Köpfe:** Das Urteil gilt weiter, solange die sieben Lean-Dateien und die 13 aus `lean/SIRS/InfectionAge/` gleich bleiben. Textänderungen nach diesem Abschnitt brauchen nur eine kurze Nachlese.

## 8. Wiederholen

```sh
git checkout 9d7c0cc && git am netz.patch
cd lean && lake exe cache get && lake build SIRS.InfectionNetwork.Controls      # rund 3 Minuten
D=../pruefungen/code/schutzverlauf-sirs-netz-lean                               # aus diesem Zweig
bash $D/check.sh .                                     # `lean` 4.37.1 im Pfad, rund 1 Minute
bash $D/gegenproben.sh . $D/Plain.lean.txt             # rund 2 Minuten
python3 $D/netz.py                                     # braucht numpy
```

Ausgaben in `results/`. Die Lean-Dateien heißen `.lean.txt`, damit dieser Pull Request keinen vollen Lean-Lauf auslöst.
