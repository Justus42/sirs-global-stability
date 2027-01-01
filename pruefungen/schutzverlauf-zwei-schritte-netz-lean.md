# Prüfung des Lean-Beweises „Schutz in zwei Schritten, mehrere Städte“

1.1.2027, Prüfer: Claude Opus 5.6 (KI), andere Sitzung als der Verfasser und als der Leser der Aussage (PR 441), an Aussage und Beweis nicht beteiligt.
**Geprüfter Stand:** `netz-commit.patch` mit `git am` auf `bfc29ab87813858cc5ae46d42d71bd48e8812eea` (Kopf von PR 436, noch offen). Einen eigenen Pull Request gab es noch nicht. Das Urteil hängt deshalb an diesen Prüfsummen (auch in `code/schutzverlauf-zwei-schritte-netz-lean/results/sha256.txt`):

| Datei | sha256 |
|---|---|
| `Statement.lean` | `e486a9b8d663c9c865b7c6a7662e34892d467c5c678649c091eee34740ed1c77` |
| `Existence.lean` | `de0c92cb2c50ef33c22c445cb9c121a7b83da0cfa7da981010f6671943525a43` |
| `Spread.lean` | `87915dcfe86a7b74d10d433b95b808539934580822a6192980f40d1f04478770` |
| `Convergence.lean` | `08c7f0f8dd75a62d601810b4c849f022cff520192e39128803211de42c23a6ab` |
| `Main.lean` | `79e228901dc925fa8f875142f6fec296be36728b660d15b4464a325826ce5d24` |
| `Controls.lean` | `1c2e7404f6b0bae4180079ac4da3f49850cc10f0283508d6fab5be405ddc346c` |
| `AUSSAGE.md` | `52a4d3dc2f6ddd6ac79108256b022a0953f1c2de74537436a22e77f65b17907a` |
| `BEWEIS.md` | `393041ecceea55ab78dac94867ba16497011eb7220be4f976927fa7b7b228500` |
| `netz-commit.patch` | `00233ae745ff5c1b7a8cf8166797b804322e9a2f166d5358b0ecbdab2a0af5df` |
| `readme-und-import.patch` | `ad3cf4ad786bb0c7fd964427d10ef9f842934e26b51ebc5e49b95e28d67efc8c` |

Die Dateien aus dem Patch sind bytegleich mit den einzeln abgelegten. Eigene Dateien: `code/schutzverlauf-zwei-schritte-netz-lean/`.

## 1. Urteil

**Bestanden. Die Lean-Sätze sagen, was der Klartext sagt, und sie sind ohne Lücke bewiesen. Am Lean-Code ist nichts zu ändern.** Drei kleine Textvorschläge (Abschnitt 7) halten den Merge nicht auf. Offen sind der GitHub-Lauf und die Prüfung von PR 436, auf dem der Beweis steht.

| Punkt | Ergebnis |
|---|---|
| Definitionen und Sätze sagen den Klartext, auch in Randfällen | **hält**, Abschnitt 2 |
| Eigene Fassung in einfachen Begriffen folgt aus den Sätzen | **hält**, Abschnitt 3 |
| Voraussetzungen zusammen erfüllbar, nicht versteckt stärker | **hält**, Abschnitte 2 und 3 |
| Bau im Container (`Controls` mit allem, was es braucht) | **hält**, ohne Fehler, keine Warnung aus Dateien des Repos |
| Bau der ganzen Bibliothek im Container | **hält**, ohne Fehler. Die einzige Warnung kommt aus einer alten Datei (`CertificateData/Variation.lean`) |
| Bau in GitHub Actions (Protokoll, Abschnitt 4, Punkt 1) | **offen**, es gibt noch keinen Pull Request |
| Kein `sorry`, kein `native_decide`, nur die drei üblichen Axiome | **hält**, über alle 65 benutzten Dateien von `SIRS`, auch die aus PR 436 |
| `source_check.py`, `leanchecker` für alle sechs Dateien | **hält** |
| `module` als erste Zeile | **hält**, in allen sechs und in jeder anderen Lean-Datei unter `lean/` |
| Gegenproben fallen auf | **hält**, Abschnitt 6 |
| `BEWEIS.md` gleich Lean und von Hand richtig | **hält**, Abschnitt 5 |
| Herkunft, Grenzen, keine Neuheit behauptet | **hält**, Abschnitt 7 |

**Nicht geprüft:** der Kern aus PR 436 (Zahlenungleichung, stetiges β, Ljapunow-Funktion). Den prüft eine andere Sitzung. Ich habe nur nachgesehen, dass `PartialProtection.state_tendsto` das sagt, wofür es hier gebraucht wird. Lean nimmt auch diese Dateien an. Bis beides erledigt ist, bleibt der Status „behauptet“. Prüfer und Verfasser sind dasselbe KI-Modell. Kein Mathematiker hat das gelesen. Neuheit habe ich nicht untersucht.

**Umfang:** sechs neue Lean-Dateien, `AUSSAGE.md`, `BEWEIS.md`, je eine Zeile in `lean/SIRS.lean` und `lean/README.md`. In den sechs Dateien gibt es kein `axiom`, `set_option`, Makro, keine eigene Notation und keine Instanz. Mit dem heutigen `main` (`3e1a88d`) lässt sich alles ohne Konflikt zusammenführen.

## 2. Aussage gegen Klartext

| Klartext | Lean | Urteil |
|---|---|---|
| erst voll, dann teilweise geschützt, dann wieder empfänglich, beide Phasen exponentiell | z' = S·F − c z, p' = c z − d p − σ F p, empfänglich ist 1 − p − z, mit S = 1 − p − z + σp, c, d > 0 | gleich. Wer teilweise geschützt ist, steckt sich σ-mal so schnell an, und jede Ansteckung führt zurück in den vollen Schutz |
| teilweise geschützt | 0 < σ < 1, je Stadt ein eigenes σ | gleich. **Beide Grenzen sind ausgeschlossen**, das gehört in jeden Klartext |
| ansteckend nur in der ersten Phase, beliebiger beschränkter Verlauf | `lam i j` messbar, ≥ 0, `lam i j a ≤ C·e^(−c_j a)` | gleich: Genau diese `lam` entstehen aus einer beliebigen beschränkten Ansteckungskraft derer, die noch voll geschützt sind (in Lean gezeigt, `exists_data`) |
| mehrere Städte, von jeder in jede, auch über andere | `nextGen` irreduzibel: Wege über positive Einträge in beide Richtungen | gleich |
| R0 > 1 | größter Betrag aller Eigenwerte, auch der komplexen, von `nextGen` = ∫ lam i j | gleich |
| Infektion vorhanden | in mindestens einer Stadt ist `F₀` nicht fast überall 0 | gleich, wenn man es so liest: Die anfangs Infizierten müssen noch jemanden erreichen |
| jeder Verlauf | zu jedem zulässigen Start gibt es genau einen Verlauf für alle Zeiten (`ExactlyOneCourse`), und jeder läuft ins Gleichgewicht (`Settling`) | gleich. Zulässig heißt: Anteile ≥ 0 mit Summe höchstens 1, `F₀` ≥ 0, messbar, beschränkt, **integrierbar**, mit Grenzwert 0 |
| ins einzige Gleichgewicht | `EndemicLevel`: genau eines mit Infektion, in jeder Stadt alle Gruppen und F positiv. Es hat keine Formel und darf in jeder Stadt andere Werte haben | gleich |

**Indizes:** `link i j` nimmt c, d, σ von Stadt j, der Quelle, und die Wirkung auf Stadt i. In `F_eq`, `nextGen` und `IsEndemic` steht dieselbe Reihenfolge, S_j mit dem σ der Stadt, in der angesteckt wurde. Vertauschungen fallen auf (Abschnitt 6).

**Nichts ist versteckt stärker.** `exactlyOneCourse`, `endemicLevel`, `settling` und die drei Kontrollsätze haben wörtlich die Typen aus `Statement.lean`, ohne Zusatzvoraussetzung (`check.sh` lässt Lean das vergleichen).

**Randfälle, von Hand:**

- **Keine Stadt:** R0 = 0, die Sätze sagen nichts. **Eine Stadt:** irreduzibel nur, wenn sie sich selbst anstecken kann, das folgt aus R0 > 1.
- **Eine Stadt, die ihre eigenen Leute nicht ansteckt, ein Start ohne Empfängliche, `F₀`, das nicht zu p₀ und z₀ passt:** alles enthalten.
- **Gleichgewicht mit `F ≠ 0` statt F > 0:** genügt, weil p, z ≥ 0 verlangt ist. Daraus folgt F ≥ 0 (`IsEndemic.F_nonneg`). Ohne z ≥ 0 wäre der Beweis nicht mehr gültig (Gegenprobe).
- **Die Voraussetzungen sind nötig.** Ohne irreduzibel: eine Stadt, die von außen niemand erreicht (`netz.py`). Ohne Infektion: Alle bleiben empfänglich (in Lean, `healthy`). Bei R0 = 1 gibt es kein Gleichgewicht mit Infektion.

## 3. Eigene Fassung

`Plain.lean.txt` schreibt das Modell ohne einen Begriff des Repos auf und leitet es aus den Sätzen her, nur mit den drei üblichen Axiomen. Anders gefasst als im Original:

- Die Empfänglichen x sind eine eigene Unbekannte mit x' = d p − xF. Dass die Summe 1 bleibt, wird bewiesen.
- Gegeben ist `q i j a`, die beschränkte Ansteckungskraft eines Menschen, der **noch voll geschützt ist**. Dass er es noch ist, hat die Wahrscheinlichkeit e^(−c_j a).
- Die Ansteckungskraft ist eine Summe über das Alter der Infektion statt über den Zeitpunkt.
- Zusammenhängend heißt: endliche Ketten von Ansteckungen. R0 > 1 heißt: K hat einen Eigenwert vom Betrag über 1 (gleichwertig zum Repo, `supercritical_iff`).

| Satz | Inhalt |
|---|---|
| `one_course` | zu jedem zulässigen Start genau ein Verlauf, nichts negativ, Summe 1 |
| `settles` | genau ein Gleichgewicht mit Infektion, alles darin positiv, und x, p, z, F laufen von jedem Start mit Infektion dorthin |
| `exists_data` | jedes zulässige Netz des Repos ist von dieser Art, meine Fassung ist also nicht enger |
| `ordinary` | **der Fall konstanter Raten als gewöhnliche Differentialgleichungen mit Ableitungen** ist enthalten: z_i' = (x_i + σ_i p_i) Σ β_ij z_j − c_i z_i, K_ij = β_ij/c_j |
| `two_cities` (`Extra.lean.txt`) | **ein Beispiel mit Zahlen:** zwei Städte mit c = (1, 2), d = (1, 3), σ = (1/2, 1/4), keine steckt sich selbst an, R0 = 2. Alle Voraussetzungen sind erfüllt |
| `rest_unique` (`Extra.lean.txt`) | die Eindeutigkeit des Gleichgewichts noch einmal, ohne einen Satz des Repos |
| `healthy` (`Extra.lean.txt`) | ohne Infektion am Start ist „alle bleiben empfänglich“ ein Verlauf |

## 4. Beweise aus der Sitzung, die die Aussage gelesen hat

`onePopulation`, `exampleTheorem`, `nextGen_nonneg`, `IsEndemic.F_nonneg`, `IsEndemic.pos`, `IsEndemic.exists_pos` und `single_endemic_iff` stammen nicht vom Verfasser. Ich bin dafür die dritte Sitzung und habe sie gelesen: **richtig.** Die Angaben zur Herkunft in den Dateien stimmen. Bei `onePopulation` ist R0 der Betrag des Integrals, für zulässige Daten ist das Integral ≥ 0. Das Beispiel für beliebige Matrizen ist das für eine Bevölkerung mit R0 = 2, für jedes Paar mit K_ij/2 malgenommen und mit den Raten der Stadt j.

`constantCourse` (vom Verfasser) ist auch richtig. Irreduzibel und R0 > 1 werden dort zu Recht nicht gebraucht.

## 5. `BEWEIS.md` und die Lean-Dateien

- **Abschnitt 1 (Verlauf):** Jede Stadt wird als eine Bevölkerung behandelt, die niemanden ansteckt und auf die F von außen wirkt. Das ist zulässig, weil die Sätze dort beliebiges `F₀` ≥ 0 erlauben und für diese Hilfssätze kein R0 > 1 brauchen. Eindeutigkeit: Der Abstand zweier Verläufe, über alle Städte summiert, ist höchstens eine Konstante mal sein eigenes Integral, also 0.
- **Abschnitt 2 (Ausbreitung):** Lean wählt erst die Zeit b mit positivem Zustrom und dann τ = b/2. Das ist die richtige Reihenfolge. Jede Stadt liegt auf einem Rundweg, eine eigene Ansteckung ist nicht nötig.
- **Abschnitt 3 (Einpendeln):** Σ_j ρ_iK_ij q_j = ρ_iF_i* = q_i stimmt. Mit den Gewichten fällt der Austausch zwischen den Städten heraus. `Regular.state` weist jede Voraussetzung von `state_tendsto` nach: Der Schwanz von ρ_i·lam_ij fällt mit c_j (wegen ρ_i < 1), und der Rest aus der Vergangenheit ist höchstens ρ_i(F₀ + D·e^(−κ(t−a))), also integrierbar. Hier wird gebraucht, dass `F₀` integrierbar ist. Danach `Regular.force`: z läuft gegen einen Grenzwert, und z' ist bis auf eine Nullfolge gleichmäßig stetig, also z' → 0 und F → c z*/ρ = F*.
- **Abschnitt 4 (Gleichgewicht), von Hand nachgerechnet:** Aus c z = (d+σF)p und SF = c z folgt xF = d p, damit (1−z)F = p(d+F) und (1−z)·g(F) = c z mit g(F) = F(d+σF)/(d+F). g wächst, g(F)/F fällt wegen σ < 1, und die Steigung bei 0 ist 1. Mit beiden Raten 2c gehört zu (p, z, F) das Gleichgewicht (z/2, z/2, F). Beide Richtungen stimmen. **Unabhängig davon** habe ich die Eindeutigkeit direkt bewiesen (`rest_unique`): Die Neuinfektionen sind h(F) = c·g/(c+g), h wächst und h(tF) < t·h(F) für t > 1. Zwei Lösungen vergleicht man an der Stadt mit dem größten Verhältnis.
- **Abschnitt 5:** Die Prüfläufe konnte ich wiederholen.

Ich habe keinen Fehler gefunden, weder im Text noch in Lean.

## 6. Gegenproben

`gegenproben.sh` ändert je eine Stelle und übersetzt neu, zuletzt auch meine eigene Fassung. Unverändert läuft alles durch. Ein eingebautes `sorry` in `IsEndemic.level` wird übersetzt, erscheint aber als `sorryAx` in der Axiomliste. **Alle 19 geänderten Fassungen scheitern:**

| Geändert | Scheitert in |
|---|---|
| ohne irreduzibel, ohne Infektion am Start, ohne zulässige Daten, R0 ≥ 1 statt > 1, falscher Grenzwert, F immer > 0, F = 0 als Gleichgewicht erlaubt, negatives z im Gleichgewicht erlaubt, Ersatzmodell mit c statt 2c | `Main` |
| Ansteckungsrichtung vertauscht, Empfänglichkeit der falschen Stadt, Raten der angesteckten statt der ansteckenden Stadt, teilweise Geschützte verlassen ihre Gruppe nicht durch Ansteckung | `Existence` |
| Gleichgewicht ohne Ansteckung teilweise Geschützter, Gewichte vertauscht | `Convergence` |
| Matrix mit negativen Einträgen, unendliche Latenz, anderes R0 bei einer Stadt, konstanter Verlauf ohne abklingende Vergangenheit | `Controls` |

„Scheitert“ heißt: Der vorhandene Beweis passt nicht mehr. Ob die geänderte Aussage falsch ist, zeigt das für sich allein nicht.

**Hinweis aus Gleitkomma, kein Beleg** (`netz.py`): 12 zufällige Netze mit 2 bis 4 Städten, R0 zwischen 1,7 und 14,5, kurze Ansteckungsfenster mit Latenz, Infektion anfangs nur in einer Stadt. Alle enden auf Rundung genau im getrennt berechneten Gleichgewicht. Die zwei Kontrollen (keine Infektion, abgeschnittene Stadt) enden erwartungsgemäß nicht dort.

## 7. Texte, Herkunft, Grenzen

**Stimmen:** README-Zeile, Kommentare im Code, `AUSSAGE.md`, `BEWEIS.md`. Gegenüber dem Handbeweis fehlt die lokale Stabilität, und `F₀` muss integrierbar sein, beides steht da. Neuheit wird nirgends behauptet.

**Vorschläge, keiner hält den Merge auf:**

1. **`AUSSAGE.md`, Latenz:** „mit beliebig langer Latenz“ lässt sich missverstehen. Der volle Schutz läuft ab der **Ansteckung**, nicht ab der Genesung. Modelle, in denen er erst nach Latenz oder Krankheit zu laufen beginnt (SEIRS), sind nicht enthalten. Das gehört als Halbsatz zu „Nicht enthalten“.
2. **`AUSSAGE.md`, Start:** Was ein zulässiger Start ist, steht nur in der Fassung für eine Bevölkerung. Ein Verweis genügt.
3. **Überholt:** In `../schutzverlauf-zwei-schritte-lean/BEWEIS.md` Abschnitt 6 „Ausgeführt wird das erst, wenn eine Bevölkerung in Lean steht“ und in der dortigen `AUSSAGE.md` „mehrere Bevölkerungen (kommt danach)“. Dazu die Sätze „von keiner anderen Sitzung geprüft“, sobald dieser Bericht auf `main` ist.

**Neue Köpfe:** Das Urteil gilt weiter, solange die sechs Lean-Dateien und die Dateien, auf denen sie stehen (`PartialProtection/` in `bfc29ab`, `InfectionAge/`, `InfectionNetwork/`, `InfectionResponse/` und die übrigen aus `results/check.txt`), gleich bleiben. Textänderungen nach diesem Abschnitt brauchen nur eine kurze Nachlese.

## 8. Wiederholen

```sh
git checkout bfc29ab && git am netz-commit.patch
cd lean && lake exe cache get && lake build SIRS.PartialProtectionNetwork.Controls      # rund 5 Minuten
D=../pruefungen/code/schutzverlauf-zwei-schritte-netz-lean       # aus diesem Zweig
bash $D/check.sh .                                     # `lean` 4.37.1 im Pfad, rund 1 Minute
bash $D/gegenproben.sh . $D/Plain.lean.txt             # rund 2 Minuten
python3 $D/netz.py                                     # braucht numpy
```

Ausgaben in `results/`. Die Lean-Dateien heißen `.lean.txt`, damit dieser Pull Request keinen vollen Lean-Lauf auslöst.
