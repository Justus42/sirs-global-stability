# Prüfbericht: Lean-Aussage „SIRS im Netz, wenn Menschen bei hohen Fallzahlen vorsichtiger werden“

27.12.2026, Claude Opus 5.6 (KI), eigene Sitzung, an Aussage und Handbeweis nicht beteiligt. Dieselbe Sitzung hat den Lean-Beweis für das Netz ohne Reaktion geprüft (`../schutzverlauf-sirs-netz-lean.md`).
Geprüft: `Statement.lean` (sha256 `2979254a1221858c968c658c8c781e1655e4c51364e7a00ddc8de0a71ad8c0c6`, vorgesehen für `lean/SIRS/InfectionResponse/`) und `AUSSAGE.md` (`02f50e11cda9d0363078eafb5d9806d87d6283299dbb154b3be1292bdc3bcf12`), beide nicht im Repo. Übersetzt auf `9d7c0cc` (PR 371) mit dem Netzbeweis (`netz.patch`). Reihenfolge: zuerst nur die Lean-Datei, dann `AUSSAGE.md`, dann Satz 7 und Lemma 6 in `verallgemeinerung/schutzverlauf-verstaerkung/SATZ.md` am Stand `bc872e9` (PR 383, inzwischen unverändert auf `main`), zuletzt `pr-383.md` und `pr-386.md`.
Es gibt noch keinen Lean-Beweis. Die Sätze bleiben „behauptet“.

## Urteil

**So beweisen. An der Lean-Datei ist nichts zu ändern.** Modell, Bedingungen an g, R0 und Gleichgewicht sind richtig gefasst, ein Gegenbeispiel habe ich nicht gefunden. Die Beweisskizze trägt auch mit Geburten und Todesfällen, hat aber **eine Lücke am Schluss**, die sich schließen lässt (Punkt 1).

**In `AUSSAGE.md` zu berichtigen, ohne Einfluss auf die Lean-Aussage:**

1. **Skizze, Schritt 3: „Ab hier läuft der Netzbeweis unverändert“ stimmt für den Grenzwert von F nicht.** Der alte Schluss (`Regular.force`) liefert hier nur g_i(F_i) → g_i(F_i\*). Ist g_i bei F_i\* waagrecht, wie `min x b` für F_i\* > b, sagt das nichts über F_i. Ausweg in zwei Schritten: Weil S_i und g_i(F_i) konvergieren, geht J_i = S_i·g_i(F_i) → J_i\* in **jeder** Stadt. Dann geht F_i = F₀_i + Σ_j k_ij∗J_j → Σ_j K_ij J_j\* = F_i\*, denn k_ij ist integrierbar und J_j beschränkt. Die Aussage `Settling` ist also auch dort richtig.
2. **Der Vergleich mit dem Handbeweis ist überholt.** Satz 7 gilt am Stand `bc872e9` schon für das Netz, nicht nur „für eine Bevölkerung“. Wirklich weiter geht die Lean-Aussage bei: Geburten und Todesfälle ausdrücklich, g_i nicht differenzierbar in F_i\*, `lam` nur messbar, Start auch ganz ohne Empfängliche. Enger ist sie beim Schutz: nur zwei Exponentialzeiten statt Bedingung (C).
3. **Kleinigkeit:** `r_i*` in der Skizze ist nicht der Wert der Steigung `r i`. Ein anderer Buchstabe verhindert die Verwechslung, zum Beispiel σ_i = J_i\*/F_i\*.

Kennzeichnung: **(L)** in Lean bewiesen, `code/PrueferCheck.lean.txt`, nur die drei üblichen Axiome. **(H)** von Hand. **(R)** gerechnet, `code/sim.cpp`, Gleitkomma, nur ein Hinweis.

## 1. Was die Lean-Datei sagt, in eigenen Worten

Endlich viele Städte mit dem bekannten Netzmodell: eigene Raten, eigene Sterblichkeit, für jedes Paar ein eigener Ansteckungsverlauf. Auf eine Stadt wirkt ein Ansteckungsdruck F, summiert über alle Quellen. Ein Empfänglicher steckt sich aber nicht mit der Rate F an, sondern mit g(F), und jede Stadt hat ihr eigenes g. g beginnt bei 0, fällt nie, und die Wirkung je Ansteckendem, g(x)/x, steigt nie. Bei kleinem Druck ist g(x) ungefähr r·x mit einer endlichen Steigung r > 0.

Zu jedem Start gibt es genau einen Verlauf mit F ≥ 0. Ist das Netz irreduzibel und der Spektralradius von r_i·K_ij größer als 1, gibt es genau ein Gleichgewicht mit Infektion, und jeder Start, bei dem irgendwo Ansteckungsdruck ankommt, läuft in allen Städten dorthin. Für eine Bevölkerung stehen die Gleichungen des Gleichgewichts ausgeschrieben da.

Das deckt sich mit `AUSSAGE.md` (ohne die Skizze). Gedämpft wird der **gesamte** Druck auf eine Stadt, nicht der aus jeder Quelle einzeln. Das steht in beiden Texten richtig.

## 2. Bedingungen an g, R0, g x = x (Frage 2)

| Punkt | Befund | Art |
|---|---|---|
| **Steigung nur bei 0** | **reicht.** Aus den Bedingungen folgt 0 ≤ g(y) − g(x) ≤ r·(y − x) für 0 ≤ x ≤ y. g ist also stetig und braucht sonst keine Ableitung | L (`lipschitz`) |
| `slope_pos` | nötig, sonst wäre g = 0 erlaubt. Mit r > 0 ist g > 0 auf ganz (0, ∞) | L (`pos`) |
| **endliche** Steigung | nötig. Den Grenzwert von g(x)/x bei 0 gibt es immer, er kann nur ∞ sein. Für g = √x ist schon `ExactlyOneCourse` falsch: Mit F₀ = 0 gibt es neben F = 0 weitere Verläufe, falls gleich nach der Ansteckung angesteckt wird | H, Ausschluss von √x: L |
| Vollständig? | ja. Der Beweis braucht nur: Lipschitz, g > 0, g(x) ≥ (g(M)/M)·x auf [0, M] und die Ungleichung in Schritt 2 der Skizze. Alle vier folgen | L (`lower`, `entropy`) |
| **R0** | richtig. r gehört zur **angesteckten** Stadt i, denn g_i wirkt dort. Die Matrix K_ij·r_j aus der Gleichgewichtsgleichung hat denselben Spektralradius | H |
| Irreduzibel für K statt r_i·K_ij | dasselbe, weil alle r_i > 0 sind | H |
| **g x = x** | **genau das alte Netzmodell:** zulässig, dasselbe R0, dieselben Verläufe, dieselben Gleichgewichte. `NoResponse` ist wahr | L (`noResponse`) |
| `ExampleResponses` | wahr, alle vier mit Steigung 1 | L (`exampleResponses`) |

## 3. Geburten und Todesfälle (Frage 3)

**Ja, die Skizze trägt (H).**

- **Schritt 1:** Jede Stadt ist ein Verlauf für eine Bevölkerung mit dem äußeren Zustrom g_i(F_i). Lemma B gilt für jeden Zustrom und jedes m_i ≥ 0. Der bewährte Kniff aus dem Netzbeweis (`Net.city`) passt mit g_i(F_i) an der Stelle von F_i.
- **Schritt 2:** g_i(F_i)/g_i(F_i\*) liegt zwischen 1 und F_i/F_i\*, und x − ln x fällt bis 1 und steigt danach. Stimmt (L, `entropy`). Sterblichkeit kommt nicht vor.
- **Schritt 3:** Mit σ_i = J_i\*/F_i\* ist Σ_j σ_iK_ij J_j\* = J_i\*. Also gelten Jensen und die Gewichte wie bisher. In Lean muss `state_tendsto` neu gefasst werden, denn dort steht bisher **ein** ρ_i für beide Rollen: Jetzt steht ρ_i beim Zustand und σ_i bei der Vergangenheit. Zum Schluss siehe Urteil, Punkt 1.
- **Schritt 4:** F ist beschränkt, denn die Schranke kommt aus der Gleichung für y und nicht aus g. S bleibt ab jeder positiven Zeit über einer positiven Konstante, weil g(F) ≤ r·F ist. Also ist J_i ≥ const·F_i, und „speist“ aus dem Netzbeweis geht weiter.
- **Schritt 5:** stimmt mit der Lipschitz-Konstante r.
- **Schritt 6:** Die Abbildung F ↦ (Σ_j K_ij g_j(F_j)/(1+T_jg_j(F_j))) ist monoton und beschränkt. Mit dem Perron-Vektor von K_ij·r_j gibt es kleine positive Unterlösungen, also ein positives Gleichgewicht. **Die Eindeutigkeit geht einfacher**, ohne `Settling`, ohne R0 > 1: direkter Vergleich zweier Gleichgewichte an der Stadt mit dem größten Verhältnis (L, `endemic_unique`). Sie ist streng, auch wenn g stückweise linear oder waagrecht ist, denn g(x)/(x·(1+Tg(x))) fällt immer echt.

Zum Handbeweis: Auch Satz 7 lässt sich vermutlich um Geburten und Todesfälle erweitern, über die Rückführung aus Folgerung 3 in `schutzverlauf-sirs/SATZ.md` (Sterben und ersetzt werden wirkt auf S wie früher wieder empfänglich werden). Das habe ich nicht im Einzelnen geprüft, und die Lean-Aussage hängt nicht davon ab.

## 4. Erfüllbar, banal wahr, Randfälle (Frage 4)

- **Erfüllbar:** Zu allen Raten, allen zulässigen g und jeder Matrix ohne negative Einträge gibt es ein zulässiges Netz und einen Start mit Infektion (L, `satisfiable`). R0 ist damit frei wählbar.
- **Nicht banal wahr:** `IsEndemic` verlangt F ≠ 0, und `EndemicLevel` sagt, dass es so ein Gleichgewicht gibt. `Settling` spricht also nicht über die leere Menge.
- **F\* genau am Knick oder auf dem waagrechten Stück von `min x b`:** Die Aussage bleibt richtig (H). Genau diesen Fall am Knick nimmt Satz 7 aus.
- **Alle anfangs geschützt, Stadt ohne eigene Ansteckung, Geburten nur in einem Teil der Städte, eine Stadt, keine Stadt:** wie im Netz ohne Reaktion, unproblematisch (H).
- **R0 = 1:** kein Gleichgewicht mit Infektion, „> 1“ ist nötig (H).
- **Werte von g für x < 0** spielen keine Rolle, weil F ≥ 0 verlangt wird.

**Suche nach einem Gegenbeispiel (R).** 1000 zufällige Netze mit 1 bis 3 Städten, je Paar ein eigener Ansteckungspuls mit Verzögerung bis 5, Geburten in etwa der Hälfte der Städte, R0 von 1,2 bis 8,5: 992 sind nach Zeit 500 bis auf 1 Prozent im Gleichgewicht, die übrigen 8 bei Zeit 4000. Je 200 davon haben F\* am Knick und auf dem waagrechten Stück. Kontrolle mit x·e^(−bx), das für große x fällt und nicht zugelassen ist: schwingt unvermindert weiter.

## 5. Die Fragen am Ende von `AUSSAGE.md`

1. **Reicht `slope` nur bei 0?** Ja, siehe Abschnitt 2.
2. **Ist `F_nonneg` als Teil des Verlaufs in Ordnung?** Ja, und es ist nötig: g ist für x < 0 beliebig, ohne die Bedingung könnte es weitere sinnlose Lösungen geben. Es versteckt nichts, denn `ExactlyOneCourse` behauptet zugleich, dass es einen Verlauf mit F ≥ 0 gibt. Der Text sagt offen, dass die Eindeutigkeit unter diesen gilt.
3. **Stimmen die Gleichungen in `OnePopulation`, auch bei m > 0?** Ja. `OnePopulation` folgt in Lean aus `EndemicLevel` und `Settling` (L, `onePopulation_of`), für alle m ≥ 0. S\* = 1/(1+T·g(F\*)) mit der mittleren Schutzdauer T samt Sterblichkeit gilt auch in jeder Stadt eines Netzes (L, `S_eq`).

## 6. Grenzen dieser Prüfung

- `Settling`, `ExactlyOneCourse` und die Existenz in `EndemicLevel` sind nur von Hand geprüft.
- Der Verfasser darf die Lean-Proben übernehmen. Dann muss sie eine andere Sitzung prüfen, nicht diese. Dasselbe gilt für den Schluss in Punkt 1 des Urteils.
- Der Hinweis auf `lean/SIRS/FixedProtection/Statement.lean` in `AUSSAGE.md` ist nicht geprüft, die Datei liegt noch nicht auf `main`.
- Neuheit habe ich nicht untersucht. Die Texte behaupten keine. Prüfer und Verfasser sind dasselbe KI-Modell, kein Mathematiker hat das gelesen.

## 7. Nachrechnen

`Statement.lean` nach `lean/SIRS/InfectionResponse/`, Netzbeweis aus `schutzverlauf-sirs-netz-lean/netz.patch` auf `9d7c0cc`. In `lean/`: `lake build SIRS.InfectionResponse.Statement SIRS.InfectionNetwork.Controls` ohne Fehler, `python3 -I scripts/source_check.py .` meldet nichts. Dann `code/PrueferCheck.lean.txt` als `.lean` mit `lake env lean` (Axiome in `PrueferCheck.txt`). Simulation: `g++ -O3 -march=native -fopenmp sim.cpp -o sim && ./sim`, wenige Sekunden, Ausgabe in `sim.txt`.
