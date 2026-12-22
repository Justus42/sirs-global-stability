# Prüfung von Pull Request 37, Teil B: Schwellensatz mit Latenzzeit

Geprüfter Commit: `55075c6a0eb085c1991e6b31ff4f207fb6c76ca8`. Datum: 22.12.2026. Prüfer: Claude Opus 5.6, frische Sitzung, am Beweis nicht beteiligt.
Gelesen: `CLAUDE.md`, Abschnitt 4 des Protokolls, „Modell“ in `ZIEL.md`, `lean/`, `erweiterung/LEAN.md`. Nicht gelesen: Texte der Pull Requests, `STATUS.md`, `LOG.md`, frühere Prüfberichte, `erweiterung/SATZ.md`.
Teil A und `lean/SIRS/Threshold/` sind nur so weit geprüft, wie Teil B sie benutzt.

## Urteil

| Punkt | Urteil |
|---|---|
| 1. Lean-Aussage gleich Klartext | bestanden |
| 2a. GitHub-Prüfungen am Commit | bestanden |
| 2b. Eigener Bau aus frischem Checkout | bestanden |
| 2c. Axiome | bestanden |
| 2d. Beispiele erfüllen alle Voraussetzungen | bestanden |
| 3. Keine Umdeutung durch Definitionen, Schreibweisen, Instanzen, Namen, Optionen | bestanden |
| 4. Fassung ohne Definitionen des Repos | bestanden |
| 5. Beweis auf Papier, Numerik, Immunstufen | bestanden |
| 6. `erweiterung/LEAN.md`, Teil B, sagt nicht mehr als Lean | bestanden, bis auf die Verweise auf `SATZ.md` (offen, nicht gelesen) |

**Endgültiges Urteil: bestanden.** Teil B erfüllt am geprüften Commit alle vier Punkte aus Abschnitt 4 des Protokolls. Kein Fehler gefunden. Das Urteil gilt nicht für Teil A und `lean/SIRS/Threshold/` als eigene Ergebnisse. Hinweise ohne Einfluss auf den Satz stehen am Ende.

## 1. Aussage gegen Klartext

`Latency.ThresholdTheorem`, `ThresholdLaw`, `Latency.exists_lyapunov_function` und jede Definition darin.

- **Modell.** Gespeichert sind a, y, z; x ist als 1 − a − y − z definiert. `da`, `dy`, `dz` sind die drei Gleichungen des Klartexts. Die Gleichung für x folgt daraus (`dx_eq`). Umgekehrt habe ich in Lean gezeigt: Löst man alle vier Gleichungen getrennt und ist die Summe am Start 1, bleibt sie 1. Beide Schreibweisen sind also gleichwertig.
- **Voraussetzungen.** W nichtnegativ und irreduzibel (`Matrix.IsIrreducible` enthält beides), α, γ, δ > 0, μ ≥ 0. Weiter nichts.
- **R0.** Neuinfektionen F und Übergänge V der infizierten Gruppen (a, y) am krankheitsfreien Zustand geben F V⁻¹ mit dem oberen linken Block W_ij α_j/((α_j + μ_j)(γ_j + μ_j)) und unteren Zeilen 0. Der Spektralradius ist genau das R0 des Pull Requests. Er wird über ℂ gebildet, alle Eigenwerte zählen. Mathlibs `spectralRadius` nimmt das Quasispektrum, also zusätzlich die 0. Das ändert den Wert nicht.
- **Lösung.** Ableitung für alle t ≥ 0, bei t = 0 einseitig. Die Eindeutigkeit gilt gegenüber allen Lösungen, nicht nur zulässigen.
- **„Stabil“** ist Ljapunow-Stabilität für zulässige Starts, Abstand ist die größte Abweichung eines a_i, y_i, z_i. Die Abweichung von x_i ist höchstens dreimal so groß. Mit x im Abstand ist die Aussage gleichwertig (in Lean gezeigt).
- **„Infektion“** ist a_i ≠ 0 oder y_i ≠ 0 in mindestens einer Stadt, für Startwerte und Gleichgewichte gleich.
- **V.** Gewichte und Formel stimmen Zeichen für Zeichen. Der Satz gilt für jedes c > 0 mit gleichen Zeilen- und Spaltensummen, die Existenz eines solchen c ist mitbewiesen.

Randfälle:

- **μ = 0** ist erlaubt, auch nur in einzelnen Städten. **R0 = 1** gehört zum Fall R0 ≤ 1.
- **n = 0:** Voraussetzung erfüllt, R0 = 0, Aussage trivial wahr.
- **n = 1:** „Irreduzibel“ verlangt in Mathlib W_11 > 0. Eine einzelne Stadt mit W = 0 ist also nicht erfasst. Dort gibt es keine Ansteckung, der Fall ist uninteressant. `LEAN.md` nennt das über Teil A.
- **V am Rand:** Wegen `log 0 = 0` hätte V dort in Lean einen endlichen, sinnlosen Wert. Alle Aussagen über V und V' verlangen x, a, y, z > 0 in jeder Stadt. Jede zulässige Lösung mit Infektion am Start erfüllt das für t > 0, auch das ist bewiesen.

## 2. Abschnitt 4 des Protokolls

- **GitHub:** Beide Prüfungen am geprüften Commit grün, „Build“ und „Build, axiom audit, controls“ (Lauf 51065222230, fertig um 13:47 UTC, Protokoll endet mit `ALL CHECKS PASSED`). Gebaut wurde aus frischem Checkout der Zusammenführung mit `main` bei 046f4c7. Das ist der Abzweigpunkt, der Inhalt ist also der des Commits.
- **Eigener Bau:** frischer Klon, `lake exe cache get`, `scripts/check.sh build` (18551 Schritte, kein Fehler), danach `scripts/check.sh verify`: Quelltextprüfung, Axiom- und Importprüfung und Kernel-Wiederholung aller Module bestanden. Die sechs absichtlich unzulässigen Beweise habe ich einzeln laufen lassen, die fünf Axiom- und Importkontrollen zusammen mit `SIRS.Model` statt mit allen Modulen, weil das Skript dafür jedes Mal alles neu durchgeht. Alle sechs wurden aus dem richtigen Grund abgelehnt. Den letzten Abschnitt des Skripts habe ich deshalb nicht zu Ende laufen lassen.
- **Axiome:** Alle Deklarationen der Module aus `Latency`, `Demography`, `Threshold` hängen nur von `propext`, `Classical.choice`, `Quot.sound` ab. Dasselbe zeigt ein eigenes `#print axioms` für `thresholdTheorem`, `exists_lyapunov_function`, `Vdot_eq` und beide Beispiele. Kein `sorry`, kein `native_decide`.
- **Beispiele:** `ringLatent` und `ringLatentCritical` erfüllen `Valid`. Von Hand: Beim Ring ist R0 die dritte Wurzel aus dem Produkt der drei Einträge. Das gibt 1,373 und genau 1 (48/48), wie behauptet.

## 3. Verdeckte Umdeutungen

- Der Pull Request ändert nur eine vorhandene Lean-Datei, `SIRS.lean`, und dort nur drei neue Importe. Workflow, `scripts/`, `controls/`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `PROTOKOLL.md`, `ZIEL.md`, `CLAUDE.md` sind unberührt.
- Keine Schreibweisen, Makros, Attribute, Optionen, keine eigenen Instanzen und keine eigenen simp-Regeln. Ein eigenes Programm hat alle 471 Konstanten der neuen Module durchgesehen: alle liegen unter `SIRS`, Instanzen und simp-Einträge sind nur die automatisch erzeugten.
- Keine verwechselbaren Schriftzeichen.
- `Params`, `State`, `admissible`, `infected` gibt es im Repo mehrfach. Im Namensraum `SIRS.Latency` sind überall die Fassungen mit Latenzzeit gemeint.

## 4. Fassung ohne Definitionen des Repos

`pruefungen/code/pr037_latenz_eigene_fassung.lean.txt`, Satz `latenz_schwellensatz`. Baut am geprüften Commit, gleiche drei Axiome. Die Aussage benutzt nur Mathlib:

- vier getrennte Gleichungen mit x als eigener Funktion, Zulässigkeit einschließlich Summe 1,
- Irreduzibilität als „zu i, j gibt es k > 0 mit (W^k)_ij > 0“,
- R0 ≤ 1 als „jeder komplexe Eigenwert hat Betrag ≤ 1“, R0 > 1 als „ein Eigenwert hat Betrag > 1“,
- Stabilität und Konvergenz für x, a, y, z einzeln,
- V **und V'** ausgeschrieben. In `exists_lyapunov_function` steht V' nur als „es gibt“, hier ist es die Summe Gradient mal rechte Seite.

Alle Teile der Behauptung sind darin enthalten.

## 5. Beweis auf Papier

Verhältnisse in einer Stadt: σ = x/x*, ε = a/a*, v = y/y*, w = z/z*; h(r) = r − 1 − ln r ≥ 0; B = (α + μ) a* = μ(1 − x*) + δ z*.

**Formel für V'.** Die Gewichte sind so gewählt, dass der y-Term (B + δ z* a*)(1 − 1/v)(ε − v) und der z-Term δ z*(a* + y*)(1 − 1/w)(v − w) wird. Die Ansteckung gibt v_j(1 − σ/ε) = [φ(v_j) − φ(v)] − h(σ v_j/ε) − h(ε/v) + (v − 2 + ε/v − ln σ) mit φ(r) = r − ln r.
Die eckigen Klammern heben sich über alle Städte weg, weil Zeilen- und Spaltensummen gleich sind. Von B bleibt B(−ln σ − h(ε/v)). Aufgeteilt nach μ und δ z*:

```
V' = − Σ_ij c_i β_ij h(σ_i v_j/ε_i) − Σ_i c_i μ_i [h(1/σ) + x* h(σ) + (1 − x*) h(ε/v)] − Σ_i c_i δ_i z_i* R_i ,   β_ij = x_i* W_ij y_j*
R  = h(ε/v) + (1 − x)[h(w/σ) + h(1/w)] + x h(1/σ) − a* (ε/v − 1)(v/w − 1)
```

Das ist `Vdot_eq` mit `loss` = R.

**R > 0 außer im Gleichgewicht (`loss_pos`).** Nur der letzte Summand hat kein Vorzeichen. Sei ρ = ε/v, τ = v/w.

- Produkt (ρ − 1)(τ − 1) ≤ 0: alles ≥ 0. Null nur bei ρ = σ = w = 1, und dann erzwingt die Summe 1 auch ε = v = 1.
- Produkt > 0: h ist konvex, also (1 − x) h(1/w) + x h(1/σ) ≥ h(m) mit m = (1 − x)/w + x* = 1 + a*(ρτ − 1) + y*(τ − 1). Zu zeigen ist a*(ρ − 1)(τ − 1) < h(ρ) + h(m) (`coupling_lt`).
  - ρ, τ > 1: ln m ≤ ln ρ + m/ρ − 1 gibt h(ρ) + h(m) ≥ (ρ − 1/ρ − 2 ln ρ) + (m − 1)(1 − 1/ρ). Die erste Klammer ist > 0. Der Rest ist ≥ a*(ρ − 1)(τ − 1/ρ) ≥ a*(ρ − 1)(τ − 1).
  - ρ, τ < 1: h(ρ) > (1 − ρ)²/2 und h(m) > (a*(1 − τ))²/2, dann 2pq ≤ p² + q².

Weil jedes c_i δ_i z_i* > 0 ist, folgt V' < 0 außerhalb von e. LaSalle wird nicht gebraucht.

**Gleichgewichte.** Aus α a = (γ + μ) y und γ y = (δ + μ) z ist (y, a + z) ein Gleichgewicht des Modells ohne Latenzzeit mit Rate g = (α + μ)(γ + μ)/α und passender Verlustrate, und umgekehrt. R0 ist gleich, denn W_ij/g_j und W_ij/g_i sind ähnliche Matrizen. Die Lösungen der beiden Modelle werden nicht gleichgesetzt. Die Eindeutigkeit folgt aus der Konvergenz.

**R0 ≤ 1.** Es gibt v > 0 mit Σ_j W_ij v_j ≤ g_i v_i. Mit w_i = (γ_i + μ_i) v_i/α_i (hier ein Gewicht) fällt das Maximum aller a(1 + a)/w, y/v, (δ + μ) z/(2γv):

- Maximum bei a: a' ≤ (α + μ) a [(1 − a)(1 + a) − 1] = −(α + μ) a³ < 0.
- Maximum bei y: α a(1 + a) ≤ (γ + μ) y, also y' ≤ −α a² < 0, und bei a = 0 ist y' = −(γ + μ) y < 0.
- Maximum bei z: γ y ≤ (δ + μ) z/2, also z' < 0.

Ohne den Faktor 1 + a gäbe es im zweiten Fall bei Gleichstand y' = 0. Bei R0 = 1 lässt sich das mit keinen anderen festen Gewichten vermeiden. Der Faktor ist also nötig, wie `LEAN.md` sagt.

**Numerik mit eigenem Code** (Hinweis, kein Beleg):

| Programm in `pruefungen/code/` | Ergebnis |
|---|---|
| `pr037_latenz_formel.py`: V' direkt gegen die Formel, 1 bis 4 Städte, Raten 10⁻⁶ bis 10⁶, μ auch 0, Anteile bis etwa 10⁻¹², 80 Stellen | 61644 Zustände, größte relative Abweichung 5·10⁻⁷¹, nie V' ≥ 0 oder R ≤ 0 |
| `pr037_latenz_ungleichung.py`: Suche nach R < 0 | 16 Mio. Punkte, keiner (direkt am Gleichgewicht bis auf Rundung). Positivkontrollen: ohne h(ε/v) oder mit vierfachem letzten Summanden findet die Suche sofort Verstöße |
| `pr037_latenz_simulation.py`: Lösungen für R0 < 1, = 1, > 1, Starts auch mit winziger Infektion oder fast allen immun | rund 200 Läufe, alle laufen zum vorhergesagten Zustand (Endabstand bei R0 = 1 höchstens 2·10⁻⁵, dort ist die Annäherung langsam). Das Maximum aus dem Fall R0 ≤ 1 stieg nie |

In zwei Läufen brach der Löser zuerst ab, weil die Infektion zwischendurch unter seine Genauigkeit fiel (bis 10⁻⁴⁴). In Logarithmen gerechnet liefen beide zum Gleichgewicht.

**Viele Immunstufen.** Ja, das Argument bricht, und zwar an der richtigen Stelle. Bei k Immunstufen hintereinander (Bestände S_1 = a*, S_2 = y*, S_3, …, Verhältnisse r_1, r_2, …, r_m) steht in R statt eines Summanden ohne Vorzeichen

```
Σ_{l=2}^{m−1} ( Σ_{j<l} S_j (r_j/r_l − 1) ) (r_l/r_{l+1} − 1)
```

Zum Ausgleich gibt es weiterhin nur h(r_1/r_2) aus der Ansteckung und h(m). Für die Paare hinter y fehlt ein solcher Term. `coupling_lt` deckt genau ein Paar ab, also genau eine Immunstufe. Numerisch:

- k = 1: V' > 0 kommt nicht vor, und das Gleichgewicht ist in jeder Stichprobe linear stabil.
- k = 2: Die naheliegende Verallgemeinerung von V steigt in manchen Zuständen, obwohl das Gleichgewicht in allen Stichproben stabil war.
- Ab k = 3 (mit Latenzzeit) wird das Gleichgewicht für manche Raten instabil. Beispiel k = 4, μ = 0, R0 = 1,19, α/γ = 0,94, mittlere Immundauer 346/γ: größter Realteil +2,9·10⁻⁴ γ. Bei k = 10 größer. Dort kann es keine Funktion mit den Eigenschaften von V geben.

Der Satz behauptet nur eine Immunstufe und widerspricht den bekannten Schwingungen nicht.

## 6. `erweiterung/LEAN.md`, Teil B

Modell, Voraussetzungen, R0, Folgerungen, Formel für V, Tabelle der Beweisschritte, Beispiele und „keine Zusatzannahme“ decken sich mit Lean. Nichts geht darüber hinaus. Die Umrechnung der Gewichte, (B + D a*)/((γ + μ) y*) = c(α + μ + δ z*)/α mit B = c(α + μ) a* und D = c δ z*, stimmt.

**Offen:** ob der Handbeweis in `SATZ.md` dieselben Gewichte hat und ob dort „kein Fehler aufgefallen“ ist. Diese Datei sollte ich nicht lesen.

## Hinweise, alle ohne Einfluss auf den Satz

1. `exists_lyapunov_function` nennt V' nur als „es gibt“. Wer den Satz zitiert, sollte `Vdot_eq` dazunehmen oder die eigene Fassung aus Punkt 4.
2. Die Tabelle in `lean/README.md` führt `Threshold/`, `Demography/` und `Latency/` nicht auf.
3. Im Kopf von `Latency/LyapunovV.lean` ist die Formel für G mitten im Bruch umgebrochen.
4. Der zweite GitHub-Lauf brauchte 37 von erlaubten 45 Minuten. Fünf der sechs Kontrollen gehen dafür jedes Mal alle Module neu durch, je etwa 5 Minuten. Mit weiteren Modulen kann er an der Zeitgrenze scheitern.

## Nicht geprüft

- Neuheit gegenüber der Literatur.
- `SATZ.md` und die Verweise darauf.
- Lean, Mathlib und Mathlibs vorgefertigte Dateien gelten als vertrauenswürdig. Der Host für die Lean-Installation war gesperrt. Ich habe Lean 4.37.1 aus dem offiziellen GitHub-Release `leanprover/lean4` genommen, dessen Prüfsumme ich nicht unabhängig abgleichen konnte.
