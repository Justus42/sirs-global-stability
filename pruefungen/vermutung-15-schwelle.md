# Prüfung: dritter Teilsatz zu Vermutung 15 (R0 bis zu einer Schwelle)

22.12.2026, Prüfer: Claude Opus 5.6, andere Sitzung als der Verfasser, am Beweis nicht beteiligt.
**Geprüfter Stand:** Commit `452d36428bf337353a9ed1ede32334f44636c65e`, `verallgemeinerung/vermutung-15-schwelle/SATZ.md` (sha256 `171cc2cb359804ab2077559aa67b7c7ca6343da9b1a63e0e513d823e0fd8d968`) und `STAND.md` daneben
(sha256 `b671496a7cfec46963732657011542849ef9c06a74e4bb091e81870ce1336572`). Beim Prüfen lagen beide noch in keinem Pull Request.
Dazu gelesen: `verallgemeinerung/vermutung-15/SATZ.md` aus Pull Request 73 (Kopf `ab80683`), `vermutung-15-rest/SATZ.md` aus demselben Commit, die Urteile `pr-046.md` (nur Urteil), `pr-056.md`, `pr-073.md` und `vermutung-15-rest.md`,
Abschnitte 1 und 2 der Impfungs-Datei aus Pull Request 56 und die Programme des Verfassers.

## 1. Urteil

**Der Beweis in Abschnitt 2: bestanden, für alle Verläufe mit a(0) > 0, bei β_I > 0 auch mit a(0) + y(0) > 0.** Jeder Schritt trägt, auch genau auf der Grenze und bei β_A = 0.
**Eine Korrektur im Wortlaut des Satzes ist vor dem Merge nötig** (Befund 1): Bei β_I = 0 stimmt „jeder Verlauf mit Infizierten“ nicht.

**Status bleibt: behauptet.** Kein Lean, kein Mathematiker, Prüfer und Verfasser sind dasselbe Modell.

| Gegenstand | Urteil |
|---|---|
| Schritt 1, Mischen von S₀ und S₁ | bestanden |
| Übernommenes aus Pull Request 73 | steht dort so und passt hier, auch für β_A = 0 |
| Formeln (1), (2) und τ = T/(R0 − 1), „exakt“ | bestätigt, aus allen vier Modellgleichungen neu gerechnet |
| Schritt 3, drei Fälle, N < Q | bestanden, zusätzlich maschinell bewiesen |
| Schritt 4, Konvergenz und Stabilität | bestanden, eine Begründung gilt bei q = 0 nicht für jeden Start (Befund 1) |
| Voraussetzungen im Satz | an die Raten vollständig, am Start fehlt eine (Befund 1) |
| `STAND.md` | gibt die Sätze richtig wieder, drei Ergänzungen (Befund 4) |

## 2. Befunde

**Schwer: keine.**

**Mittel:**

1. **Bei β_I = 0 fehlt a(0) > 0.** Der Satz sagt „jeder Verlauf mit Infizierten“ und „für jede Aufteilung“. Start mit A(0) = 0 und I(0) > 0 bei β_I = 0: Dann ist A' = (β_A S − r)A, also A = 0 für immer, I klingt ab, und der Verlauf geht in den Zustand
   ohne Infektion, auch bei R0 > 1. Ebenso stimmt in Schritt 4 „a und y werden sofort positiv“ dort nicht.
   Pull Request 73 und `vermutung-15-rest/SATZ.md` nennen die Bedingung, hier fehlt sie. **Vorschlag für den Satz:** „‚Mit Infizierten‘ heißt a(0) + y(0) > 0, bei β_I = 0 a(0) > 0.“ Für Vermutung 15 ist das ohne Folgen, weil dort im Inneren gestartet wird.

**Klein, nur Text:**

2. **„Bei langer Immunität, langsamer Impfung und wenig Geburten geht … die Grenze gegen 2“** braucht ein festes γ > 0. Bei γ = 0 ist g = μ, und G wächst mit. Für γ = κ = ν = 0 und δ = μ → 0 bleibt die Grenze bei genau 1,5 (`remarks.py`).
3. **Abschnitt 4 ist unvollständig:** Bei κ > γ fehlt der Bereich ν ≥ α + κ + γ + μ, für den es hier gar keine Grenze gibt. `STAND.md`, Punkt 3, hat ihn. Umgekehrt fehlt dort und in Abschnitt 1 („Oberhalb der Grenze offen, soweit …“) der Hinweis, dass
   Pull Request 56 einen Teil schon abdeckt, etwa ν < γ < κ unter der dortigen Bedingung.
4. **`STAND.md`:** (a) Die Startbedingung aus Befund 1 und die gemeinsame Voraussetzung α, δ, γ + μ > 0 stehen nirgends. (b) Offener Punkt 1 sagt „in allen 6.790 Ratensätzen“, gerechnet wurde nur für ν < α + κ + γ + μ (Geburten eingerechnet). Der Rest
   gehört zu Punkt 3. (c) Die Zeilen ν ≤ κ ≤ γ und ν < γ < κ aus Pull Request 56 hängen zusätzlich an Pull Request 46 (auch gelesen, Status behauptet).
5. **Bezeichnungen:** G ist zugleich eine Zahl und die Funktion G(·) in V₀. `vermutung-15-rest/SATZ.md` weist darauf hin, hier fehlt der Satz.
6. **Schritt 1, β_A = 0:** Der Satz der Vorarbeit setzt β_A > 0 voraus. Dass das nicht stört, sollte dastehen (Begründung unten).

## 3. Der Beweis, Schritt für Schritt

Von Hand nachgeleitet, danach mit eigenen Programmen exakt geprüft: `symbolic.py` (sympy, 21 Gleichungen, alle bestätigt) und `cases.py` (z3, exakte reelle Arithmetik).

- **Gleichgewicht.** x* = X₀/R0, a* = (X₀ − x*)/T, y* = αa*/g lösen alle vier Gleichungen, für beliebige β_A, β_I ≥ 0, auch β_A = 0. Daraus τ = T/(R0 − 1). T > 0 gilt immer, G > 0 ist genau ν < α + κ + γ + μ.
  Also T + G > 0, und die Bedingung an R0 ist genau τ ≥ T + G.
- **Schritt 1, V₀'.** In Pull Request 73, Schritt 1, steht V₀'/B = σε + qW. Mit freiem q aus dem Modell bestätigt, β_A > 0 wird dabei nicht benutzt.
- **Schritt 1, Mischen.** û' und ŷ' enthalten q nicht, bei festen Raten und festem Gleichgewicht. Damit ist V' = (1 − q)[S₀' + Bσε] + q[S₁' + B(σε + W)], beide Klammern sind außerhalb des Gleichgewichts negativ (die erste ≤ −c(û² + ŷ² + â²)), und q liegt in [0, 1]. Das trägt.
- **S₀.** Die Vorarbeit liefert die Form aus (F) mit q = 0, also Re H(iω) > 0 für alle ω einschließlich ∞. Das gilt für alle Raten mit α, δ, g > 0: Der Zähler ist mindestens A(r + δ) − δα + ω², und A(r + δ) − δα = (μ + ν)r + δ(κ + μ) + Aδ > 0, bei ω → ∞ ist Re H = 1.
  S₀ hängt nur von den Raten, x* und a* ab, nicht von β_A und β_I. **β_A = 0** heißt q = 1, dann hat S₀ das Gewicht 0 und wird gar nicht gebraucht. Für q < 1 ist β_A > 0, die Voraussetzung der Vorarbeit ist dann erfüllt.
- **Schritt 2.** (1) und (2) stimmen exakt, mit S₁, k, p, n wie im Text.
- **Schritt 3.** Die drei Vorzeichenfälle überdecken alles, auch σ = 0 und w = 0 (erster Fall).
  - *σw ≥ 0:* Gleichheit nur im Gleichgewicht, TG > 0 wird wirklich gebraucht.
  - *σ > 0 > w:* 0 < ψ < 1 wegen v > 0. N < σ²/4 und Q > σ². Hier ist viel Luft.
  - *σ < 0 < w:* b ≤ 1 wegen x ≥ 0, x = 0 ist zugelassen. (1 − c)² − [bw − w²/(1 + w)] = (c(1 + w) − 1)²/(1 + w) mit c = √(1 − b), und 1 − c ≤ 1 − c² = b.
  - **Genau auf der Grenze** (τ = T + G) bleibt alles streng, weil in beiden letzten Fällen Q > τσ²/(T + G) schon streng ist. „≤“ im Satz ist also richtig. Eine Schranke wie x ≤ X₀ (im zweiten Teilsatz nötig) wird nicht gebraucht.
- **Schritt 4.** Für die Starts aus Befund 1 werden a und y sofort positiv, auch im ungünstigsten Fall x = 0, R = 0, μ = 0 (dann ist γ = g > 0, erst wird R positiv, dann x, dann a). Danach ist V endlich und fällt, a und bei q > 0 auch y bleiben von 0 weg,
  die Grenzmenge besteht aus dem Gleichgewicht. Bei q = 0 ist V' auch für y = 0 negativ. Das Argument zur Stabilität ist kein Zirkel, es benutzt nur die schon gezeigte Konvergenz. S₁ darf negativ werden.

**Maschinell bewiesen (z3).** N ≥ Q ist unter τ ≥ T + G in den ersten beiden Vorzeichenfällen unerfüllbar (außer im Gleichgewicht). Der dritte Fall lief am Stück in mehreren Minuten nicht durch und ist deshalb in den zwei Teilschritten des Textes bewiesen
(N ≤ b² und Q > b²). Kontrollen mit zu kleinem τ und mit G < 0 liefern wie erwartet Verstöße. z3 gibt kein Zertifikat aus, das ein Lean-Kern prüfen würde. Das ersetzt also keinen Lean-Beweis.

**Nicht leer und nicht schon abgedeckt:** SEIRS mit Impfung, α = γ = δ = ν = 1, κ = μ = 0, β_A = 0. Dann ist A = 2, T = 3/2, G = 1, die Grenze 1,6. (B) aus `vermutung-15-rest/` gilt dort nicht (T > G), Pull Request 56 auch nicht (ν > κ ≠ γ).

## 4. `STAND.md` und übrige Abschnitte

- Alle vier Zeilen der Tabelle stimmen mit den Sätzen in den Quellen überein. „Kein Fehler gefunden“ bei den ersten drei Zeilen deckt sich mit den Urteilen, soweit es Satz und Beweis betrifft. Die vierte Zeile kann nach Befund 1 auf dieses Urteil verweisen.
- Die offenen Punkte 1 bis 3 zusammen mit der Tabelle lassen keinen Bereich aus. „Nicht entschieden“ ist richtig.
- 32.610 simulierte Verläufe sind 17.760 + 14.850 aus den beiden anderen Ordnern. Der Satz zu Theorem 14 entspricht `pr-073.md`.
- Die Zahlen in Abschnitt 2 und 3 von `SATZ.md` stimmen mit den abgelegten Ausgaben überein. Abschnitt 3 ist klar als Hinweis gekennzeichnet, die Formel im Text ist die im Programm, V' ist dort linear in q.
  „Würde das bewiesen, wäre die Vermutung für κ < γ und ν < α + κ + γ + μ vollständig bestätigt“ stimmt, wenn der Satz hier gilt.

## 5. Angriff, nur Hinweis

`attack.py` rechnet V' der ganzen Funktion V direkt aus den vier Gleichungen, für q = 0, q = 1 und ein zufälliges q, und sucht mit lokaler Maximierung. Gleitkomma findet nur Kandidaten, das Vorzeichen am Ende wird in Brüchen bestimmt.
S₀ ist je Ratensatz eine Form mit rationalen Zahlen, deren strenge Matrixungleichung exakt geprüft ist. Das bestätigt die Existenz von S₀ in diesen Fällen ohne den Frequenzsatz. Zustände ab 10⁻⁹, dazu x = 0, Raten gleich null, ν knapp unter α + κ + γ + μ, lange Immunität.

| | V' ≥ 0 gefunden |
|---|---|
| unter den Voraussetzungen, je drei Werte von q, bei 4.246 Ratensätzen genau auf der Grenze | **0 bei 8.507** Ratensätzen |
| Kontrolle: R0 − 1 zwanzigmal so groß, q = 1 | 4.721 von 8.507 |

Dass V' in der Kontrolle positiv wird, heißt nur, dass diese Funktion dort nicht passt, nicht dass die Vermutung dort falsch ist.

## 6. Nicht geprüft

- Neuheit.
- Abschnitt 3 inhaltlich: `above.py` habe ich gelesen, nicht ausgeführt. Von den Programmen des Verfassers lief bei mir nur `symbolic.py` (gleiches Ergebnis).
- Die Beweise in Pull Request 46 und 56 und der zweite Teilsatz, dafür stütze ich mich auf die Urteile dort. Aus Pull Request 73 habe ich nur geprüft, was hier gebraucht wird.
- Der Frequenzsatz, LaSalle und die Theorie gewöhnlicher Differentialgleichungen sind als bekannt benutzt.

Programme: `code/vermutung-15-schwelle/`, `sh run_all.sh`, eine knappe Minute, Ausgaben in `results/`. Vom Prüfer neu geschrieben.
