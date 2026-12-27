# Beweis: Bei gammaverteilter Schutzdauer mit Form höchstens 2 pendelt sich die Infektion immer ein

Stand 27.12.2026, Claude Opus 5.6 (KI). In Lean ausgeführt in `lean/SIRS/GammaProtection/` (Zuordnung am Ende). Eine dritte Sitzung hat Beweis und Text geprüft (`../../pruefungen/schutzverlauf-gamma-lean-beweis/BERICHT.md`, bestanden). Status **geprüft**: Der volle GitHub-Lauf zu PR 410, der diesen Beweis enthält, ist grün, gemergt als `0082185`. Aussage: `AUSSAGE.md`. Einordnung in die Literatur: `../../literatur/2026-12-27_schutzverlauf-sirs-neuheit.md`, Abschnitte 4 und 8, und `../../literatur/2026-12-27_schwankung-saettigung-neuheit.md`. Neuheit wird nicht behauptet.

**Bezeichnungen.** f Dichte der Schutzdauer, P(t) Wahrscheinlichkeit, nach der Zeit t noch geschützt zu sein (P = 0 für t < 0), T = k/r Mittelwert, g Ansteckungsverlauf (g = 0 für t < 0), J Ansteckungen je Zeit zu allen Zeiten, auch vor 0. ∗ ist die Faltung über alle Zeiten. Dann ist S = 1 − P∗J, F = g∗J und J = S·F ab der Zeit 0. ρ = 1/R0 < 1, c = (1 − ρ)/T.

Die Abschnitte 1 bis 4 und 7 gelten für jede Verteilung mit einer Dichte, die auf (0, ∞) positiv und stetig ist, und mit exponentiell fallendem P (`Law`). Nur die Abschnitte 5 und 6 brauchen k < 2. Der Fall k = 2 steht in Abschnitt 8.

## 1. Genau ein Verlauf

Existenz: Fixpunkt für J wie im SIRS-Satz mit zwei Abschnitten, S zunächst bei 0 abgeschnitten. Fiele S unter 0, gäbe es ab der letzten Nullstelle keine Ansteckungen mehr, und P∗J könnte nicht wachsen, Widerspruch. Eindeutigkeit: `FixedProtection.uniqueCourse`.

## 2. S bleibt oben, die Infektion bleibt erhalten

- Es ist g ≤ B·P, also F ≤ B(1 − S) ≤ B. S fällt höchstens so schnell, wie angesteckt wird. Rückwärts in der Zeit wächst S deshalb höchstens wie e^{B(t−s)}. Wäre S spät sehr klein, wäre es über eine lange Zeit davor klein gewesen, dann wären dort kaum Ansteckungen und kaum jemand geschützt. Also S ≥ s₀ > 0 ab einer Zeit.
- S(t) > 0 für jedes t > 0: Sonst wäre S = 0 auf [0, t], also J = 0 dort und P∗J an den Zeiten 0 und t gleich 1. Weil P streng fällt, wäre vorher niemand angesteckt worden, Widerspruch.
- Enthält die Vergangenheit Infektion, ist F an einer Zeit p > 0 positiv. Aus F ≥ s₀·g∗F ab p/2 folgt mit dem vorhandenen Satz `InfectionAge.spread`: Ab einer Zeit ist F > 0, und −ln J wächst höchstens linear.

## 3. Eine künstliche Vergangenheit

Vor einer späten Zeit a wird J durch eine kleine Konstante j₀ ≥ 0 ersetzt (T·j₀ ≤ s₀/2). Sei v dieser neue Verlauf, X = 1 − P∗v und q = f∗v der Rückfluss. Dann ist |X − S| ≤ const·e^{−κ(t−a)}, s₀/2 ≤ X ≤ 1 und X' = q − J ab a.

## 4. Die Energie

U = X − ρ ln X. Ab a gilt bis auf einen integrierbaren Fehler

U' = [ρF − J + c·ln(J/(ρF))] − [c·ln(X/ρ) − q(1 − ρ/X)].

Das Integral der ersten Klammer bleibt beschränkt. Das ist derselbe Speicher der Ansteckungen wie im SIRS-Satz mit zwei Abschnitten (Jensen mit den Gewichten ρg), der Schutz kommt darin nicht vor. Für die zweite Klammer wird die **Lückenbedingung** gebraucht: Es gibt K und ein stetiges D ≥ 0, das nur bei X = ρ null ist, mit

∫ₐᵗ D(X) ds ≤ K + ∫ₐᵗ [c·ln(X/ρ) − q(1 − ρ/X)] ds für alle t ≥ a.  (L)

Aus (L) folgt ∫ₐ^∞ D(X) < ∞. X hat eine beschränkte Ableitung, also X → ρ und S → ρ.

## 5. Lückenbedingung für 0 < k ≤ 1

Hier ist j₀ = 0, Z = P∗v = 1 − X und D(X) = (X − ρ)²/(T·X).

**Quotienten.** Für k ≤ 1 fällt P(t+h)/P(t) nicht in t. Das folgt aus derselben Eigenschaft von f, und die gilt, weil der Exponent k − 1 nicht positiv ist.

**Rechnung.** Sei φ(z) = ρ/(1 − z) − 1 und Φ die Stammfunktion mit Φ(0) = 0. φ wächst, Φ ist konvex. Mit ln(X/ρ) ≥ 1 − ρ/X und Z' = J − q ist

[c·ln(X/ρ) − q(1 − ρ/X)] ≥ D(X) + φ(Z)(J − Z/T) − Φ(Z)'.

Φ(Z) ist beschränkt. Es bleibt zu zeigen: **∫φ(Z)(J − Z/T) ist nach unten beschränkt.**

**Gitter statt Erneuerungsdichte.** Im Handbeweis hilft hier die Erneuerungsdichte. In Lean geht es über ein Zeitgitter der Weite h: p_n = P(nh) hat nicht fallende Quotienten. Nach Kaluza sind die Zahlen c_i in p_{n+1} = Σ c_i p_{n−i} nicht negativ. β_n = 1 − Σ_{i<n} c_i fällt also, erfüllt Σ β_i p_{n−i} = 1 und ist ≥ 1/σ mit σ = Σp. (In Lean steht für σ die obere Schranke (T + h)/h, das genügt.) Aus der Konvexität von Φ folgt durch Umordnen für die Gitterfaltung z

Σ φ(z_n)(x_n − z_n/σ) ≥ −3A·Σ(β_n − 1/σ).

Die rechte Summe bleibt für h → 0 beschränkt, unabhängig von der Endzeit, weil P exponentiell fällt. Dann h → 0 (majorisierte Konvergenz).

## 6. Lückenbedingung für 1 < k < 2

Hier ist j₀ = s₀/(2T) > 0 und D(X) = c·X(√(ρ/X) − 1)². Also ist q > 0 überall.

**Das Gedächtnis N.** Sei θ = 1/r, g̃ und H Dichte und Überlebensfunktion von Gamma(2 − k, r) und

N(t) = θ²g̃(t) − 2θH(t) + ∫ₜ^∞ H für t > 0.

- **N ist fallend, nicht negativ und integrierbar.** Es ist −N' = H − θg̃ + θ²(k−1)g̃/t. Dessen Ableitung ist −θ²k(k−1)g̃/t² ≤ 0, und es geht gegen 0, also ist −N' ≥ 0. N geht ebenfalls gegen 0, also N ≥ 0.
- **(N∗f)(t) = ∫₀ᵗ (P − T·f).** Denn g̃∗f ist die Dichte von Gamma(2, r), also r²te^{−rt} (Beta-Integral), und die beiden anderen Faltungen folgen daraus durch Integrieren.

Mit y = f∗(v − j₀) = q − j₀ heißt das (N∗y)' = P∗v − T·q =: w.

**Der Speicher.** Q(u) = u − c·ln u ist konvex mit Q' = 1 − c/u. Für N ≥ 0 fallend und stetige Verläufe gilt ∫(1 − c/q)·(N∗y)' ≥ (N∗(Q(q) − Q(j₀)))(t). In Lean wird das mit Differenzenquotienten gezeigt, denn N kann bei 0 unbeschränkt sein: y ist Lipschitz-stetig, weil f' integrierbar ist, und der Fehler eines Schritts h ist höchstens const·h·∫₀ʰN. Die rechte Seite ist ≥ −(Q(j₀) − Q(c))·∫N, unabhängig von t.

**Rest.** Der vorhandene Satz `InfectionAge.gap_bound`, angewandt auf T·q und X und durch T geteilt, liefert punktweise

c·ln(X/ρ) − q(1 − ρ/X) ≥ D(X) + c(1 − c/q)·w.

Integrieren gibt (L).

## 7. Auch F konvergiert

Sei jetzt a = 0 und j₀ = 0. Es ist X → ρ und X' = q − J, und X' − (q − ρF) = (ρ − S)F → 0. q − ρF ist gleichmäßig stetig, also q − ρF → 0 und damit **v − f∗v → 0**. Außerdem P∗v → 1 − ρ.

**Erneuerung.** Ein beschränktes v mit v − f∗v → 0 und P∗v → ℓ konvergiert gegen ℓ/T. Beweis: Sei V = limsup v und t spät mit v(t) nahe V. Dann ist das mit f gewichtete Mittel von V − v(t − s) klein, und V − v(t − s) ist bis auf ε nicht negativ. Auf [δ, L] ist P ≤ K·f, davor und danach trägt P wenig bei. Also ist auch das mit P gewichtete Mittel klein: T·V ≤ ℓ. Dasselbe für −v.

Also J → c und F = J/S → c/ρ = (R0 − 1)/T.

## 8. k = 2

Zwei gleiche Abschnitte, P(t) = (1 + rt)e^{−rt}. Das ist der SIRS-Satz `InfectionAge.settling` mit c = d = r und m = 0. `FixedProtection.ordinaryCase` und die Eindeutigkeit übertragen ihn.

## 9. Folgerungen und Kontrollen

- **Keine Dauerwelle für k ≤ 2:** Eine Dauerwelle hat F > 0, also enthält ihre Vergangenheit Infektion (`wave_infected`), und S müsste konvergieren.
- **Grenze:** `exactBorder` in `Border.lean` sagt ohne Annahme, dass k = 2 die genaue Grenze ist. Der Satz setzt `settling` und `ProtectionSpread.gammaWaves` (Dauerwellen für k > 2, PR 395) zusammen, über `border` und `border_settling` in `Main.lean`. Diese beiden haben `GammaWaves` noch als Voraussetzung. Für k > 2 geht es nur um manche Ansteckungsverläufe und R0 knapp über 1.
- Gleichgewicht, Mittelwert, Schwankung, k = 1 und 2 in Formeln und die Beispiele sind direkte Rechnungen.

## 10. Unterschiede zum Handbeweis

Für k ≤ 1 das Gitter statt der Erneuerungsdichte, für k > 1 Differenzenquotienten statt einer Ableitung unter dem Integral, und k = 2 über den vorhandenen Satz statt über die Formel mit β = 1/r². Der Schluss in Abschnitt 7 ist im Handbeweis nur angedeutet.

## 11. Zuordnung zu Lean

| Abschnitt | Datei | Sätze |
|---|---|---|
| Bezeichnungen | `Law.lean` | `Law`, `Decays`, `conv`, `Law.balance` |
| 1 | `Existence.lean` | `exists_regular` |
| 2 | `Existence.lean`, `Convergence.lean` | `Regular.exists_S_lower`, `Regular.S_pos`, `Regular.state` |
| 3, 4 | `Core.lean` | `virtual`, `storage_bound`, `Gap`, `Regular.S_tendsto` |
| 5 | `Kaluza.lean`, `SmallShape.lean` | `coeff_nonneg`, `exists_weights`, `small_shape_bound`, `gap_small` |
| 6 | `MiddleShape.lean` | `memory_bound`, `gap_middle` |
| 7 | `Convergence.lean` | `renewal`, `Regular.F_tendsto` |
| Gammaverteilung | `GammaLaw.lean` | `gamma_law`, `gamma_quotients`, `memory_falling`, `gamma_memory` |
| Übersetzung zur Aussage | `Bridge.lean` | `Regular.isCourse`, `course_unique`, `Regular.exists_F_pos` |
| 8, 9 | `Main.lean`, `Border.lean` | `settling` und die übrigen Sätze, `exactBorder` |

**Von der Sitzung übernommen, die die Aussage gelesen hat** (aus `pruefungen/schutzschwankung-gamma-lean-aussagen/code/GammaCheck.lean.txt`): `wave_infected`, `noWave`, `border`, `border_settling`, `constant_state`. Die dritte Sitzung hat sie geprüft.

`storage_bound` in `Core.lean` ist eine Abwandlung des entsprechenden Teils von `InfectionAge.state_tendsto`. Aus `lean/SIRS/ProtectionSpread/Gamma.lean` (anderer Thread) werden Mittelwert, zweites Moment und Integrierbarkeit der Gammaverteilung benutzt.

## 12. Geprüft

Selbst ausgeführt am 27.12.2026, Lean und Mathlib 4.37.1:

- `lake build SIRS.GammaProtection.Main`: ohne Fehler und ohne Warnung in den neuen Dateien.
- `python3 -I scripts/source_check.py .`: keine Beanstandung.
- `#print axioms` für alle sieben Sätze, die beiden Folgerungen und `exactBorder`: nur `propext`, `Classical.choice`, `Quot.sound`.
- `scripts/AxiomAudit.lean` für alle beteiligten eigenen Module, auch mit `Border.lean`: keine Beanstandung.
- `leanchecker` nimmt alle zwölf neuen Module an.
- `Statement.lean` ist unverändert gegenüber der gegengelesenen Fassung.
- `lake build SIRS` (ganze Bibliothek): ohne Fehler.

`check.sh compare` läuft nur auf GitHub.
