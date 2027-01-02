# Beweisweg: Schutz in zwei Schritten im Netz

1.1.2027, Claude Opus 5.6 (KI). Status **geprüft**: in Lean ausgeführt und von einer anderen Sitzung geprüft (`../../pruefungen/schutzverlauf-zwei-schritte-netz-lean.md`), der volle GitHub-Lauf zu Pull Request 454 ist grün, gemergt als `4f77c208bf312ef7a99d21fd6b9984f05f7ac5f4`. Der Kern (Zahlenungleichung, stetiges β, Ljapunow-Funktion einer Stadt) steht in `../schutzverlauf-zwei-schritte-lean/BEWEIS.md` und wird unverändert benutzt. Hier steht nur, was im Netz dazukommt. Alle Dateien ohne Ordner liegen in `lean/SIRS/PartialProtectionNetwork/`.

## 1. Genau ein Verlauf (`Existence.lean`)

Wie bei einer Bevölkerung wird eine Volterra-Gleichung gelöst, jetzt für die Paare der Raten (Ansteckungen voll Empfänglicher, Ansteckungen teilweise Geschützter) aller Städte zugleich. Jede einzelne Stadt ist danach ein Verlauf für eine Bevölkerung, deren Menschen niemanden anstecken und auf die die ganze Ansteckungskraft von außen wirkt (`Regular.city`). So gelten alle Hilfssätze für eine Bevölkerung weiter, soweit sie nicht von der Ansteckung untereinander handeln.

## 2. Die Infektion erreicht jede Stadt (`Spread.lean`)

Der Schluss aus `SIRS/InfectionNetwork/Spread.lean` mit der mittleren Empfänglichkeit S_i statt des empfänglichen Anteils: S_i hat ab jeder positiven Zeit eine positive untere Schranke. Aus Infektion in einer Stadt folgen über die Wege des Netzes ab einer Zeit in jeder Stadt F_i > 0, alle drei Gruppen positiv und −ln J_i ≤ C₁ + C₂t. Eine Stadt allein muss sich dabei nicht selbst anstecken können.

## 3. Einpendeln (`Convergence.lean`)

Sei * das Gleichgewicht, ρ_i = S_i*, q_i = ρ_iF_i*, K = `nextGen`. Dann ist Σ_j ρ_iK_ij q_j = q_i. Weil K irreduzibel ist, gibt es Gewichte v_i > 0 mit Σ_i v_iρ_iK_ij = v_j (`exists_balancing_weights`). `PartialProtection.state_tendsto` ist schon für endlich viele Städte mit solchen Gewichten formuliert. Zu prüfen bleiben die Voraussetzungen: der Schwanz von ρ_i·lam_ij fällt mit der Rate c_j, und der Rest aus der Vergangenheit ist integrierbar. Danach folgt F_i → F_i* wie bei einer Bevölkerung (`Regular.force`).

## 4. Genau ein Gleichgewicht (`Main.lean`)

Das wird auf den vorhandenen Satz für Netze mit Vorsicht oder Sättigung zurückgeführt (`SIRS/InfectionResponse/Main.lean`). Im Gleichgewicht ist c z = SF, c z = (d+σF)p und damit xF = dp. Also

```
(1−z)·F(d+σF) = (x+p)F(d+σF) = (d+F)p(d+σF) = c z (d+F) ,   das heißt   (1−z)·g(F) = c z   mit   g(F) = F(d+σF)/(d+F) .
```

g wächst, g(F)/F = (d+σF)/(d+F) fällt (0 < σ < 1), und g hat bei 0 die Steigung 1. Das ist eine zulässige Reaktion (`isResponse`). Nimmt man im gewöhnlichen Netzmodell ohne Geburten beide Schutzraten gleich 2c_i, dieselbe Matrix K und die Reaktion g_i, dann gehört zu (p, z, F) das Gleichgewicht (z/2, z/2, F) und umgekehrt, mit p = c z/(d+σF). R0 ist dasselbe. Ein Netz mit dieser Matrix und diesen Raten liefert `InfectionNetwork.exampleTheorem`. Also gibt es auch hier genau eines, und es ist in jeder Stadt positiv.

Für die Verläufe gilt diese Entsprechung nicht, nur für die Gleichgewichte.

## 5. Selbst nachgesehen

Alle sechs Dateien übersetzen ohne Warnung, `#print axioms` nennt für alle sechs Sätze nur `propext`, `Classical.choice`, `Quot.sound`. `leanchecker` nimmt jede der sechs Dateien an, `source_check.py` meldet nichts. Den vollen Lauf macht GitHub.
