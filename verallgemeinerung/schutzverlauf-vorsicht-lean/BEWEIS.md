# Beweis: Einpendeln auch bei Vorsicht oder Sättigung, im Netz

Stand 27.12.2026, Claude Opus 5.6 (KI). In Lean ausgeführt in `lean/SIRS/InfectionResponse/` (Zuordnung am Ende). Eine dritte Sitzung hat Beweis und Text geprüft und nichts zu ändern gefunden (`../../pruefungen/schutzverlauf-vorsicht-lean/BERICHT.md`). Status **geprüft**: Der volle GitHub-Lauf zu PR 410, der diesen Beweis enthält, ist grün, gemergt als `0082185`. Aussage: `AUSSAGE.md`. Grundlage ist der Netzbeweis ohne Reaktion, `../schutzverlauf-sirs-netz-lean/BEWEIS.md`. Hier steht nur, was anders ist. Neuheit wird nicht behauptet.

**Bezeichnungen.** S_i = 1 − y_i − z_i, J_i = S_i·g_i(F_i), K = `nextGen` ohne Reaktion, k_ij der Kern, T_i die mittlere Schutzdauer. Ein Stern bezeichnet das Gleichgewicht, ρ_i = S_i*, q_i = J_i* = ρ_i g_i(F_i*), **σ_i = q_i/F_i***. σ_i ist nicht die Steigung r_i.

## 1. Was die Bedingungen an g geben

Für 0 ≤ x ≤ y: 0 ≤ g(y) − g(x) ≤ r(y − x), g(x) ≤ r·x, g > 0 auf (0, ∞) und g(x) ≥ (g(M)/M)·x für x ≤ M.

**Hauptungleichung.** Für x, x₁ > 0 sei u = x/x₁ und w = g(x)/g(x₁). Dann liegt w zwischen 1 und u: Für x ≤ x₁ ist w ≤ 1, weil g nicht fällt, und w ≥ u, weil g(x)/x nicht steigt. Für x ≥ x₁ umgekehrt. Weil s − ln s auf (0, 1] fällt und auf [1, ∞) wächst, ist w − ln w ≤ u − ln u. Eine Ableitung von g in x₁ kommt nicht vor. Mit x₁ = F_i* folgt

ρ_i g_i(F_i) − q_i ln(ρ_i g_i(F_i)/q_i) ≤ σ_iF_i − q_i ln(σ_iF_i/q_i).  (1)

## 2. Genau ein Verlauf

Wie im Netz. Der Fixpunkt wird für J gesucht, mit g_i(F_i) an der Stelle von F_i. Die Schranke für F kommt aus der Gleichung für y und hängt nicht von g ab. g ist Lipschitz-stetig mit Konstante r_i, deshalb gehen beide Abschätzungen (Existenz und Eindeutigkeit) mit einem Faktor r_i durch.

## 3. Ausbreitung

F_i ≤ M. Ab jeder positiven Zeit ist S_i ≥ s₀ > 0, also J_i ≥ s₀·(g_i(M+1)/(M+1))·F_i. Mit dieser kleineren Konstante gilt „speist“ wie im Netz. In jeder Stadt ist F_i ab einer Zeit positiv, und −ln J_i wächst höchstens linear.

## 4. Der Zustand jeder Stadt konvergiert

Die Energieidentität einer Stadt gilt für jeden Zustrom, auch für g_i(F_i). In ihr steht die linke Seite von (1). Nach (1) darf man sie durch die rechte ersetzen, und σ_iF_i ist bis auf den Beitrag des Starts Σ_j σ_ik_ij∗J_j. Wegen Σ_j σ_iK_ijq_j = σ_iF_i* = q_i passen Jensen und die Gewichte v_i wie bisher, jetzt mit den Kernen σ_ik_ij statt ρ_ik_ij. Also S_i → ρ_i, y_i → y_i*, z_i → z_i*.

## 5. Die Ansteckungskraft konvergiert

**Hier genügt der alte Schluss nicht.** Aus dem Zustand folgt nur g_i(F_i) → g_i(F_i*), und wo g_i waagrecht ist, sagt das nichts über F_i. Darauf hat die Sitzung hingewiesen, die die Aussage gelesen hat, von ihr stammt auch der Ausweg:

1. **J_i → q_i in jeder Stadt.** F_i = F₀_i + V_i mit gleichmäßig stetigem V_i. Weil |g_i(F_i) − g_i(V_i)| ≤ r_iF₀_i → 0 ist und g_i(V_i) gleichmäßig stetig, folgt aus y_i → y_i* und y_i' = J_i − (c_i+m_i)y_i, dass J_i → (c_i+m_i)y_i* = q_i.
2. **F_i = F₀_i + Σ_j k_ij∗J_j → Σ_j K_ijq_j = F_i***, denn k_ij ist integrierbar und J_j beschränkt (majorisierte Konvergenz).

## 6. Genau ein Gleichgewicht

Ein Gleichgewicht ist dasselbe wie eine Lösung von F_i = Φ_i(F) = Σ_j K_ijφ_j(F_j) mit φ_j(x) = g_j(x)/(1 + T_jg_j(x)).

**Höchstens eines.** φ_j wächst schwach, und φ_j(tx) < tφ_j(x) für t > 1. Man vergleicht zwei Gleichgewichte in der Stadt mit dem größten Verhältnis. Dieser Lean-Beweis stammt von der Sitzung, die die Aussage gelesen hat.

**Mindestens eines.** Das Netz ohne Reaktion mit den Ansteckungsverläufen r_i·lam_ij hat dasselbe R0 > 1, also nach `InfectionNetwork.endemicLevel` ein Gleichgewicht S', F' mit S'_j < 1 und F'_i = r_iΣ_j K_ijS'_jF'_j. Bei 0 ist φ_j(x)/x → r_j > S'_jr_j. Für kleines ε > 0 erfüllt deshalb a_i = εF'_i/r_i die Ungleichung a ≤ Φ(a). Φ ist monoton und durch Σ_j K_ij/T_j beschränkt, bildet also einen Quader [a, b] in sich ab. Nach dem Fixpunktsatz von Knaster und Tarski gibt es dort einen Fixpunkt. Er ist ≥ a > 0.

## 7. Zuordnung zu Lean

| Abschnitt | Datei | Sätze |
|---|---|---|
| 1 | `Response.lean` | `lipschitz`, `lower`, `entropy`, `entropy'` |
| 2 | `Existence.lean` | `exists_regular`, `IsCourse.eqOn` |
| 3 | `Spread.lean` | `Regular.spread` |
| 4 | `Core.lean`, `Convergence.lean` | `state_tendsto`, `Regular.state` |
| 5 | `Convergence.lean` | `conv_tendsto`, `Regular.infections`, `Regular.force` |
| 6 | `Main.lean` | `endemic_unique`, `exists_small`, `endemicLevel` |
| Kontrollen | `Controls.lean` | `exampleResponses`, `noResponse`, `onePopulation` |

**Von der lesenden Sitzung übernommen** (aus `pruefungen/schutzverlauf-vorsicht-lean-aussage/code/`): die ersten sechs Sätze in `Response.lean`, in `Main.lean` der Teil von `T` bis `endemic_unique`, und die drei Kontrollen. Diese und den Schluss in Abschnitt 5 hat die dritte Sitzung geprüft.

`Existence.lean`, `Spread.lean`, `Core.lean` und der Satz `Regular.state` sind Abwandlungen der gleichnamigen Teile in `lean/SIRS/InfectionNetwork/`. Ein Vergleich mit `diff` zeigt die Änderungen.

## 8. Geprüft

Selbst ausgeführt am 27.12.2026, Lean und Mathlib 4.37.1:

- `lake build SIRS.InfectionResponse.Controls`: ohne Fehler.
- `python3 -I scripts/source_check.py .`: keine Beanstandung.
- `#print axioms` für alle sechs Sätze: nur `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` nimmt alle sieben neuen Module an.

Die ganze Bibliothek und `check.sh compare` habe ich nicht laufen lassen.
