# Beweisweg: die Ljapunow-Funktion im Netz

Stand 27.12.2026, Claude Opus 5.6 (KI). Von einer Sitzung hergeleitet und in Lean ausgeführt (`lean/SIRS/InfectionNetwork/`), von einer anderen von Hand nachgerechnet und mit Lean verglichen (PR 382, `../../pruefungen/schutzverlauf-sirs-netz-lean.md`). Status **geprüft**: Der Kopf `dc20ed1` von PR 392 stimmt mit den Prüfsummen des Prüfers überein, der volle GitHub-Lauf dort ist grün. Aussage: `AUSSAGE.md`. Grundlage ist der Beweis für eine Bevölkerung, `../schutzverlauf-sirs-lean/BEWEIS.md`, dessen Abschnitte hier mit „E1“ bis „E5“ zitiert werden. Neuheit wird nicht behauptet.

## 1. Bezeichnungen

Städte i, j. S_i = 1−y_i−z_i, J_i = S_iF_i, k_ij(a) = e^{−m_ja}lam_ij(a), K_ij = ∫k_ij (`nextGen`). Das Gleichgewicht ist mit * bezeichnet, ρ_i = S_i*, q_i = J_i* = ρ_iF_i*. Weiter N_i = ρ_iF_i und h_i(x) = x − q_i ln(x/q_i).

Aus den Gleichungen für das Gleichgewicht folgt

```
q_i = (1−ρ_i)(m_i + c_id_i/(c_i+d_i+m_i)) ,        Σ_j ρ_iK_ij q_j = q_i .                               (1)
```

**Gewichte.** Weil K irreduzibel ist, gibt es v_i > 0 mit Σ_j v_iρ_iK_ijq_j = Σ_j v_jρ_jK_jiq_i (`exists_balancing_weights`, schon im Repo). Mit (1) heißt das

```
Σ_i v_iρ_iK_ij = v_j   für jede Stadt j .                                                                (2)
```

## 2. Eine Stadt mit gegebenem Zustrom

Jede Stadt ist für sich ein Verlauf des Modells für eine Bevölkerung, in der niemand jemanden ansteckt und die ganze Ansteckungskraft F_i von außen kommt (`Net.city`). Deshalb gelten E3 (Lemma B) und die Schranken aus E5 (ii), (iii) für jede Stadt unverändert. Lemma B gibt mit S_i/ρ_i = J_i/N_i

```
U_i' = −h_i(J_i) + h_i(N_i) − D_i ,      D_i ≥ 0 ,  D_i = 0 nur im Gleichgewicht.                         (3)
```

## 3. Jensen und Speicher

Ab einer Zeit a sei die Infektion in jeder Stadt vorhanden (Abschnitt 4). Für jedes j ist

```
ln(J_j(s)/q_j) ≤ ln(N_i(t)/q_i) + (J_j(s)/q_j)·(q_i/N_i(t)) − 1 .
```

Mit q_jρ_ik_ij(t−s) multipliziert, über s in [a,t] integriert und über j summiert gibt das mit (1)

```
h_i(N_i(t)) ≤ Σ_j ∫_a^t ρ_ik_ij(t−s) h_j(J_j(s)) ds + e_i(t) + (q_i − θ_i(t))(1 + |ln(N_i(t)/q_i)|) .      (4)
```

Dabei ist e_i der Beitrag zu N_i aus der Zeit vor a und θ_i(t) = Σ_j q_jρ_i∫_0^{t−a}k_ij ≤ q_i. Beide Fehler sind integrierbar, denn k_ij klingt exponentiell ab und −ln J_j wächst höchstens linear.

Integriert man (4) über t und vertauscht die Integrale, bleibt für jedes Paar (h_j ≥ −H_j, Rest von k_ij exponentiell klein)

```
∫_a^t∫_a^s ρ_ik_ij(s−r)h_j(J_j(r)) dr ds ≤ ρ_iK_ij ∫_a^t h_j(J_j) ds + H_jC/κ .                            (5)
```

Mit (3), (4), (5) ist also U_i(t) + ∫_a^t D_i ≤ const + Σ_j ρ_iK_ij∫_a^t h_j(J_j) − ∫_a^t h_i(J_i). Mit v_i multipliziert und summiert **heben sich nach (2) alle Integrale über h auf**. Es bleibt

```
Σ_i v_i ( U_i(t) + ∫_a^t D_i ds ) ≤ B   für alle t ≥ a .
```

Jeder Summand ist ≥ 0, also ist jeder einzeln beschränkt. Der Schluss auf S_i → ρ_i und z_i → z_i* geht dann in jeder Stadt wie in E4, ebenso der Grenzwert von F_i. ∎

## 4. Die Infektion erreicht jede Stadt

Sei A_i(t) = Σ_j ∫_0^t k_ij(t−s)J_j(s)ds, also F_i = F₀_i + A_i. Sei τ > 0 und S_i ≥ s₀ > 0 ab τ. „A_j speist A_i“ heiße: Es gibt einen integrierbaren, beschränkten Kern k ≥ 0 mit ∫k > 0 und ein c > 0, so dass A_i(t) ≥ c∫_τ^t k(t−s)A_j(s)ds für alle t ≥ τ.

- Ist K_ij > 0, speist A_j die Stadt i, mit k = k_ij und c = s₀.
- „Speist“ ist transitiv: Zwei Kerne hintereinander sind die Faltung der Kerne.
- Das Netz ist irreduzibel. Also speist jede Stadt jede andere und über einen Rundweg auch sich selbst.
- Infektion am Start in Stadt i₀ gibt J_{i₀} > 0 auf einer Menge mit positivem Maß, also A_i > 0 zu einer Zeit in einer Stadt i mit K_{i,i₀} > 0, und damit in jeder Stadt. „Speist“ sieht nur Zeiten nach τ. Deshalb nimmt man erst eine Zeit p > 0 mit A_i(p) > 0 und wählt dann τ = p/2, so auch in Lean (`Regular.spread`).
- Für jede Stadt einzeln gilt nun die Lage von E5 (iv) mit dem Kern des Rundwegs. Das gibt A_i > 0 ab einer Zeit und −ln A_i(t) ≤ C₁ + C₂t.

Ob eine Stadt sich selbst ansteckt, spielt keine Rolle.

## 5. Gleichgewicht

Existenz und Eindeutigkeit führt `endemicLevel` auf den vorhandenen Netzsatz zurück: γ_i = c_i+m_i, W_ij = K_ij(c_j+m_j), Immunitätsrate (c_i+m_i)(d_i+m_i)/c_i. Dieser Lean-Beweis stammt von der Sitzung, die die Aussage gelesen hat, ebenso `onePopulation` und `exampleTheorem`. Alle drei hat eine dritte Sitzung gelesen (PR 382, Abschnitt 4 des Berichts).

## 6. Zuordnung zu den Lean-Dateien

| Abschnitt | Datei | Sätze |
| --- | --- | --- |
| genau ein Verlauf | `Existence.lean` | `exists_regular`, `IsCourse.eqOn` |
| 2 | `Existence.lean` | `Net.city`, `Regular` |
| 3, (4) | `Core.lean` | `past_bound` |
| 3, (5) | `Core.lean` | `store_bound` |
| 3, Summe und Schluss | `Core.lean` | `state_tendsto`, `city_tendsto` |
| 4 | `Spread.lean` | `Feeds`, `Feeds.trans`, `Regular.spread` |
| 1, (2), Grenzwerte | `Convergence.lean` | `Regular.state`, `Regular.force` |
| 5, Hauptsätze | `Main.lean` | `exactlyOneCourse`, `endemicLevel`, `settling` |
| Kontrollen | `Controls.lean` | `onePopulation`, `constantCourse`, `exampleTheorem` |

## 7. Prüfläufe

Selbst ausgeführt am 27.12.2026, Lean und Mathlib 4.37.1. Der Prüfer hat sie wiederholt und auch die ganze Bibliothek gebaut (PR 382).

- `lake build SIRS.InfectionNetwork.Controls` läuft ohne Fehler durch.
- `source_check.py` meldet nichts, `sorry` kommt nicht vor.
- Axiom-Audit über alle eingebundenen Module: nur `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` nimmt alle sieben Dateien an, jede einzeln geprüft.
- `check.sh compare` ist nicht lokal gelaufen, das macht GitHub.
