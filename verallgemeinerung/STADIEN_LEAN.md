# Beliebig viele Infektionsstadien in Lean

Stand 22.12.2026, Claude Opus 5.6. Status: **geprüft** am Stand `0b5a465` (`pruefungen/pr-054.md`). Kein Mathematiker hat das gelesen. Neuheit ist nicht geprüft.
Danach kamen in den Lean-Dateien nur Kopfzeilen des Modulsystems dazu, keine Aussage und kein Beweis ist geändert.
Handbeweis für R0 > 1: `verallgemeinerung/infektionsverlauf/SATZ.md` (Pull Request 46), dort Typ II mit einem Schweregrad (K = 1). Der Fall R0 ≤ 1 fehlte dort und steht unten in Abschnitt 4.

## 1. Der Satz

`SIRS.Stages.thresholdTheorem` in `lean/SIRS/Stages/Main.lean`, Wortlaut in `lean/SIRS/Stages/Statement.lean`.

Endlich viele Städte, beliebig viele. Jede Stadt i hat ihre eigene endliche Zahl von Infektionsstadien. In jeder Stadt ist x + Σ_q I_q + z = 1:

```
x_i'   = μ_i (1 − x_i) + δ_i z_i − J_i                 J_i = x_i Σ_j Σ_q W_ijq I_jq
I_iq'  = b_iq J_i + Σ_p T_i,pq I_ip − (r_i + μ_i + Σ_p T_i,qp) I_iq
z_i'   = r_i Σ_q I_iq − (δ_i + μ_i) z_i
```

| Größe | Bedeutung |
|---|---|
| W_ijq | Rate, mit der Menschen im Stadium q der Stadt j Menschen in Stadt i anstecken. Darf null sein |
| b_iq | Anteil der Neuinfizierten von Stadt i, der im Stadium q beginnt |
| T_i,pq | Übergangsrate von Stadium p nach q. Verzweigungen und Wege zurück sind erlaubt |
| r_i | Genesungsrate, **in jedem Stadium der Stadt i dieselbe** |
| δ_i, μ_i | Verlust der Immunität; Geburten- und Sterberate zugleich |

**Voraussetzungen, mehr nicht** (`Params.Valid`):

1. W, b, T, μ ≥ 0, alle r_i > 0, alle δ_i > 0, Σ_q b_iq = 1 in jeder Stadt.
2. Die Next-Generation-Matrix K (unten) ist irreduzibel: Die Infektion kommt von jeder Stadt in jede andere, auch über Umwege. Bei einer Stadt heißt das K_11 > 0.

Alle Raten dürfen je Stadt verschieden sein. **Nicht** verlangt wird, dass jedes Stadium erreichbar ist oder dass man aus jedem Stadium noch ansteckt.

**R0, ausdrücklich definiert:**

- `outRate i q` = r_i + μ_i + Σ_p T_i,qp ist die Rate, mit der man Stadium q verlässt.
- `time i p q` ist die erwartete Zeit, die jemand aus Stadium p noch in Stadium q verbringt, als Matrix (diag(outRate) − T)^(−1). Dass die Matrix invertierbar ist, ist bewiesen (`Valid.isUnit_det`), ebenso die Gleichung,
  die diese Zeiten beschreibt (`Valid.outRate_mul_time`): outRate_p · time_pq = [p = q] + Σ_k T_pk · time_kq.
- `offspring i j p` = Σ_q time_j,pq W_ijq: So viele Menschen in Stadt i steckt jemand aus Stadium p der Stadt j im Mittel noch an, wenn dort alle empfänglich sind.
- K_ij = `nextGen i j` = Σ_p b_jp · offspring i j p. **R0 ist der Spektralradius von K** über den komplexen Zahlen.

**Begriffe.** „Zulässig“: alle Anteile ≥ 0. „Krankheitsfrei“: x = 1, sonst alles 0. **„Mit Infektion“ (`Params.infected`): Irgendwo ist jemand in einem Stadium, aus dem noch Ansteckungen zu erwarten sind (`offspring` ≠ 0 für eine
Stadt i), sofort oder nach weiteren Übergängen.** Wer nur noch in einem Stadium ohne diese Möglichkeit ist, zählt nicht. Von dort entsteht keine Epidemie.

**Aussage** (`ThresholdLaw`, Wort für Wort dieselbe Definition wie beim Modell mit Geburten und beim SEIRS-Modell):

- **Immer:** Zu jedem zulässigen Start gibt es für t ≥ 0 genau eine Lösung, und sie bleibt zulässig.
- **R0 ≤ 1, auch R0 = 1:** Es gibt kein zulässiges Gleichgewicht mit Infektion. Der krankheitsfreie Zustand ist stabil, und jede zulässige Lösung läuft dorthin.
- **R0 > 1:** Es gibt genau ein zulässiges Gleichgewicht mit Infektion. Es ist stabil, und jede zulässige Lösung, die mit Infektion startet, läuft dorthin. Der krankheitsfreie Zustand ist nicht stabil. Zu ihm laufen nur die Lösungen, die ohne
  Infektion starten.

„Stabil“ heißt: Wer nah genug startet, bleibt für alle Zeiten beliebig nah. Es zählen nur zulässige Starts. Abstand ist die größte Abweichung eines I_iq oder z_i.

## 2. Was der Satz nicht sagt

- **Dieselbe Genesungsrate in jedem Stadium ist eine echte Einschränkung.** Die übliche Kette „latent, ansteckend, erst dann Genesung“ ist nicht enthalten (für ein latentes und ein ansteckendes Stadium gilt der eigene Satz in `lean/SIRS/Latency/`).
  Bei beliebigen Genesungsraten ist die Aussage laut Pull Request 46 ab drei Stadien falsch.
- Ohne Todesfälle ist die Dauer der Infektion in jeder Stadt exponentiell verteilt. Die Stadien bestimmen, wie stark und wen man wann ansteckt, nicht wie lange man infiziert ist.
- Nicht enthalten: mehrere Schweregrade mit verschiedener Genesungsrate, mehrere Immunstufen, Impfung, Todesfälle durch die Krankheit, δ = 0.

## 3. Beweis für R0 > 1

| Schritt | Lean, Ordner `lean/SIRS/Stages/` |
|---|---|
| Erwartete Zeiten: invertierbar, ≥ 0, Bilanzgleichungen, Σ_q der Zeiten eines Neuinfizierten = 1/(r + μ) | `Duration.lean` |
| Existenz, Eindeutigkeit. Für t > 0 wird in jeder Stadt angesteckt, x, z und alle erreichbaren Stadien sind > 0 | `Dynamics.lean` (`force_pos`, `pos_of_infected`) |
| Gleichgewichte und R0 sind die eines Modells mit einem Stadium | `Equilibrium.lean` |
| Infektionsteil, Schritt 1 des Handbeweises. Gilt für beliebige Genesungsraten | `stage_bound`, `log_sum_le` (`LyapunovV.lean`) |
| V' ≤ −Σ c_i · loss_i mit ausgeschriebenem loss_i ≥ 0, null nur bei x_i = x_i*, z_i = z_i* | `Vdot_le`, `loss_nonneg` (`LyapunovV.lean`) |
| Laufen die Neuinfektionen ins Gleichgewicht, dann auch alle Stadien und z. Bleiben sie nah, bleibt alles nah | `tendsto_of_newInf`, `close_of_newInf` (`Cascade.lean`) |
| Schluss auf Konvergenz und Stabilität | `Endemic.lean` |

```
V = Σ_i [ c_i G(x_i) + c_i δ_i N_i*/(δ_i + μ_i) · G(z_i) ] + Σ_j Σ_q w_jq G(I_jq) ,     G(r) = r − r* − r* ln(r/r*) ,   N = Σ_q I_q
```

w_jq = Σ_i c_i x_i* · offspring i j q ist der gewichtete Wert der Ansteckungen, die noch kommen, und c > 0 erfüllt Σ_i c_i x_i* K_ij = c_j. Ausgeschrieben in `exists_lyapunov_function`.

**Die zwei heiklen Stellen:**

- *Nicht erreichbare Stadien* haben im Gleichgewicht I* = 0. Dort ist G(r) = r, V also linear, und dieselbe Rechnung geht durch. Annahmen über solche Stadien sind nicht nötig.
- *Stadien ohne weitere Ansteckungen* haben w = 0 und kommen in V nicht vor. V' = 0 ist dann auch außerhalb des Gleichgewichts möglich. Der Handbeweis benutzt LaSalle, das in Mathlib fehlt. Hier steht stattdessen zweimal das Lemma von Barbalat
  (`tendsto_deriv_zero` in `Decay.lean`, bewiesen): V' → 0, also x → x* und z → z*. Dann x' → 0, also J → J*. Den Rest erledigt `tendsto_of_newInf`.

Die Positivität (Befund 3 in `pruefungen/pr-046.md`, Pull Request 50) ist ein eigener Schritt, `force_pos`. **Im Handbeweis ist beim Formalisieren kein Fehler aufgefallen**, soweit er diesen Fall betrifft. Typ I und K > 1 kommen hier nicht vor.

## 4. Beweis für R0 ≤ 1, von Hand

Das fehlte im Handbeweis. In Lean: `Extinction.lean`.

1. Ist R0 ≤ 1, dann gibt es a_i > 0 mit Σ_i a_i K_ij ≤ a_j für alle j (vorhandener Satz, angewandt auf die transponierte Matrix).
2. Sei L = Σ_jq w_jq I_jq mit w_jq = Σ_i a_i · offspring i j q, und F_i = Σ_jq W_ijq I_jq, also J_i = x_i F_i. Dann ist

   L' = Σ_j (Σ_i a_i K_ij) x_j F_j − Σ_i a_i F_i ≤ −Σ_i a_i (1 − x_i) F_i ≤ 0.
3. L fällt und ist ≥ 0, also L' → 0 (Barbalat), also (1 − x_i) F_i → 0. Weil N_i ≤ 1 − x_i ist, folgt N_i F_i → 0.
4. N_i' = x_i F_i − (r_i + μ_i) N_i gibt (N_i²)' ≤ 2 N_i F_i − 2 (r_i + μ_i) N_i². Also N_i → 0, damit auch J → 0 und z → 0.
5. Stabil: L bleibt klein, L = 0 erzwingt F = 0, also bleibt J klein, also alles.

Eine strikte Reserve R0 < 1 wird nirgends gebraucht.

**Start ohne Infektion** (`tendsto_of_not_infected`, auch bei R0 > 1): Dort ist L = 0, und L' ≤ C·L hält L bei 0. Niemand wird angesteckt, alles klingt ab.

## 5. Sonderfall: ein Stadium

`OneStage.lean`. `Demography.Params.oneStage` schreibt das Modell mit Geburten und Todesfällen als Modell mit einem Stadium je Stadt.

- Bewiesen ist, dass Gleichungen, zulässige Zustände, Next-Generation-Matrix und R0 übereinstimmen.
- Für die Voraussetzungen ist nur eine Richtung bewiesen, und nur sie wird gebraucht: Erfüllt das Modell mit Geburten seine Voraussetzungen, dann erfüllt das zugehörige Modell mit einem Stadium die Voraussetzungen aus Abschnitt 1 (`oneStage_valid`).
- „Start mit Infektion“ bedeutet in beiden Modellen dasselbe. Das ist unter den Voraussetzungen des Modells mit Geburten bewiesen (`toDemography_infected`).

`demography_of_stages` leitet daraus den vorhandenen Satz `Demography.ThresholdTheorem` ab. Für μ = 0 ist das das Modell von Gatti und Como.

## 6. Beispiel

`Example.lean`, `twoCities β`: zwei Städte mit je drei Stadien, angesteckt wird nur die jeweils andere Stadt.

- Stadt 0: Kette latent → ansteckend → nicht mehr ansteckend. r = 1, μ = 0, δ = 1/100.
- Stadt 1: je die Hälfte beginnt in Stadium 0 und 1, dazwischen Wechsel in beide Richtungen. Stadium 2 ist ansteckend, aber von einer Ansteckung aus nie erreichbar. r = 1, μ = 1, δ = 3.
- K = [[0, β/2], [2, 0]]. In Lean nachgewiesen: die Voraussetzungen für jedes β > 0, R0 > 1 für β = 2, und R0 **genau 1** für β = 1.

Das Beispiel enthält beide heiklen Fälle aus Abschnitt 3.

## 7. Gemeinsamer Satz mit den zwei Stadien (Typ I)?

Nicht umgesetzt, nur notiert. Beide Fälle haben einen gemeinsamen Kern, aber **einen einfachen gemeinsamen Satz sehe ich nicht**.

- `stage_bound` gilt schon jetzt für jeden Infektionsverlauf. `Duration.lean` ginge mit Raten r_iq statt r_i, bräuchte für Stadien ohne Genesung und Todesfälle (Latenz) aber einen anderen Beweis, dass die Zeiten endlich sind. Auch die Zerlegung „jede Stadt für sich“ bleibt, verschiedene Städte dürften also verschiedenen Typs sein.
- Verschieden ist die Rückkehr aus der Immunität. Bei gleicher Genesungsrate geht nur die Summe N ein. Bei zwei Stadien mit κ < γ braucht man ein zusätzliches Logarithmusglied und dazu einen Teil der Verluste, die `stage_bound` weglässt.
- Ein gemeinsamer Satz hieße also: „Jede Stadt ist von Typ I oder hat überall dieselbe Genesungsrate.“ Das ist möglich, aber kein kürzerer Beweis. Überschneidung: Zwei Stadien mit κ = γ sind in beiden enthalten.

## 8. Lücken

**Keine bekannt** für den Satz in Abschnitt 1. Kein `sorry`, keine Zusatzannahme. `#print axioms` zeigt nur `propext`, `Classical.choice`, `Quot.sound`. Vorhandene Definitionen und Sätze sind unverändert.
Ob die Definitionen das gemeinte Modell treffen, muss ein Prüfer lesen. Kontrollen dafür: `Params.dx_eq` (Gleichung für x), `Valid.outRate_mul_time` und `Valid.outRate_mul_offspring` (Zeiten und Ansteckungen), Abschnitt 5.

Prüfen: `cd lean && lake exe cache get && scripts/check.sh`
