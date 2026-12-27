# Beweis: SIRS mit fester Verzögerung und Sättigung

Stand 27.12.2026, Claude Opus 5.6 (KI). In Lean ausgeführt in `lean/SIRS/InfectionDelay/`. Status **behauptet**: noch von niemand anderem geprüft. Aussage: `AUSSAGE.md`. Der Beweis ist ein Einsetzen in den Satz zur Vorsicht (`../schutzverlauf-vorsicht-lean/`, `InfectionResponse.onePopulation`). Neuheit wird nicht behauptet.

**Bezeichnungen.** N = B/μ, a = μ + γ, y = I/N, z = R/N. Weil die Bevölkerung mit N startet und (S+I+R)′ = B − μ(S+I+R) ist, gilt immer S/N = 1 − y − z.

## 1. Die Verzögerung als Ansteckungsverlauf

y und z sind die beiden Schutzphasen mit den Raten γ und δ, die Sterberate ist μ. Eine Person, die vor der Zeit u angesteckt wurde, zählt in I(t−h) mit, wenn u ≥ h ist und sie zur Zeit t−h noch in der ersten Phase war. Das hat die Wahrscheinlichkeit e^{−a(u−h)}. Also ist der Kern k(u) = e^{−a(u−h)} für u ≥ h und sonst 0 (`Params.age`, `kernel_age`).

- k(u) = e^{−μu}·lam(u), und lam(u) ≤ e^{ah}·e^{−γu} ist höchstens ein Vielfaches der Wahrscheinlichkeit, noch geschützt zu sein (`Valid.age`).
- ∫k = 1/a (`Valid.R0_age`).
- Die Ansteckungskraft ist F(t) = I(t−h)/N, und eine empfängliche Person steckt sich mit der Rate g(F) = β·G(N·F) = βN·F/(1+αN·F) an. Das ist eine zulässige Reaktion mit der Steigung βN bei 0 (`Valid.response`). Also ist die Bedingung βN·∫k > 1 dasselbe wie R0 > 1.

## 2. Der Start

Vor der Zeit h stammt I(t−h) aus dem vorgegebenen Teil, danach klingt der Rest mit e^{−a(t−h)} ab: F₀(t) = I(t−h)/N für t ≤ h und F₀(t) = (I(0)/N)·e^{−a(t−h)} für t ≥ h. F₀ ist stetig, beschränkt, integrierbar und geht gegen 0. War auf [−h, 0] irgendwann Infektion, ist F₀ auf einem offenen Stück positiv (`Start.Valid.age`, `Start.Infected.age`).

## 3. Verlauf des einen Modells, Verlauf des anderen

`exists_course`: Sei (y, z, F) der Verlauf im Modell mit Vorsicht. Aus y′ = J − a·y folgt y(t−h) = e^{−a(t−h)}·y(0) + ∫₀^{t−h} e^{−a(t−h−s)}·J(s) ds, und das ist genau F(t). Damit ist F stetig, die Integralgleichungen lassen sich ableiten, und S = N(1−y−z), I = N·y, R = N·z lösen System (6.1).

`IsCourse.eqOn`: System (6.1) hat höchstens einen Verlauf. Auf [nh, (n+1)h] ist I(t−h) schon bekannt, dort ist das System also linear. Hier wird die Größe N nicht gebraucht.

Zusammen ist jeder Verlauf von (6.1) mit Anfangsgröße N der aus dem Modell mit Vorsicht.

## 4. Gleichgewicht und Konvergenz

`endemicLevel`: Aus I₁ > 0 folgt S₁ = (a/β)(1+αI₁) und R₁ = γI₁/(μ+δ). Die Summe ist N, und das ist eine lineare Gleichung für I₁.

`settling`: I₁/N löst die Gleichgewichtsgleichung des Modells mit Vorsicht und ist deshalb deren einzige Lösung. Also F → I₁/N und S/N → S₁/N, daraus I → I₁ und R → R₁.

`bothFail`: Weil δ₂(α) > 0 ist, folgt δ > 0, sobald (6.3) verletzt ist.

`bothFailExample`: B = 10, μ = 0,02, β = 0,05, γ = 0,077, h = 0,1, α = 0,1, δ = 0,03. Für diese Funktion G ist der Differenzenquotient von I/G(I) gleich α, also C₂ ≤ 0,1. Bei I = 500 folgt C₁ ≤ 1/51. Damit ist δ₂ ≤ 0,03 für jede Wahl.

## 5. Geprüft

Selbst ausgeführt am 27.12.2026, Lean und Mathlib 4.37.1:

- `lake build SIRS.InfectionDelay.Main`: ohne Fehler. `Statement.lean` ist gegenüber der Fassung zum Gegenlesen unverändert.
- `python3 -I scripts/source_check.py .`: keine Beanstandung.
- `#print axioms` für alle fünf Sätze: nur `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` nimmt alle drei Module an.

Die ganze Bibliothek und `check.sh compare` habe ich mit diesem Stand nicht laufen lassen.
