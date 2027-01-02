# Beweis: SIRS mit fester Verzögerung und Sättigung

Stand 27.12.2026, Claude Opus 5.6 (KI). In Lean ausgeführt in `lean/SIRS/InfectionDelay/`. Status **behauptet**, bis der Bau in GitHub Actions grün ist. Eine andere Sitzung hat den Beweis geprüft und nichts am Lean-Code beanstandet (`pruefungen/schutzverlauf-verzoegerung-lean/BERICHT.md`). Aussage: `AUSSAGE.md`. Abschnitte 1 bis 4 beweisen Fassung 1 (Größe B/μ), Abschnitte 5 bis 7 Fassung 2 (beliebige Größe, global asymptotisch stabil). Der Beweis von Fassung 1 ist ein Einsetzen in den Satz zur Vorsicht (`../schutzverlauf-vorsicht-lean/`, `InfectionResponse.onePopulation`). Neuheit wird nicht behauptet.

**Bezeichnungen.** N = B/μ, a = μ + γ, y = I/N, z = R/N. Weil die Bevölkerung mit N startet und (S+I+R)′ = B − μ(S+I+R) ist, gilt in Fassung 1 immer S/N = 1 − y − z.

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

## 5. Beliebige Anfangsgröße: genau ein Verlauf

Die Größe der Bevölkerung geteilt durch N ist n(t) = 1 + ε₀·e^{−μt} mit ε₀ = (S(0)+I(0)+R(0))/N − 1 (`Start.excess`, `Start.ratio`). Es gilt S/N = n − y − z.

`exists_regular` (`Existence.lean`): y und z werden als Funktionen der Neuansteckungen J geschrieben. Für J bleibt dann eine Gleichung mit Gedächtnis, und `exists_volterra` aus `SIRS/InfectionAge/` gibt eine Lösung. y, z und S/N bleiben ≥ 0. `IsCourse.eqOn` aus Abschnitt 3 braucht die Größe nicht und gibt die Eindeutigkeit (`exactlyOneCourseAnySize`).

## 6. Beliebige Anfangsgröße: Jeder Verlauf läuft ins Gleichgewicht

Der Satz zur Vorsicht ist hier nicht direkt anwendbar, weil S/N nicht 1 − y − z ist. Der Ausweg: Setze **T = 1 − y − z**, also S/N ohne die Abweichung ε₀e^{−μt}. Für T und z gelten dann genau die Gleichungen des alten Modells mit der Ansteckungsrate F̃ = J/T, wobei J die Neuansteckungen durch N sind. Nur an einer Stelle entsteht ein Fehler: F̃ ist nicht mehr g(I(t−h)/N), sondern g(I(t−h)/N)·(S/N)/T.

`rate_compare`: Die Ungleichung, die im Satz zur Vorsicht F und g(F) vergleicht, gilt dadurch bis auf einen Fehler E₀·|ε₀|·e^{−μt}. Dafür muss S/N nach unten beschränkt sein (`S_lower`), und das gilt, weil der Zuzug B positiv ist und die Ansteckungsrate höchstens β/α. Der Fehler ist über die Zeit integrierbar.

`state_tendsto` (`Core.lean`) ist der Kernsatz aus `SIRS/InfectionResponse/Core.lean`, wiederholt mit einem solchen integrierbaren Fehler. Die geprüfte Datei selbst ist nicht geändert. Damit laufen T und z gegen ihre Gleichgewichtswerte, und wegen ε₀e^{−μt} → 0 auch S, I und R (`tends`).

## 7. Nahe Starts bleiben nahe

Alles in `Stability.lean`. Seien ρ, y₁, z₁ die Gleichgewichtswerte von S/N, I/N, R/N und q = a·y₁. Setze gap(c, x) = x − c − c·log(x/c). Das ist nie negativ und nur für x = c gleich 0. Die Lyapunov-Funktion ist

V(t) = gap(ρ, T) + K·gap(z₁, z) + gap(y₁, y) + ∫ von t−h bis t über gap(q, a·I(s)/N) ds, mit K = δ(1−ρ)/(γ+δ+μ).

`Regular.balance`: **V(t) ≤ V(0) + E₀·|ε₀|/μ für alle t ≥ 0**, unter vier Bedingungen: Auf ganz [−h, 0] ist Infektion da, R(0) > 0, S/N ≥ s₀ > 0 für alle Zeiten t ≥ 0, und |ε₀| ≤ s₀/2. Für Starts nahe am Gleichgewicht sind alle vier erfüllt (`near_scaled`). Beim Ableiten heben sich die Glieder auf bis auf drei: den Verlust aus dem Altersmodell (`loss_nonneg`, nie positiv in V′), ein Glied q·(1 + log x − x) ≤ 0 mit x = J/(a·y), und den Fehler aus Abschnitt 6. In Lean steht der letzte Summand von V nicht als Funktion der Zeit, sondern wird über die Integrale umgerechnet. Links lässt Lean ihn weg, weil er nie negativ ist.

E₀ hängt von einer unteren Schranke s₀ für S/N ab. Startet man nahe am Gleichgewicht, reicht s₀ = min(ρ/2, μ/(μ+β/α)) für alle Zeiten (`Regular.S_above`), also eine feste Zahl.

`start_small`: Ist der Start in allen Größen höchstens ζ vom Gleichgewicht entfernt (geteilt durch N), dann ist V(0) + E₀|ε₀|/μ ≤ C·ζ mit festem C. Das benutzt gap(c, x) ≤ (x−c)²/x.

`near_of_gap`: Umgekehrt folgt aus gap(c, x) ≤ c·w² mit w ≤ 1, dass |x − c| ≤ 3cw ist. Das kommt von log r ≤ 2(√r − 1).

`exists_tolerance`, `near_scaled`: Zu jedem Abstand η gibt es also ein ζ, sodass T, y und z näher als η/2 bleiben. S/N weicht von T höchstens um |ε₀| ≤ 3ζ ab.

`stableAnySize` setzt das mit Abschnitt 6 zusammen, `bothFailAnySize` folgt wie `bothFail`.

## 8. Geprüft

Selbst ausgeführt am 27.12.2026, Lean und Mathlib 4.37.1:

- `lake build SIRS.InfectionDelay.Stability SIRS.InfectionDelay.Main`: ohne Fehler. `Statement.lean`, `Reduction.lean` und `Main.lean` sind gegenüber der Fassung in Prüfung unverändert.
- `lake build` für die ganze Bibliothek samt neuer Zeile in `lean/SIRS.lean`: ohne Fehler.
- `python3 -I scripts/source_check.py .`: keine Beanstandung.
- `#print axioms` für alle acht Sätze: nur `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` nimmt alle acht Module an.

`check.sh compare` läuft hier nicht, weil `bwrap` fehlt, das macht nur GitHub.
