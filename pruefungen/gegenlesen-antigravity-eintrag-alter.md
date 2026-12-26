# Gegenlese des Eintrags zur Altersstruktur durch Antigravity

26.12.2026. Fremde Gegenlese, von Justus veranlasst und weitergegeben. Laut Justus lief sie mit **Gemini 4 Helium (high)**, der Bericht selbst weist das Modell nicht aus.
**Gelesener Stand:** `main`, Commit `cb4b433`. **Grenzen:** Lean lief dort nicht. Die Beweise zu Faktor 2 und zwei Niveaus wurden in Teilen nachgerechnet, die zu Starts nahe den Niveaus nachgelesen und nachvollzogen, `LevelsCohort` nur gelesen, die Beweise zu Eindeutigkeit, Einpendeln und Existenz sowie `SharpRates` gar nicht geprüft. Die Arbeit von 2019 lag nicht im Volltext vor.

## Was daraus wurde

Geprüft und eingearbeitet von Claude Opus 5.6 (Verfasser des Eintrags), Pull Request 328. Kein Lean geändert.

| Befund | Eigene Prüfung | Folge |
|---|---|---|
| „every start with infected people“ sagt etwas zu viel | stimmt, Lean verlangt ∫ I₀ > 0 | geändert: Abstract (Wortlaut von Justus am 26.12.2026 freigegeben), Kurzfassung, `EXPLAINER.md` |
| „every age“ statt „almost every age“ | stimmt, der Text verlangt mehr als nötig, ist also nicht falsch | Zusatz an der Stelle, die „at every age“ erklärt |
| Randfall γ = δ = 0 | stimmt, die Bedingung ist dort erfüllt | Zusatz in `EXPLAINER.md` |
| „if deaths are left out“ steht nur in den Metadaten | keine Lücke: Aus γ ≤ 2δ folgt auch γ + μ ≤ 2(δ + μ), der Vergleich gilt also mit natürlichen Todesfällen ebenso | nichts in den Texten, Satz in den Metadaten berichtigt |
| Tabellenzeilen zu `factor_two_is_sharp` und `unique_iff_factor_le_two` verkürzt | stimmt | ergänzt |
| „the same two equilibria“ ist kein eigener Satz | stimmt | Hinweis ergänzt, dass es aus `two_stable_levels` folgt |
| „by less than this“ meint eine gleichmäßige Schranke | stimmt | geändert |
| „At 23 they recover“ ist vereinfacht | stimmt | Satz ergänzt |
| Link auf den Zweig statt auf `main` | stimmt | geändert |
| `axioms: []` könnte irritieren | stimmt, gemeint sind zusätzliche Axiome, wie beim Netzsatz | Satz unter `status` ergänzt |
| Djaoué u. a.: Autorenreihenfolge | Crossref führt die Zeitschriftenfassung als Djaoué, Damakoa, Perasso, Richard, wie im Entwurf. arXiv hat Djaoue, Richard, Perasso, Damakoa. Die Verlagsseite selbst ist aus dem Container nicht erreichbar | Reihenfolge bleibt, Abweichung vermerkt |
| Djaoué u. a.: Jahr „2026“ fehlt | Das Jahr fehlte. Band 94 trägt laut Crossref April 2027, die DOI ist seit Juli 2026 eingetragen | als 94 (2027) ergänzt |
| Griffin: „not the best-fitting ones“ fehlt in den Metadaten | stimmt | ergänzt |
| Kumar und Abbas fehlen unter References | stimmt | ergänzt, mit dem Hinweis, dass wir die Arbeit selbst nicht gelesen haben |
| Verhalten bei R0 ≤ 1 nicht als unbewiesen genannt | stimmt | in `EXPLAINER.md` ergänzt |
| Runde 14 in `CHECKLISTE.md` noch offen | war im Pull Request 328 schon abgehakt | nichts |

## Der Bericht im Wortlaut

Weggelassen ist nur das Protokoll der aufgerufenen Befehle am Anfang. Verweise auf Dateien des fremden Rechners sind durch Dateiname und Zeile ersetzt.

---

**Prüfender Agent / Modell:** Antigravity (Google; genaue Modellversion ist in meinem Systemkontext nicht ausgewiesen).  
**Geprüfter Stand:** `Justus42/sirs-global-stability`, Branch `main`, Commit `cb4b433` (Arbeitsbaum sauber, nichts geändert).  
**Prüfreihenfolge eingehalten:** Zuerst `ChallengeAgeSIRS.lean` und `SolutionAgeSIRS.lean` gelesen, danach `palomar-altersstruktur/`, dann gezielte Beweismodule und Literatur, und **erst nach Abschluss des eigenen Urteils** die Berichte in `pruefungen/`.  
**Wichtige Einschränkung:** `lean` und `lake` sind in dieser VM nicht installiert. Es wurden **keine** Lean-Dateien kompiliert, kein `leanchecker`, kein `source_check.py` und kein `lake comparator` ausgeführt.

---

### Gesamturteil

Substantiell sauber und ungewöhnlich ehrlich abgegrenzt: Die sieben Sätze in `ChallengeAgeSIRS.lean` stimmen mit den Definitionen in `SolutionAgeSIRS.lean` überein, die Kernargumente der eingesehenen Beweise sind mathematisch schlüssig, und keiner der sieben Sätze ist aus einem banalen Grund wahr. In den Texten und Literaturangaben gibt es aber **mehrere kleinere Ungenauigkeiten bzw. Lücken**, die über `pr-324.md` hinausgehen (insb. Autorenreihenfolge/Jahr bei Djaoué et al., Branch-Link in `KURZFASSUNG.md`, „fast jedes Alter“ vs. „jedes Alter“, Randfall $\gamma = \delta = 0$, Nullmengen-Starts bei `every_start_settles`, gleichmäßige vs. punktweise Schranke bei `starts_near_the_levels`).

---

### 1. Die sieben Sätze in `ChallengeAgeSIRS.lean` (eigenständig gelesen)

*(Status: alle sieben Aussagen **selbst geprüft** auf Ebene des Lean-Typs, ohne Kompilation.)*

1. **`exactly_one_equilibrium`** (Z. 342–348)
   - **Voraussetzungen:** `P.Valid` (Z. 98–120: $\omega, B > 0$, Messbarkeit, punktweise Beschränktheit und Nichtnegativität von $m, \gamma, \delta, \beta$ auf $(0, \omega)$, $\mu \ge 0$ lokal integrierbar auf $[0, a]$ mit $\int_0^a \mu \to \infty$ für $a \uparrow \omega$, Nettoreproduktion $\int_0^\omega m \cdot \text{survival} = 1$, Älteste können alle anstecken, gleichmäßige $L^1$-Translationsstetigkeit von $\beta_{\text{ext}}$ in $a$), `P.Separable` (Z. 123–126: punktweise Produktform $\beta(a,\sigma) = \beta_1(a)\beta_2(\sigma)$ auf $(0,\omega)^2$ mit messbaren, beschränkten, nichtnegativen Faktoren) und `P.SlowRecovery` (Z. 178: $\gamma(a) \le 2\delta(a)$ für **fast alle** $a \in (0, \omega)$).
   - **Behauptung:** Es existiert eine Basiszahl $r \ge 0$ mit `P.HasR0 r` (Z. 147–150: der Next-Generation-Operator `nextGen` induziert einen beschränkten Operator auf $L^1(0,\omega;\mathbb{C})$ mit Spektralradius $r$). Falls $r \le 1$, gibt es kein `IsEndemicAE`-Gleichgewicht (d. h. absolut stetig auf $[0, a]$ für $a < \omega$, stetig auf $[0, \omega]$, Gleichungen f.ü. auf $(0,\omega)$, $I(a) > 0$ für mindestens ein $a \in (0,\omega)$). Falls $r > 1$, existiert ein `IsEndemicAE`-Gleichgewicht, und jedes weitere `IsEndemicAE`-Gleichgewicht stimmt auf dem gesamten abgeschlossenen Intervall $[0, \omega]$ punktweise (`EqOn`) damit überein.

2. **`every_start_settles`** (Z. 353–362)
   - **Voraussetzungen:** Wie oben (`Valid`, `Separable`, `SlowRecovery`), zusätzlich `above : ∃ r, P.HasR0 r ∧ 1 < r`.
   - **Behauptung:** Es existiert ein `IsEndemicAE`-Gleichgewicht $(S', I', R')$, sodass für jeden zulässigen Startzustand `P.IsStart` (Z. 233–237: auf $(0,\omega)$ f.ü.-messbar, auf $[0, \omega)$ nichtnegativ mit $S_0 + I_0 + R_0 = \text{pop}$) mit **positivem Integral** $\int_0^\omega I_0(a)\,da > 0$ genau eine Lösung `P.IsSolutionAE` (Z. 209–228) existiert (punktweise eindeutig auf $[0, \omega]$ für alle $t > 0$), die im Sinne von `StartsAt` (Z. 241–244: Grenzwert für $t \downarrow 0$ längs $(t, a+t)$ für alle $a \in [0, \omega)$) darin startet und gleichmäßig auf $[0, \omega]$ gegen $(S', I', R')$ konvergiert (`TendsTo`, Z. 252–254).

3. **`factor_two_is_sharp`** (Z. 368–371)
   - **Voraussetzungen:** Beliebige $c > 2$, $\delta_0 > 0$, $B > 0$.
   - **Behauptung:** Es existieren Parameter $P$ (wobei $\omega, m, \mu, \beta$ von $c, \delta_0, B$ abhängen dürfen) mit `P.Valid`, `P.Separable`, `P.B = B`, überall (für **alle** $a \in \mathbb{R}$) $\delta(a) = \delta_0$ und $\gamma(a) = c\delta_0$, `∃ r, P.HasR0 r ∧ 1 < r` sowie `P.ThreeEndemic` (Z. 172–175: drei Gleichgewichte im **stärkeren** Sinn `IsEndemic` mit höchstens endlich vielen Ausnahmestellen $F$, deren Infektionskräfte für alle $a \in [0, \omega)$ strikt geordnet sind: $0 < \lambda_1(a) < \lambda_2(a) < \lambda_3(a)$).

4. **`unique_iff_factor_le_two`** (Z. 375–380)
   - **Voraussetzungen:** Beliebiges $c \in \mathbb{R}$.
   - **Behauptung:** Die All-Aussage „für alle $P$ mit `Valid`, `Separable`, $\gamma \le c\delta$ f.ü. auf $(0, \omega)$ und $R_0 > 1$ stimmen je zwei `IsEndemic`-Gleichgewichte auf $[0, \omega]$ punktweise überein“ gilt genau dann, wenn $c \le 2$.

5. **`two_stable_levels`** (Z. 388–398)
   - **Voraussetzungen:** Beliebiges $B > 0$.
   - **Behauptung:** Die konkreten 7-Stufen-Raten `levelRates B` (Z. 317–324, $\omega = 70$) erfüllen `Valid` und `Separable` und haben ein $R_0 \in (14{,}5,\; 14{,}6)$. Es existieren zwei `IsEndemicAE`-Gleichgewichte $(S_1, I_1, R_1)$ und $(S_2, I_2, R_2)$ mit gewichteten Infektionsniveaus (`level B`, Z. 328) in $(1/50, 1/20)$ bzw. $(3, 5)$. Beide sind Lyapunov-stabil (`IsStable`, Z. 258–260: für alle $\eta > 0$ gibt es $\varepsilon > 0$ unabhängig von Lösung und $t_0 > 0$). Das untere zieht jede Lösung an (`AttractsNear`, Z. 264–266), die zu irgendeiner Zeit $t_0 > 0$ auf $[0, 70]$ in $S, I, R$ je höchstens um $(1/1100)\cdot\text{pop}(a)$ abweicht; das obere analog für $(1/7)\cdot\text{pop}(a)$. Zudem zieht jedes jede Lösung an (`AttractsLevel`, Z. 332–335), deren Niveau über eine volle Lebensspanne $[t_0, t_0 + 70]$ ($t_0 > 0$) im Fenster $[1/50, 1/20]$ bzw. $[3, 5]$ bleibt.

6. **`level_between`** (Z. 402–404)
   - **Voraussetzungen:** Beliebiges $B > 0$.
   - **Behauptung:** Für `levelRates B` existiert ein `IsEndemicAE`-Gleichgewicht mit Niveau in $(1/20, 3)$ (also strikt zwischen den Fenstern von `two_stable_levels`). Zur Stabilität oder zur genauen Anzahl wird nichts ausgesagt.

7. **`starts_near_the_levels`** (Z. 411–419)
   - **Voraussetzungen:** Beliebiges $B > 0$.
   - **Behauptung:** Für `levelRates B` existieren zwei `IsEndemicAE`-Gleichgewichte mit Niveaus in $(1/50, 1/20)$ bzw. $(3, 5)$, sodass für **jedes** $0 < \varepsilon < 1/1100$ (unten) bzw. $0 < \varepsilon < 1/7$ (oben) sowohl `AttractsStarts ε` (Z. 276–282: jeder zulässige Start mit `NearStart ε` auf $[0, 70)$ hat genau eine `IsSolutionAE`, die gleichmäßig gegen das Gleichgewicht konvergiert) als auch `HasOtherStart ε` (Z. 287–289: es existiert ein solcher Start mit $\int_0^{70} I_0 \ne \int_0^{70} I'$) gilt.

---

### 2. Vergleich mit `EXPLAINER.md`, `KURZFASSUNG.md` und `formalization.yaml`

*(Status: alle drei Dateien vollständig gelesen und **selbst geprüft** gegen `ChallengeAgeSIRS.lean`.)*

| Fundstelle | Text sagt | Lean sagt | Art der Abweichung |
|---|---|---|---|
| `EXPLAINER.md` Z. 18, `KURZFASSUNG.md` Z. 9 | „at every age“ / „in jedem Alter“ | `∀ᵐ a`, also **fast jedes** Alter (`SlowRecovery`, Z. 178) | Etwas strenger formuliert als nötig (im Abstract und in der Tabelle Z. 46 richtig) |
| `EXPLAINER.md` Z. 18, `KURZFASSUNG.md` Z. 37 | Immunität hält im Mittel höchstens doppelt so lange wie die Infektion (bei gleichbleibenden Raten dieses Alters) | $\gamma(a) \le 2\delta(a)$ | Der Randfall **$\gamma = \delta = 0$** (SI-Fall, beide Dauern $\infty$) wird nicht erwähnt; die Klarstellung „if deaths are left out“ steht nur in `formalization.yaml` Z. 148 |
| `EXPLAINER.md` Z. 47, `KURZFASSUNG.md` Z. 9 / Z. 37 / Z. 55 | „every start with infected people“ / „jeder Verlauf mit Infizierten“ | `0 < ∫ a in 0..P.ω, I₀ a` (Z. 356) | **Text sagt leicht mehr:** Starts mit Infizierten nur auf einer Nullmenge ($\int I_0 = 0$) sind ausgeschlossen |
| `EXPLAINER.md` Z. 48 | `factor_two_is_sharp`: „For every *c > 2* and every *δ > 0* …“ | Zusätzlich `∀ B > 0` mit `P.B = B` (Z. 368–369) | Text sagt weniger (harmlos) |
| `EXPLAINER.md` Z. 49 | Kurzeintrag zu `unique_iff_factor_le_two` | Verlangt `Valid`, `Separable`, `γ ≤ cδ` **f.ü.**, und nutzt `IsEndemic` (endlich viele Ausnahmen) statt `IsEndemicAE` (Z. 376–379) | Stark verkürzte Tabellenzelle |
| `EXPLAINER.md` Z. 52 | „These are the same two equilibria as in `two_stable_levels`: each window contains only one“ | In `ChallengeAgeSIRS.lean` sind es **zwei getrennte `∃`-Aussagen** (Z. 391, Z. 412) | **Mathematisch wahr** (jedes `IsEndemicAE` liefert eine konstante `IsSolutionAE`, also erzwingt `AttractsLevel` Eindeutigkeit je Fenster; im Beweis `LevelStartsMain.lean` Z. 135 werden sie direkt übernommen), aber in `ChallengeAgeSIRS.lean` nicht als eigener Satz ausgesprochen |
| `EXPLAINER.md` Z. 54 | „for `starts_near_the_levels` by less than this“ | `∀ ε > 0, ε < 1/1100 → AttractsStarts ε …` mit `≤ ε * pop a` (Z. 271, Z. 414) | Leicht missverständlich: verlangt wird eine **gleichmäßige** Schranke $\varepsilon < 1/1100$ bzw. $< 1/7$, nicht nur punktweise $< 1/1100$ (wo der Quotient für $a \to 70$ gegen $1/1100$ streben könnte) |
| `EXPLAINER.md` Z. 28 | „At 23 they recover …“ | $\gamma = 8$ auf $[23, 24)$, d. h. Genesung mit Wahrscheinlichkeit $1 - e^{-8} \approx 99{,}97\,\%$ | Verständliche Vereinfachung (wie auch bei „at 20“ / „at 22“) |
| `KURZFASSUNG.md` Z. 21 | Link auf `EXPLAINER.md` | Verweist auf Branch `claude/project-thread-75hzv0` statt auf `main` | **Defekter/veralteter Branch-Link** |
| `formalization.yaml` Z. 122 | `axioms: []` | `comparator-age-sirs.json` Z. 14–18 erlaubt die drei Standardaxiome `propext`, `Quot.sound`, `Classical.choice` | Technisch vermutlich „keine Zusatzaxiome“ im Schema, könnte aber ohne Erläuterung neben `KURZFASSUNG.md` Z. 47 („standard axioms only“) irritieren |

Positiv geprüft (**selbst geprüft**):
- Die genannten Sprungfaktoren in `EXPLAINER.md` Z. 116 stimmen exakt: $(1/20)/10^{-8} = 5\cdot 10^6$ (5 Mio.) und $400/10^{-8} = 4\cdot 10^{10}$. Infektionsdauern über Jahrzehnte stimmen wegen $\gamma = 0$ auf $[24, 70)$.
- Alle relativen Dateilinks in `EXPLAINER.md` existieren auf `main` (per Shell geprüft).
- Titel und englisches Abstract in `KURZFASSUNG.md` und `formalization.yaml` sind inhaltlich deckungsgleich (Abstract nicht Zeichen für Zeichen gedifft, nur verglichen).

---

### 3. Passung zu Okuwa, Inaba & Kuniya (2019) und Prüfung auf banale Wahrheit

*(Status: Lean-Definitionen **selbst geprüft**; Primärquelle 2019 **nur über Suchergebnis-Snippets und Repo-Notizen** gesehen, PDF nicht selbst im Volltext gelesen.)*

**Modellpassung:**
- Die Gleichungen, Randbedingungen, `survival`, `pop`, `net_reproduction`, `oldest_infect` und `continuous_in_mean` entsprechen System (2.1)–(2.6) sowie Annahmen 3.3 und 3.8.
- `nextGen` (`ChallengeAgeSIRS.lean` Z. 141–143) ist mathematisch äquivalent zur umgekehrten Integrationsreihenfolge (wegen $\text{pop}(\sigma)e^{-\int_\eta^\sigma \gamma} = \text{pop}(\eta)e^{-\int_\eta^\sigma (\mu+\gamma)}$; Fubini nicht separat von mir in Lean geprüft).
- Dokumentierte Abweichungen (`formalization.yaml` Z. 142–148): punktweise statt f.ü. Schranken/Produktform, `IsSolutionAE` (absolut stetig längs Kohorten) statt milder Lösung (2.17) ohne bewiesene Äquivalenz, nur messbare statt stetige Starts.

**Kann ein Satz aus einem banalen Grund wahr sein?**
- **`IsStable`, `AttractsNear`, `AttractsLevel` isoliert** (Z. 258–266, Z. 332–335) sind All-Aussagen über `IsSolutionAE`, sichern also allein keine Existenz nichttrivialer Lösungen. **Diese Lücke wird durch `starts_near_the_levels` geschlossen**, weil `AttractsStarts` die eindeutige Existenz liefert und `HasOtherStart` einen Start mit $\int I_0 \ne \int I'$ erzwingt.
- **`every_start_settles`** (Z. 353–362): nicht leer (z. B. konstante Raten mit $\gamma \le 2\delta$ und $R_0 > 1$). `StartsAt` umfasst bewusst $a = 0$ (`Ico 0 P.ω`), sodass auch die Grenzcharakteristik $a = t$ festgelegt ist.
- **`factor_two_is_sharp`** (Z. 368–371): schließt $\delta_0 = 0$ aus, verlangt $R_0 > 1$ und strikt getrennte positive Infektionskräfte auf $[0, \omega)$ (`ThreeEndemic`). Keine Banalität.
- **`unique_iff_factor_le_two`** (Z. 375–380): für $c < 0$ erzwingt $\gamma \le c\delta$ mit $\gamma, \delta \ge 0$ f.ü. $\gamma = \delta = 0$ (SI-Fall), was `SlowRecovery` erfüllt; keine triviale Verletzung.
- **`level_between`** (Z. 402–404): Niveau in $(1/20, 3)$ ist disjunkt zu $(1/50, 1/20)$ und $(3, 5)$, also garantiert ein drittes Gleichgewicht.
- **`IsEquilibrium` vs. `IsEquilibriumAE`**: `IsEquilibrium` (Z. 155–164) fordert `AbsolutelyContinuousOnInterval` nicht explizit. Unter `P.Valid` (lokal integrierbares $\mu$, beschränkte Raten) folgt das aber aus Stetigkeit + Differenzierbarkeit außerhalb einer endlichen Menge + integrierbarer Ableitung.

---

### 4. Prüfung der Beweise (Faktor 2, zwei Niveaus, Starts in deren Nähe)

**Formale Konsistenz (selbst geprüft, ohne Lean-Kompilation):**
- `diff` der Definitionen in `ChallengeAgeSIRS.lean` (Z. 60–291, 293–335) gegen `SolutionAgeSIRS.lean` (Z. 17–248, 250–292): **leer (Byte-für-Byte identisch)**.
- `rg` nach `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide` in `lean/SolutionAgeSIRS.lean` und `lean/SIRS/AgeStructure/`: **keine Treffer**. In `ChallengeAgeSIRS.lean` stehen exakt die 7 gewollten `sorry` (Z. 348, 362, 371, 380, 398, 404, 419).
- **Nicht geprüft:** Lean-Kompilation, `AxiomAudit`, `leanchecker`, `lake comparator` (`lake`/`lean` fehlen in der VM).

**Faktor 2 — `SharpCohort.lean`, `SharpBalance.lean`, `SharpMain.lean`:**
- **Selbst geprüft (nachgerechnet):**
  - Die vier Differenzengleichungen für $p = s - s'$, $\rho = r' - r$, $D = 2i - i'$ und $E = w\rho - gp$ (`SharpCohort.lean` Z. 116–135) stimmen exakt (insb. die Kürzung von $wg\rho$ in $E'$).
  - `stage_one` (Z. 142–185), `stage_two` (Z. 190–261), `exists_time` (Z. 266–292), `stage_three` (Z. 295–376) und die zirkelfreie Stufenkonstruktion in `exists_stages` (Z. 396–448): alle Schranken und das entscheidende $g - 2w > 0$ gehen auf.
  - `exists_three` (`SharpBalance.lean` Z. 26–150): mit $q = 4/(A_2 + 2A_1)$ und $2A_1 < A_2$ folgt $F(1) < 1$, $F(2) > 2$, $R_0 > 1$ und per Zwischenwertsatz drei strikt geordnete Fixpunkte $J_1 < J_2 < J_3$.
  - `threshold` (`SharpMain.lean` Z. 113–118): sauber aus `sharp` (für $c > 2$) und `uniquenessClaimSlow` (für $c \le 2$).
- **Nicht geprüft (Zeile für Zeile):** `SharpRates.lean` (`continuous_in_mean`, `valid`, `pointwise`) und `AEDeriv.hasDerivAt`.

**Zwei Niveaus — `LevelsRates.lean`, `LevelsWindow.lean`, `LevelsMain.lean`:**
- **Selbst geprüft (nachgerechnet):**
  - Überlebensfunktion von `levelRates B`: $\text{survival}(a) = 1$ auf $[0, 44)$ und $(70 - a)/26$ auf $[44, 70)$, Integral $= 44 + 13 = 57$, also $m = 1/57$ exakt; Gewichte $1/40$ auf $[22, 23)$ und Integral $4$ auf $[44, 70)$; Überschlagsrechnung für $R_0$: $\approx 10{,}000 + 4{,}537 \approx 14{,}537 \in (14{,}5,\; 14{,}6)$.
  - `low_window` (`LevelsWindow.lean` Z. 42–102): $(0{,}9496 - 1/1100)/40 - 4/1100 \approx 0{,}02008 > 1/50$, $(1 + 1/1100)/40 + 4(0{,}00293 + 1/1100) \approx 0{,}04038 < 1/20$, Kontraktion $1{,}137/40 + 4\cdot 0{,}108 = 0{,}460425 \le 1/2$.
  - `high_window` (`LevelsWindow.lean` Z. 104–158): $(-1/7)/40 + 4(0{,}902 - 1/7) \approx 3{,}033 > 3$, $(1 + 1/7)/40 + 4(1 + 1/7) = 4{,}6 < 5$, Kontraktion $0{,}0504/40 + 4\cdot 0{,}1011 = 0{,}40566 \le 1/2$.
  - `exists_equilibrium`, `follow_level`, `window_main` (`LevelsMain.lean` Z. 152–558): Stabilitäts- und Anziehungsargument sauber; $161/40 = 1/40 + 4$ und $(161/40 + 13/2)\varepsilon' = 10{,}525\varepsilon' \le 13\varepsilon'$.
- **Nur gelesen (nicht nachgerechnet):** `LevelsCohort.lean` (`young`, `old`, `diff_young`, `diff_old`) und `levels_continuous_in_mean`.

**Starts in deren Nähe — `LevelStartsMain.lean`:**
- **Selbst geprüft (nachgelesen und nachvollzogen):**
  - `near_of_start` (Z. 23–71): sauber über Lipschitz-Schranke $K = C\omega + C$ und $t = (\varepsilon' - \varepsilon)/(2K + 1) > 0$; deshalb das strikte $\varepsilon < 1/1100$ bzw. $< 1/7$.
  - `attractsStarts` (Z. 74–91): kombiniert `existence` mit `two_levels` (Gleichgewicht als konstanter Verlauf).
  - `hasOtherStart` (Z. 94–130): schiebt Anteil $\theta = \min(\varepsilon, 1) > 0$ nach $S$, senkt $\int I$ um Faktor $1 - \theta$.
  - `level_starts` (Z. 133–138): verwendet direkt die beiden Gleichgewichte aus `two_levels`.
- **Nicht geprüft:** `ExistenceMain.lean`, `Flow.lean`, `Mild.lean`, `UniqueMain.lean`, `ConvergenceMain.lean`.

---

### 5. Literaturangaben und Angaben zu Grenzen

**Bibliographie (per Websuche bzw. `browse` selbst geprüft):**
- **Stimmen:** Okuwa, Inaba & Kuniya (2019), El-Doma (2006), Hethcote (2000; Zitat „could be unstable for unusual or asymmetric choices“ bestätigt), Khan & Zaman (2018), Gupur & Li (2004; Reihenfolge laut AIMS/Crossref **Gupur, Li** und Seiten 643–652 bestätigt), Franceschetti, Pugliese & Breda (2012), Breda & Visetti (2012), Griffin (2016), Thieme (1991).
- **Befunde / Unvollständigkeiten:**
  1. **Djaoué et al. (`EXPLAINER.md` Z. 144, `formalization.yaml` Z. 101–104):** Es fehlt die **Jahreszahl `(2026)`** bei `Nonlinear Anal. Real World Appl. 94, 104716`. Außerdem weicht die Autorenreihenfolge von `arXiv:2603.15201` ab (per `browse` geprüft: dort **Djaoue, Richard, Perasso, Damakoa**; im Entwurf **Djaoué, Damakoa, Perasso, Richard** — laut Suchtreffer *geodesic.mathdoc.fr* führt die Zeitschriftenfassung ggf. *Damakoa* an zweiter Stelle; bitte am Verlags-PDF verifizieren und bei Abweichung vermerken).
  2. **Griffin (2016) (`formalization.yaml` Z. 92):** Es fehlt der wichtige Zusatz „not the best-fitting ones“, den `EXPLAINER.md` Z. 84 korrekt bringt.
  3. **Kumar & Abbas (2020, `arXiv:2012.10068`):** im Fließtext (`EXPLAINER.md` Z. 94, `formalization.yaml` Z. 111) erwähnt, aber nicht in `References` bzw. `sources`.
  4. **Nur gelesen / nicht geprüft:** Volltexte von Khan & Zaman (2018) und Gupur & Li (2004) waren auch mir per `browse` nicht zugänglich (Verlagsseiten abgelehnt). Die Darstellung „abstract only“ im Entwurf ist ehrlich und passend.

**Grenzen:** Sehr transparent (künstliche Raten, Sprungfaktor $\ge 5$ Mio., $R_0 \approx 14{,}5$, keine Aussage über reale Krankheiten/Maßnahmen, Atemwegsinfekte, $\omega\delta$-Vorbehalt, keine Aussage zu Stabilität in `sharp` oder genauer Anzahl). Kleine Lücke: In `EXPLAINER.md` Z. 114–119 fehlt der Hinweis, dass das Langzeitverhalten für $R_0 \le 1$ nicht bewiesen ist (steht in `formalization.yaml` Z. 118).

---

### Nachträglicher Abgleich mit `pruefungen/`

*(Erst **nach** obigem Urteil gelesen: `pr-324.md`, `gegenlesen-antigravity-alter.md`, `pr-316.md`, `pr-289.md`, `pr-300.md`.)*

- Die Korrekturen N1–N3 aus `pr-324.md` (gleichbleibende Raten eines Alters, *Gupur & Li*, `review.notes`) sind im geprüften Stand eingearbeitet.
- `pr-324.md` hat zudem die Lean-Kompilation, `AxiomAudit`, `leanchecker`, den 78-Deklarationen-Abgleich, `source_check.py`, `Same.lean.txt` und die Volltexte von Okuwa (2019), El-Doma (2006), Franceschetti et al. (2012) und Griffin (2016) geprüft (von mir **nur gelesen**, nicht wiederholt).
- **Neu gegenüber `pr-324.md` gefunden** wurden insbesondere: der veraltete Branch-Link in `KURZFASSUNG.md` Z. 21, fehlendes Jahr und Autorenreihenfolge-Diskrepanz bei Djaoué et al. (vs. `arXiv:2603.15201`), fehlender Griffin-Zusatz in `formalization.yaml` Z. 92, der Randfall $\gamma = \delta = 0$, „positive Gesamtzahl“ ($\int I_0 > 0$) bei `every_start_settles`, die gleichmäßige vs. punktweise Deutung von „by less than this“ in `EXPLAINER.md` Z. 54, `B > 0` / `IsEndemic` in den Tabelleneinträgen sowie `R_0 <= 1`-Langzeitverhalten in `EXPLAINER.md` Z. 119.
- Außerdem nennt `CHECKLISTE.md` Z. 45 den `LOG.md`-Nachtrag für Runde 14 noch als offen, obwohl die jüngste Commit-Nachricht `673e69d` „Status und Logbuch nach Runde 14“ lautet (`LOG.md` selbst nicht geöffnet).

### Empfohlene kleine Korrekturen vor Einreichung (ohne Lean-Änderung)
1. `KURZFASSUNG.md` Z. 21: Branch `claude/project-thread-75hzv0` durch `main` ersetzen.
2. `EXPLAINER.md` Z. 144 & `formalization.yaml` Z. 101–104: Jahr `(2026)` ergänzen und Autorenreihenfolge von Djaoué et al. gegen Verlags-PDF vs. `arXiv:2603.15201` prüfen.
3. `formalization.yaml` Z. 92: „not the best-fitting ones“ bei Griffin (2016) ergänzen.
4. Präzisions-Hinweise in `EXPLAINER.md`/`KURZFASSUNG.md`: „almost every age“ statt „every age“ in Z. 18 / Z. 9, „positive total number of infected people“ bei `every_start_settles`, Randfall $\gamma = \delta = 0$ kurz erwähnen, und in Z. 54 „by a uniform bound less than this“.
