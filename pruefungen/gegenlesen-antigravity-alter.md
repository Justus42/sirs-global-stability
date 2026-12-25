# Unabhängige Gegenlese: Altersstruktur (SIRS mit Lebensalter)

- **Datum:** 25.12.2026 · **Modellkennung:** nicht ausgewiesen
- **Basis:** `Justus42/sirs-global-stability`, Branch `main`, Commit `31a0038` (beinhaltet `3885621`; PR #281 nach `3885621` änderte laut `git show --stat` nur Status-/Logbuchzeilen).
- **Vorgehen:** Eigene Programme in `pruefungen/code/antigravity-alter/` ohne Nutzung vorhandenen Codes: `iv.py` (80-stellige `Decimal`-Intervallrechnung mit `ROUND_FLOOR`/`ROUND_CEILING`, `copy_negate`/`copy_abs`, Selbsttest `exp(1)·exp(-1)` Breite `7,8·10⁻⁷⁸`), `block_a_verify.py`, `block_a_sim.c`, `block_b_verify.py` (komplexe Intervall-Matrixexponentiale + Krawczyk/Banach-Kontraktion). `pr-275.md`, `pr-278.md` und die drei Aussage-Prüfungen wurden erst nach dem Speichern des eigenen Urteils (`pruefungen/code/antigravity-alter/zwischenstand.md`) gelesen.
- **Primärquelle 2019:** Okuwa, Inaba, Kuniya, *Math. Biosci. Eng.* 16(5), 6071–6102 (`doi:10.3934/mbe.2019304`), PDF von `aimspress.com` über Browse-Tool bis S. 19 (Abschnitte 1–4.2 bis Theorem 4.8) im Volltext gelesen. Seiten ab S. 19 (Abschnitte 4.3 ff., inkl. Abschnitt 8) wurden vom Tool gekürzt und werden **nicht** aus dem Gedächtnis bewertet.

---

## Teil 1: Urteile und Befunde

| Block | Gegenstand | Urteil |
|---|---|---|
| **A** | `verallgemeinerung/altersstruktur-zwei-niveaus/BEWEIS.md` | **stimmt mit Lücken** |
| **B** | `verallgemeinerung/altersstruktur-lange-immunitaet/BEWEIS.md` (Satz 3 & Hilfssatz) | **stimmt mit Lücken** |
| **C** | `lean/SIRS/AgeStructure/{Statement,UniqueStatement,ConvergenceStatement}.lean` | **stimmt** |

In **keinem** Block wurde ein Fehler gefunden, der die Hauptaussage umwirft. Nach Abschnitt 4 von `PROTOKOLL.md` bleiben A und B mangels Lean-Beweis im Status **behauptet**.

### Befunde nach Schwere

1. **Mittel / Abgrenzung — Primärquelle ab S. 19 nicht einsehbar** (`Statement.lean` Z. 22–24; Block A Abschn. 6 Z. 134): Die Abschnitte 1–4.2 (bis Theorem 4.8) von Okuwa u. a. 2019 decken Modell (2.1)–(2.8), Annahmen 2.1, 3.3.1, 3.3.2, 3.8, (3.21) und Lemma 4.7 vollständig ab — sie sind in A und C erfüllt. Der Verweis auf Abschnitt 8 in `Statement.lean` (offene Eindeutigkeitsfrage) und eventuelle spätere Zusatzannahmen ab S. 19 sind von hier aus **nicht geprüft**.
2. **Klein — Block A, Satz 3, `R0 > 1` nicht vollständig begründet** (`BEWEIS.md` Z. 132): „streng kleiner“ nach Integration mit $\tilde H$ wird behauptet, ohne zu zeigen, warum $\tilde s(\tau) < 1$ f.ü. auf $\{\tilde b > 0\}$ gilt. Der Schluss stimmt: $\tilde s' \ge -\|\tilde b\|_\infty J \tilde s$ liefert $\tilde s(\tau) \ge e^{-\|\tilde b\|_\infty J \tau} > 0$, sodass $\tilde i(\tau) = 0$ auf $\tau > \tau_0 := \inf\{\xi : \int_0^\xi \tilde b > 0\}$ unmöglich ist und folglich $\tilde s < 1$ auf $(\tau_0, \omega]$ gilt.
3. **Klein — Block A, Abschnitt 1, Stetigkeit von `J`** (`BEWEIS.md` Z. 16): „`J` ist stetig“ gilt für `J = min(V, 1/20)` (Satz 5) und stetiges `θ(t)`, nicht für beliebiges unstetiges messbares `θ(t)` (nur `V` ist dann stetig).
4. **Klein — Block A, Satz 4, Störterm nur skizziert** (`BEWEIS.md` Z. 152): „kommt ein Störterm hinzu, der von selbst gegen 0 geht, das ändert nichts“ (abweichende Mücken-/Menschenzahl) ist nicht ausgeführt.
5. **Klein — Block A, Satz 1.1, grobe Beschreibung der `e`-Terme** (`BEWEIS.md` Z. 89): In $G'(J)$ auf $[1/5, 9/5]$ ist der `e`-Term aus $P$ sogar positiv; nur der Anteil aus $4u(1-u)e$ ist negativ und höchstens $404 e^{-80} < 2000 e^{-80} < 10^{-6}$.
6. **Klein — Block B, Hilfssatz, Randfall `max w = 0`** (`verallgemeinerung/altersstruktur-realismus/BERICHT.md` Z. 41): Ein endliches optimales $c = \sqrt{\lambda/w} > 0$ existiert nur für $\max w > 0$; für $w \equiv 0$ gilt $g \ge \lambda$ im Grenzfall $c \to \infty$. Für M10, M5, M2 unerheblich ($w > 0$ konstant).
7. **Klein — Block B, Hilfssatz, strenges Fallen knapp begründet** (`BERICHT.md` Z. 53): $\Phi'(J) < 0$ braucht präzise $\tau > \tau_0 = \inf\{\xi : \int_0^\xi b > 0\}$ (dort $U > 0$), $\int_{\tau_0}^{a_0} b > 0$ (dort $Z(a_0) > 0$) und $R_0 > 1$ (positive Maßmenge mit $h\pi > 0$ und $\int_0^{a_0} b > 0$). Zudem trägt der Hilfssatz Status `behauptet` (kein Lean).
8. **Klein — Block B, Satz 3, nichtlineare Instabilität nur zitiert** (`BEWEIS.md` Z. 182–188): Bewiesen wird mit Fehlerschranken nur eine Nullstelle $z^*$ mit $\mathrm{Re}(z^*) > 0$ der charakteristischen Gleichung $F(z) = 0$. Der Übergang zur Instabilität der nichtlinearen PDE stützt sich (wie in Okuwa u. a. 2019, Abschn. 4.2, Lemma 4.7) auf das Prinzip der linearisierten Stabilität.
9. **Hinweis — Block C, punktweise/Borel vs. f.ü./Lebesgue** (`Statement.lean` Z. 65–93): `Valid` und `Separable` fordern Schranken/Produktform punktweise auf `(0, ω)` und Borel-Messbarkeit statt $L^\infty_+$/Lebesgue-Messbarkeit. In `UniqueStatement.lean` und `eindeutig-lean/BEWEIS.md` offengelegt, in `gegenbeispiel-lean/BEWEIS.md` nicht erwähnt (verschärft dort aber das Gegenbeispiel).
10. **Hinweis — Block C, Notation `μ` in der Arbeit von 2019** (`Statement.lean` Z. 78): Okuwa u. a. schreiben auf S. 4 $\mu \in L^1_{\mathrm{loc},+}(0,\omega)$, benutzen aber in (2.4) $\int_0^a \mu$ (tatsächlich also $L^1_{\mathrm{loc},+}[0,\omega)$). Lean verlangt korrekt `IntervalIntegrable μ volume 0 a`.
11. **Hinweis — Block C, Kleinigkeiten**: `UniqueStatement.lean` enthält keinen eigenen Zeugen für $R_0 \le 1$ (laut `BEWEIS.md` Z. 20 in `pruefungen/code/pr-273/Gegen.lean`, nicht nachgeprüft). In `ConvergenceStatement.lean` Z. 16 ist „limit for `t → 0`“ etwas ungenau, da `IsSolutionAE` nur `0 < c + a` verlangt (der Grenzwert existiert aber wegen beschränkter Raten). In allen drei Statement-Dateien kein `sorry`, `axiom`, `admit` oder `native_decide`.

### Methodentrennung (was wie geprüft wurde)

- **Selbst hergeleitet:**
  - *Block A:* Kohortenformeln (1) und (3), $R_0 = G'(0)$ gleich OIK (3.21), partielle Ableitungen für Lemma 2, Konvergenzschritt $E_{n+1} \le q E_n$ (endliches $E_{n+1}$), gleichmäßige Konvergenz von $s,i,r$ (Faktor 402 aus halber $\ell^1$-Norm), lineare Instabilität von $J_M$ (Zwischenwertsatz trägt auch für vorzeichenwechselndes $k \in L^1$), Satz 2 (inkl. $\Delta = \max(|s_0-s^*|, |i_0-i^*|, |r_0-r^*|)$), Satz 3 (Störung (4), $|\tilde\kappa - \kappa| \le 2\eta$), Satz 4 (Gleichung (5), $\psi' \le 1$, Halanay), Satz 5 (Fallüberdeckung wegen $24 \ge 23$), alle OIK-2019-Bedingungen bis S. 19 für $\tilde b = \max(b, 10^{-8})$: $\int\ell = 57$, $m = 1/57$, $\delta_0 = 26$, $\underline\beta = 10^{-8}\cdot 4/(13B)$, $L^1$-Translationsstetigkeit gleichmäßig in $\eta$.
  - *Block B:* Charakteristische Gleichung $F(z) = \int H j - \int H i^* = 0$ (Normierung $\delta J = J^*$), äquivalent zu OIK (4.26); alle Ableitungen, Vorzeichen, kooperatives System ($B \ge 0$) und Schranke $\int_0^a g i \le 1 + w a$ im Hilfssatz.
  - *Block C:* Wort-für-Wort-Abgleich von `Statement.lean`, `UniqueStatement.lean`, `ConvergenceStatement.lean` mit OIK 2019 (S. 1–19) und den drei `BEWEIS.md` (inkl. `rates B`, `slowRates B`, `nextGen`/`HasR0`, `IsEquilibrium`/`AE`, `IsSolution`/`AE`, Nicht-Leerheit über `ExampleTheorem` + `isEquilibriumAE_iff`).
- **Mit Fehlerschranken gerechnet (`iv.py`, 80 Stellen):**
  - *Block A (`block_a_verify.out`, alle assertions bestanden):* `G` aus (3) stimmt an 7 Testpunkten mit stufenweiser Kohorten-ODE überein. Lemma 1: $A \in [0{,}023772758, 0{,}036408944] \subset (0{,}0237, 0{,}0365)$, $B \in [3{,}609195742, 4{,}025]$. Lemma 2: $q_A \le 0{,}458056 < 0{,}46$, $q_B \le 0{,}399609 < 0{,}41$. Satz 1: $R_0 \in [14{,}536749041350415, 14{,}536749041350416]$; alle vier Intervallschranken erfüllt (`1,2248 > 1,22`; `-0,01365 < -0,013`; `0,1649` und `0,0987 > 0,09`; `2,7850 > 2,78` und `3,4780 > 3,47`); Gleichgewichte $J_A \in [0{,}028820799308263, 0{,}028820799308264]$, $J_M \in [0{,}321907429068140, 0{,}321907429068141]$, $J_B \in [3{,}825448964219007, 3{,}825448964219008]$. Satz 2: $\rho/(1-q)$ kleiner als Randabstand (`0,00741 < 0,00882` in A; `0,6780 < 0,8254` in B). Satz 3: $\Delta V = 5{,}025\cdot 10^{-5}$, $\Delta q = 0{,}0526017501 < 0{,}053$, $q_A+\Delta q \le 0{,}510658 < 0{,}52$, $q_B+\Delta q \le 0{,}452210 < 0{,}52$, OIK-Abstand $\le 3{,}5\cdot 10^{-6} < 10^{-5}$. Satz 4 ($M=1000$): untere Ränder `0,023772 > 0,02` und `3,598368 > 3`. Satz 5: Fall 1 `0,075211 > 0,075`, Fall 2 `0,023772 > 0,0237`.
  - *Block B (`block_b_verify.out`, 9×9-Matrixexponential mit Normrestglied + Krawczyk/Banach-Kontraktion auf Kreisscheibe $r = 10^{-4}$):*
    - **M10:** $c \in [0{,}653200497729542, \dots 543]$, $R_0 \in [1{,}294322583888643, \dots 644]$, $J_{\mathrm{ub}}\max b \le 0{,}63812665 < 47{,}539298 \le (\sqrt g - \sqrt w)^2$; eindeutige Nullstelle mit $\mathrm{Re}(z^*) \in [0{,}059646573803, 0{,}059846573803] > 0$, $\mathrm{Im}(z^*) \in [1{,}639878928800, 1{,}640078928800]$ ($|F(z_0)/F'(z_0)| \le 5{,}15\cdot 10^{-36}$, Lipschitz $\le 5{,}54\cdot 10^{-3}$, $r_{\text{neu}} \le 5{,}54\cdot 10^{-7}$).
    - **M5:** $c \in [0{,}657850562196872, \dots 873]$, $R_0 \in [1{,}292102195202511, \dots 512]$, $J_{\mathrm{ub}}\max b \le 1{,}41690891 < 45{,}750193$; $\mathrm{Re}(z^*) \in [0{,}050409868539, 0{,}050609868539] > 0$, $\mathrm{Im}(z^*) \in [2{,}139982811188, 2{,}140182811188]$ ($r_{\text{neu}} \le 3{,}18\cdot 10^{-7}$).
    - **M2:** $c \in [0{,}375800813776606, \dots 607]$, $R_0 \in [1{,}303767542173943, \dots 944]$, $J_{\mathrm{ub}}\max b \le 7{,}20887138 < 42{,}301960$; $\mathrm{Re}(z^*) \in [0{,}249987247970, 0{,}250187247970] > 0$, $\mathrm{Im}(z^*) \in [3{,}242026818821, 3{,}242226818821]$ ($r_{\text{neu}} \le 8{,}02\cdot 10^{-8}$).
- **Nur Gleitkomma (`block_a_sim.c` / `block_a_sim.out`, `dt = 0,05` J.):**
  - Gleichgewichte bleiben stationär (Fehler $\le 3{,}6\cdot 10^{-12}$); Infiziertenanteile: `3,31 %` ($J_A$), `10,36 %` ($J_M$), `77,81 %` ($J_B$).
  - Störungen um $J_M$ (`T = 1000` J.): `±1e-3`, `±1e-4` laufen sauber nach A (minus) bzw. B (plus).
  - Gleichmäßige Einschleppung (`T = 600` J.): `p ≤ 0,030` → A, `p ≥ 0,040` → B.
  - 40 zufällige altersabhängige Starts (log-uniform in $[10^{-3}, 1]$): `A = 20`, `B = 20`, keine anderen Endzustände. (Der Textbefund „39 oben, 1 unten“ hängt stark von der Zufallsverteilung ab.)
  - Gestörtes OIK-Modell ($\tilde b = \max(b, 10^{-8})$): `p = 0,005` → A, `p = 0,200` → B.
  - Satz 5 (Deckel `1/20` für 70 J. ab $J_B$): `min V = 0,034549 ≥ 0,02`, `V(70) = 0,034549 < 0,0365`, `V(250) = 0,028830` → A.
  - 70 % Reduktion ab $J_B$ (`T = 800` J.): `50 J.` → B, `100 J.` → A, `120 J.` → A.
- **Nicht geprüft:** `measure.py`-Zellentabelle (Block A Z. 172–176) nicht mit eigener Intervallrechnung reproduziert; arXiv `2603.15201` (Satz 4) nicht geöffnet; Seiten ab S. 19 von Okuwa u. a. 2019 (inkl. Abschnitt 8) nicht einsehbar; Dauerwellen (Block B Z. 190) nicht nachsimuliert; Lean-Beweise (auftragsgemäß) und GitHub-Actions-Lauf / Axiom-Ausgabe nicht neu ausgeführt; `pruefungen/code/pr-273/Gegen.lean` nicht gelesen.

### Abgleich mit `pr-275.md`, `pr-278.md` und den Aussage-Prüfungen (nach eigenem Urteil)

In allen wesentlichen Punkten Deckung. Unsere unabhängige Rechnung trifft sämtliche Werte von `pr-275` und `pr-278` (inkl. `J_A, J_M, J_B`, `c`, `R0`, `z*` für M10/M5/M2 und der `J_ub·max b`-Schranken) mit einem dritten Verfahren (`Decimal`-Krawczyk). Zusätzlich aufgefallen sind die kleinen Punkte 2, 3 und 6 oben (Begründung $\tilde s < 1$ in Satz 3 von A; `J`-Stetigkeit bei unstetigem $\theta$; Randfall $w = 0$ im Hilfssatz von B). Umgekehrt hatte `pr-275` die `measure.py`-Tabelle streng nachgerechnet und `arXiv 2603.15201` sowie die drei früheren Berichte den Volltext von Okuwa u. a. 2019 ab S. 19 geöffnet.

---

## Teil 2: Vermutete nächste Schritte (höchstens drei Punkte)

1. **Lean-Formalisierung von Block A (Satz 1–3, 5) statt weiterer Handvarianten:** Der Kern (Lemma 1 und 2, Satz 1.2 und Satz 5) kommt ganz ohne PDE-Spektraltheorie und LaSalle aus und ist bereits weitgehend auf elementare Ungleichungen für $(P, S, Q)$ reduziert. Eine schlanke Formalisierung nur des 7-Stufen-Modells (inkl. Satz 5) würde die erste vollständig geprüfte Bistabilitäts- und Maßnahmenaussage im Repo liefern.
2. **Satz 3 von Block A auf „genau drei“ und `UniqueTheorem` auf $R_0 \le 1$ abrunden:** Wie `pr-275` schon skizziert, dürfte sich „genau drei“ in Block A direkt auf Satz 3 (und 4) übertragen lassen, womit im OIK-2019-Beispiel ein vollständiger Gegenstück-Satz zu `UniqueTheorem` stünde. In `UniqueStatement.lean` selbst könnte ein kurzer eingebauter Zeuge für $R_0 \le 1$ (Skalierung von `slowRates B`) die Nicht-Leerheit beider Fälle im selben Modul dokumentieren.
3. **Satz 3 von Block B ohne `behauptet`-Hilfssatz:** Die Eindeutigkeit in M10, M5, M2 hängt am Hilfssatz in `altersstruktur-realismus/BERICHT.md`. Dessen Beweis ist ein sehr kurzes kooperatives 2×2-ODE-Argument und böte sich als kompaktes Lemma für `lean/SIRS/AgeStructure/` an, um `J·max b ≤ (√min g − √max w)²` sauber von „behauptet“ auf „geprüft“ zu heben.
