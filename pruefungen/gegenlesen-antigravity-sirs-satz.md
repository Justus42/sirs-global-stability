# Unabhängige Gegenlese: Eintrag 3 (kurze Infektion) und gewöhnliches SIRS

**Stand:** `Justus42/sirs-global-stability`, Branch `main`, Commit `7f6d791` (HEAD beim Klonen `fb6a716`; Differenz betrifft nur `pruefungen/schutzverlauf-sirs-lean-aussage/`).
**Modell:** Antigravity (konkrete Modellkennung ist in dieser Sitzung nicht einsehbar).
**Unabhängigkeit:** Vorhandene Prüfberichte (`pr-350.md`, `eintrag-alter-punkt-4.md`, `pr-355.md`, `pr-332.md`) wurden erst gelesen, nachdem das eigene Urteil feststand und im Commit `c492dc2` gesichert war. Kein Mathematiker hat geprüft.
**Werkzeuglage:** `lean`/`lake` sind in dieser Umgebung nicht installiert, `mpmath`/`numpy`/`scipy` ebenfalls nicht. Alle Programme nutzen Python-Standardbibliothek (`math`, `cmath`, `decimal`, `random`) in `pruefungen/code/antigravity-sirs-satz/`.

---

## Teil 1: Urteil und Befunde

### Gesamturteil

| Block | Urteil | Begründung in einem Satz |
|---|---|---|
| **A** (drei neue Sätze in Eintrag 3) | **stimmt** | Aussagen, Handbeweis (Abschnitte 1–3) und Zahlen sind korrekt und erfüllbar; nur kleine Text-Ungenauigkeiten. Lean wurde hier nicht gebaut. |
| **B** (gewöhnliches SIRS, (∗) und Folgerung 2) | **stimmt mit Lücken** | Lemma 1, Lemma 2, Satz 1 und Beispiele 1–3 sind vollständig nachgerechnet und ohne Gegenbeispiel; in den aus `schutzverlauf-klasse/SATZ.md` übernommenen Teilen (Abschnitte 3–6) sind mehrere Beweisschritte bzw. Startannahmen lückenhaft oder implizit (jeweils leicht reparierbar). |

### Befunde nach Schwere

#### Mittel (Block B)

1. **`verallgemeinerung/schutzverlauf-klasse/SATZ.md`, Z. 65 (Schritt (i): `S > 0` auf `Ω`).** Die Begründung „Aus `S(t) = 0` folgte `ρ = 0` auf `(−∞, t)`, also `J = 0` auf der ganzen Vergangenheit“ überspringt `S' ≥ −λ_* S ⇒ S = 0` auf `(−∞, t]` und ist mit `ρ = 0` allein lückenhaft, wenn `ζ ≥ τ > 0` f.s. gilt (dann erzwingt `ρ = 0` auf `(−∞, t)` nicht `J = 0` auf `(t−τ, t)`). *Reparatur (2 Zeilen):* Aus `S(t₀) = 0` und `S' ≥ −λ_* S` folgt `S = 0` auf `(−∞, t₀]`, also `J = S·F = 0` auf `(−∞, t₀]` und damit `S(t₀) = 1`, Widerspruch. *(selbst hergeleitet)*
2. **`verallgemeinerung/schutzverlauf-klasse/SATZ.md`, Z. 82 (Schritt (iv) im Netz).** Der Netzabsatz führt `lim inf F_i > 0` nicht aus. Es fehlt die Konstruktion über `M(t) = max_i F_i(t)` und das Argument aus (ii) im Netz, dass `F_i(t_k) → 0` in *einer* Stadt bereits `M(t_k) → 0` erzwingt; erst damit ist `s_k = max{r < t_k : M(r) = δ₁}` tragfähig. *(selbst hergeleitet)*

#### Klein (Block A)

3. **`palomar-altersstruktur/EXPLAINER.md`, Z. 26; `verallgemeinerung/altersstruktur-kurze-infektion-lean/AUSSAGE.md`, Z. 24; `palomar-altersstruktur/KURZFASSUNG.md`, Z. 12 (Prosa-Erklärung von `1,5·γ₀`).** Die Lean-Voraussetzung `P.force P.pop a ≤ 1,5·γ₀` begrenzt `(b_max/γ₀)·∫₀^ω h(σ)·pop(σ) dσ`. Das hypothetische `R₀` ohne Schutz, mit maximaler Empfänglichkeit `b_max` und kleinster Genesungsrate `γ₀`, enthält aber den Faktor `1 − exp(−γ₀σ)`: `R₀_hyp = (b_max/γ₀)·∫₀^ω h(σ)·pop(σ)·(1 − e^{−γ₀σ}) dσ`. Liegt Ansteckungsfähigkeit nahe Alter 0 (`σ ≲ 1/γ₀ = 14 Tage`), ist `R₀_hyp` deutlich kleiner (bei Gleichverteilung von `h` auf `[0; 0,005]` Jahren Faktor `0,062`, auf `[0; 0,05]` Jahren `0,441`, ab `[0; 0,5]` Jahren `0,923`; `check_block_a.py`). Die Gleichsetzung im Klartext (einschl. „Hängt keine Rate vom Alter ab, heißt das: R0 zwischen 1 und etwa 1,5“ in `AUSSAGE.md` Z. 24) gilt streng genommen nur für `σ, ω ≫ 1/γ₀`; allgemein liefert die Lean-Bedingung nur `R₀_hyp ≤ 1,5`, nicht umgekehrt. *(selbst hergeleitet; Zahlen Gleitkomma)*
4. **`EXPLAINER.md`, Z. 24; `AUSSAGE.md`, Z. 18; `lean/ChallengeAgeSIRS.lean`, Z. 55 („at every age“ / „in jedem Alter“).** Lean verlangt `RateBounds` und `ForceAtMost` nur fast überall (`∀ᵐ a`). Die Formulierung ist konservativ (schwächer als behauptet), weicht aber von `ChallengeAgeSIRS.lean` Z. 448/457, `EXPLAINER.md` Z. 60 und dem Abstract ab. *(selbst hergeleitet)*
5. **`EXPLAINER.md`, Z. 24; `AUSSAGE.md`, Z. 18 („at most 13 times a year“ / „13-mal im Jahr“) und Abstract Z. 44 (`KURZFASSUNG.md`).** Der Abstract trifft `ForceAtMost I 13` genau („rate of at most 13 per year“), `EXPLAINER.md`/`AUSSAGE.md` geben die Hazardrate umgangssprachlich wieder. Im Abstract fehlt bei „immunity at least half a year“ der Zusatz „ignoring natural deaths“ (`1/δ ≥ 1/2` statt `1/(δ+μ) ≥ 1/2`; in `formalization.yaml` Z. 160 und `AUSSAGE.md` Z. 26 richtig erläutert). *(selbst hergeleitet)*
6. **`verallgemeinerung/altersstruktur-kurze-infektion-lean/BEWEIS.md`, Z. 27 (Lemma).** Die Voraussetzung `δ₀ ≥ 0` steht nicht im Lemma-Wortlaut (wird erst Z. 46 aus `0 ≤ δ ≤ δ₀` begründet; in Lean über `Params.RateBounds.nonneg` abgedeckt). *(selbst hergeleitet)*

#### Klein (Block B)

7. **`verallgemeinerung/schutzverlauf-sirs/SATZ.md`, Z. 20 (Folgerung 2: Startbedingungen).** (a) „`F(0)` nicht überall 0“ genügt nur zusammen mit Rechtsstetigkeit von `F` bei 0 (aus K2 in `[V]`), sonst erlischt die Infektion (wie Folgerung 3 Z. 135 selbst anmerkt). (b) Da ausdrücklich „schon Genesene und noch Geschützte“ erlaubt sind, bleiben `S_init(t) → 0`, `F_init(t) → 0` und die Beschränktheit von `F_init` implizit. *(selbst hergeleitet)*
8. **`verallgemeinerung/schutzverlauf-klasse/SATZ.md`, Z. 61, 78, 115.**
   - Z. 61: `λ̄` BV und „nicht null“ genügt für ein Positivitätsintervall nicht ohne `∫ λ̄ > 0` (bei `R₀ > 1` bzw. positiven `R_ij` erfüllt).
   - Z. 78: `s_k → ∞` (aus `lim sup F ≥ δ₀ > δ₁`) sowie das Abwarten bis `t = L = L₀ + A` (damit `S_∞ ≥ 1 − ε` aus `F_∞ ≤ δ₁` für `t ≥ 0` folgt) sind nicht ausgeschrieben.
   - Z. 115 („Sichere Schutzphase“): Für ggf. unstetiges `P` ist eine Faltung `Ψ = (χ ∗ χ̃) ∗ Φ` mit `supp(χ) ⊂ (−τ/4, τ/4)` sauberer als Bochner direkt auf `Φ(t) = P(|t|)` anzuwenden (liefert `Ψ` stetig, positiv definit, konstant auf `(−τ/2, τ/2)` und in `L¹`). *(selbst hergeleitet)*
9. **`verallgemeinerung/schutzverlauf-sirs/SATZ.md`, Z. 110 (Klammer nach Satz 1, unstetiges `J`).** Konvergenz fast überall gilt nur längs einer Teilfolge, und die Reihenfolge der Grenzübergänge ist entscheidend: erst `η → 0` für stetiges `m`, danach Approximation unstetiger monotoner `m` durch gleichmäßig beschränkte stetige monotone `m_n`. Folgerung 2 braucht diese Klammer nicht. *(selbst hergeleitet)*
10. **Hinweis zum Übergang „Mittelwerte ⇒ jeder Verlauf läuft ein“ (`schutzverlauf-klasse/SATZ.md`, Z. 102–108).** Aus „jedes invariante Maß sitzt auf `{x*}`“ allein folgen keine ausgeschlossenen homoklinen Orbits; zwingend nötig ist der „Letzte Schritt“ (lokale asymptotische Stabilität via Matrix-Paley-Wiener und Bootstrap/Kontraktion in `L^∞`). Dass Sprünge von `S_init` dabei nicht stören, gilt sauber, weil `R, P, λ̄ ∈ L¹` keine Punktmasse bei 0 tragen. *(selbst hergeleitet; Paley-Wiener als Standardsatz genutzt)*

### Was genau wie geprüft wurde

| Kategorie | Inhalt und Fundstelle |
|---|---|
| **Selbst hergeleitet** | Block A: Textvergleich `ChallengeAgeSIRS.lean` vs. `SolutionAgeSIRS.lean` vs. `ShortStatement.lean` (Definitionen und drei Sätze deckungsgleich); vollständige Nachrechnung von `BEWEIS.md` Abschnitte 1–3 (`N'`, `Z'`, `U'`, `best_factor`, Monotonie/Striktungleichung, `low_of_weak`, `δ₀ = 0`, `δ₀ = γ₀`, Erfüllbarkeit von `ShortExampleTheorem` und `low_level_in_numbers`, letzteres mit skaliertem `h = 2,5·γ/B`). Block B: Nachrechnung von Lemma 1 (inkl. (i)–(v), (3), (4), (5), `x ≤ 0`, `x = ρ`), Lemma 2 (Laplace-Form (6), glattes Abschneiden, `⟨H'⟩ = 0`, Monoton-Approximation), Satz 1 (inkl. Gleichheit), Beispiele 1–3, `(C) ⇒ Re P̂ ≥ 0` und `Var ζ ≤ T²`, sowie `schutzverlauf-klasse/SATZ.md` Abschnitte 3–6 (inkl. Eindeutigkeit der positiven Lösung von `J = (1−TJ)RJ`, Perron-Frobenius-Eigenvektor im Netz, Superadditivität des geometrischen Mittels, „Sichere Schutzphase“, „Keine Nullstelle“, Satz 4, „Letzter Schritt“). |
| **Mit Fehlerschranken / exakt gerechnet** | `check_block_a.py` (`Decimal`, 60 Stellen): `γ₀ = 365/14`, `(√γ₀−√2)² = 13,629426… ≥ 13`, `γ₀/2 = 13,035714…`, `1 + F/γ₀ = 1,522772…`, Schwelle `4(3+2√2) = 23,313708…` (15,66 Tage), `365/39 = 9,359` Tage, homogenes `R₀ = 7,9986` (`λ*=13`) und `8,3375` (`λ*=F`), `best_factor`-Residuum `10⁻⁵⁸`. `check_block_b.py` (`Decimal`, 50 Stellen): Identität (4) bei `p=10⁻⁴, f=0,999g` Residuum `0,00e−44`. |
| **Gleitkomma (nur Hinweis)** | `check_block_a.py`: `ShortExampleTheorem` (`R₀ = 1,35`, `H₀/γ₀ = 1,5`, `A(3)γ = 0,90 ≥ 0,8`, obere `low_of_weak`-Schranke `13,036 > 13` – zeigt: für `low_level_in_numbers` braucht man einen kleineren `h`-Faktor); 2000 Zufallsprofile am Rand des Kohortenlemmas (max. `0,99974`, Positivkontrollen `1,00007` und `1,00004 > 1`); Faktor `1−e^{−γ₀σ}` für `h` nahe 0. `check_block_b.py`, `verify_candidates.py`, `check_star_exact.py`: Lemma 1 (50.000 Punkte, Gitter `Q_− < Q_+`, Monotonie: 0 Verletzungen nach Gitterverfeinerung bei `ρ = 0,01`); `(∗)` mit exakten periodischen Dirac-Stoßfolgen (1–4 Stöße, `min S` bis `10⁻⁶`, Positivkontrolle `Gamma(6,1)`: `−1,68e−2`, alle `(C)`-Fälle `> 0`, ebenso getestete Fälle außerhalb `(C)` inkl. `Ex3 c>p` und `Uniform(0,1)`); glatte `N=1024`-FFT-Profile (`PC Gamma(3)` L2 `−5,24e−2`, `(C)`-Fälle `(∗) > 0`; ein anfänglicher negativer Wert in grobem FFT/Linksrand-Raster verschwand exakt wie `1/N` bei Verfeinerung); Zeitverläufe (`PC Gamma(3), β=300, R₀=1,1`: schwingt in `[6e−6; 0,348]`; `Gamma(2)` sowie verzögerte 1-, 2- und 3-Stadt-SIRS-Netze mit anfänglichem `S(0)` bis `10⁻⁵` dämpften alle ab, z. B. 3-Stadt-Ring rel. Amplitude `6,3e−1` bei `t=400` → `1,0e−6` bei `t=2000`). |
| **Nicht geprüft** | Lean-Kompilation, `lake comparator`, `leanchecker`, `#print axioms` (`lean`/`lake` fehlen lokal); `BEWEIS.md` Abschnitt 4 (Block A) und `schutzverlauf-sirs/SATZ.md` Abschnitt 6 (Folgerung 3, Block B); ältere Lean-Beweismodule außerhalb `ShortCohort.lean`/`ShortMain.lean`; Neuheit/Literatur; Lehrbuchsätze (Paley-Wiener, Bernstein-Darstellung, Krylov-Bogoliubov). |

*(Hinweis nach dem Abgleich mit den vorhandenen Prüfberichten: Die inhaltlichen Haupturteile decken sich. Die Befunde 1, 2, 3 und 6–8 gingen über die dortigen Befunde hinaus; `pr-355.md` hatte Punkt 9 in Commit `2580401` bereits als erledigt gewertet, der jetzige Wortlaut von `SATZ.md` Z. 110 bleibt jedoch verkürzt.)*

---

## Teil 2: Vermutete Punkte und Folgen (ohne ausgeführte Beweise)

1. **Vermutlich lässt sich `EXPLAINER.md` Z. 26 / `AUSSAGE.md` Z. 24 ohne Verlust präzisieren**, indem man die Bedingung an `1,5·γ₀` als hinreichende Schranke („…und selbst ohne Berücksichtigung der Nicht-Ansteckbarkeit bei Geburt unter `1,5`“) statt als Äquivalenz formuliert; für die Lean-Sätze ändert sich nichts.
2. **Vermutlich gilt die Ungleichung `(∗)` auch für `Ex3` knapp außerhalb von `(C)` (kurze Ansteckung, zwei Schutzklassen mit `c > p`) sowie für `P(t) = max(1 − t, 0)`**, weil weder unsere Dirac-Stoßsuche noch frühere Suchen eine Verletzung fanden. Träfe das zu, wäre `(C)` eine bequeme hinreichende Bedingung, aber nicht die echte Grenze von `(∗)` — und ein gemeinsamer Beweis müsste die Vorzeichenwechsel von `⟨Q(X)(S−X)⟩` umgehen.
3. **Vermutlich lässt sich die Übernahme von `[Q]` Abschnitte 3–6 in Folgerung 2 vollständig und schlank in Lean formalisieren**, sobald man den Schritt (i) direkt über `S = 0 ⇒ J = 0` führt, Schritt (iv) im Netz über `M(t) = max_i F_i(t)` schreibt und die Startannahmen (`F` rechtsstetig bei 0, `S_init, F_init → 0`) explizit macht. Daraus ergäbe sich erstmals ein maschinengeprüfter globaler Stabilitätssatz für das verzögerte SIRS-Netz.
