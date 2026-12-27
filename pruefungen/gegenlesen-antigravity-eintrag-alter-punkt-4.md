# Gegenlese der drei Sätze zu kurzen Infektionen durch Antigravity

27.12.2026. Fremde Gegenlese, von Justus veranlasst und weitergegeben. Laut Justus lief sie mit **Gemini 4 Helium (high)**, der Bericht selbst weist das Modell nicht aus.
**Gelesener Stand:** `main`, Commit `7f6d791`. **Grenzen:** Lean lief dort nicht. `ShortStatement`, `ShortCohort` und `ShortMain` wurden ganz gelesen und nachgerechnet. Von den Beweisen, auf denen sie aufbauen, wurden `AEDeriv`, `Response`, `Balance` und `Equilibrium` nur in Teilen geprüft, die übrigen nicht (höchstens überblickt). Quellen außerhalb des Repos wurden nicht geprüft.

## Was daraus wurde

Geprüft von Claude Opus 5.6 (Verfasser des Eintrags). Titel, Abstract und Lean sind unverändert. Justus hat die Texte nur für den ersten Punkt und für die Angaben zur Gegenlese noch einmal geöffnet.

| Befund | Eigene Prüfung | Folge |
|---|---|---|
| Umschreibung von „weak“/„schwach“ in `EXPLAINER.md` und `KURZFASSUNG.md` | stimmt. Lean verlangt, dass die Ansteckungskraft bei vollständig infizierter Bevölkerung in fast jedem Alter höchstens 1,5·γ₀ ist. Die gedachte Bevölkerung im Text ergab denselben Ausdruck mit dem zusätzlichen Faktor 1 − e^(−γ₀σ) unter dem Integral. Der Text verlangte also weniger als Lean und versprach etwas zu viel | geändert, die Umschreibung nennt jetzt die Bedingung aus Lean |
| Alle übrigen Anmerkungen | der Bericht nennt sie selbst Auslassungen oder kleine Unschärfen, einen Fehler in den Sätzen nennt er nicht | nicht geändert, hier nachzulesen |

## Der Bericht im Wortlaut

Weggelassen ist nur das Protokoll der aufgerufenen Befehle am Anfang. Verweise auf Dateien des fremden Rechners sind durch Dateiname und Zeile ersetzt.

---

### Meta-Angaben

- **Repo & Commit:** `Justus42/sirs-global-stability`, Commit `7f6d791d6b15dad90ec266b99707f924d2c86b67` (`git rev-parse HEAD` geprüft, Arbeitsverzeichnis sauber, nichts geändert).
- **Lean ausgeführt?** **Nein.** `lake`, `lean` und `elan` sind in dieser Umgebung nicht installiert (`which lake lean elan` ohne Treffer). Ich habe nichts installiert.
- **Modell mit Version:** Ich bin Antigravity (Google DeepMind). Die genaue Kennung/Version des zugrunde liegenden Sprachmodells ist mir in dieser Umgebung nicht sichtbar; ich erfinde keine Versionsnummer.
- **Reihenfolge:** Zuerst wurde ausschließlich ChallengeAgeSIRS.lean gelesen, danach `palomar-altersstruktur/`, Zahlen/Voraussetzungen, die Beweisdateien ab SolutionAgeSIRS.lean und Literaturhinweise im Repo. Die Berichte in `pruefungen/` (pr-350.md, eintrag-alter-punkt-4.md) wurden erst nach dem eigenen Urteil gelesen.

---

### Kurzfassung des Urteils

Die drei Lean-Sätze in ChallengeAgeSIRS.lean#L442-L466 sind mathematisch schlüssig, mit konsistenten, nicht banal unerfüllbaren Voraussetzungen, und die zugehörigen Kernbeweise in ShortCohort.lean und ShortMain.lean wirken nach manueller Lektüre und Nachrechnung fehlerfrei (Lean selbst lief nicht). In den Begleittexten gibt es einige kleinere Unschärfen/Auslassungen — insbesondere bei der Umschreibung von „weak“/„schwach“ in EXPLAINER.md#L26 und KURZFASSUNG.md#L12 (die dortige Bevölkerung hat wegen des Faktors `1 - exp(-γ₀ σ)` eine *etwas schwächere* Bedingung als Lean).

---

### 1. Die drei Sätze aus ChallengeAgeSIRS.lean (zuerst allein gelesen)

*Status: selbst geprüft (durch direktes Lesen der Definitionen und Aussagen; Lean nicht ausgeführt).*

Gemeinsame Voraussetzungen aller drei Sätze:
- `valid : P.Valid` (L106–L128): Modellparameter mit `ω > 0`, `B > 0`, messbaren Raten, nichtnegativen und auf `(0, ω)` **für jedes Alter** beschränkten `m, γ, δ, β`, `μ ≥ 0`, lokal integrierbarem `μ` mit Divergenz gegen `ω⁻`, stationärer Bevölkerung (`∫ m * survival = 1`), `oldest_infect` (die Ältesten stecken jedes Alter mit mindestens `c > 0` an) und `continuous_in_mean`.
- `separable : P.Separable` (L131–L134): `β a σ = β₁ a * β₂ σ` **für alle** `a, σ ∈ (0, ω)` mit messbaren, nichtnegativen, beschränkten `β₁, β₂`.
- Gleichgewichtsbegriff `IsEndemicAE` (L200–L215): auf `[0, ω]` stetige, auf `[0, a]` (`a < ω`) absolut stetige, nichtnegative `S, I, R` mit `S + I + R = pop`, Geburten-/Neugeborenenbedingung, DGLn fast überall auf `(0, ω)` und `∃ a ∈ (0, ω), 0 < I a`.
- Die Lean-Sätze sind **einheitenfrei** (Zeiteinheiten stehen nur in den Kommentaren).
- `RateBounds γ₀ δ₀` (L189–L190) und `ForceAtMost I x` (L194–L195) gelten **fast überall** auf `(0, ω)`.

1. **`at_most_one_low_level`** (ChallengeAgeSIRS.lean#L442-L446)
   - *Zusätzliche Voraussetzungen:* reelle Zahlen `γ₀, δ₀` mit `δ₀ ≤ γ₀`, `P.RateBounds γ₀ δ₀` (`γ₀ ≤ γ a` und `δ a ≤ δ₀` f. ü.), zwei Gleichgewichte mit Infektion `(S, I, R)` und `(S', I', R')` (`IsEndemicAE`), beide mit `ForceAtMost … ((√γ₀ - √δ₀) ^ 2)`. (Keine Voraussetzung an `R0`, keine explizite Vorzeichenannahme `0 ≤ δ₀`.)
   - *Behauptung:* `S = S'`, `I = I'` und `R = R'` **in jedem Alter** auf `[0, ω]`. Es gibt also höchstens ein solches Gleichgewicht; Existenz wird nicht behauptet.

2. **`low_level_in_numbers`** (ChallengeAgeSIRS.lean#L451-L455)
   - *Zusätzliche Voraussetzungen:* `P.RateBounds (365 / 14) 2`, zwei `IsEndemicAE`-Gleichgewichte mit `ForceAtMost I 13` und `ForceAtMost I' 13`.
   - *Behauptung:* Beide Gleichgewichte stimmen auf `[0, ω]` überein (höchstens eines).

3. **`exactly_one_if_transmission_is_weak`** (ChallengeAgeSIRS.lean#L461-L466)
   - *Zusätzliche Voraussetzungen:* ein `γ₀ : ℝ` mit `365 / 14 ≤ γ₀`, `P.RateBounds γ₀ 2` (`δ₀ = 2` ist fest eingebaut), `P.ForceAtMost P.pop (3 / 2 * γ₀)` (die Infektionskraft, falls *alle* infiziert wären, ist f. ü. `≤ 1,5 * γ₀`), sowie `∃ r, P.HasR0 r ∧ 1 < r`.
   - *Behauptung:* Es **existiert** ein `IsEndemicAE`-Gleichgewicht `(S, I, R)`, und **jedes** `IsEndemicAE`-Gleichgewicht (ohne zusätzliche Kraftschranke!) stimmt auf `[0, ω]` mit ihm überein.

---

### 2. Vergleich mit `palomar-altersstruktur/` (mehr, weniger oder anders als Lean)

*Status: selbst geprüft (durch zeilenweisen Vergleich der Dateien).*

| Fundstelle | Abweichung / Verhältnis zu Lean |
|---|---|
| KURZFASSUNG.md#L44, L64; formalization.yaml#L18 (Abstract) | **Sagt weniger:** Punkt 4 im Abstract beschreibt nur `low_level_in_numbers`. Weder die allgemeine Formel `(√γ₀ - √δ₀)²` (`at_most_one_low_level`) noch `exactly_one_if_transmission_is_weak` kommen vor. |
| EXPLAINER.md#L24, L75–L76 | **Sagt weniger:** In der Einleitung und der Status-Tabelle („Both are proved in Lean“) werden nur die zwei Zahlensätze zusammengefasst; `at_most_one_low_level` taucht erst in der Satztabelle L59 auf. |
| EXPLAINER.md#L26; KURZFASSUNG.md#L12 | **Sagt leicht etwas anderes (Umschreibung von „weak“/„schwach“):** Dort wird `weak` umschrieben als: In einer hypothetischen Bevölkerung ohne Schutz, mit überall höchster Empfänglichkeit `M₁ = ess sup β₁` und Genesungsrate `γ₀`, steckt ein Infizierter *im Durchschnitt höchstens etwa 1,5 andere* an. Das entspricht `R₀_mod = (M₁ / γ₀) ∫₀^ω β₂(σ) pop(σ) (1 - exp(-γ₀ σ)) dσ ≤ 1,5`. Leans Bedingung `ess sup force(pop) / γ₀ ≤ 1,5` lässt den Faktor `1 - exp(-γ₀ σ)` weg und ist daher **strenger** (für `γ₀ = 365/14` ist z. B. bei `σ = 7` Tagen `1 - exp(-γ₀ σ) ≈ 0,393`, bei `σ = 14` Tagen `≈ 0,632`, bei `σ = 90` Tagen `≈ 0,998`). Das Wort „about“/„etwa“ federt das nur vage ab; bei sehr junger Ansteckungsfähigkeit gälte die Implikation nur in eine Richtung (Lean ⇒ Text, nicht umgekehrt). |
| EXPLAINER.md#L24 | **Leicht missverständlich:** „Several levels would thus need a very high pressure of infection in at least all but one of them.“ Da `ForceAtMost` *fast jedes* Alter begrenzt, genügt für ein zweites Gleichgewicht, dass `force > 13` auf einer **Menge positiven Maßes** von Altern gilt — nicht notwendig in allen oder im Durchschnitt. |
| EXPLAINER.md#L24, L134; KURZFASSUNG.md#L12; Abstract | **Geringere Präzision bei den Dauern:** Die Umrechnung `γ ≥ 365/14` / `δ ≤ 2` auf „14 Tage / halbes Jahr“ setzt zusätzlich voraus, dass **natürliche Sterblichkeit weggelassen** wird (bei `δ ≤ 2` verkürzt `μ > 0` die tatsächliche mittlere Schutzdauer `1/(δ+μ)`). Das steht explizit nur in formalization.yaml#L160 (`fidelity.divergences`), nicht in `EXPLAINER.md`, `KURZFASSUNG.md` oder Abstract. |
| EXPLAINER.md#L24; KURZFASSUNG.md#L12 vs. Abstract | **Wortwahl zur Rate:** `EXPLAINER.md` („would be infected at most 13 times a year“) und `KURZFASSUNG.md` („höchstens 13-mal im Jahr anstecken würden“) nutzen den Konjunktiv für eine *Hazard-Rate* (Infektionsdruck `λ ≤ 13/Jahr`). Der Abstract („at a rate of at most 13 per year“) ist präziser. |
| EXPLAINER.md#L48; Abstract vs. ChallengeAgeSIRS.lean#L26 | **Unterschied zum Paper:** Im Abstract und in `EXPLAINER.md` L48 fehlt der Hinweis, dass Beschränktheit und Produktform in Lean für **jedes** Alter auf `(0, ω)` verlangt werden, im Paper nur für *fast jedes* Alter (dokumentiert in formalization.yaml#L154 und ChallengeAgeSIRS.lean#L26). |
| EXPLAINER.md#L59–L61; formalization.yaml#L224 | **Auslassung im Kurzverweis:** In der Satztabelle wird bei den drei Sätzen nicht explizit `IsEndemicAE` erwähnt (anders als `IsEquilibrium` bei L55). In `formalization.yaml` L224 fehlen in der kurzen `note` zudem `Valid`, `Separable` und „f. ü.“ (stehen aber in `status.scope` L126). |
| EXPLAINER.md#L24 („as is usual for respiratory infections“); ChallengeAgeSIRS.lean#L44, L55 | **Kleine Docstring-Ungenauigkeiten:** `ChallengeAgeSIRS.lean` L44 nennt `δ₀ ≤ γ₀` „for long immunity“ (lässt aber `δ₀ = γ₀` zu), L48–L49 schreibt „could never exceed“ statt f. ü., und L55 schreibt „for every age“ statt f. ü. |
| EXPLAINER.md#L135 | **Stimmt:** Die Handrechnung „from *R₀* about 8 on“ für homogenes SIRS mit langem Leben (`μ → 0`), `γ = 365/14`, `δ = 2` stimmt genau (siehe Punkt 3). |
| EXPLAINER.md#L26; formalization.yaml#L127, L234 | **Korrekt als nicht-Lean markiert:** „`R₀ ≤ 1,5` allein genügt nicht“ ist sauber als Handrechnung gekennzeichnet; `short_example` steht tatsächlich in ShortMain.lean#L239 und nicht in `ChallengeAgeSIRS.lean`. |

---

### 3. Zahlen, Einheiten und Folgerung aus dem allgemeinen Satz

*Status: selbst geprüft (mit Python nachgerechnet).*

- **Einheiten (1 Zeiteinheit = 1 Jahr zu 365 Tagen, Schaltjahre vernachlässigt):**
  - `γ ≥ 365 / 14 ≈ 26,071429 / Jahr` ⇒ `1 / γ ≤ 14 / 365 Jahre = 14,0000 Tage` (bei 365,25 Tagen/Jahr: `14,0096 Tage`). Ohne Sterblichkeit `μ`.
  - `δ ≤ 2 / Jahr` ⇒ `1 / δ ≥ 0,5000 Jahre` (halbes Jahr). Ohne Sterblichkeit `μ`.
  - `λ ≤ 13 / Jahr` ⇒ mittlere Wartezeit `1 / λ ≥ 1/13 Jahr = 4 Wochen` (bei 52 Wochen/Jahr) bzw. `28,08 Tage` (bei 365 Tagen/Jahr).
- **Folgt `low_level_in_numbers` aus `at_most_one_low_level`?** **Ja.**
  - `δ₀ = 2 ≤ 365 / 14 = γ₀`.
  - `√(365/14) ≈ 5,106019`, `√2 ≈ 1,414214`, Differenz `≈ 3,691805`.
  - `(√(365/14) - √2)² ≈ 13,629426`.
  - Damit gilt `13 ≤ 13,629426`, sodass `ForceAtMost I 13` unmittelbar `ForceAtMost I ((√(365/14) - √2)²)` impliziert (so macht es auch ShortMain.lean#L226–L230). `14` läge über der Grenze.
- **Konstante `3 / 2 * γ₀` in `exactly_one_if_transmission_is_weak`:**
  - Die allgemeine Schranke in ShortStatement.lean#L59 lautet `γ₀ + (√γ₀ - √δ₀)²`.
  - Für `δ₀ = 2` und `γ₀ ≥ 365 / 14` gilt `γ₀ / 2 ≤ (√γ₀ - √2)²` (algebraisch äquivalent zu `(√γ₀ - 2√2)² ≥ 4`, also `γ₀ ≥ 12 + 8√2 ≈ 23,3137 < 26,0714 = 365/14`).
  - Also `3 / 2 * γ₀ ≤ γ₀ + (√γ₀ - √2)²` für alle `γ₀ ≥ 365 / 14` (bei `γ₀ = 365/14`: `39,1071 ≤ 39,7009`).
- **Gegenprobe zu EXPLAINER.md#L135:**
  - Homogenes SIRS mit `μ → 0`: `λ* = (R₀ - 1) · γδ / (γ + δ) ≈ (R₀ - 1) · 1,857506`.
  - `λ* = 13` wird bei `R₀ ≈ 7,99863` erreicht (bei `R₀ = 8`: `13,0025`). Die Angabe „about 8“ stimmt. (Die exakte Grenze `13,6294` würde erst bei `R₀ ≈ 8,3375` überschritten.)

---

### 4. Vereinbarkeit der Voraussetzungen & triviale/banale Wahrheit

*Status: selbst geprüft (anhand von ShortMain.lean#L142-L145 und `short_example`, ShortMain.lean#L239-L322, Lean nicht ausgeführt).*

- **Sind die Voraussetzungen vereinbar (nicht leer)?** **Ja.** `short_example` (ShortMain.lean#L239-L322) konstruiert in der Bibliothek (nicht in `ChallengeAgeSIRS.lean`) explizit für jedes `B > 0` ein Beispiel mit `ω = 4`, `γ = 365/14`, `δ = 2`, fallender Empfänglichkeit (`1` bis Alter `2`, `9/10` ab `2`), Ansteckung nur ab Alter `3`, `force(pop) ≤ 3/2 * γ₀` und `R₀ ≥ 6/5 = 1,2 > 1`.
  - Damit ist `exactly_one_if_transmission_is_weak` nicht banal wahr (es gibt ein zulässiges `P` mit `R₀ > 1` und nach `exists_balance` mindestens ein endemisches Gleichgewicht).
  - Über `low_of_weak` (ShortMain.lean#L95–L138) erfüllt dieses endemische Gleichgewicht zugleich `force I ≤ (√(365/14) - √2)²` (und sogar `≤ 365/28 ≈ 13,04`; laut pr-350.md#L89 numerisch sogar `≈ 0,72 < 13`, nicht selbst nachgerechnet). Damit sind auch `at_most_one_low_level` und `low_level_in_numbers` nicht banal leer.
- **Randfälle von `at_most_one_low_level`:**
  - `δ₀ < 0` oder `γ₀ < 0`: durch `Valid.bounded`, `Valid.ω_pos`, `RateBounds` und `order : δ₀ ≤ γ₀` ausgeschlossen (`Params.RateBounds.nonneg`, ShortMain.lean#L142–L145). Deshalb fehlt eine explizite Nichtnegativitätsannahme zu Recht.
  - `δ₀ = γ₀` (inkl. `0 = 0`): dann ist `(√γ₀ - √δ₀)² = 0`. Ein `IsEndemicAE`-Gleichgewicht mit `force I ≤ 0` f. ü. existiert nicht (`J > 0` und `b ≥ ℓ > 0` geben `J * b > 0`). In diesem Randfall ist der Satz also **banal wahr** (leer erfüllte Prämisse).
  - `δ₀ = 0, γ₀ > 0` (lebenslange Immunität): wird über `Cohort.lt_of_lifelong` (ShortCohort.lean#L150-L171) abgedeckt.
- **Hinweis zur Eindeutigkeit der Konklusion:** Für `S' = S, I' = I, R' = R` ist die Aussage trivial; gehaltvoll ist sie erst für zwei potenziell verschiedene `IsEndemicAE`-Gleichgewichte.

---

### 5. Prüfung der Beweise ab SolutionAgeSIRS.lean

*Lean wurde nicht ausgeführt.* Escape-Hatch-Suche per `rg` nach `sorry|admit|axiom|unsafe|implemented_by|extern|native_decide` in `lean/SolutionAgeSIRS.lean` und `lean/SIRS/AgeStructure/`: **keine Treffer** (*selbst geprüft*).

| Datei / Stelle | Umfang | Kerninhalt / Befund |
|---|---|---|
| SolutionAgeSIRS.lean#L310-L493 | selbst geprüft (Diff gegen `ChallengeAgeSIRS.lean` und Weiterleitung geprüft) | Übersetzt `AgeSIRS.Params` über `Params.lib` auf `SIRS.AgeStructure.Params` und leitet die drei Sätze direkt an `low_level`, `low_level_numbers`, `low_transmission_numbers` weiter. Die Definitionen und Signaturtypen sind deckungsgleich (Diff auf den ersten ~16 Zeilen abgeschnitten, Signaturen der drei Sätze vollständig verglichen). |
| ShortStatement.lean#L36-L88 | selbst geprüft | Definitionen `RateBounds`, `ForceAtMost` und die fünf Props (`LowLevelTheorem`, `LowTransmissionTheorem`, `LowLevelNumbers`, `LowTransmissionNumbers`, `ShortExampleTheorem`). |
| ShortCohort.lean#L25-L171 | selbst geprüft (alle ODE-Umformungen und Schranken nachgerechnet) | `pos_of_cooperative` nutzt `V = -((min U 0)² + (min Z 0)²)` für Nichtnegativität und lineare/quadratische Unterschranken `η * a`, `ζ * a²` für strikte Positivität. `Cohort.lt_of_fast` und `lt_of_lifelong` für `N = s - s'`, `Z = k*i - i'`, `U = c*N - Z` sind algebraisch exakt nachgerechnet und schlüssig. |
| ShortMain.lean#L25-L322 | selbst geprüft (vollständig gelesen und nachgerechnet) | `best_factor` (`c = (√γ₀ - √δ₀)/√δ₀`), `lt_of_lt_low`, `unique_low`, `low_of_weak` (schönes Grönwall-Argument: `(X + γ₀) * i ≤ X` liefert integriert `X ≤ K - γ₀`), `low_level`, `low_transmission`, `half_le_bound`, `low_level_numbers`, `low_transmission_numbers`, `short_example`. Kein Fehler gefunden. |
| AEDeriv.lean#L120-L210 | punktuell geprüft | `integral_eq`, `le_of_nonneg`, `exp_le`, `nonneg_of_nonneg` stimmen mit ihrer Verwendung in `ShortCohort`/`ShortMain` überein. |
| Response.lean#L1-L160 | punktuell geprüft | `min_sq`, `min_mul_le`, `min_mul_self`, `Sys.shares_nonneg`, `Sys.sus_ge` stimmen. |
| Balance.lean#L1-L100, L170–L230 | punktuell geprüft | `Setting`, `integral_lt`, `integral_mono`, Anfang von `exists_balance`. Rest **nicht geprüft**. |
| Equilibrium.lean#L155-L260 | punktuell geprüft | `Mix.isEndemicAE`, Anfang von `Mix.balance`. `exists_mix`, `Mix.hasR0` und Rest **nicht geprüft**. |
| Weitere Importe (`SharpMain`, `SharpRates`, `UniqueMain`, `Statement`, `Compare`, `Cohort` usw.) sowie check.sh | nur überblickt bzw. **nicht geprüft** | Importgraph per `rg` nachverfolgt; `check.sh` gelesen, nicht ausgeführt. |

---

### 6. Literaturangaben und genannte Grenzen

*Status: Repo-Dateien gelesen; externe Quellen/Web/PDFs **nicht geprüft**.*

- **Genannte Quellen zu diesen drei Sätzen:**
  - In EXPLAINER.md#L107 und formalization.yaml#L46 wird auf Okuwa, Inaba, Kuniya (2019), Proposition 3.9 (Vorwärtsverzweigung bei `R₀ = 1`, keine explizite Schranke) sowie den Bericht 2026-12-26_kurze-infektion-neuheit.md verwiesen. Die dort genannte Einschränkung (keine Neuheitsbehauptung, begrenzte Suche) ist redlich.
  - **Kleine Lücke in der Zusammenfassung:** EXPLAINER.md#L101 und formalization.yaml#L66, L73 nennen namentlich nur *Khan & Zaman (2018)* und *Gupur & Li (2004)* als nur im Abstract gelesen. Im verlinkten 2026-12-26_kurze-infektion-neuheit.md#L61–L66 stehen zusätzlich **Gupur, Zhu & Li (2004)**, **Benkhaled & Yadi (2025)** und **Yin et al. (2020)** als ungelesen/nur Abstract, außerdem **El-Doma (2006) Theorem 11** (L28, lokale Stabilität bei kleiner Ansteckungskraft, nicht Eindeutigkeit). In `EXPLAINER.md` L107 wird das nur pauschal („Several papers …“) abgedeckt.
- **Genannte Grenzen:**
  - Gut genannt: nichts über Gleichgewichte oberhalb der Schranke, nichts über Stabilität/Dynamik, 14 Tage / halbes Jahr als Annahmen statt Messwerte, `R₀`-Schranke allein genügt nicht, `13/Jahr` ist keine Schranke des Möglichen (EXPLAINER.md#L133–L137; formalization.yaml#L126–L129).
  - **Ergänzend zu nennen wäre:** (a) in `exactly_one_if_transmission_is_weak` ist `δ₀ = 2` fest verdrahtet (die allgemeinere `LowTransmissionTheorem` aus ShortStatement.lean#L57–L61 ist in `ChallengeAgeSIRS.lean` nicht exportiert); (b) in `EXPLAINER.md` / `KURZFASSUNG.md` fehlt der Hinweis auf den Faktor `1 - exp(-γ₀ σ)` bei der „weak“-Umschreibung; (c) nur `formalization.yaml` erwähnt explizit, dass natürliche Sterblichkeit bei den Dauern weggelassen ist.
- **Inhaltliche Prüfung der externen Literatur** (Okuwa et al. Prop. 3.9, DOIs, Abstracts, Zitate): **nicht geprüft** (kein externer Zugriff genutzt).

---

### 7. Abgleich mit `pruefungen/` (erst nachträglich gelesen)

*Status: pr-350.md und eintrag-alter-punkt-4.md gelesen; deren Skripte/Ergebnisse nicht neu ausgeführt.*

- **Übereinstimmung:** Die Befunde zu `low_level`, `low_transmission`, `half_le_bound`, den Randfällen (`δ₀ = 0`, `δ₀ = γ₀`, `δ₀ < 0`), `short_example`, der `8,0`-Korrektur in `EXPLAINER.md` L135 und dem Umstand, dass Abstract-Fassung A weniger als Lean sagt, decken sich mit meinem Befund.
- **Zusätzlich von mir angemerkt (dort nicht aufgeführt):**
  1. In EXPLAINER.md#L26 und KURZFASSUNG.md#L12 fehlt weiterhin der Unterschied zwischen `R₀_mod ≤ 1,5` (mit Faktor `1 - exp(-γ₀ σ)`) und der strengeren Lean-Bedingung `ess sup force(pop) / γ₀ ≤ 1,5`.
  2. In EXPLAINER.md#L24 ist „very high pressure of infection in at least all but one of them“ etwas unscharf (es genügt `force > 13` auf einer Menge positiven Maßes).
  3. Die Konvention „natural deaths are left out“ steht nur in formalization.yaml#L160, nicht in `EXPLAINER.md`/`KURZFASSUNG.md`/Abstract.
  4. In `ChallengeAgeSIRS.lean` fehlt die allgemeine `LowTransmissionTheorem` (nur `δ₀ = 2` ist exportiert), und im Docstring stehen L44/L48–L49/L55 kleinere Ungenauigkeiten (`every age` statt f. ü.).
  5. In pr-350.md#L89 wird für `short_example` `R₀ = 1,35` und maximale Ansteckungskraft `0,72/Jahr` angegeben — *nur gelesen, nicht nachgerechnet*.
