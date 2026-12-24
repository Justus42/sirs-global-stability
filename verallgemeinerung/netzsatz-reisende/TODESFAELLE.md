# Geimpfte Neugeborene und Einschleppung zusammen mit Todesfällen

Stand 24.12.2026, Claude Opus 5.6 (KI). Status: **behauptet**, von niemandem geprüft, nicht in Lean. Setzt zudem den Satz in
`netzsatz-todesfaelle/B/SATZ.md` (hier **[B]**) voraus, der selbst noch in Prüfung ist. Literatur wurde für diese Verbindung nicht eigens gesucht.

## 1. Antwort

1. **Geimpfte Neugeborene gehen mit, ohne neue Bedingung.** (A), (B), (C) aus [B] bleiben Wort für Wort gleich.
2. **Die frühere Umrechnung der Raten** (μ → μ(1−p), κ → κ+μp, γ → γ+μp, ν → ν+μp) **trägt nicht mehr.** Sie braucht, dass jede
   Stadt immer genau die Größe 1 hat, und das stimmt mit Todesfällen nicht.
3. **Eine andere trägt exakt:** den festen Bestand der von Geburt an Geimpften abziehen. Alle Raten bleiben, nur die Gewichte W ändern sich.
4. **Einschleppung geht von Hand auch**, ist aber ein anderer Satz (keine Schwelle, die Infektion bleibt immer). Für Lean getrennt halten.

## 2. Neugeborene

Modell von [B] mit Λ = μ, geimpfter Anteil p_i ∈ [0,1] der Neugeborenen, e₀ = δ + μ + η:

    x' = μ(1−p) − (μ+ν)x + δz − J ,   a' = J − r₀a ,   y' = αa − ρ₀y ,   z' = μp + κa + γy + νx − e₀z .

Setze z_m = μp/e₀ und σ = 1 − p(μ+η)/e₀. Es ist μ(1−p) + δz_m = μσ, und σ > 0 genau dann, wenn δ + μ(1−p) > 0 (für μ > 0; bei μ = 0 ist σ = 1).
Dann erfüllen

    X = x/σ ,   A = a/σ ,   Y = y/σ ,   Z = (z − z_m)/σ

**genau das Modell ohne geimpfte Neugeborene**, mit denselben Raten und W_ij σ_j statt W_ij. (Nachgerechnet: `identities_deaths.py`.)
Die Matrix der nächsten Generation geht in eine ähnliche über, R0 ist also dasselbe. Gleichgewichte entsprechen sich eins zu eins: In jedem
Gleichgewicht mit x, a, y ≥ 0 ist e₀(z − z_m) = κa + γy + νx ≥ 0.

**Einzige Lücke: Starts mit z < z_m, also Z < 0.** Es ist Z' ≥ −e₀Z, also Z(t) ≥ −|Z(0)|e^(−e₀t). Jeder Häufungspunkt hat Z ≥ 0,
und [B], Abschnitt 9, argumentiert ohnehin auf der Menge der Häufungspunkte. Die lokale Stabilität aus der Linearisierung (Aussage L) kennt kein Vorzeichen von Z.
Für R0 ≤ 1 gilt dasselbe; die Zusatzbedingung (ν = 0 oder η = 0 oder δ = 0) bleibt unverändert.

**Bemerkung.** Geimpfte Neugeborene vertragen sich auch in (B) mit η > 0, anders als die Impfung ν > 0 von Empfänglichen. Das Modell
gibt dann aber auch den Geimpften die zusätzliche Sterberate η. Medizinisch sinnvoll ist das nur, wenn η nicht als Spätfolge der Krankheit gemeint ist.

## 3. Lean-Aussage

Änderungen an `SIRS/FatalNetwork/Statement.lean` (**hier nicht kompiliert**). Unverändert bleiben `CondA`, `CondB`, `CondC`, `admissible`, `infected`,
`nextGen`, `force`, `R0`, `FatalTheorem`, `UnconditionalTheorem`. Mit `p = 0` entsteht die jetzige Aussage.

```lean
  /-- Shares of the newborns who are vaccinated at birth. -/
  p : ι → ℝ                                          -- new field of `Params`

  p_nonneg : ∀ i, 0 ≤ P.p i                          -- new in `Valid`
  p_le_one : ∀ i, P.p i ≤ 1
  δμ_pos : ∀ i, 0 < P.δ i + P.μ i * (1 - P.p i)      -- replaces `0 < P.δ i + P.μ i`

noncomputable def x₀ (P : Params ι) (i : ι) : ℝ :=
  if P.μ i = 0 then P.δ i / (P.δ i + P.ν i)
  else P.μ i * (P.δ i + P.μ i + P.dZ i - P.p i * (P.μ i + P.dZ i))
    / (P.μ i * (P.δ i + P.μ i + P.dZ i) + P.ν i * (P.μ i + P.dZ i))

noncomputable def diseaseFree (P : Params ι) : State ι :=
  (P.x₀, 0, 0, fun i => (P.ν i * P.x₀ i + P.μ i * P.p i) / (P.δ i + P.μ i + P.dZ i))

-- `field`, first and fourth component:
  fun i => P.μ i * (1 - P.p i) - P.μ i * s.x i + P.δ i * s.z i - P.ν i * s.x i - s.x i * P.force s i
  fun i => P.μ i * P.p i + P.κ i * s.a i + P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μ i + P.dZ i) * s.z i
```

`0 < δ + μ(1−p)` ist nötig: Bei δ = 0 und p = 1 gibt es auf Dauer keine Empfänglichen.

**Beweisweg.** Den Kern für p = 0 beweisen, aber auf der etwas größeren Zustandsmenge

    x, a, y ≥ 0 ,   z ≥ −ζ_i   mit festen ζ_i ≥ 0, δ_iζ_i ≤ μ_i   (und Größe 1, falls μ_i = 0; dort ζ_i = 0).

Sie wird nicht verlassen: bei x = 0 ist x' ≥ μ − δζ ≥ 0, bei z = −ζ ist z' ≥ e₀ζ ≥ 0. ζ = 0 ist die jetzige Menge. Für p > 0 nimmt man
ζ = z_m/σ = μp/(e₀ − p(μ+η)); δζ ≤ μ heißt dann p·e₀ ≤ e₀, also p ≤ 1. Danach überträgt die Umrechnung aus Abschnitt 2 alles.
Zusätzliche Arbeit macht nur, wo im Beweis z ≥ 0 benutzt wird: Einzug (gilt für Häufungspunkte) und **Stabilität des Zustands ohne Infektion**, der bei ν = 0
in den neuen Koordinaten am Rand Z = 0 liegt. Dort muss man kleine negative Z mitnehmen.

Für den Netzsatz **ohne** Todesfälle (`EveryNetworkTheorem`) reicht weiter die alte Umrechnung der Raten, weil dort jede Stadt die Größe 1 hat (`SATZ.md`, Satz A).

## 4. Einschleppung mit Todesfällen

- **Infizierte Zuziehende** (Anteile ε^a, ε^y am Zustrom): a_m = με^a/r₀, y_m = (με^y + αa_m)/ρ₀, z_m = (μp + κa_m + γy_m)/e₀ abziehen. Übrig bleibt exakt das
  Modell von [B] mit Zustrom μ(1−p−ε^a−ε^y) + δz_m (muss > 0 sein) und einem festen Infektionsdruck h_i ≥ 0 von außen.
- **Fester Druck h:** Die Ungleichung (1) in [B] gilt je Stadt und für beliebiges J(t), bleibt also stehen. Nur die Gewichte c ändern sich, wie in `SATZ.md`, Satz B:
  Der Überschuss liefert das zusätzliche Glied −Σh(e_i) ≤ 0. Eindeutigkeit: f → Wf + h bleibt wachsend und konkav. Lokale Stabilität: Aussage L mit f* + h statt f*.
- **Ergebnis:** Unter (A), (B) oder (C) in jeder Stadt und h ≠ 0 läuft **jeder** Start in das eine Gleichgewicht, und dort ist die Infektion vorhanden. Eine Schwelle R0 gibt es nicht.
- In Lean neu: Gewichte, Existenz des Gleichgewichts, eigene Aussage ohne `ThresholdLaw`. Deshalb nicht in `FatalTheorem` hineinnehmen.

## 5. Rechnungen

- `identities_deaths.py`: Verschiebung, Umskalierung und Zustand ohne Infektion exakt; Kontrolle (Zustrom nicht angepasst) schlägt wie gewünscht fehl.
- `simulate_deaths.py`, Seeds 1 bis 3: 215 zufällige Netze mit 1 bis 3 Städten, jede Stadt mit (A), (B) oder (C), dazu geimpfte Neugeborene, in 79 Netzen auch fester Druck von außen.
  Drei Starts je Netz, zwei davon mit z = 0, also unter z_m. **Kein Netz mit verschiedenen Enden.** R0 < 1: in keinem der 48 Netze Infektion am Ende; R0 > 1: in allen 88; mit Einschleppung: in allen 79.
  Das ist ein Hinweis, kein Beweis. Infizierte Zuziehende sind nur in den Formeln geprüft, nicht simuliert.

## 6. Schwächste Stellen

1. Alles hängt an [B], Abschnitte 5 bis 9. 2. Starts mit Z < 0: hier nur kurz begründet. 3. Abschnitt 4 ist nur skizziert; Gewichte und Aussage L mit h sind nicht Zeile für Zeile neu aufgeschrieben.
