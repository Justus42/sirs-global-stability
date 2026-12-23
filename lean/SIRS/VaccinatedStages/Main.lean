module

public import SIRS.VaccinatedStages.Dynamics
public import SIRS.VaccinatedStages.Fast
public import SIRS.VaccinatedStages.Lifelong
public import SIRS.VaccinatedStages.QuickFast
public import SIRS.VaccinatedStages.QuickSlow
public import SIRS.VaccinatedStages.Slow

@[expose] public section

/-!
# One city, two infectious stages and vaccination: the main theorem

`conjecture15` is the statement of `SIRS/VaccinatedStages/Statement.lean`.

`Rates.good` combines the cases.

* `δ = 0`: `Lifelong.lean`.
* `0 < δ`, `γ ≤ κ`: `Fast.lean` and `Slow.lean`.
* `0 < δ`, `κ < γ`: `QuickFast.lean` and `QuickSlow.lean`, for vaccination faster and slower than the
  average recovery, in the units of `Normal.lean`.

The rest of the file translates between a solution of the model and the ratios to the equilibrium
(`Params.rates`): deaths are added to the rates `κ`, `γ`, `ν`, and the time starts when the susceptible
fraction is below its value without infection.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages

/-- For `γ ≤ κ` one of the two cases applies. -/
theorem Rates.good_of_le {R : Rates} (hR : R.Valid) (hδ : 0 < R.δ) (hκ : R.γ ≤ R.κ) : R.Good := by
  by_cases h : (R.α + R.κ) * R.E ≤ R.ν * (R.E + R.Y)
      ∨ (R.γ - R.ν) * (R.α + R.κ - R.ν) ≤ R.δ * (R.κ - R.ν)
  · exact good_of_fast hR hδ hκ h
  · push Not at h
    obtain ⟨h1, h2⟩ := h
    have hE := hR.E_pos
    have hY := hR.Y_pos
    have hα := hR.α_pos
    -- `(α + κ) E = γ Y + κ E ≤ κ (E + Y)`, so `ν < κ`
    have h3 : R.ν < R.κ := by
      have h4 := mul_le_mul_of_nonneg_right hκ hY.le
      have h5 := hR.eq_Y
      exact lt_of_mul_lt_mul_right (by linarith : R.ν * (R.E + R.Y) < R.κ * (R.E + R.Y))
        (by positivity)
    have h4 : 0 < (R.γ - R.ν) * (R.α + R.κ - R.ν) :=
      (mul_pos hδ (sub_pos.2 h3)).trans h2
    exact good_of_slow hR hδ hκ (sub_pos.1 (pos_of_mul_pos_left h4 (by linarith))) h2

/-- `κ < γ`, by a change of units. -/
theorem Rates.good_of_lt {R : Rates} (hR : R.Valid) (hδ : 0 < R.δ) (hκ : R.κ < R.γ) : R.Good := by
  have hE := hR.E_pos
  have hY := hR.Y_pos
  have hr := hR.r_pos
  have hN : 0 < R.E + R.Y := by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = (R.α + R.κ) * R.E / (R.E + R.Y) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcN : c * (R.E + R.Y) = (R.α + R.κ) * R.E := by rw [hc]; field_simp
  -- `(α + κ) E = γ Y + κ E > κ (E + Y)`
  have hκc : R.κ < c := by
    have h1 := mul_lt_mul_of_pos_right hκ hY
    have h2 := hR.eq_Y
    exact lt_of_mul_lt_mul_right (by linarith : R.κ * (R.E + R.Y) < c * (R.E + R.Y)) hN.le
  have h : (R.scale c (R.E + R.Y)).Normal := by
    refine ⟨hR.scale hc0 hN, div_pos hδ hc0, (div_lt_one hc0).2 hκc, ?_, ?_⟩
    · simp only [Rates.scale]; field_simp
    · simp only [Rates.scale]; field_simp; linarith
  refine Rates.Good.of_scale hR.X_pos hc0 hN ?_
  rcases le_or_gt 1 (R.scale c (R.E + R.Y)).ν with h1 | h1
  · exact Rates.good_of_quick_fast h h1
  · exact Rates.good_of_quick_slow h h1

/-- **`Good` holds for all rates with `Rates.Valid`.** -/
theorem Rates.good {R : Rates} (hR : R.Valid) : R.Good := by
  rcases hR.δ_nonneg.eq_or_lt with hδ | hδ
  · exact Rates.good_of_lifelong hR hδ.symm
  · rcases le_or_gt R.γ R.κ with hκ | hκ
    · exact Rates.good_of_le hR hδ hκ
    · exact Rates.good_of_lt hR hδ hκ

variable {P : Params}

/-! ### The equilibrium -/

/-- Infections per unit of time caused by an equilibrium with one person in the first stage. -/
noncomputable def Params.force (P : Params) : ℝ := P.βA + P.βI * (P.α / (P.γ + P.μ))

/-- Susceptible fraction at the equilibrium with infection. -/
noncomputable def Params.X (P : Params) : ℝ := (P.α + P.κ + P.μ) / P.force

/-- Fraction in the first stage at the equilibrium with infection. -/
noncomputable def Params.E (P : Params) : ℝ :=
  (P.δ + P.μ + P.ν) * (P.x₀ - P.X)
    / (P.δ * (1 + P.α / (P.γ + P.μ)) + (P.α + P.κ + P.μ))

/-- Fraction in the second stage at the equilibrium with infection. -/
noncomputable def Params.Y (P : Params) : ℝ := P.α / (P.γ + P.μ) * P.E

/-- The equilibrium with infection. -/
noncomputable def Params.endemic (P : Params) : State := (P.E, P.Y, 1 - P.X - P.E - P.Y)

/-- The rates with deaths added, together with the equilibrium. -/
noncomputable def Params.rates (P : Params) : Rates where
  α := P.α
  κ := P.κ + P.μ
  γ := P.γ + P.μ
  ν := P.ν + P.μ
  δ := P.δ
  X₀ := P.x₀
  X := P.X
  E := P.E
  Y := P.Y
  q := P.βI * (P.α / (P.γ + P.μ)) / P.force

section

variable (hP : P.Valid) (hR : 1 < P.R0)

include hP hR

theorem x₀_eq : (P.δ + P.μ + P.ν) * P.x₀ = P.δ + P.μ := by
  have := hP.A_pos (hP.inflow_pos hR)
  rw [Params.x₀]; field_simp

theorem force_pos : 0 < P.force := by
  have hg := hP.γμ_pos
  have hr := hP.r_pos
  have h0 : 0 ≤ P.force := add_nonneg hP.βA_nonneg
    (mul_nonneg hP.βI_nonneg (div_nonneg hP.α_pos.le hg.le))
  refine lt_of_le_of_ne h0 fun h => ?_
  have h1 : P.R0 = P.x₀ * P.force / (P.α + P.κ + P.μ) := by
    rw [Params.R0, Params.force]; field_simp
  rw [h1, ← h] at hR
  norm_num at hR

theorem X_lt : P.X < P.x₀ := by
  have hg := hP.γμ_pos
  have hr := hP.r_pos
  have h1 : P.R0 = P.x₀ * P.force / (P.α + P.κ + P.μ) := by
    rw [Params.R0, Params.force]; field_simp
  rw [h1, one_lt_div hr] at hR
  rwa [Params.X, div_lt_iff₀ (force_pos hP (by rwa [h1, one_lt_div hr]))]

theorem rates_valid : P.rates.Valid := by
  have hg := hP.γμ_pos
  have hr := hP.r_pos
  have hA := hP.A_pos (hP.inflow_pos hR)
  have hα := hP.α_pos
  have hδ := hP.δ_nonneg
  have hf := force_pos hP hR
  have hX := X_lt hP hR
  have hE : 0 < P.E := by
    have := sub_pos.2 hX
    unfold Params.E
    positivity
  have hq := mul_nonneg hP.βI_nonneg (div_pos hα hg).le
  refine ⟨hα, hg, add_nonneg hP.κ_nonneg hP.μ_nonneg,
    add_nonneg hP.ν_nonneg hP.μ_nonneg, hδ, by simp only [Params.rates]; linarith,
    div_pos hr hf, hE, mul_pos (div_pos hα hg) hE, div_nonneg hq hf.le, ?_, ?_, ?_⟩
  · refine (div_le_one hf).2 ?_
    unfold Params.force
    linarith [hP.βA_nonneg]
  · simp only [Params.rates, Params.Y]
    field_simp
  · have h1 : P.E * (P.δ * (1 + P.α / (P.γ + P.μ)) + (P.α + P.κ + P.μ))
        = (P.δ + P.μ + P.ν) * (P.x₀ - P.X) := by
      unfold Params.E
      field_simp
    simp only [Params.rates, Params.Y]
    linear_combination -h1

/-- New infections in terms of the ratios to the equilibrium. -/
theorem newInfections_eq (s : State) : P.newInfections s
    = (P.α + P.κ + P.μ) * P.E * P.rates.inc (s.x / P.X) (s.a / P.E) (s.y / P.Y) := by
  have hV := rates_valid hP hR
  have hX : 0 < P.X := hV.X_pos
  have hE : 0 < P.E := hV.E_pos
  have hY : 0 < P.Y := hV.Y_pos
  have hf := force_pos hP hR
  have hg := hP.γμ_pos
  have h1 : P.X * P.force = P.α + P.κ + P.μ := by unfold Params.X; field_simp
  have h2 : 1 - P.rates.q = P.βA / P.force := by
    simp only [Params.rates]
    rw [eq_div_iff hf.ne', sub_mul, div_mul_cancel₀ _ hf.ne']
    unfold Params.force
    ring
  have h3 : P.rates.q = P.βI * (P.α / (P.γ + P.μ)) / P.force := rfl
  have h4 : P.Y = P.α / (P.γ + P.μ) * P.E := rfl
  have hα := hP.α_pos
  rw [Rates.inc, h2, h3, ← h1, h4, Params.newInfections]
  field_simp

omit hP hR in
theorem endemic_x : P.endemic.x = P.X := by
  simp only [Params.endemic, State.x, State.a, State.y, State.z]; ring

theorem field_endemic : P.field P.endemic = 0 := by
  have hV := rates_valid hP hR
  have hX : 0 < P.X := hV.X_pos
  have hE : 0 < P.E := hV.E_pos
  have hY : 0 < P.Y := hV.Y_pos
  have h1 : P.newInfections P.endemic = (P.α + P.κ + P.μ) * P.E := by
    rw [newInfections_eq hP hR, endemic_x]
    change _ * P.rates.inc _ (P.E / P.E) (P.Y / P.Y) = _
    rw [div_self hX.ne', div_self hE.ne', div_self hY.ne', Rates.inc]
    ring
  have h2 : P.α * P.E = (P.γ + P.μ) * P.Y := hV.eq_Y
  have h3 : (P.ν + P.μ + P.δ) * (P.x₀ - P.X)
      = P.δ * (P.E + P.Y) + (P.α + (P.κ + P.μ)) * P.E := hV.balance
  have h4 := x₀_eq hP hR
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change P.newInfections P.endemic - (P.α + P.κ + P.μ) * P.E = 0
    rw [h1, sub_self]
  · change P.α * P.E - (P.γ + P.μ) * P.Y = 0
    rw [h2, sub_self]
  · change P.κ * P.E + P.γ * P.Y + P.ν * P.endemic.x - (P.δ + P.μ) * (1 - P.X - P.E - P.Y) = 0
    rw [endemic_x]
    linear_combination h4 - h3 - h2

theorem endemic_admissible : P.endemic ∈ admissible := by
  have hV := rates_valid hP hR
  have hX : 0 < P.X := hV.X_pos
  have hE : 0 < P.E := hV.E_pos
  have hY : 0 < P.Y := hV.Y_pos
  refine ⟨by rw [endemic_x]; exact hX.le, hE.le, hY.le, ?_⟩
  have h1 : P.κ * P.E + P.γ * P.Y + P.ν * P.endemic.x - (P.δ + P.μ) * P.endemic.z = 0 :=
    congrArg (fun s : State => s.2.2) (field_endemic hP hR)
  rw [endemic_x] at h1
  have h2 : 0 ≤ P.κ * P.E + P.γ * P.Y + P.ν * P.X := by
    have := hP.κ_nonneg; have := hP.γ_nonneg; have := hP.ν_nonneg
    positivity
  have h3 := hP.inflow_pos hR
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (P.δ + P.μ) * P.endemic.z) h3

/-! ### Solutions in terms of the ratios -/

theorem traj {u : ℝ → State} (hu : Solves P.field u) (h0 : u 0 ∈ admissible)
    (hx : (u 0).x < P.x₀) (hpos : ∀ t, 0 ≤ t → 0 < (u t).x ∧ 0 < (u t).a ∧ 0 < (u t).y) :
    P.rates.Traj (fun t => (u t).x / P.X) (fun t => (u t).a / P.E) fun t => (u t).y / P.Y := by
  have hV := rates_valid hP hR
  have hX : 0 < P.X := hV.X_pos
  have hE : 0 < P.E := hV.E_pos
  have hY : 0 < P.Y := hV.Y_pos
  have h2 : P.α * P.E = (P.γ + P.μ) * P.Y := hV.eq_Y
  have h3 : (P.ν + P.μ + P.δ) * (P.x₀ - P.X)
      = P.δ * (P.E + P.Y) + (P.α + (P.κ + P.μ)) * P.E := hV.balance
  have h4 := x₀_eq hP hR
  refine ⟨fun t ht => ((hasDeriv_x hu ht).div_const P.X).congr_deriv ?_,
    fun t ht => ((hasDeriv_a hu ht).div_const P.E).congr_deriv ?_,
    fun t ht => ((hasDeriv_y hu ht).div_const P.Y).congr_deriv ?_, fun t ht => ?_⟩
  · rw [Rates.ds, newInfections_eq hP hR]
    generalize P.rates.inc _ _ _ = i
    simp only [Params.rates]
    field_simp
    linear_combination h3 - h4
  · rw [Rates.de, newInfections_eq hP hR]
    generalize P.rates.inc _ _ _ = i
    simp only [Params.rates]
    field_simp
    ring
  · simp only [Rates.dv, Params.rates]
    field_simp
    linear_combination (u t).a * h2
  · obtain ⟨hx1, ha1, hy1⟩ := hpos t ht
    have e1 : P.X * ((u t).x / P.X) = (u t).x := by field_simp
    have e2 : P.E * ((u t).a / P.E) = (u t).a := by field_simp
    have e3 : P.Y * ((u t).y / P.Y) = (u t).y := by field_simp
    refine ⟨div_pos hx1 hX, div_pos ha1 hE, div_pos hy1 hY, ?_, ?_⟩
    · simp only [Params.rates]
      rw [e1, e2, e3]
      have h5 : (u t).x + ((u t).a + (u t).y) ≤ 1 := by
        have h6 := (mem_admissible hP hu h0 ht).2.2.2
        have h7 : (u t).x = 1 - (u t).a - (u t).y - (u t).z := rfl
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hP.δ_nonneg
      linarith [hP.μ_nonneg]
    · simp only [Params.rates]
      rw [e1]
      exact x_lt_of_lt hP hu h0 (hP.inflow_pos hR) le_rfl hx ht

omit hP hR in
theorem Solves.shift {u : ℝ → State} (hu : Solves P.field u) {t₀ : ℝ} (h0 : 0 ≤ t₀) :
    Solves P.field fun t => u (t₀ + t) := fun t ht => by
  have h1 : HasDerivWithinAt (fun t => t₀ + t) 1 (Ici 0) t :=
    ((hasDerivAt_id t).const_add t₀).hasDerivWithinAt
  simpa [Function.comp_def] using
    (hu _ (add_nonneg h0 ht)).scomp t h1 fun x (hx : 0 ≤ x) => add_nonneg h0 hx

theorem tendsto_endemic {u : ℝ → State} (hu : Solves P.field u) (h0 : u 0 ∈ admissible)
    (hI : u 0 ∈ P.infected) : Tendsto u atTop (𝓝 P.endemic) := by
  have hV := rates_valid hP hR
  have hX : 0 < P.X := hV.X_pos
  have hE : 0 < P.E := hV.E_pos
  have hY : 0 < P.Y := hV.Y_pos
  obtain ⟨T, hT, hx⟩ := exists_x_lt hP hu h0 hI hR
  have hT' := traj hP hR (Solves.shift hu hT.le)
    (by simpa using mem_admissible hP hu h0 hT.le) (by simpa using hx) fun t ht =>
      ⟨x_pos hP hu h0 (hP.inflow_pos hR) (by linarith),
        infected_pos hP hu h0 (hP.inflow_pos hR) hI (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := (Rates.good hV).tendsto hV hT'
  have hx1 : Tendsto (fun t => (u (T + t)).x) atTop (𝓝 P.X) := by
    simpa [hX.ne'] using h1.mul_const P.X
  have ha1 : Tendsto (fun t => (u (T + t)).a) atTop (𝓝 P.E) := by
    simpa [hE.ne'] using h2.mul_const P.E
  have hy1 : Tendsto (fun t => (u (T + t)).y) atTop (𝓝 P.Y) := by
    simpa [hY.ne'] using h3.mul_const P.Y
  have hz1 : Tendsto (fun t => (u (T + t)).z) atTop (𝓝 (1 - P.X - P.E - P.Y)) := by
    refine (((hx1.const_sub 1).sub ha1).sub hy1).congr fun t => ?_
    simp only [State.x]; ring
  have key : Tendsto (fun t => u (T + t)) atTop (𝓝 P.endemic) :=
    ha1.prodMk_nhds (hy1.prodMk_nhds hz1)
  refine (key.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).congr fun t => ?_
  simp

theorem stableIn_endemic : StableIn P.field admissible P.endemic := by
  have hV := rates_valid hP hR
  have hX : 0 < P.X := hV.X_pos
  have hE : 0 < P.E := hV.E_pos
  have hY : 0 < P.Y := hV.Y_pos
  have hXlt := X_lt hP hR
  -- the ratios are small if the state is close to the equilibrium, and conversely
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M, M = P.X + P.E + P.Y := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨η, hη, h1⟩ := (Rates.good hV).stable hV (div_pos hε (by positivity : 0 < 2 * M))
  have hcx : Continuous State.x := (fractions.smooth 0).continuous
  have hca : Continuous State.a := (fractions.smooth 1).continuous
  have hcy : Continuous State.y := (fractions.smooth 2).continuous
  have hx' : P.endemic.x = P.X := endemic_x
  have hnear : ∀ᶠ s in 𝓝 P.endemic, (0 < s.x ∧ 0 < s.a ∧ 0 < s.y ∧ s.x < P.x₀) ∧
      |s.x / P.X - 1| < η ∧ |s.a / P.E - 1| < η ∧ |s.y / P.Y - 1| < η := by
    have gx := (hcx.tendsto P.endemic)
    have ga := (hca.tendsto P.endemic)
    have gy := (hcy.tendsto P.endemic)
    rw [hx'] at gx
    change Tendsto _ _ (𝓝 P.E) at ga
    change Tendsto _ _ (𝓝 P.Y) at gy
    have small : ∀ {f : State → ℝ} {l : ℝ}, 0 < l → Tendsto f (𝓝 P.endemic) (𝓝 l) →
        ∀ᶠ s in 𝓝 P.endemic, |f s / l - 1| < η := fun {f l} hl hf => by
      have h2 : Tendsto (fun s => |f s / l - 1|) (𝓝 P.endemic) (𝓝 0) := by
        simpa [hl.ne'] using ((hf.div_const l).sub_const 1).abs
      exact h2.eventually_lt_const hη
    filter_upwards [gx.eventually_const_lt hX, ga.eventually_const_lt hE,
      gy.eventually_const_lt hY, gx.eventually_lt_const hXlt, small hX gx, small hE ga,
      small hY gy] with s a1 a2 a3 a4 a5 a6 a7
    exact ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨r, hr, fun u hu h0 hd t ht => ?_⟩
  obtain ⟨⟨p1, p2, p3, p4⟩, q1, q2, q3⟩ := hball hd
  have hpos : ∀ t, 0 ≤ t → 0 < (u t).x ∧ 0 < (u t).a ∧ 0 < (u t).y := fun t ht => by
    refine ⟨?_, a_pos_of_pos hP hu h0 p2 ht, y_pos_of_pos hP hu h0 p3 ht⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact p1
    · exact x_pos hP hu h0 (hP.inflow_pos hR) ht
  obtain ⟨b1, b2, b3⟩ := h1 _ _ _ (traj hP hR hu h0 p4 hpos) q1 q2 q3 t ht
  have conv : ∀ {f l : ℝ}, 0 < l → |f / l - 1| < ε / (2 * M) → |f - l| < ε / (2 * M) * l :=
    fun {f l} hl h => by
      have h2 : f - l = (f / l - 1) * l := by field_simp
      rw [h2, abs_mul, abs_of_pos hl]
      exact mul_lt_mul_of_pos_right h hl
  have c1 := conv hX b1
  have c2 := conv hE b2
  have c3 := conv hY b3
  have hsum : ε / (2 * M) * P.X + ε / (2 * M) * P.E + ε / (2 * M) * P.Y = ε / 2 := by
    rw [← mul_add, ← mul_add, ← hM]; field_simp
  have k : 0 < ε / (2 * M) := by positivity
  have k1 := mul_pos k hX
  have k2 := mul_pos k hE
  have k3 := mul_pos k hY
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(u t).a - P.E| < ε ∧ |(u t).y - P.Y| < ε ∧ |(u t).z - (1 - P.X - P.E - P.Y)| < ε
  refine ⟨by linarith, by linarith, ?_⟩
  have hz : (u t).z - (1 - P.X - P.E - P.Y)
      = -(((u t).x - P.X) + ((u t).a - P.E) + ((u t).y - P.Y)) := by
    simp only [State.x]; ring
  rw [hz, abs_neg]
  have := abs_add_three ((u t).x - P.X) ((u t).a - P.E) ((u t).y - P.Y)
  linarith

theorem endemicGloballyStable : P.EndemicGloballyStable := by
  have hE : 0 < P.E := (rates_valid hP hR).E_pos
  refine ⟨P.endemic, endemic_admissible hP hR, Or.inl hE.ne', field_endemic hP hR,
    fun e h1 h2 h3 => ?_, stableIn_endemic hP hR, fun u => tendsto_endemic hP hR⟩
  exact tendsto_nhds_unique tendsto_const_nhds
    (tendsto_endemic hP hR (solves_const h3) h1 h2)

end

/-- **The main theorem**: Conjecture 15 of arXiv 2109.05122 for `0 < α`, `0 < γ + μ` and all
other rates `≥ 0`. -/
theorem conjecture15 : Conjecture15 := fun P hP => ⟨P.hasSolutions hP, endemicGloballyStable hP⟩

end SIRS.VaccinatedStages
