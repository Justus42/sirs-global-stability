module

public import SIRS.VaccinatedNetwork.Extinction

@[expose] public section

/-!
# Lagging averages as additional variables, and a uniform lower bound for the susceptible

* `Params.Basic.exists_x_lower`: there is `ξ > 0` such that from time `1` on every solution with an admissible
  start satisfies `ξ ≤ x i` in every city. The bound does not depend on the start.
* `Clock`: two additional variables per city, `t₁ i` and `t₂ i`, which follow `1 + σ i * (x i / x* i - 1)` with
  the rates `p₁ i < p₂ i`. For `σ i = 1` they are lagging averages of `x i / x* i`, for `σ i = 0` they just tend
  to `1`. `Clock.exists_solution` adds them to a given solution of the model, with the start `1`.
* `Clock.region`: the states where the functions of the cities make sense. `Clock.stays`: solutions stay there.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible fractions adm_eq)

variable {ι : Type*} [Fintype ι] {P : Params ι}

omit [Fintype ι] in
/-- A solution that starts later is a solution. -/
theorem solves_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {u : ℝ → E}
    (hu : Solves F u) {T : ℝ} (hT : 0 ≤ T) : Solves F fun τ => u (T + τ) := fun t ht => by
  have h1 : HasDerivWithinAt (fun τ : ℝ => T + τ) 1 (Ici 0) t :=
    (hasDerivWithinAt_id t _).const_add T
  have h2 := (hu (T + t) (add_nonneg hT ht)).scomp t h1 fun τ hτ => add_nonneg hT hτ
  rwa [one_smul] at h2

/-! ### A uniform lower bound for the susceptible -/

namespace Params.Basic

variable (hP : P.Basic)

include hP

/-- At every positive time there are susceptible people in every city. -/
theorem x_pos {u : ℝ → State ι} (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) {t : ℝ} (ht : 0 < t)
    (i : ι) : 0 < (u t).x i := by
  have hadm : ∀ t, 0 ≤ t → u t ∈ (fractions ι).adm := fun t ht => by
    rw [adm_eq]; exact hP.stays_admissible hu h0 ht
  have hs := hP.stays_admissible hu h0 ht.le
  refine (hs i).1.lt_of_ne' fun hi => ?_
  have h1 : -(P.toParams.da (u t) i + P.toParams.dy (u t) i + P.dz (u t) i) = 0 :=
    Fractions.dq_eq_zero (C := fractions ι) (k := (i, 0)) hu hadm ht hi
  rw [P.dx_eq, hi, zero_mul, mul_zero, sub_zero, sub_zero, sub_zero, mul_one] at h1
  have h2 := mul_nonneg (hP.δ_nonneg i) (hs i).2.2.2
  have h3 := hP.μ_nonneg i
  have h4 : (u t).z i = 0 :=
    (mul_eq_zero.1 (by linarith : P.δ i * (u t).z i = 0)).resolve_left
      (by linarith [hP.δμ_pos i] : 0 < P.δ i).ne'
  have hμ : P.μ i = 0 := by linarith
  have h5 : P.dz (u t) i = 0 := Fractions.dq_eq_zero (C := fractions ι) (k := (i, 3)) hu hadm ht h4
  have hγ : 0 < P.γ i := by linarith [hP.γμ_pos i]
  simp only [Params.dz, h4, mul_zero, sub_zero] at h5
  have k2 := mul_nonneg (hP.κ_nonneg i) (hs i).2.1
  have k3 := mul_nonneg hγ.le (hs i).2.2.1
  have k4 := mul_nonneg (hP.ν_nonneg i) (hs i).1
  have h6 : (u t).y i = 0 :=
    (mul_eq_zero.1 (by linarith : P.γ i * (u t).y i = 0)).resolve_left hγ.ne'
  have h7 : P.toParams.dy (u t) i = 0 :=
    Fractions.dq_eq_zero (C := fractions ι) (k := (i, 2)) hu hadm ht h6
  simp only [TwoStage.Params.dy, h6, mul_zero, sub_zero] at h7
  have h8 := (mul_eq_zero.1 h7).resolve_left (hP.α_pos i).ne'
  have h9 := (u t).sum_eq_one i
  rw [hi, h4, h6, h8] at h9
  norm_num at h9

/-- **A lower bound for the susceptible** from time `1` on, the same for all solutions. -/
theorem exists_x_lower : ∃ ξ > 0, ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι →
    ∀ t, 1 ≤ t → ∀ i, ξ ≤ (u t).x i := by
  choose! U hU0 hU hUadm hUniq using hP.hasSolutions
  -- the state at time `1` depends continuously on the start
  obtain ⟨K, hK⟩ := (P.contDiff_field.locallyLipschitz.locallyLipschitzOn (s := admissible ι))
    |>.exists_lipschitzOnWith_of_compact Latency.isCompact_admissible
  have hcont : ContinuousOn (fun s => U s 1) (admissible ι) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (Real.exp (K * (1 - 0))))
      fun s hs s' hs' => ?_).continuousOn
    have h1 : ∀ s ∈ admissible ι, ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt (U s) (P.field (U s t)) (Ici t) t := fun s hs t ht =>
      (hU s hs t ht.1).mono (Ici_subset_Ici.2 ht.1)
    have h2 := dist_le_of_trajectories_ODE_of_mem (v := fun _ => P.field) (s := fun _ => admissible ι)
      (K := K) (a := 0) (b := 1) (f := U s) (g := U s') (δ := dist s s') (fun _ _ => hK)
      ((hU s hs).continuousOn.mono Icc_subset_Ici_self) (h1 s hs) (fun t ht => hUadm s hs t ht.1)
      ((hU s' hs').continuousOn.mono Icc_subset_Ici_self) (h1 s' hs') (fun t ht => hUadm s' hs' t ht.1)
      (by rw [hU0 s hs, hU0 s' hs']) 1 ⟨zero_le_one, le_rfl⟩
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    exact h2
  -- the minimum over all starts
  have key : ∀ i, ∃ ξ > 0, ∀ s ∈ admissible ι, ξ ≤ (U s 1).x i := fun i => by
    rcases (admissible ι).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun s hs => by simp [h] at hs⟩
    · obtain ⟨m, hm, hmin⟩ := Latency.isCompact_admissible.exists_isMinOn h
        ((Latency.State.continuous_x i).comp_continuousOn hcont)
      have h3 : 0 < (U m 1).x i :=
        hP.x_pos (hU m hm) (by rw [hU0 m hm]; exact hm) one_pos i
      exact ⟨_, h3, fun s hs => hmin hs⟩
  choose ξ hξ hle using key
  obtain ⟨ξ₀, h₀, hξ₀⟩ : ∃ ξ₀ > 0, ∀ i, ξ₀ ≤ ξ i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min ξ
      exact ⟨ξ j, hξ j, hj⟩
  refine ⟨ξ₀, h₀, fun u hu h0 t ht i => ?_⟩
  have ht' : 0 ≤ t - 1 := by linarith
  have h1 := hP.stays_admissible hu h0 ht'
  have h2 : Solves P.field fun τ => u (t - 1 + τ) := solves_translate hu ht'
  have h3 := hUniq _ h1 _ (by simp) h2 1 zero_le_one
  have h4 := hle i _ h1
  rw [← h3] at h4
  refine (hξ₀ i).trans (h4.trans (le_of_eq ?_))
  simp

end Params.Basic

/-! ### The additional variables -/

/-- A state of the model together with the two additional variables of every city. -/
abbrev Ext (ι : Type*) := State ι × (ι → ℝ) × (ι → ℝ)

/-- The rates of the additional variables, and the bounds `ρ i` for `x i / x* i`. -/
structure Clock (ι : Type*) where
  p₁ : ι → ℝ
  p₂ : ι → ℝ
  σ : ι → ℝ
  ρ : ι → ℝ

namespace Clock

structure Valid (K : Clock ι) : Prop where
  p₁_pos : ∀ i, 0 < K.p₁ i
  p_lt : ∀ i, K.p₁ i < K.p₂ i
  σ_nonneg : ∀ i, 0 ≤ K.σ i
  σ_le_one : ∀ i, K.σ i ≤ 1
  ρ_gt : ∀ i, 1 < K.ρ i

/-- What the additional variables of city `i` follow. -/
noncomputable def input (K : Clock ι) (e s : State ι) (i : ι) : ℝ := 1 + K.σ i * (s.x i / e.x i - 1)

/-- The model with the additional variables. -/
noncomputable def field (K : Clock ι) (P : Params ι) (e : State ι) (q : Ext ι) : Ext ι :=
  (P.field q.1, fun i => K.p₁ i * (K.input e q.1 i - q.2.1 i),
    fun i => K.p₂ i * (K.input e q.1 i - q.2.2 i))

/-- The combination of the two variables that follows the first one. -/
noncomputable def mean (K : Clock ι) (i : ι) (t₁ t₂ : ℝ) : ℝ :=
  (K.p₂ i * t₁ - K.p₁ i * t₂) / (K.p₂ i - K.p₁ i)

/-- The equilibrium of the enlarged model. -/
def rest (e : State ι) : Ext ι := (e, 1, 1)

/-- The states where the functions of the cities make sense. -/
def region (K : Clock ι) (P : Params ι) (e : State ι) (ξ : ℝ) : Set (Ext ι) :=
  {q | q.1 ∈ P.domain ∧ ∀ i, ξ ≤ q.1.x i ∧ q.1.x i ≤ K.ρ i * e.x i ∧ 0 < q.2.1 i ∧ q.2.1 i < K.ρ i ∧
    0 < q.2.2 i ∧ q.2.2 i < K.ρ i ∧ 0 < K.mean i (q.2.1 i) (q.2.2 i)}

/-- The linear equation `g' = p * (f - g)`. -/
theorem exists_lag_solution {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (p : ℝ) :
    ∃ g : ℝ → ℝ, g 0 = 1 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt g (p * (f t - g t)) (Ici 0) t := by
  have hF : Continuous fun t => f (max t 0) :=
    hf.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right _ _
  have hG : Continuous fun τ => Real.exp (p * τ) * (p * f (max τ 0)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_const.mul hF)
  refine ⟨fun t => Real.exp (-(p * t)) * (1 + ∫ τ in (0 : ℝ)..t, Real.exp (p * τ) * (p * f (max τ 0))),
    by simp, fun t ht => ?_⟩
  have h1 := (hG.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add 1
  have h2 : HasDerivAt (fun t => Real.exp (-(p * t))) (Real.exp (-(p * t)) * -p) t := by
    simpa using (((hasDerivAt_id t).const_mul p).neg).exp
  refine ((h2.mul h1).congr_deriv ?_).hasDerivWithinAt
  have h3 : Real.exp (-(p * t)) * Real.exp (p * t) = 1 := by rw [← Real.exp_add]; simp
  rw [max_eq_left ht]
  linear_combination p * f t * h3

variable {K : Clock ι} {e : State ι}

/-- The additional variables for a given solution of the model. -/
theorem exists_solution (K : Clock ι) (P : Params ι) (e : State ι) {u : ℝ → State ι}
    (hu : Solves P.field u) :
    ∃ v : ℝ → Ext ι, Solves (K.field P e) v ∧ (∀ t, (v t).1 = u t) ∧ (v 0).2 = (1, 1) := by
  have hf : ∀ i, ContinuousOn (fun t => K.input e (u t) i) (Ici 0) := fun i =>
    continuousOn_const.add (continuousOn_const.mul
      ((((Latency.State.continuous_x i).comp_continuousOn hu.continuousOn).div_const _).sub
        continuousOn_const))
  choose g₁ h₁ d₁ using fun i => exists_lag_solution (hf i) (K.p₁ i)
  choose g₂ h₂ d₂ using fun i => exists_lag_solution (hf i) (K.p₂ i)
  refine ⟨fun t => (u t, fun i => g₁ i t, fun i => g₂ i t), fun t ht => ?_, fun t => rfl,
    Prod.ext (funext h₁) (funext h₂)⟩
  exact (hu t ht).prodMk ((hasDerivWithinAt_pi.2 fun i => d₁ i t ht).prodMk
    (hasDerivWithinAt_pi.2 fun i => d₂ i t ht))

section Along

variable {v : ℝ → Ext ι} (hv : Solves (K.field P e) v) {t : ℝ} (ht : 0 ≤ t)

include hv ht

theorem hasDeriv_state : HasDerivWithinAt (fun τ => (v τ).1) (P.field (v t).1) (Ici 0) t :=
  (hv t ht).fst

theorem hasDeriv₁ (i : ι) : HasDerivWithinAt (fun τ => (v τ).2.1 i)
    (K.p₁ i * (K.input e (v t).1 i - (v t).2.1 i)) (Ici 0) t :=
  hasDerivWithinAt_pi.1 (hv t ht).snd.fst i

theorem hasDeriv₂ (i : ι) : HasDerivWithinAt (fun τ => (v τ).2.2 i)
    (K.p₂ i * (K.input e (v t).1 i - (v t).2.2 i)) (Ici 0) t :=
  hasDerivWithinAt_pi.1 (hv t ht).snd.snd i

end Along

/-- **Bounds for the additional variables**, if `x i` stays between two bounds. -/
theorem bounds (hK : K.Valid) {v : ℝ → Ext ι} (hv : Solves (K.field P e) v)
    {l b : ℝ} {i : ι} (hl : l < 1) (hb : 1 < b)
    (hx : ∀ t, 0 ≤ t → l ≤ (v t).1.x i / e.x i ∧ (v t).1.x i / e.x i ≤ b)
    (h1 : l < (v 0).2.1 i ∧ (v 0).2.1 i < b) (h2 : l < (v 0).2.2 i ∧ (v 0).2.2 i < b)
    (h3 : l < K.mean i ((v 0).2.1 i) ((v 0).2.2 i)) {t : ℝ} (ht : 0 ≤ t) :
    (l < (v t).2.1 i ∧ (v t).2.1 i < b) ∧ (l < (v t).2.2 i ∧ (v t).2.2 i < b) ∧
      l < K.mean i ((v t).2.1 i) ((v t).2.2 i) := by
  have hσ0 := hK.σ_nonneg i
  have hσ1 := hK.σ_le_one i
  have hp₁ := hK.p₁_pos i
  have hp := hK.p_lt i
  have hp₂ := hp₁.trans hp
  have hin : ∀ t, 0 ≤ t → l ≤ K.input e (v t).1 i ∧ K.input e (v t).1 i ≤ b := fun t ht => by
    obtain ⟨k1, k2⟩ := hx t ht
    unfold input
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left k1 hσ0, mul_nonneg (sub_nonneg.2 hσ1) (sub_nonneg.2 hl.le)]
    · nlinarith [mul_le_mul_of_nonneg_left k2 hσ0, mul_nonneg (sub_nonneg.2 hσ1) (sub_nonneg.2 hb.le)]
  have low : ∀ {f : ℝ → ℝ} {p : ℝ}, 0 < p → (∀ t, 0 ≤ t →
      HasDerivWithinAt f (p * (K.input e (v t).1 i - f t)) (Ici 0) t) → l < f 0 →
      ∀ t, 0 ≤ t → l < f t := fun {f p} hp' hf h0 t ht => by
    refine sub_pos.1 (VaccinatedStages.pos_of_deriv_ge (c := p) (fun t ht => (hf t ht).sub_const l)
      (fun t ht => ?_) (sub_pos.2 h0) ht)
    have := mul_le_mul_of_nonneg_left (hin t ht).1 hp'.le
    linarith
  have upp : ∀ {f : ℝ → ℝ} {p : ℝ}, 0 < p → (∀ t, 0 ≤ t →
      HasDerivWithinAt f (p * (K.input e (v t).1 i - f t)) (Ici 0) t) → f 0 < b →
      ∀ t, 0 ≤ t → f t < b := fun {f p} hp' hf h0 t ht => by
    refine sub_pos.1 (VaccinatedStages.pos_of_deriv_ge (c := p) (fun t ht => (hf t ht).const_sub b)
      (fun t ht => ?_) (sub_pos.2 h0) ht)
    have := mul_le_mul_of_nonneg_left (hin t ht).2 hp'.le
    linarith
  have d1 := fun t (ht : 0 ≤ t) => hasDeriv₁ hv ht i
  have d2 := fun t (ht : 0 ≤ t) => hasDeriv₂ hv ht i
  have l1 := low hp₁ d1 h1.1
  refine ⟨⟨l1 t ht, upp hp₁ d1 h1.2 t ht⟩, ⟨low hp₂ d2 h2.1 t ht, upp hp₂ d2 h2.2 t ht⟩, ?_⟩
  refine sub_pos.1 (VaccinatedStages.pos_of_deriv_ge (c := K.p₂ i)
    (f := fun τ => K.mean i ((v τ).2.1 i) ((v τ).2.2 i) - l)
    (f' := fun t => K.p₂ i * ((v t).2.1 i - K.mean i ((v t).2.1 i) ((v t).2.2 i)))
    (fun t ht => ?_) (fun t ht => ?_) (sub_pos.2 h3) ht)
  · refine ((((d1 t ht).const_mul (K.p₂ i)).sub ((d2 t ht).const_mul (K.p₁ i))).div_const
      (K.p₂ i - K.p₁ i)).sub_const l |>.congr_deriv ?_
    have : K.p₂ i - K.p₁ i ≠ 0 := (sub_pos.2 hp).ne'
    unfold mean
    field_simp
    ring
  · have := mul_le_mul_of_nonneg_left (l1 t ht).le hp₂.le
    linarith

omit [Fintype ι] in
theorem mean_one (hK : K.Valid) (i : ι) : K.mean i 1 1 = 1 := by
  have : K.p₂ i - K.p₁ i ≠ 0 := (sub_pos.2 (hK.p_lt i)).ne'
  unfold mean
  field_simp

omit [Fintype ι] in
theorem continuous_mean (K : Clock ι) (i : ι) :
    Continuous fun q : Ext ι => K.mean i (q.2.1 i) (q.2.2 i) := by
  unfold mean; fun_prop

omit [Fintype ι] in
theorem continuous_x (i : ι) : Continuous fun q : Ext ι => q.1.x i :=
  (Latency.State.continuous_x i).comp continuous_fst

/-- The region is a neighbourhood of the equilibrium. -/
theorem region_mem_nhds (hK : K.Valid) (hd : e ∈ P.domain) {ξ : ℝ} (hξ : ∀ i, ξ < e.x i) :
    K.region P e ξ ∈ 𝓝 (rest e) := by
  have hc₁ : ∀ i, Continuous fun q : Ext ι => q.2.1 i := fun i => by fun_prop
  have hc₂ : ∀ i, Continuous fun q : Ext ι => q.2.2 i := fun i => by fun_prop
  have h1 : ∀ᶠ q in 𝓝 (rest e), q.1 ∈ P.domain :=
    continuous_fst.continuousAt.eventually (P.isOpen_domain.mem_nhds hd)
  have h2 : ∀ i, ∀ᶠ q in 𝓝 (rest e), ξ ≤ q.1.x i ∧ q.1.x i ≤ K.ρ i * e.x i ∧ 0 < q.2.1 i ∧
      q.2.1 i < K.ρ i ∧ 0 < q.2.2 i ∧ q.2.2 i < K.ρ i ∧ 0 < K.mean i (q.2.1 i) (q.2.2 i) := fun i => by
    have hρ := hK.ρ_gt i
    have low : ∀ {f : Ext ι → ℝ} {r : ℝ}, Continuous f → r < f (rest e) → ∀ᶠ q in 𝓝 (rest e), r < f q :=
      fun hf h => hf.continuousAt.eventually (lt_mem_nhds h)
    have upp : ∀ {f : Ext ι → ℝ} {r : ℝ}, Continuous f → f (rest e) < r → ∀ᶠ q in 𝓝 (rest e), f q < r :=
      fun hf h => hf.continuousAt.eventually (gt_mem_nhds h)
    have k1 := low (continuous_x i) (hξ i)
    have k2 := upp (continuous_x i) (show e.x i < K.ρ i * e.x i by nlinarith [(hd i).1])
    have k3 := low (hc₁ i) (show (0 : ℝ) < 1 from one_pos)
    have k4 := upp (hc₁ i) (show 1 < K.ρ i from hρ)
    have k5 := low (hc₂ i) (show (0 : ℝ) < 1 from one_pos)
    have k6 := upp (hc₂ i) (show 1 < K.ρ i from hρ)
    have k7 := low (K.continuous_mean i) (show 0 < K.mean i 1 1 by rw [mean_one hK]; exact one_pos)
    filter_upwards [k1, k2, k3, k4, k5, k6, k7] with q a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1.le, a2.le, a3, a4, a5, a6, a7⟩
  filter_upwards [h1, eventually_all.2 h2] with q a b
  exact ⟨a, b⟩

end Clock

end SIRS.VaccinatedNetwork
