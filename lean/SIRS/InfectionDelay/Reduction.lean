module

public import SIRS.InfectionDelay.Statement
public import SIRS.InfectionResponse.Controls

@[expose] public section

/-!
# The delay system is a case of the model with responses

Let `N = B / μ` be the size of the population. The fractions `I / N` and `R / N` are the two stages of protection of
`SIRS/InfectionAge/Statement.lean` with the rates `γ` and `δ`. A person infected at time `s` counts in `I (t - h)` if
`h ≤ t - s` and with the probability `exp (-(μ + γ) * (t - s - h))`. So the force of infection `I (t - h) / N` comes from an
infectivity that is zero up to the age `h` of the infection (`Params.age`), and the rate at which a susceptible person is
infected is `β * G (N * F)`, a response with slope `β * N` (`Params.response`).

* `exists_course`: the course of the model with responses gives a course of the delay system.
* `IsCourse.eqOn`: the delay system has at most one course, step by step on `[0, n * h]`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionDelay

open SIRS.AgeStructure SIRS.InfectionAge

namespace Params

/-- The size of the population. -/
noncomputable def size (P : Params) : ℝ := P.B / P.μ

/-- The rates of the two stages, and the infectivity that a fixed delay means. -/
noncomputable def age (P : Params) : InfectionAge.Params :=
  ⟨P.γ, P.δ, P.μ, fun a => if P.h ≤ a then Real.exp (P.μ * a) * Real.exp (-(P.μ + P.γ) * (a - P.h)) else 0⟩

/-- The rate at which a susceptible person is infected, if the fraction `x` of the population infects. -/
noncomputable def response (P : Params) (x : ℝ) : ℝ := P.β * P.G (P.size * x)

theorem kernel_age (P : Params) (a : ℝ) :
    P.age.kernel a = if P.h ≤ a then Real.exp (-(P.μ + P.γ) * (a - P.h)) else 0 := by
  unfold InfectionAge.Params.kernel age
  dsimp only
  split_ifs
  · rw [← mul_assoc, ← Real.exp_add]; simp
  · simp

variable {P : Params}

theorem Valid.size_pos (hP : P.Valid) : 0 < P.size := div_pos hP.B_pos hP.μ_pos

theorem Valid.G_nonneg (hP : P.Valid) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.G x := by
  have := hP.α_pos; unfold G; positivity

theorem Valid.G_le (hP : P.Valid) {x : ℝ} (hx : 0 ≤ x) : P.G x ≤ 1 / P.α := by
  have := hP.α_pos
  unfold G
  rw [div_le_div_iff₀ (by positivity) this]
  linarith

theorem Valid.age (hP : P.Valid) (hδ : 0 < P.δ) : P.age.Valid := by
  have hh := hP.h_pos
  refine ⟨hP.γ_pos, hδ, hP.μ_pos.le, ?_, fun a _ => ?_, Real.exp ((P.μ + P.γ) * P.h), fun a ha => ?_⟩
  · exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  · unfold Params.age; dsimp only; split_ifs <;> positivity
  · have h1 : Real.exp (-P.γ * a) ≤ P.age.stillProtected a := by
      refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg ha fun s _ => ?_)
      have : 0 < P.age.c := hP.γ_pos
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    unfold Params.age
    dsimp only
    split_ifs
    · rw [← Real.exp_add, ← Real.exp_add]
      exact le_of_eq (congrArg _ (by ring))
    · positivity

theorem Valid.R0_age (hP : P.Valid) : P.age.R0 = 1 / (P.μ + P.γ) := by
  have ha : 0 < P.μ + P.γ := add_pos hP.μ_pos hP.γ_pos
  have hh := hP.h_pos
  have h1 : P.age.kernel = (Ici P.h).indicator fun a => Real.exp (-(P.μ + P.γ) * (a - P.h)) := by
    funext a; rw [P.kernel_age]; rfl
  have h2 : Ici P.h ∩ Ioi 0 = Ici P.h := inter_eq_left.2 fun a (h : P.h ≤ a) => hh.trans_le h
  unfold InfectionAge.Params.R0
  rw [h1, setIntegral_indicator measurableSet_Ici, inter_comm, h2, integral_Ici_eq_integral_Ioi]
  have h3 : ∀ a, Real.exp (-(P.μ + P.γ) * (a - P.h)) = Real.exp ((P.μ + P.γ) * P.h) * Real.exp (-(P.μ + P.γ) * a) :=
    fun a => by rw [← Real.exp_add]; congr 1; ring
  simp only [h3]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(P.μ + P.γ) < 0), neg_div_neg_eq, ← mul_div_assoc,
    ← Real.exp_add]
  congr 1
  rw [show (P.μ + P.γ) * P.h + -(P.μ + P.γ) * P.h = 0 by ring, Real.exp_zero]

theorem Valid.response (hP : P.Valid) : InfectionResponse.IsResponse P.response (P.β * P.size) := by
  have hN := hP.size_pos
  have hα := hP.α_pos
  have hβ := hP.β_pos
  have h := (InfectionResponse.exampleResponses.2 (P.α * P.size) (mul_pos hα hN)).2.1
  have e : P.response = fun x => P.β * P.size * (x / (1 + P.α * P.size * x)) := by
    funext x; unfold Params.response G; rw [← mul_assoc P.α]; ring
  have hs : 0 < P.β * P.size := mul_pos hβ hN
  rw [e]
  refine ⟨by simp, fun x hx y hy hxy => mul_le_mul_of_nonneg_left (h.mono hx hy hxy) hs.le, fun x y hx hxy => ?_, hs, ?_⟩
  · have := mul_le_mul_of_nonneg_left (h.per_person x y hx hxy) hs.le
    simp only [mul_assoc] at this ⊢
    exact this
  · simpa using h.slope.const_mul (P.β * P.size)

end Params

/-! ## The start -/

variable {P : Params} {A : Start}

namespace Start

/-- `I₀`, continued by its values at `-h` and `0`. -/
noncomputable def past (P : Params) (A : Start) (θ : ℝ) : ℝ := A.I₀ (max (-P.h) (min 0 θ))

/-- The start in the model with responses. -/
noncomputable def age (P : Params) (A : Start) : InfectionAge.Start :=
  ⟨A.I₀ 0 / P.size, A.R₀ / P.size,
    fun t => A.past P (t - P.h) / P.size * Real.exp (-(P.μ + P.γ) * max (t - P.h) 0)⟩

theorem past_mem (hP : P.Valid) (θ : ℝ) : max (-P.h) (min 0 θ) ∈ Icc (-P.h) 0 :=
  ⟨le_max_left _ _, max_le (by linarith [hP.h_pos]) (min_le_left _ _)⟩

theorem past_eq {θ : ℝ} (hθ : θ ∈ Icc (-P.h) 0) : A.past P θ = A.I₀ θ := by
  unfold past; rw [min_eq_right hθ.2, max_eq_right hθ.1]

theorem past_of_nonneg (hP : P.Valid) {θ : ℝ} (hθ : 0 ≤ θ) : A.past P θ = A.I₀ 0 := by
  unfold past; rw [min_eq_left hθ, max_eq_right (by linarith [hP.h_pos])]

theorem Valid.past_continuous (hP : P.Valid) (hA : A.Valid P) : Continuous (A.past P) :=
  hA.I_continuous.comp_continuous (by fun_prop) (past_mem hP)

theorem Valid.past_nonneg (hP : P.Valid) (hA : A.Valid P) (θ : ℝ) : 0 ≤ A.past P θ := hA.I_nonneg _ (past_mem hP θ)

theorem Valid.age (hP : P.Valid) (hA : A.Valid P) : (A.age P).Valid := by
  have hN := hP.size_pos
  have ha : 0 < P.μ + P.γ := add_pos hP.μ_pos hP.γ_pos
  have hh := hP.h_pos
  have h0 : (0 : ℝ) ∈ Icc (-P.h) 0 := ⟨by linarith, le_rfl⟩
  have hc := hA.past_continuous hP
  have hF : Continuous (A.age P).F₀ := by
    unfold Start.age; dsimp only; fun_prop
  have hF0 : ∀ t, 0 ≤ (A.age P).F₀ t := fun t =>
    mul_nonneg (div_nonneg (hA.past_nonneg hP _) hN.le) (Real.exp_pos _).le
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.I_continuous
  have hC' : ∀ θ, A.past P θ ≤ C := fun θ => (le_abs_self _).trans (hC _ (past_mem hP θ))
  have hC0 : 0 ≤ C := (hA.past_nonneg hP 0).trans (hC' 0)
  -- an exponential bound for all `t`
  have hE : ∀ t, (A.age P).F₀ t ≤ C / P.size * Real.exp ((P.μ + P.γ) * P.h) * Real.exp (-(P.μ + P.γ) * t) := fun t => by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (div_le_div_of_nonneg_right (hC' _) hN.le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    nlinarith [le_max_left (t - P.h) 0]
  have hlim : Tendsto (fun t => C / P.size * Real.exp ((P.μ + P.γ) * P.h) * Real.exp (-(P.μ + P.γ) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => -(P.μ + P.γ) * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (C / P.size * Real.exp ((P.μ + P.γ) * P.h))
  refine ⟨div_nonneg (hA.I_nonneg 0 h0) hN.le, div_nonneg hA.R_nonneg hN.le, ?_, hF.measurable, fun t _ => hF0 t,
    ⟨C / P.size, fun t _ => ?_⟩, ?_, squeeze_zero hF0 hE hlim⟩
  · change A.I₀ 0 / P.size + A.R₀ / P.size ≤ 1
    rw [← add_div, div_le_one hN]
    have h1 : A.S₀ + A.I₀ 0 + A.R₀ = P.size := hA.size
    linarith [hA.S_nonneg]
  · refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 ?_) (div_nonneg (hA.past_nonneg hP _) hN.le)).trans ?_
    · nlinarith [le_max_right (t - P.h) 0]
    · rw [mul_one]; exact div_le_div_of_nonneg_right (hC' _) hN.le
  · refine Integrable.mono' ((integrableOn_exp_mul_Ioi (by linarith : -(P.μ + P.γ) < 0) 0).const_mul
      (C / P.size * Real.exp ((P.μ + P.γ) * P.h))) hF.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (hF0 t)]
    exact hE t

theorem Infected.age (hP : P.Valid) (hA : A.Valid P) (hI : A.Infected P) : (A.age P).Infected := by
  obtain ⟨θ, hθ, hpos⟩ := hI
  have hN := hP.size_pos
  have hc := hA.past_continuous hP
  have hF : Continuous (A.age P).F₀ := by
    unfold Start.age; dsimp only; fun_prop
  have h1 : 0 < (A.age P).F₀ (θ + P.h) := by
    unfold Start.age
    dsimp only
    rw [add_sub_cancel_right, past_eq hθ]
    positivity
  intro h
  rw [ae_restrict_iff' measurableSet_Ioi] at h
  have h2 : volume ((A.age P).F₀ ⁻¹' Ioi 0 ∩ Ioi 0) = 0 := by
    refine measure_mono_null (fun t ht => ?_) (ae_iff.1 h)
    exact fun h' => (ne_of_gt ht.1) (h' ht.2)
  have h3 : ((A.age P).F₀ ⁻¹' Ioi 0 ∩ Ioi 0).Nonempty :=
    mem_closure_iff.1 (by rw [closure_Ioi]; exact (by linarith [hθ.1] : 0 ≤ θ + P.h)) _ (isOpen_Ioi.preimage hF) h1
  exact ((isOpen_Ioi.preimage hF).inter isOpen_Ioi).measure_pos volume h3 |>.ne' h2

end Start

/-! ## A course of the model with responses is a course of the delay system -/

/-- The number of infectious people at all times: the start, and then the first stage. -/
noncomputable def infectious (P : Params) (A : Start) (y : ℝ → ℝ) (θ : ℝ) : ℝ := if θ ≤ 0 then A.past P θ else P.size * y θ

/-- The model with responses that belongs to the delay system. -/
noncomputable def Params.net (P : Params) : InfectionResponse.Net (Fin 1) :=
  InfectionResponse.single P.age P.response (P.β * P.size)

theorem Params.Valid.net (hP : P.Valid) (hδ : 0 < P.δ) : P.net.Valid := ⟨fun _ _ => hP.age hδ, fun _ => hP.response⟩

theorem exists_course (hP : P.Valid) (hδ : 0 < P.δ) (hA : A.Valid P) :
    ∃ y z F : ℝ → ℝ, InfectionResponse.IsCourse P.net (fun _ => A.age P) (fun _ => y) (fun _ => z) (fun _ => F) ∧
      (∀ t, 0 ≤ t → 0 ≤ y t ∧ 0 ≤ z t ∧ 0 ≤ 1 - y t - z t) ∧ (∀ θ, 0 ≤ infectious P A y θ) ∧
      (∀ θ, 0 ≤ θ → infectious P A y θ = P.size * y θ) ∧
      (∀ t, 0 ≤ t → F t = infectious P A y (t - P.h) / P.size) ∧
      IsCourse P A (fun t => P.size * (1 - y t - z t)) (infectious P A y) (fun t => P.size * z t) := by
  have hN := hP.size_pos
  have hh := hP.h_pos
  have hα := hP.α_pos
  set a := P.μ + P.γ with ha
  obtain ⟨y, z, F, J, M, R⟩ := InfectionResponse.exists_regular (hP.net hδ) (A := fun _ => A.age P) (fun _ => hA.age hP)
  have C := R.course (hP.net hδ)
  have ey : (fun _ => y 0) = y := funext fun i => by rw [Subsingleton.elim i 0]
  have ez : (fun _ => z 0) = z := funext fun i => by rw [Subsingleton.elim i 0]
  have eF : (fun _ => F 0) = F := funext fun i => by rw [Subsingleton.elim i 0]
  have Q := R.city 0
  have y0 : y 0 0 = A.I₀ 0 / P.size :=
    (C.y_eq 0 0 le_rfl).trans (by rw [intervalIntegral.integral_same, add_zero]; rfl)
  have z0 : z 0 0 = A.R₀ / P.size :=
    (C.z_eq 0 0 le_rfl).trans (by rw [intervalIntegral.integral_same, add_zero]; rfl)
  have hJi : ∀ a b, IntervalIntegrable (J 0) volume a b := fun a b =>
    (intervalIntegrable_const (c := M)).mono_fun Q.J_meas.aestronglyMeasurable (ae_of_all _ fun t =>
      ((Q.J_bound t).trans (le_abs_self M)))
  have i0 : infectious P A (y 0) 0 = P.size * y 0 0 := by
    rw [infectious, ite_eq_left le_rfl, Start.past_of_nonneg hP le_rfl, y0]; field_simp
  have ipos : ∀ θ, 0 ≤ θ → infectious P A (y 0) θ = P.size * y 0 θ := fun θ hθ => by
    rcases hθ.eq_or_lt with rfl | h
    · exact i0
    · rw [infectious, ite_eq_right (not_le.2 h)]
  have inn : ∀ θ, 0 ≤ infectious P A (y 0) θ := fun θ => by
    rcases le_total θ 0 with h | h
    · rw [infectious, ite_eq_left h]; exact hA.past_nonneg hP θ
    · rw [ipos θ h]; exact mul_nonneg hN.le (Q.y_nonneg θ h)
  have icont : Continuous (infectious P A (y 0)) := by
    refine Continuous.if_le (hA.past_continuous hP) (Q.y_cont.const_mul _) continuous_id continuous_const fun θ hθ => ?_
    have e : θ = 0 := hθ
    rw [e, ← i0, infectious, ite_eq_left le_rfl]
  -- the first stage in terms of the infections
  have yrel : ∀ t, 0 ≤ t → y 0 t = relax a (A.I₀ 0 / P.size) (J 0) t := fun t ht => by
    refine eq_relax ht (hJi 0 t) ((Q.dy t ht).congr_deriv fun s => ?_) y0
    change J 0 s - (P.γ + P.μ) * y 0 s = _
    rw [ha]; ring
  have force : ∀ t, 0 ≤ t → F 0 t = infectious P A (y 0) (t - P.h) / P.size := fun t ht => by
    have e1 : F 0 t = (A.age P).F₀ t + ∫ s in 0..t, P.age.kernel (t - s) * J 0 s := by
      have h1 := C.F_eq 0 t ht
      rw [Fin.sum_univ_one] at h1
      refine h1.trans (congrArg _ (intervalIntegral.integral_congr fun s hs => ?_))
      rw [uIcc_of_le ht] at hs
      have h2 := Q.J_eq s hs.1
      rw [InfectionResponse.ext_eq (R.F_nonneg 0 s hs.1)] at h2
      simp only [h2]
      rfl
    rw [e1]
    rcases lt_or_ge t P.h with hth | hth
    · have h1 : ∫ s in 0..t, P.age.kernel (t - s) * J 0 s = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le ht] at hs
        simp only
        rw [P.kernel_age, ite_eq_right (by linarith [hs.1]), zero_mul]
      rw [h1, add_zero, infectious, ite_eq_left (by linarith)]
      unfold Start.age
      dsimp only
      rw [max_eq_right (by linarith), mul_zero, Real.exp_zero, mul_one]
    · have h0 : 0 ≤ t - P.h := by linarith
      have c1 : EqOn (fun s => Real.exp (-a * (t - P.h)) * (Real.exp (a * s) * J 0 s))
          (fun s => P.age.kernel (t - s) * J 0 s) (uIcc 0 (t - P.h)) := fun s hs => by
        rw [uIcc_of_le h0] at hs
        simp only
        rw [P.kernel_age, ite_eq_left (by linarith [hs.2]), ← mul_assoc, ← Real.exp_add]
        congr 2
        rw [ha]; ring
      have c2 : EqOn (fun _ => (0 : ℝ)) (fun s => P.age.kernel (t - s) * J 0 s) (uIoc (t - P.h) t) := fun s hs => by
        rw [uIoc_of_le (by linarith)] at hs
        simp only
        rw [P.kernel_age, ite_eq_right (by linarith [hs.1]), zero_mul]
      have j1 : IntervalIntegrable (fun s => P.age.kernel (t - s) * J 0 s) volume 0 (t - P.h) :=
        ((exp_mul_integrable (hJi 0 (t - P.h))).const_mul _).congr (c1.mono uIoc_subset_uIcc)
      have j2 : IntervalIntegrable (fun s => P.age.kernel (t - s) * J 0 s) volume (t - P.h) t :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr c2
      rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2, ← intervalIntegral.integral_congr c1,
        ← intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => c2 hs), intervalIntegral.integral_zero, add_zero,
        intervalIntegral.integral_const_mul, ipos _ h0, yrel _ h0, relax]
      unfold Start.age
      dsimp only
      rw [max_eq_left h0, Start.past_of_nonneg hP h0, ← ha]
      field_simp
  -- the rate at which people are infected is continuous
  have pcont : Continuous fun t => P.β * P.G (infectious P A (y 0) (t - P.h)) := by
    unfold Params.G
    refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
    have := mul_nonneg hα.le (inn (t - P.h))
    linarith
  have resp : ∀ t, 0 ≤ t → P.response (F 0 t) = P.β * P.G (infectious P A (y 0) (t - P.h)) := fun t ht => by
    rw [Params.response, force t ht, mul_div_cancel₀ _ hN.ne']
  have dy : ∀ t, 0 ≤ t → HasDerivWithinAt (y 0)
      ((1 - y 0 t - z 0 t) * (P.β * P.G (infectious P A (y 0) (t - P.h))) - a * y 0 t) (Ici 0) t := fun t ht => by
    have hc : Continuous fun s =>
        (1 - y 0 s - z 0 s) * (P.β * P.G (infectious P A (y 0) (s - P.h))) - a * y 0 s := by
      have := Q.y_cont; have := Q.z_cont; fun_prop
    refine ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (A.I₀ 0 / P.size)).hasDerivWithinAt.congr
      (fun s hs => ?_) ?_
    all_goals
      first
        | refine (C.y_eq 0 s hs).trans (congrArg _ (intervalIntegral.integral_congr fun u hu => ?_))
          rw [uIcc_of_le hs] at hu
        | refine (C.y_eq 0 t ht).trans (congrArg _ (intervalIntegral.integral_congr fun u hu => ?_))
          rw [uIcc_of_le ht] at hu
      simp only [← resp u hu.1, ha, add_comm P.μ]
      rfl
  have dz : ∀ t, 0 ≤ t → HasDerivWithinAt (z 0) (P.γ * y 0 t - (P.μ + P.δ) * z 0 t) (Ici 0) t := fun t ht => by
    have hc : Continuous fun s => P.γ * y 0 s - (P.μ + P.δ) * z 0 s := by
      have := Q.y_cont; have := Q.z_cont; fun_prop
    refine ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (A.R₀ / P.size)).hasDerivWithinAt.congr
      (fun s hs => ?_) ?_
    all_goals
      first
        | refine (C.z_eq 0 s hs).trans (congrArg _ (intervalIntegral.integral_congr fun u hu => ?_))
        | refine (C.z_eq 0 t ht).trans (congrArg _ (intervalIntegral.integral_congr fun u hu => ?_))
      simp only [add_comm P.μ]
      rfl
  have hsz : P.B = P.μ * P.size := by unfold Params.size; have := hP.μ_pos; field_simp
  refine ⟨y 0, z 0, F 0, by rw [ey, ez, eF]; exact C, fun t ht => ⟨Q.y_nonneg t ht, Q.z_nonneg t ht, Q.S_nonneg t ht⟩,
    inn, ipos, force, ?_, fun θ hθ => ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [y0, z0]
    have h1 : A.S₀ + A.I₀ 0 + A.R₀ = P.size := hA.size
    field_simp
    linarith
  · rw [infectious, ite_eq_left hθ.2, Start.past_eq hθ]
  · simp only [z0]; field_simp
  · refine ((((dy t ht).const_sub 1).sub (dz t ht)).const_mul P.size).congr_deriv ?_
    rw [hsz, ha]; ring
  · refine (((dy t ht).const_mul P.size).congr ipos (ipos t ht)).congr_deriv ?_
    rw [ipos t ht]; ring
  · refine ((dz t ht).const_mul P.size).congr_deriv ?_
    rw [ipos t ht]; ring

/-! ## At most one course -/

/-- The delay system has at most one course. The rate at which people are infected on `[n * h, (n + 1) * h]` is given by the
course on `[(n - 1) * h, n * h]`, so on each such interval the system is linear. -/
theorem IsCourse.eqOn (hP : P.Valid) {S I R S' I' R' : ℝ → ℝ} (H : IsCourse P A S I R) (hI : ∀ θ, 0 ≤ I θ)
    (H' : IsCourse P A S' I' R') : EqOn S' S (Ici 0) ∧ EqOn I' I (Ici (-P.h)) ∧ EqOn R' R (Ici 0) := by
  have hh := hP.h_pos
  have hα := hP.α_pos
  have hβ := hP.β_pos
  have hμ := hP.μ_pos
  have hγ := hP.γ_pos
  have hδ := hP.δ_nonneg
  have h0 : (0 : ℝ) ∈ Icc (-P.h) 0 := ⟨by linarith, le_rfl⟩
  let b : ℝ → ℝ := fun t => P.β * P.G (I (t - P.h))
  have hb : ∀ t, 0 ≤ b t ∧ b t ≤ P.β * (1 / P.α) := fun t =>
    ⟨mul_nonneg hβ.le (hP.G_nonneg (hI _)), mul_le_mul_of_nonneg_left (hP.G_le (hI _)) hβ.le⟩
  let v : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t p =>
    (P.B - P.μ * p.1 - b t * p.1 + P.δ * p.2.2, b t * p.1 - (P.μ + P.γ) * p.2.1, P.γ * p.2.1 - (P.μ + P.δ) * p.2.2)
  set L : ℝ := P.μ + P.β * (1 / P.α) + P.γ + P.δ with hL
  have hL0 : 0 ≤ L := by positivity
  have hv : ∀ t, LipschitzWith (Real.toNNReal L) (v t) := fun t => by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal L hL0]
    have d1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have d2 : |p.2.1 - q.2.1| ≤ dist p q := by
      rw [Prod.dist_eq, Prod.dist_eq (x := p.2), ← Real.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
    have d3 : |p.2.2 - q.2.2| ≤ dist p q := by
      rw [Prod.dist_eq, Prod.dist_eq (x := p.2), ← Real.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    set D := dist p q
    have hD : 0 ≤ D := dist_nonneg
    obtain ⟨b0, b1⟩ := hb t
    have two : ∀ {k l x w : ℝ}, 0 ≤ k → 0 ≤ l → k + l ≤ L → |x| ≤ D → |w| ≤ D → |k * x - l * w| ≤ L * D := by
      intro k l x w hk hl hkl hx hw
      have h1 := abs_sub (k * x) (l * w)
      rw [abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hl] at h1
      have h2 := mul_le_mul_of_nonneg_left hx hk
      have h3 := mul_le_mul_of_nonneg_left hw hl
      have h4 := mul_le_mul_of_nonneg_right hkl hD
      linarith
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [Real.dist_eq, show (v t p).1 - (v t q).1 = P.δ * (p.2.2 - q.2.2) - (P.μ + b t) * (p.1 - q.1) by
        simp only [v]; ring]
      exact two hδ (by positivity) (by linarith) d3 d1
    · rw [Real.dist_eq, show (v t p).2.1 - (v t q).2.1 = b t * (p.1 - q.1) - (P.μ + P.γ) * (p.2.1 - q.2.1) by
        simp only [v]; ring]
      exact two b0 (by positivity) (by linarith) d1 d2
    · rw [Real.dist_eq, show (v t p).2.2 - (v t q).2.2 = P.γ * (p.2.1 - q.2.1) - (P.μ + P.δ) * (p.2.2 - q.2.2) by
        simp only [v]; ring]
      exact two hγ.le (by positivity) (by have : 0 ≤ P.β * (1 / P.α) := by positivity
                                          linarith) d2 d3
  have start : ∀ θ ∈ Icc (-P.h) 0, I' θ = I θ := fun θ hθ => (H'.I_start θ hθ).trans (H.I_start θ hθ).symm
  have key : ∀ n : ℕ, EqOn (fun t => (S' t, I' t, R' t)) (fun t => (S t, I t, R t)) (Icc 0 (n * P.h)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have e : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      simp only [e, H.S_start, H'.S_start, H.R_start, H'.R_start, start 0 h0]
    | succ n ih =>
      have cont : ∀ {X X' : ℝ → ℝ} {T : ℝ}, (∀ t, 0 ≤ t → HasDerivWithinAt X (X' t) (Ici 0) t) → ContinuousOn X (Icc 0 T) :=
        fun hX t ht => (hX t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
      have sub : ∀ {t : ℝ}, 0 ≤ t → Ici t ⊆ Ici 0 := fun ht => Ici_subset_Ici.2 ht
      have old : ∀ t ∈ Ico 0 (((n + 1 : ℕ) : ℝ) * P.h), I' (t - P.h) = I (t - P.h) := fun t ht => by
        rcases le_total (t - P.h) 0 with h | h
        · exact start _ ⟨by linarith [ht.1], h⟩
        · refine congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (ih ⟨h, ?_⟩)
          have := ht.2
          push_cast at this
          linarith
      refine ODE_solution_unique (v := v) hv ((cont H'.S_deriv).prodMk ((cont H'.I_deriv).prodMk (cont H'.R_deriv)))
        (fun t ht => ?_) ((cont H.S_deriv).prodMk ((cont H.I_deriv).prodMk (cont H.R_deriv))) (fun t ht => ?_) ?_
      · refine (((H'.S_deriv t ht.1).mono (sub ht.1)).prodMk (((H'.I_deriv t ht.1).mono (sub ht.1)).prodMk
          ((H'.R_deriv t ht.1).mono (sub ht.1)))).congr_deriv ?_
        rw [old t ht]
        simp only [v, b, Prod.mk.injEq, and_true]
        constructor <;> ring
      · refine (((H.S_deriv t ht.1).mono (sub ht.1)).prodMk (((H.I_deriv t ht.1).mono (sub ht.1)).prodMk
          ((H.R_deriv t ht.1).mono (sub ht.1)))).congr_deriv ?_
        simp only [v, b, Prod.mk.injEq, and_true]
        constructor <;> ring
      · simp only [H.S_start, H'.S_start, H.R_start, H'.R_start, start 0 h0]
  have all : ∀ t, 0 ≤ t → (S' t, I' t, R' t) = (S t, I t, R t) := fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_ge (t / P.h)
    exact key n ⟨ht, (div_le_iff₀ hh).1 hn⟩
  refine ⟨fun t ht => congrArg Prod.fst (all t ht), fun t ht => ?_, fun t ht => congrArg (fun p => p.2.2) (all t ht)⟩
  rcases le_total t 0 with h | h
  · exact start t ⟨ht, h⟩
  · exact congrArg (fun p => p.2.1) (all t h)

end SIRS.InfectionDelay
