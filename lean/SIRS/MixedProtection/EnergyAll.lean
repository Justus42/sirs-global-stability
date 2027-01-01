module

public import SIRS.MixedProtection.Pointwise
public import SIRS.MixedProtection.Shape
public import SIRS.MixedProtection.Energy

@[expose] public section

/-!
# The energy estimate without conditions

`Numbers` collects what is needed of the course with the virtual past: `y` is the number of the infectious and `u i` the number of those
with protection of type `i`, multiplied by a constant such that `u i' = g i * (y - u i)`. `Numbers.gap` turns the inequality
`pointwise` into an estimate for the integrals, and `gap_always` applies it to the model.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.AgeStructure SIRS.InfectionAge SIRS.GammaProtection

/-- The course in the variables of the inequality. Type `i` has the probability `p i`, its protection ends with rate `g i`, and the
infectious stage with rate `κ`. At the equilibrium the susceptible fraction is `ρ` and the number of the infectious is `e`. -/
structure Numbers {n : ℕ} (p g : Fin n → ℝ) (κ ρ e b δ U a : ℝ) (y : ℝ → ℝ) (u : Fin n → ℝ → ℝ) : Prop where
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i ≤ 1
  g_pos : ∀ i, 0 < g i
  κ_pos : 0 < κ
  ρ_pos : 0 < ρ
  e_pos : 0 < e
  δ_pos : 0 < δ
  b_eq : b = ρ + e
  all : b + (∑ i, p i * (κ / g i)) * e = 1
  y_cont : Continuous y
  y_pos : ∀ t, a ≤ t → 0 < y t
  u_pos : ∀ i t, a ≤ t → 0 < u i t
  u_le : ∀ i t, a ≤ t → u i t ≤ U
  u_deriv : ∀ i t, a ≤ t → AEDeriv (u i) (fun t => g i * (y t - u i t)) a t
  rest : ∀ t, a ≤ t → δ ≤ 1 - (∑ i, p i * (κ / g i) * u i t) - y t

/-- The harmonic mean is not larger than the arithmetic mean. -/
theorem div_mean_le {n : ℕ} {p u : Fin n → ℝ} {y : ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hy : 0 < y) (hu : ∀ i, 0 < u i)
    (hr : 0 < (1 - ∑ i, p i) * y + ∑ i, p i * u i) :
    -∑ i, p i * (y / u i - 1) ≤ 1 - y / ((1 - ∑ i, p i) * y + ∑ i, p i * u i) := by
  set r := (1 - ∑ i, p i) * y + ∑ i, p i * u i with hrd
  have tangent : ∀ x > 0, 2 * (y / r) - x * (y / r ^ 2) ≤ y / x := fun x hx => by
    have e1 : y / x - (2 * (y / r) - x * (y / r ^ 2)) = y * (x - r) ^ 2 / (x * r ^ 2) := by field_simp; ring
    have : 0 ≤ y * (x - r) ^ 2 / (x * r ^ 2) := by positivity
    linarith
  have h1 : ∑ i, p i * (2 * (y / r) - u i * (y / r ^ 2)) ≤ ∑ i, p i * (y / u i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (tangent _ (hu i)) (hp i)
  have h2 := mul_le_mul_of_nonneg_left (tangent y hy) (sub_nonneg.2 hp1)
  rw [div_self hy.ne'] at h2
  have e1 : ∑ i, p i * (2 * (y / r) - u i * (y / r ^ 2)) = (∑ i, p i) * (2 * (y / r)) - (∑ i, p i * u i) * (y / r ^ 2) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, p i * (y / u i - 1) = ∑ i, p i * (y / u i) - ∑ i, p i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : r * (y / r ^ 2) = y / r := by field_simp
  have e4 : ((1 - ∑ i, p i) * y + ∑ i, p i * u i) * (y / r ^ 2) = y / r := e3
  rw [e1] at h1
  rw [e2]
  linarith

namespace Numbers

variable {n : ℕ} {p g : Fin n → ℝ} {κ ρ e b δ U a : ℝ} {y : ℝ → ℝ} {u : Fin n → ℝ → ℝ}

/-- The number of those protected after the infectious stage. -/
noncomputable def late (p g : Fin n → ℝ) (κ : ℝ) (u : Fin n → ℝ → ℝ) (t : ℝ) : ℝ := ∑ i, p i * (κ / g i) * u i t

/-- The energy. -/
noncomputable def energy (p g : Fin n → ℝ) (κ ρ e b : ℝ) (u : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / κ * (-ρ * Real.log (1 - late p g κ u t) - late p g κ u t) + e ^ 2 / b * ∑ i, p i / g i * Real.log (u i t)

/-- The derivative of the energy. -/
noncomputable def rate (p g : Fin n → ℝ) (κ ρ e b : ℝ) (y : ℝ → ℝ) (u : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  (ρ / (1 - late p g κ u t) - 1) * (y t - Flow.avg p y u t) + e ^ 2 / b * ∑ i, p i * (y t / u i t - 1)

theorem energy_deriv (H : Numbers p g κ ρ e b δ U a y u) {t : ℝ} (ht : a ≤ t) :
    AEDeriv (energy p g κ ρ e b u) (rate p g κ ρ e b y u) a t := by
  have hκ := H.κ_pos
  have hg := fun i => (H.g_pos i).ne'
  have h1 : AEDeriv (late p g κ u) (fun s => κ * (y s - Flow.avg p y u s)) a t :=
    (aederiv_sum _ fun i => (H.u_deriv i t ht).const_mul (p i * (κ / g i))).congr_deriv fun s => by
      have e4 : y s - Flow.avg p y u s = ∑ i, p i * (y s - u i s) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Flow.avg]; ring
      rw [e4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by have := hg i; field_simp
  have h2 : AEDeriv (fun s => -ρ * Real.log (1 - late p g κ u s) - late p g κ u s)
      (fun s => (ρ / (1 - late p g κ u s) - 1) * (κ * (y s - Flow.avg p y u s))) a t :=
    h1.comp ht isOpen_Iio (F := fun z => -ρ * Real.log (1 - z) - z) (F' := fun z => ρ / (1 - z) - 1) (s := Iio 1)
      (fun z hz => by
        have hz' : 1 - z ≠ 0 := by have : z < 1 := hz; linarith
        exact ((((hasDerivAt_id z).const_sub 1).log hz').const_mul (-ρ)).sub (hasDerivAt_id z) |>.congr_deriv (by
          simp only [id]; ring))
      ((continuousOn_const.div (by fun_prop) fun z hz => by have : z < 1 := hz; linarith).sub continuousOn_const)
      fun s hs => by
        have h3 := H.rest s hs.1
        have h4 := H.y_pos s hs.1
        have h5 := H.δ_pos
        change late p g κ u s < 1
        rw [late]; linarith
  have h3 : AEDeriv (fun s => ∑ i, p i / g i * Real.log (u i s))
      (fun s => ∑ i, p i / g i * (1 / u i s * (g i * (y s - u i s)))) a t := aederiv_sum _ fun i =>
    ((H.u_deriv i t ht).comp ht isOpen_Ioi (F := Real.log) (F' := fun x => 1 / x)
      (fun x hx => by rw [one_div]; exact Real.hasDerivAt_log (ne_of_gt hx))
      (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx) fun s hs => H.u_pos i s hs.1).const_mul _
  refine (((h2.const_mul (1 / κ)).add (h3.const_mul (e ^ 2 / b))).congr_deriv fun s => rfl).congr' (ae_of_all _ fun s hs => ?_)
  rw [rate]
  congr 1
  · field_simp
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hg i
    have := (H.u_pos i s hs.1.le).ne'
    field_simp

theorem energy_le (H : Numbers p g κ ρ e b δ U a y u) : ∃ K, ∀ t, a ≤ t → energy p g κ ρ e b u t ≤ K := by
  have hκ := H.κ_pos
  have hρ := H.ρ_pos
  have hb : 0 < b := by rw [H.b_eq]; linarith [H.e_pos]
  refine ⟨1 / κ * (-ρ * Real.log δ) + e ^ 2 / b * ∑ i, p i / g i * U, fun t ht => ?_⟩
  have h1 := H.rest t ht
  have h2 := H.y_pos t ht
  have h3 : 0 ≤ late p g κ u t := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (H.p_nonneg i) (div_pos hκ (H.g_pos i)).le) (H.u_pos i t ht).le
  have h4 : Real.log δ ≤ Real.log (1 - late p g κ u t) := Real.log_le_log H.δ_pos (by rw [late]; linarith)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have := mul_le_mul_of_nonneg_left h4 hρ.le
    linarith
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (div_nonneg (H.p_nonneg i) (H.g_pos i).le)
    have := Real.log_le_sub_one_of_pos (H.u_pos i t ht)
    linarith [H.u_le i t ht]

/-- **The estimate for the integrals.** -/
theorem gap (H : Numbers p g κ ρ e b δ U a y u) :
    ∃ K, ∀ t, a ≤ t → ∫ s in a..t, e * (1 - late p g κ u s - y s - ρ) ^ 2 / 8 ≤
      K + ∫ s in a..t, (e * Real.log ((1 - late p g κ u s - y s) / ρ) - Flow.avg p y u s * (1 - ρ / (1 - late p g κ u s - y s))) := by
  have hκ := H.κ_pos
  have hρ := H.ρ_pos
  have he := H.e_pos
  have hδ := H.δ_pos
  have hb : 0 < b := by rw [H.b_eq]; linarith
  set θ := ∑ i, p i * (κ / g i) with hθ
  have hpg : ∀ i, 0 ≤ p i * (κ / g i) := fun i => mul_nonneg (H.p_nonneg i) (div_pos hκ (H.g_pos i)).le
  have hθ0 : 0 ≤ θ := Finset.sum_nonneg fun i _ => hpg i
  set Z := late p g κ u with hZ
  have hZ0 : ∀ t, a ≤ t → 0 ≤ Z t := fun t ht => Finset.sum_nonneg fun i _ => mul_nonneg (hpg i) (H.u_pos i t ht).le
  have hrest : ∀ t, a ≤ t → δ ≤ 1 - Z t - y t := H.rest
  have hZθ : θ = 0 → ∀ t, Z t = 0 := fun h t => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpg i).1 h
    exact Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_mul]
  have hr : ∀ t, a ≤ t → 0 < Flow.avg p y u t := fun t ht => by
    rcases H.p_sum.eq_or_lt with h | h
    · rw [Flow.avg, h, sub_self, zero_mul, zero_add]
      refine Finset.sum_pos' (fun i _ => mul_nonneg (H.p_nonneg i) (H.u_pos i t ht).le) ?_
      by_contra! hno
      have h0 : ∀ i, p i = 0 := fun i => by
        refine le_antisymm (not_lt.1 fun h' => ?_) (H.p_nonneg i)
        linarith [hno i (Finset.mem_univ i), mul_pos h' (H.u_pos i t ht)]
      simp [h0] at h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (H.y_pos t ht))
        (Finset.sum_nonneg fun i _ => mul_nonneg (H.p_nonneg i) (H.u_pos i t ht).le)
  -- those protected after the infectious stage
  obtain ⟨K₁, hK₁⟩ : ∃ K, ∀ t, a ≤ t → -K ≤ ∫ s in a..t, (b / (1 - Z s) - 1) * (y s - Z s / θ) := by
    rcases (Finset.sum_nonneg fun i _ => H.p_nonneg i : 0 ≤ ∑ i, p i).eq_or_lt with h | h
    · have h0 : θ = 0 := Finset.sum_eq_zero fun i hi => by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => H.p_nonneg i).1 h.symm i hi, zero_mul]
      have hb1 : b = 1 := by have := H.all; rw [← hθ, h0] at this; linarith
      refine ⟨0, fun t _ => ?_⟩
      simp [hZθ h0, hb1]
    · exact later_bound (Y := 1) H.p_nonneg h H.g_pos hκ hb hδ H.y_cont
        (fun t ht => ⟨(H.y_pos t ht).le, by linarith [hrest t ht, hZ0 t ht]⟩) (fun i => (H.u_pos i a le_rfl).le) H.u_deriv
        fun t ht => by
          change Z t ≤ 1 - δ
          linarith [hrest t ht, H.y_pos t ht]
  obtain ⟨K₂, hK₂⟩ := H.energy_le
  refine ⟨K₁ + K₂ - energy p g κ ρ e b u a, fun t ht => ?_⟩
  have hE := H.energy_deriv ht
  have huc : ∀ i, ContinuousOn (u i) (Icc a t) := fun i => (H.u_deriv i t ht).continuousOn ht
  have hyc : ContinuousOn y (Icc a t) := H.y_cont.continuousOn
  have hZc : ContinuousOn Z (Icc a t) := continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (huc i)
  have hrc : ContinuousOn (Flow.avg p y u) (Icc a t) :=
    (continuousOn_const.mul hyc).add (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (huc i))
  have hSc : ContinuousOn (fun s => 1 - Z s - y s) (Icc a t) := (continuousOn_const.sub hZc).sub hyc
  have hS0 : ∀ s ∈ Icc a t, 1 - Z s - y s ≠ 0 := fun s hs => by have := hrest s hs.1; linarith
  have i1 : IntervalIntegrable (fun s => e * (1 - Z s - y s - ρ) ^ 2 / 8) volume a t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (continuousOn_const.mul ((hSc.sub continuousOn_const).pow 2)).div_const _
  have i2 : IntervalIntegrable (fun s => (b / (1 - Z s) - 1) * (y s - Z s / θ)) volume a t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    refine ((continuousOn_const.div (continuousOn_const.sub hZc) fun s hs h0 => ?_).sub continuousOn_const).mul
      (hyc.sub (hZc.div_const _))
    have h1 : 1 - Z s = 0 := h0
    linarith [hrest s hs.1, H.y_pos s hs.1]
  have i3 : IntervalIntegrable (fun s => e * Real.log ((1 - Z s - y s) / ρ) - Flow.avg p y u s * (1 - ρ / (1 - Z s - y s)))
      volume a t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (continuousOn_const.mul ((hSc.div_const ρ).log fun s hs => div_ne_zero (hS0 s hs) hρ.ne')).sub
      (hrc.mul (continuousOn_const.sub (continuousOn_const.div hSc hS0)))
  have i4 := hE.intervalIntegrable ht
  have h1 := intervalIntegral.integral_mono_on ht ((i1.add i2).sub i4) i3 fun s hs => by
    have h2 := hrest s hs.1
    have h3 := H.y_pos s hs.1
    have h4 := pointwise hρ he hθ0 H.b_eq H.all h3 (hr s hs.1) (hZ0 s hs.1) (fun h => hZθ h s) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left (div_mean_le H.p_nonneg H.p_sum h3 (fun i => H.u_pos i s hs.1) (hr s hs.1))
      (show 0 ≤ e ^ 2 / b by positivity)
    have h6 : Flow.avg p y u s = (1 - ∑ i, p i) * y s + ∑ i, p i * u i s := rfl
    rw [← h6] at h5
    rw [split (θ := θ) H.b_eq hb (hr s hs.1) (by linarith) (by linarith), rate]
    simp only [← hZ]
    linarith
  rw [intervalIntegral.integral_sub (i1.add i2) i4, intervalIntegral.integral_add i1 i2, hE.integral_eq ht] at h1
  linarith [hK₁ t ht, hK₂ t ht]

end Numbers

/-- **The gap condition** for the mixed protection, without conditions. -/
theorem gap_always {n : ℕ} {P : Params n} (h : P.Valid) {C l : ℝ} (L : Law P.dens P.still P.duration C l) {g j S F : ℝ → ℝ}
    {B M a s₀ R j₀ : ℝ} (Rg : Regular P.still g j S F B M) (hR : 1 < R) (hs₀ : 0 < s₀) (hS : ∀ t, a ≤ t → s₀ ≤ S t) (hj₀ : 0 < j₀)
    (hj : P.duration * j₀ ≤ s₀ / 2) :
    Gap P.dens P.still P.duration a j₀ (1 / R) j fun x => (1 - 1 / R) / P.duration * ((x - 1 / R) ^ 2 / 8) := by
  set T := P.duration with hTd
  set κ := P.c + P.m with hκd
  set V := virtual a j₀ j with hV
  have hT : 0 < T := L.T_pos
  have hκ : 0 < κ := h.rate_pos
  have hR0 : 0 < R := by linarith
  have hVm : Measurable V := Rg.v_meas
  have hV0 : ∀ s, 0 ≤ V s := Rg.v_nonneg hj₀.le
  have hVM : ∀ s, |V s| ≤ M + j₀ := Rg.v_abs hj₀.le
  have hVj : ∀ s ≤ a, V s = j₀ := fun s hs => virtual_of_le hs
  set e := (1 - 1 / R) / (κ * T) with hed
  have he : 0 < e := div_pos (by rw [sub_pos, div_lt_one hR0]; exact hR) (by positivity)
  set p : Fin n → ℝ := fun i => P.c * P.w i / κ with hp
  set γ : Fin n → ℝ := fun i => P.γ i + P.m with hγ
  have hγ0 : ∀ i, 0 < γ i := h.ends
  set y : ℝ → ℝ := conv (expo κ) V with hy
  set u : Fin n → ℝ → ℝ := fun i t => γ i * conv (later κ (γ i)) V t with hu
  have hθ : κ * T = 1 + ∑ i, p i * (κ / γ i) := by
    have e : T = 1 / κ + ∑ i, P.c / κ * P.w i * (1 / γ i) := rfl
    rw [e, mul_add, Finset.mul_sum]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      have := (hγ0 i).ne'
      simp only [hp]
      field_simp
  have hE := expo_decays hκ le_rfl
  have hL := fun i => later_ker hκ (hγ0 i)
  have hLn : ∀ i w, 0 ≤ later κ (γ i) w := fun i w => indicator_nonneg (fun w hw => laterFun_nonneg κ (γ i) hw) w
  have hlate : ∀ t, Numbers.late p γ κ u t = ∑ i, P.c * P.w i * conv (later κ (γ i)) V t := fun t => by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hγ0 i).ne'
    simp only [hp, hu]; field_simp
  have hstill : ∀ t, 1 - Numbers.late p γ κ u t - y t = 1 - conv P.still V t := fun t => by
    have := conv_still h hVm hVM t
    change _ = y t + ∑ i, P.c * P.w i * conv (later κ (γ i)) V t at this
    rw [this, hlate]; ring
  have hm : ∀ t, conv P.dens V t = κ * Flow.avg p y u t := fun t => by
    have := conv_dens h hVm hVM t
    change _ = κ * y t + ∑ i, P.c * P.w i * (γ i * conv (later κ (γ i)) V t - y t) at this
    have e1 : ∑ i, P.c * P.w i * (γ i * conv (later κ (γ i)) V t - y t) = κ * (∑ i, p i * u i t - (∑ i, p i) * y t) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hp, hu]; field_simp
    rw [this, e1, Flow.avg]; ring
  have hN : Numbers p γ κ (1 / R) e (1 / R + e) (s₀ / 2) ((M + j₀) / κ) a y u := by
    refine ⟨fun i => div_nonneg (h.cw_nonneg i) hκ.le, ?_, hγ0, hκ, by positivity, he, by positivity, rfl, ?_,
      (conv_uc hE.integrable hVm hVM).continuous, fun t ht => ?_, fun i t ht => ?_, fun i t ht => ?_, fun i t ht => ?_, fun t ht => ?_⟩
    · simp only [hp]
      rw [← Finset.sum_div, ← Finset.mul_sum, div_le_one hκ]
      have := mul_le_mul_of_nonneg_left h.w_sum h.c_pos.le
      linarith [h.m_nonneg]
    · have e1 : κ * T * e = 1 - 1 / R := by rw [hed]; field_simp
      rw [hθ] at e1
      linarith
    · exact conv_pos hE.integrable hE.nonneg (fun w hw => by rw [expo_eq hw.le]; positivity) hVm hV0 hVM hj₀ hVj ht
    · exact mul_pos (hγ0 i) (conv_pos (hL i).K_int (hLn i)
        (fun w hw => by rw [later_eq hw.le]; exact laterFun_pos _ _ hw) hVm hV0 hVM hj₀ hVj ht)
    · have h1 := (le_abs_self _).trans (abs_conv_le (hL i).K_int (hLn i) hVM t)
      rw [later_integral hκ (hγ0 i)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (hγ0 i).le
      have h3 : γ i * ((M + j₀) * (1 / (κ * γ i))) = (M + j₀) / κ := by have := (hγ0 i).ne'; field_simp
      rwa [h3] at h2
    · refine ((hL i).deriv hVm hVM ht).const_mul (γ i) |>.congr_deriv fun s => ?_
      have e : conv (fun w => γ i * later κ (γ i) w - expo κ w) V s = γ i * conv (later κ (γ i)) V s - conv (expo κ) V s := by
        simp only [conv]
        rw [← integral_const_mul, ← integral_sub ((conv_integrable (hL i).K_int hVm.aestronglyMeasurable hVM s).const_mul _)
          (conv_integrable hE.integrable hVm.aestronglyMeasurable hVM s)]
        exact integral_congr_ae (ae_of_all _ fun w => by ring)
      rw [e]
      simp only [hy, hu]
      ring
    · have h1 := (Rg.v_bounds (a := a) L hj₀.le hj (hS t ht)).1
      have h2 := hstill t
      rw [Numbers.late] at h2
      rw [h2]; exact h1
  obtain ⟨K, hK⟩ := hN.gap
  refine ⟨κ * K, fun t ht => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hK t ht) hκ.le
  rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul] at h1
  have e1 : (1 - 1 / R) / T = κ * e := by rw [hed]; field_simp
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
  · refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hstill, e1]; ring
  · congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hstill, e1, ← hV, hm]; ring

end SIRS.MixedProtection
