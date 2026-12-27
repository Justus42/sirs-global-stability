module

public import SIRS.GammaProtection.Existence
public import SIRS.InfectionAge.Settle
public import SIRS.InfectionAge.Energy

@[expose] public section

/-!
# The Lyapunov function

* `storage_bound`: the infections of the past store at most a fixed amount. This is the part of `SIRS.InfectionAge.state_tendsto`
  that does not depend on the protection.
* `virtual`: from a late time `a` on, the course is compared with the one in which there had always been the small constant number
  `j₀` of infections before `a`. The difference decays exponentially.
* `Regular.S_tendsto`: if the *gap condition* on the protection holds, the susceptible fraction tends to `ρ = 1 / R0`. The gap
  condition is proved in `SmallShape.lean` for shapes up to `1` and in `MiddleShape.lean` for shapes between `1` and `2`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.GammaProtection

open SIRS.AgeStructure SIRS.InfectionAge

/-- The storage of the past infections. -/
theorem storage_bound {ρ j a κ C C₁ C₂ M : ℝ} {g F J E : ℝ → ℝ} (h0 : 0 < ρ) (hj0 : 0 ≤ j) (hg : Integrable g)
    (hg0 : ∀ u, 0 ≤ g u) (hgn : ∀ u < 0, g u = 0) (hκ : 0 < κ) (hC : 0 ≤ C)
    (htail : ∀ u, 0 ≤ u → 0 ≤ 1 - ∫ v in 0..u, g v ∧ 1 - ∫ v in 0..u, g v ≤ C * Real.exp (-(κ * u)))
    (hFc : Continuous F) (hF : ∀ t, a ≤ t → 0 < F t ∧ F t ≤ M) (hJm : Measurable J)
    (hJ : ∀ t, a ≤ t → 0 < J t ∧ J t ≤ F t) (hlog : ∀ t, a ≤ t → -Real.log (J t) ≤ C₁ + C₂ * t)
    (hE : IntegrableOn E (Ioi a))
    (hpast : ∀ t, a ≤ t → 0 ≤ ρ * F t - ∫ s in a..t, g (t - s) * J s ∧
      ρ * F t - ∫ s in a..t, g (t - s) * J s ≤ E t) :
    ∃ B, ∀ t, a ≤ t → IntervalIntegrable (fun s => ρ * F s - J s + j * (Real.log (J s) - Real.log (ρ * F s))) volume a t ∧
      ∫ s in a..t, (ρ * F s - J s + j * (Real.log (J s) - Real.log (ρ * F s))) ≤ B := by
  have hM : 0 < M := (hF a le_rfl).1.trans_le (hF a le_rfl).2
  have hJ0 : ∀ t, a ≤ t → 0 < J t ∧ J t ≤ F t ∧ J t ≤ M := fun t ht =>
    ⟨(hJ t ht).1, (hJ t ht).2, (hJ t ht).2.trans (hF t ht).2⟩
  -- bounds for the logarithms
  set A := |Real.log M| + |Real.log ρ| + |C₁ + C₂ * a| with hA
  have hA0 : 0 ≤ A := by positivity
  have hlogJ : ∀ t, a ≤ t → |Real.log (J t)| ≤ A + |C₂| * (t - a) := fun t ht => by
    have h2 := Real.log_le_log (hJ0 t ht).1 (hJ0 t ht).2.2
    have h3 := hlog t ht
    have h4 : C₂ * (t - a) ≤ |C₂| * (t - a) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h5 : 0 ≤ |C₂| * (t - a) := mul_nonneg (abs_nonneg _) (by linarith)
    have h6 := le_abs_self (C₁ + C₂ * a)
    have h7 := le_abs_self (Real.log M)
    have h8 := abs_nonneg (Real.log ρ)
    have h9 := abs_nonneg (Real.log M)
    have h10 := abs_nonneg (C₁ + C₂ * a)
    rw [abs_le]
    constructor <;> linarith
  have hlogN : ∀ t, a ≤ t → |Real.log (ρ * F t)| ≤ A + |C₂| * (t - a) := fun t ht => by
    have h2 := Real.log_le_log (hF t ht).1 (hF t ht).2
    have h3 := Real.log_le_log (hJ0 t ht).1 (hJ0 t ht).2.1
    have h3' := hlog t ht
    have h4 : C₂ * (t - a) ≤ |C₂| * (t - a) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h5 : 0 ≤ |C₂| * (t - a) := mul_nonneg (abs_nonneg _) (by linarith)
    have h6 := le_abs_self (C₁ + C₂ * a)
    have h7 := le_abs_self (Real.log M)
    have h8 := neg_abs_le (Real.log ρ)
    have h8' := le_abs_self (Real.log ρ)
    have h9 := abs_nonneg (Real.log M)
    have h10 := abs_nonneg (C₁ + C₂ * a)
    rw [Real.log_mul h0.ne' (hF t ht).1.ne', abs_le]
    constructor <;> linarith
  -- the storage
  set h : ℝ → ℝ := fun s => J s - j * Real.log (J s) with hh
  have hlm : Measurable fun s => Real.log (J s) := Real.measurable_log.comp hJm
  have hli : ∀ t, a ≤ t → IntervalIntegrable (fun s => Real.log (J s)) volume a t := fun t ht =>
    intervalIntegrable_of_le_continuous hlm ht (G := fun s => A + |C₂| * (s - a)) (by fun_prop)
      fun s hs => hlogJ s hs.1
  have hJi : ∀ t, a ≤ t → IntervalIntegrable J volume a t := fun t ht =>
    intervalIntegrable_of_le_continuous hJm ht (G := fun _ => M) (by fun_prop) fun s hs => by
      rw [abs_of_pos (hJ0 s hs.1).1]; exact (hJ0 s hs.1).2.2
  have hNi : ∀ t, a ≤ t → IntervalIntegrable (fun s => Real.log (ρ * F s)) volume a t := fun t ht =>
    intervalIntegrable_of_le_continuous (Real.measurable_log.comp (hFc.measurable.const_mul ρ)) ht
      (G := fun s => A + |C₂| * (s - a)) (by fun_prop) fun s hs => hlogN s hs.1
  have hhi : ∀ t, a ≤ t → IntervalIntegrable h volume a t := fun t ht => (hJi t ht).sub ((hli t ht).const_mul j)
  have hμ : ∀ t, ∫ s in a..t, g (t - s) = ∫ v in 0..t - a, g v := fun t => by
    rw [intervalIntegral.integral_comp_sub_left (fun s => g s) t, sub_self]
  set H := j * |Real.log M| with hH
  have hH0 : 0 ≤ H := by positivity
  have hhlow : ∀ s, a ≤ s → -H ≤ h s := fun s hs => by
    have h2 := Real.log_le_log (hJ0 s hs).1 (hJ0 s hs).2.2
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self _)) hj0
    have h4 := (hJ0 s hs).1
    simp only [hh]
    linarith
  have hstore : ∀ t, a ≤ t → -(H * C / κ) ≤ (∫ s in a..t, h s) - ∫ s in a..t, ∫ q in a..s, g (s - q) * h q := by
    intro t ht
    have h2 := integral_past hg hgn ht (hhi t ht)
    have hGi : IntervalIntegrable (fun q => (∫ u in 0..t - q, g u) * h q) volume a t := by
      refine (hhi t ht).continuousOn_mul (Continuous.continuousOn ?_)
      exact (intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable) 0).comp
        (by fun_prop : Continuous fun q => t - q)
    rw [h2.2, ← intervalIntegral.integral_sub (hhi t ht) hGi]
    have h3 : ∫ q in a..t, -(H * C * Real.exp (-(κ * (t - q)))) ≤
        ∫ q in a..t, (h q - (∫ u in 0..t - q, g u) * h q) := by
      refine intervalIntegral.integral_mono_on ht
        ((by fun_prop : Continuous fun q => -(H * C * Real.exp (-(κ * (t - q))))).intervalIntegrable _ _)
        ((hhi t ht).sub hGi) fun q hq => ?_
      obtain ⟨h4, h5⟩ := htail (t - q) (by linarith [hq.2])
      have h6 := mul_le_mul_of_nonneg_left (hhlow q hq.1) h4
      have h7 := mul_le_mul_of_nonneg_left h5 hH0
      linarith
    rw [intervalIntegral.integral_neg] at h3
    linarith [integral_exp_le' (a := a) (t := t) hκ (mul_nonneg hH0 hC)]
  -- the error
  set D := j * C * (1 + A + |C₂| * (2 / κ)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hmem : ∀ t, a ≤ t → ρ * F t - j * Real.log (ρ * F t) ≤
      (∫ s in a..t, g (t - s) * h s) + E t + D * Real.exp (-(κ / 2 * (t - a))) := by
    intro t ht
    have hgi : IntervalIntegrable (fun s => g (t - s)) volume a t := (hg.comp_sub_left t).intervalIntegrable
    have hb : ∀ {f : ℝ → ℝ} {B : ℝ}, Measurable f → (∀ s ∈ Icc a t, |f s| ≤ B) →
        IntervalIntegrable (fun s => g (t - s) * f s) volume a t := by
      intro f B hf hB
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hgi ⊢
      refine hgi.mul_bdd (c := B) hf.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hB s (Ioc_subset_Icc_self hs)
    have h2 := past_bound ht hg0 (fun s hs => (hJ0 s hs.1).1) (mul_pos h0 (hF t ht).1) hj0 hgi
      (hb (B := M) hJm fun s hs => by rw [abs_of_pos (hJ0 s hs.1).1]; exact (hJ0 s hs.1).2.2)
      (hb (B := A + |C₂| * (t - a)) hlm fun s hs => (hlogJ s hs.1).trans (by
        have := mul_le_mul_of_nonneg_left (show s - a ≤ t - a by linarith [hs.2]) (abs_nonneg C₂)
        linarith))
      (by rw [hμ]; linarith [(htail (t - a) (by linarith)).1]) (by linarith [(hpast t ht).1])
    rw [hμ] at h2
    obtain ⟨h4, h5⟩ := htail (t - a) (by linarith)
    have h6 : (1 - ∫ v in 0..t - a, g v) * (1 + |Real.log (ρ * F t)|) ≤
        C * ((1 + A + |C₂| * (2 / κ)) * Real.exp (-(κ / 2 * (t - a)))) := by
      have h7 := linear_mul_exp_le (A := 1 + A) (B := |C₂|) (x := t - a) hκ (by linarith) (abs_nonneg _) (by linarith)
      calc _ ≤ C * Real.exp (-(κ * (t - a))) * (1 + A + |C₂| * (t - a)) :=
            mul_le_mul h5 (by linarith [hlogN t ht]) (by positivity) (by positivity)
        _ = C * ((1 + A + |C₂| * (t - a)) * Real.exp (-(κ * (t - a)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 hC
    have h8 := mul_le_mul_of_nonneg_left h6 hj0
    have h9 := (hpast t ht).2
    have e : j * (C * ((1 + A + |C₂| * (2 / κ)) * Real.exp (-(κ / 2 * (t - a))))) =
      D * Real.exp (-(κ / 2 * (t - a))) := by rw [hD]; ring
    linarith
  have hE0 : ∀ s, a ≤ s → 0 ≤ E s := fun s hs => (hpast s hs).1.trans (hpast s hs).2
  refine ⟨H * C / κ + (∫ s in Ioi a, E s) + D / (κ / 2), fun t ht => ?_⟩
  have hint : IntervalIntegrable (fun s => ρ * F s - J s + j * (Real.log (J s) - Real.log (ρ * F s))) volume a t :=
    (((hFc.const_mul ρ).intervalIntegrable _ _).sub (hJi t ht)).add (((hli t ht).sub (hNi t ht)).const_mul j)
  refine ⟨hint, ?_⟩
  have hEi : IntervalIntegrable E volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]; exact hE.mono_set Ioc_subset_Ioi_self
  have hxi : IntervalIntegrable (fun s => D * Real.exp (-(κ / 2 * (s - a)))) volume a t :=
    (by fun_prop : Continuous fun s => D * Real.exp (-(κ / 2 * (s - a)))).intervalIntegrable _ _
  have hpi := (integral_past hg hgn ht (hhi t ht)).1
  have h3 : ∫ s in a..t, (ρ * F s - J s + j * (Real.log (J s) - Real.log (ρ * F s))) ≤
      ∫ s in a..t, ((∫ q in a..s, g (s - q) * h q) - h s + E s + D * Real.exp (-(κ / 2 * (s - a)))) := by
    refine intervalIntegral.integral_mono_on ht hint (((hpi.sub (hhi t ht)).add hEi).add hxi) fun s hs => ?_
    have h4 := hmem s hs.1
    simp only [hh] at h4 ⊢
    linarith
  rw [intervalIntegral.integral_add ((hpi.sub (hhi t ht)).add hEi) hxi,
    intervalIntegral.integral_add (hpi.sub (hhi t ht)) hEi, intervalIntegral.integral_sub hpi (hhi t ht)] at h3
  have h4 := hstore t ht
  have h5 := integral_exp_le (a := a) (t := t) (half_pos hκ) hD0
  have h6 : ∫ s in a..t, E s ≤ ∫ s in Ioi a, E s := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_mono_set hE ?_ (ae_of_all _ Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hE0 s (le_of_lt hs)
  linarith

/-! ## The course with a virtual past -/

/-- The infections `j` from time `a` on, after a constant past `j₀`. -/
noncomputable def virtual (a j₀ : ℝ) (j : ℝ → ℝ) (s : ℝ) : ℝ := if s ≤ a then j₀ else j s

variable {f P g j S F : ℝ → ℝ} {T C κ C' B M a j₀ : ℝ}

theorem virtual_of_le {s : ℝ} (h : s ≤ a) : virtual a j₀ j s = j₀ := ite_eq_left h
theorem virtual_of_lt {s : ℝ} (h : a < s) : virtual a j₀ j s = j s := ite_eq_right (not_le.2 h)

/-- **The gap condition.** Along the course with the virtual past the protection does not feed energy into the system for ever. -/
def Gap (f P : ℝ → ℝ) (T a j₀ ρ : ℝ) (j D : ℝ → ℝ) : Prop :=
  ∃ K, ∀ t, a ≤ t → ∫ s in a..t, D (1 - conv P (virtual a j₀ j) s) ≤
    K + ∫ s in a..t, ((1 - ρ) / T * Real.log ((1 - conv P (virtual a j₀ j) s) / ρ) -
      conv f (virtual a j₀ j) s * (1 - ρ / (1 - conv P (virtual a j₀ j) s)))

namespace Regular

theorem v_meas (R : Regular P g j S F B M) : Measurable (virtual a j₀ j) :=
  Measurable.ite measurableSet_Iic measurable_const R.j_meas

theorem v_nonneg (R : Regular P g j S F B M) (h : 0 ≤ j₀) (s : ℝ) : 0 ≤ virtual a j₀ j s := by
  unfold virtual; split_ifs
  · exact h
  · exact R.j_nonneg s

theorem v_le (R : Regular P g j S F B M) (h : 0 ≤ j₀) (s : ℝ) : virtual a j₀ j s ≤ M + j₀ := by
  unfold virtual; split_ifs
  · linarith [R.M_nonneg]
  · linarith [R.j_le s]

theorem v_abs (R : Regular P g j S F B M) (h : 0 ≤ j₀) (s : ℝ) : |virtual a j₀ j s| ≤ M + j₀ := by
  rw [abs_of_nonneg (R.v_nonneg h s)]; exact R.v_le h s

theorem v_sub_abs (R : Regular P g j S F B M) (h : 0 ≤ j₀) (s : ℝ) : |virtual a j₀ j s - j₀| ≤ M + j₀ := by
  rw [abs_le]; constructor <;> linarith [R.v_nonneg (a := a) h s, R.v_le (a := a) h s, R.M_nonneg]

theorem conv_virtual (R : Regular P g j S F B M) (h : 0 ≤ j₀) {q : ℝ → ℝ} (hq : Integrable q) (t : ℝ) :
    conv q (virtual a j₀ j) t = j₀ * (∫ u, q u) + conv q (fun s => virtual a j₀ j s - j₀) t := by
  have h1 := conv_sub (x := virtual a j₀ j) (y := fun _ => j₀) hq R.v_meas measurable_const (R.v_abs (a := a) h)
    (fun _ => by rw [abs_of_nonneg h]; linarith [R.M_nonneg]) t
  have h2 : conv q (fun _ => j₀) t = j₀ * ∫ u, q u := by rw [conv, integral_mul_const, integral_kernel, mul_comm]
  rw [h1, h2]; ring

/-- The derivative of the susceptible fraction with the virtual past. -/
theorem v_deriv (R : Regular P g j S F B M) (L : Law f P T C κ) (h : 0 ≤ j₀) {b : ℝ} (hab : a ≤ b) :
    AEDeriv (fun t => 1 - conv P (virtual a j₀ j) t) (fun t => conv f (virtual a j₀ j) t - j t) a b := by
  have h1 := L.conv_deriv (x := fun s => virtual a j₀ j s - j₀) (R.v_meas.sub_const j₀) (R.v_sub_abs h)
    (fun s hs => by rw [virtual_of_le hs, sub_self]) hab
  have h2 := (AEDeriv.const (1 - j₀ * T) a b).sub h1
  refine (h2.congr_fun hab fun t _ => ?_).congr' (ae_of_all _ fun t ht => ?_)
  · rw [R.conv_virtual h L.P_int, L.P_integral]; ring
  · rw [R.conv_virtual h L.f_int, L.f_integral, virtual_of_lt ht.1]; ring

/-- The virtual past is soon forgotten. -/
theorem v_close (R : Regular P g j S F B M) (L : Law f P T C κ) (h : 0 ≤ j₀) {t : ℝ} (hat : a ≤ t) :
    |(1 - conv P (virtual a j₀ j) t) - S t| ≤ C * (M + j₀) / κ * Real.exp (-(κ * (t - a))) := by
  have h1 := conv_sub L.P_int R.j_meas (R.v_meas (a := a) (j₀ := j₀)) (M := M + j₀)
    (fun s => (R.j_abs s).trans (by linarith)) (R.v_abs h) t
  have e : (1 - conv P (virtual a j₀ j) t) - S t = conv P (fun s => j s - virtual a j₀ j s) t := by
    rw [h1, R.S_eq t]; ring
  rw [e]
  refine L.decays.past_small (fun s => ?_) (fun s hs => by rw [virtual_of_lt hs, sub_self]) hat
  rw [abs_le]
  constructor <;> linarith [R.v_nonneg (a := a) h s, R.v_le (a := a) h s, R.j_nonneg s, R.j_le s]

theorem v_bounds (R : Regular P g j S F B M) (L : Law f P T C κ) (h : 0 ≤ j₀) {s₀ t : ℝ} (hj : T * j₀ ≤ s₀ / 2)
    (hS : s₀ ≤ S t) : s₀ / 2 ≤ 1 - conv P (virtual a j₀ j) t ∧ 1 - conv P (virtual a j₀ j) t ≤ 1 := by
  refine ⟨?_, by linarith [conv_nonneg L.P_nonneg (R.v_nonneg (a := a) h) t]⟩
  have h1 := conv_mono L.P_int L.P_nonneg (R.v_meas (a := a) (j₀ := j₀)) (R.j_meas.add_const j₀) (R.v_abs h)
    (fun s => by rw [abs_of_nonneg (by linarith [R.j_nonneg s])]; linarith [R.j_le s]) (fun s => by
      unfold virtual; split_ifs <;> linarith [R.j_nonneg s]) t
  have h2 := conv_add L.P_int R.j_meas (measurable_const (a := j₀)) (M := M + j₀)
    (fun s => (R.j_abs s).trans (by linarith)) (fun _ => by rw [abs_of_nonneg h]; linarith [R.M_nonneg]) t
  have h3 : conv P (fun _ => j₀) t = T * j₀ := by rw [conv, integral_mul_const, integral_kernel, L.P_integral]
  linarith [R.S_eq t]

theorem v_return (R : Regular P g j S F B M) (L : Law f P T C κ) (h : 0 ≤ j₀) (t : ℝ) :
    0 ≤ conv f (virtual a j₀ j) t ∧ conv f (virtual a j₀ j) t ≤ M + j₀ := by
  refine ⟨conv_nonneg L.f_nonneg (R.v_nonneg h) t, ?_⟩
  have := abs_conv_le L.f_int L.f_nonneg (R.v_abs (a := a) h) t
  rw [L.f_integral, mul_one] at this
  exact (le_abs_self _).trans this

theorem S_tendsto (R : Regular P g j S F B M) (L : Law f P T C κ) (H : Decays g C' κ) {ρ s₀ C₁ C₂ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hR : ρ * ∫ u, g u = 1) (ha : 0 ≤ a) (hs₀ : 0 < s₀) (hS : ∀ t, a ≤ t → s₀ ≤ S t)
    (hF : ∀ t, a ≤ t → 0 < F t) (hlog : ∀ t, a ≤ t → -Real.log (j t) ≤ C₁ + C₂ * t) (h : 0 ≤ j₀) (hj : T * j₀ ≤ s₀ / 2)
    {D : ℝ → ℝ} (hDc : ContinuousOn D (Icc (s₀ / 2) 1)) (hD0 : ∀ x ∈ Icc (s₀ / 2) 1, 0 ≤ D x)
    (hD1 : ∀ x ∈ Icc (s₀ / 2) 1, D x = 0 → x = ρ) (hgap : Gap f P T a j₀ ρ j D) : Tendsto S atTop (𝓝 ρ) := by
  have hT := L.T_pos
  have hκ := L.κ_pos
  have hC := L.decays.C_nonneg
  have hC' := H.C_nonneg
  have hM := R.M_nonneg
  have hB := R.B_nonneg
  set jj := (1 - ρ) / T with hjj
  have hjj0 : 0 ≤ jj := div_nonneg (by linarith) hT.le
  have hF' : ∀ t, a ≤ t → 0 < F t ∧ F t ≤ B := fun t ht => ⟨hF t ht, R.F_le L H (ha.trans ht)⟩
  have hSp : ∀ t, a ≤ t → 0 < S t := fun t ht => hs₀.trans_le (hS t ht)
  have hJ : ∀ t, a ≤ t → 0 < j t ∧ j t ≤ F t := fun t ht => by
    rw [R.j_eq t (ha.trans ht)]
    exact ⟨mul_pos (hSp t ht) (hF t ht), mul_le_of_le_one_left (hF t ht).le (R.S_le_one L t)⟩
  -- the storage of the infections
  obtain ⟨K₁, hK₁⟩ := storage_bound (j := jj) (g := fun u => ρ * g u) (F := F) (J := j) (a := a) (κ := κ)
    (C := ρ * (C' / κ)) (C₁ := C₁) (C₂ := C₂) (M := B)
    (E := fun t => ρ * (C' * M / κ) * Real.exp (-(κ * (t - a)))) hρ0 hjj0 (H.integrable.const_mul ρ)
    (fun u => mul_nonneg hρ0.le (H.nonneg u)) (fun u hu => by simp only [H.neg u hu, mul_zero]) hκ (by positivity)
    (fun u hu => by
      obtain ⟨h1, h2, h3⟩ := H.tail hu
      rw [intervalIntegral.integral_const_mul]
      have e : 1 - ρ * ∫ v in 0..u, g v = ρ * ∫ v in Ioi u, g v := by rw [← h1, mul_sub, hR]
      rw [e]
      exact ⟨mul_nonneg hρ0.le h2, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hρ0.le⟩)
    (R.F_uc H).continuous hF' R.j_meas hJ hlog (by
      have h1 := (integrableOn_exp_mul_Ioi (a := -κ) (neg_lt_zero.2 hκ) a).const_mul
        (ρ * (C' * M / κ) * Real.exp (κ * a))
      refine h1.congr (ae_of_all _ fun t => ?_)
      simp only []
      rw [mul_assoc _ (Real.exp (κ * a)), ← Real.exp_add]
      congr 2
      ring) (fun t ht => by
      have h1 := conv_add H.integrable (R.j_meas.indicator (measurableSet_Iic (a := a)))
        (R.j_meas.indicator (measurableSet_Ioi (a := a))) (M := M)
        (fun s => (abs_of_nonneg (indicator_nonneg (fun s _ => R.j_nonneg s) s)).trans_le
          ((indicator_le_self' (fun s _ => R.j_nonneg s) s).trans (R.j_le s)))
        (fun s => (abs_of_nonneg (indicator_nonneg (fun s _ => R.j_nonneg s) s)).trans_le
          ((indicator_le_self' (fun s _ => R.j_nonneg s) s).trans (R.j_le s))) t
      have e1 : (fun s => (Iic a).indicator j s + (Ioi a).indicator j s) = j := by
        funext s
        rcases le_or_gt s a with hs | hs
        · simp [hs]
        · simp [hs]
      rw [e1, ← R.F_eq t] at h1
      have e2 : ∫ s in a..t, ρ * g (t - s) * j s = ρ * conv g ((Ioi a).indicator j) t := by
        rw [conv, ← conv_eq H.neg j ht, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
      have h2 := conv_nonneg H.nonneg (x := (Iic a).indicator j) (indicator_nonneg fun s _ => R.j_nonneg s) t
      have h3 := H.past_small (x := (Iic a).indicator j) (M := M) (a := a) (t := t)
        (fun s => (abs_of_nonneg (indicator_nonneg (fun s _ => R.j_nonneg s) s)).trans_le
          ((indicator_le_self' (fun s _ => R.j_nonneg s) s).trans (R.j_le s)))
        (fun s hs => indicator_of_notMem (show s ∉ Iic a from not_le.2 hs) _) ht
      have h4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) hρ0.le
      have h5 := mul_nonneg hρ0.le h2
      rw [e2, h1]
      constructor <;> linarith)
  -- the course with the virtual past
  set v := virtual a j₀ j with hv
  set S₁ : ℝ → ℝ := fun t => 1 - conv P v t with hS₁
  set r : ℝ → ℝ := conv f v with hr
  have hd : ∀ t, a ≤ t → AEDeriv S₁ (fun t => r t - j t) a t := fun t ht => R.v_deriv L h ht
  have hS₁b : ∀ t, a ≤ t → s₀ / 2 ≤ S₁ t ∧ S₁ t ≤ 1 := fun t ht => R.v_bounds L h hj (hS t ht)
  have hrb : ∀ t, 0 ≤ r t ∧ r t ≤ M + j₀ := R.v_return L h
  have hvc : ∀ {q : ℝ → ℝ}, Integrable q → Continuous (conv q v) := fun hq =>
    (conv_uc hq R.v_meas (R.v_abs h)).continuous
  have hS₁c : Continuous S₁ := continuous_const.sub (hvc L.P_int)
  have hrc : Continuous r := hvc L.f_int
  set e₀ := C * (M + j₀) / κ with he₀
  have he₀0 : 0 ≤ e₀ := by positivity
  set e₁ := (2 * ρ * B / s₀ + jj / s₀) * e₀ with he₁
  have he₁0 : 0 ≤ e₁ := by positivity
  obtain ⟨K₂, hK₂⟩ := hgap
  set U : ℝ → ℝ := fun t => S₁ t - ρ * Real.log (S₁ t) with hU
  have hU0 : ∀ t, a ≤ t → 0 ≤ U t := fun t ht => by
    obtain ⟨h1, h2⟩ := hS₁b t ht
    exact sub_mul_log_nonneg (by linarith) h2 hρ0.le
  have hUd : ∀ t, a ≤ t → AEDeriv U (fun t => (r t - j t) - ρ * ((S₁ t)⁻¹ * (r t - j t))) a t := fun t ht =>
    (hd t ht).sub (((hd t ht).comp ht isOpen_Ioi (fun x hx => Real.hasDerivAt_log (ne_of_gt hx))
      (continuousOn_inv₀.mono fun x hx => ne_of_gt hx) fun s hs => by
        have := (hS₁b s hs.1).1
        show (0 : ℝ) < S₁ s
        linarith).const_mul ρ)
  -- the balance
  have hbal : ∀ t, a ≤ t → ∫ s in a..t, D (S₁ s) ≤ U a + K₁ + K₂ + e₁ / κ := by
    intro t ht
    have h1 := (hUd t ht).integral_eq ht
    have hpos : ∀ s ∈ Icc a t, S₁ s ≠ 0 := fun s hs => by have := (hS₁b s hs.1).1; linarith
    have hGi : IntervalIntegrable (fun s => jj * Real.log (S₁ s / ρ) - r s * (1 - ρ / S₁ s)) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      refine ContinuousOn.sub (continuousOn_const.mul (ContinuousOn.log (hS₁c.div_const ρ).continuousOn
        fun s hs => div_ne_zero (hpos s hs) hρ0.ne')) (hrc.continuousOn.mul
          (continuousOn_const.sub (continuousOn_const.div hS₁c.continuousOn hpos)))
    have hXi : IntervalIntegrable (fun s => e₁ * Real.exp (-(κ * (s - a)))) volume a t :=
      (by fun_prop : Continuous fun s => e₁ * Real.exp (-(κ * (s - a)))).intervalIntegrable _ _
    have h2 : ∫ s in a..t, ((r s - j s) - ρ * ((S₁ s)⁻¹ * (r s - j s))) ≤
        ∫ s in a..t, ((ρ * F s - j s + jj * (Real.log (j s) - Real.log (ρ * F s))) -
          (jj * Real.log (S₁ s / ρ) - r s * (1 - ρ / S₁ s)) + e₁ * Real.exp (-(κ * (s - a)))) := by
      refine intervalIntegral.integral_mono_on ht ((hUd t ht).intervalIntegrable ht)
        (((hK₁ t ht).1.sub hGi).add hXi) fun s hs => ?_
      have hs0 := ha.trans hs.1
      obtain ⟨b1, b2⟩ := hS₁b s hs.1
      have b0 : 0 < S₁ s := by linarith
      have hF1 := hF' s hs.1
      have hS1 := hSp s hs.1
      have hc := R.v_close L h hs.1
      set x := Real.exp (-(κ * (s - a))) with hx
      have hx0 : 0 < x := Real.exp_pos _
      change |S₁ s - S s| ≤ e₀ * x at hc
      have hex : 0 ≤ e₀ * x := by positivity
      have h3 : ρ * F s * (S s / S₁ s) ≤ ρ * F s + 2 * ρ * B / s₀ * (e₀ * x) := by
        have h4 : S s / S₁ s - 1 ≤ 2 / s₀ * (e₀ * x) := by
          have e : S s / S₁ s - 1 = (S s - S₁ s) / S₁ s := by field_simp
          rw [e, div_le_iff₀ b0]
          have h5 : S s - S₁ s ≤ e₀ * x := by linarith [(abs_le.1 hc).1]
          have h6 : 1 ≤ 2 / s₀ * S₁ s := by rw [div_mul_eq_mul_div, le_div_iff₀ hs₀]; linarith
          nlinarith [mul_le_mul_of_nonneg_left h6 hex]
        have h7 := mul_le_mul_of_nonneg_left h4 (mul_pos hρ0 hF1.1).le
        have h8 : ρ * F s * (2 / s₀ * (e₀ * x)) ≤ ρ * B * (2 / s₀ * (e₀ * x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF1.2 hρ0.le) (by positivity)
        have e : ρ * B * (2 / s₀ * (e₀ * x)) = 2 * ρ * B / s₀ * (e₀ * x) := by ring
        linarith
      have h4 : Real.log (S₁ s) - Real.log (S s) ≤ 1 / s₀ * (e₀ * x) := by
        rw [← Real.log_div b0.ne' hS1.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos b0 hS1)).trans ?_
        have e : S₁ s / S s - 1 = (S₁ s - S s) / S s := by field_simp
        rw [e, div_le_iff₀ hS1]
        have h5 : S₁ s - S s ≤ e₀ * x := (abs_le.1 hc).2
        have h6 : 1 ≤ 1 / s₀ * S s := by rw [div_mul_eq_mul_div, le_div_iff₀ hs₀]; linarith [hS s hs.1]
        nlinarith [mul_le_mul_of_nonneg_left h6 hex]
      have h5 := mul_le_mul_of_nonneg_left h4 hjj0
      have e1 : Real.log (S₁ s / ρ) = Real.log (S₁ s) - Real.log ρ := Real.log_div b0.ne' hρ0.ne'
      have e2 : Real.log (j s) = Real.log (S s) + Real.log (F s) := by
        rw [R.j_eq s hs0, Real.log_mul hS1.ne' hF1.1.ne']
      have e3 : Real.log (ρ * F s) = Real.log ρ + Real.log (F s) := Real.log_mul hρ0.ne' hF1.1.ne'
      have e4 : ρ * F s * (S s / S₁ s) = ρ * ((S₁ s)⁻¹ * j s) := by rw [R.j_eq s hs0]; ring
      have e5 : e₁ * x = 2 * ρ * B / s₀ * (e₀ * x) + jj * (1 / s₀ * (e₀ * x)) := by rw [he₁]; ring
      have e6 : ρ * ((S₁ s)⁻¹ * (r s - j s)) = r s * (ρ / S₁ s) - ρ * ((S₁ s)⁻¹ * j s) := by ring
      rw [e1, e2, e3, e5, e6]
      rw [e4] at h3
      linarith
    rw [h1, intervalIntegral.integral_add ((hK₁ t ht).1.sub hGi) hXi,
      intervalIntegral.integral_sub (hK₁ t ht).1 hGi] at h2
    have h3 := (hK₁ t ht).2
    have h4 := hK₂ t ht
    have h5 := integral_exp_le (a := a) (t := t) hκ he₁0
    have h6 := hU0 t ht
    linarith
  have hS₁t : Tendsto S₁ atTop (𝓝 ρ) :=
    tendsto_of_integral_bounded (a := a) (L := M + j₀) isCompact_Icc hDc hD0 hD1 hS₁b
      (fun s t hs hst => by
        rw [Real.dist_eq]
        refine abs_sub_le_of_deriv ((hd t (hs.trans hst)).mono hs hst le_rfl) hst fun q _ => ?_
        rw [abs_le]
        constructor <;> linarith [hrb q, R.j_nonneg q, R.j_le q]) hbal
  have hdiff : Tendsto (fun t => S₁ t - S t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => e₀ * Real.exp (-(κ * (t - a)))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t => κ * (t - a)) atTop atTop :=
        (tendsto_atTop_add_const_right _ (-a) tendsto_id).const_mul_atTop hκ
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul e₀
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop a] with t ht using R.v_close L h ht
  simpa using hS₁t.sub hdiff

end Regular

end SIRS.GammaProtection
