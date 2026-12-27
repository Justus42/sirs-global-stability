module

public import SIRS.InfectionAge.Convolution
public import SIRS.InfectionAge.Energy
public import SIRS.InfectionAge.Settle

@[expose] public section

/-!
# The Lyapunov function along a course

`state_tendsto` is section 4 of `verallgemeinerung/schutzverlauf-sirs-lean/BEWEIS.md`: from a time `a` on, at which the infection is
present, the energy of the state together with the storage of the past infections falls up to an error with finite
integral. So the losses have a finite integral, and the state tends to the equilibrium.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

open SIRS.AgeStructure

/-- Jensen's inequality for the logarithm, in the form of a tangent, if only a part of the past is known. `N` is the force of
infection divided by `R0`. -/
theorem past_bound {g J : ℝ → ℝ} {a t N j : ℝ} (hat : a ≤ t) (hg0 : ∀ u, 0 ≤ g u)
    (hJ0 : ∀ s ∈ Icc a t, 0 < J s) (hN : 0 < N) (hj : 0 ≤ j)
    (hi0 : IntervalIntegrable (fun s => g (t - s)) volume a t)
    (hi1 : IntervalIntegrable (fun s => g (t - s) * J s) volume a t)
    (hi2 : IntervalIntegrable (fun s => g (t - s) * Real.log (J s)) volume a t)
    (hμ : ∫ s in a..t, g (t - s) ≤ 1) (hle : ∫ s in a..t, g (t - s) * J s ≤ N) :
    N - j * Real.log N ≤ (∫ s in a..t, g (t - s) * (J s - j * Real.log (J s))) +
      (N - ∫ s in a..t, g (t - s) * J s) + j * ((1 - ∫ s in a..t, g (t - s)) * (1 + |Real.log N|)) := by
  set μ := ∫ s in a..t, g (t - s) with hμd
  have h1 : ∫ s in a..t, g (t - s) * Real.log (J s) ≤
      ∫ s in a..t, (g (t - s) * (Real.log N - 1) + g (t - s) * J s * N⁻¹) := by
    refine intervalIntegral.integral_mono_on hat hi2 ((hi0.mul_const _).add (hi1.mul_const _)) fun s hs => ?_
    have h2 := Real.log_le_sub_one_of_pos (div_pos (hJ0 s hs) hN)
    rw [Real.log_div (hJ0 s hs).ne' hN.ne', div_eq_mul_inv] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (hg0 (t - s))
    linarith
  rw [intervalIntegral.integral_add (hi0.mul_const _) (hi1.mul_const _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, ← hμd] at h1
  have h2 : (∫ s in a..t, g (t - s) * J s) * N⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hN]; exact hle
  have h3 : ∫ s in a..t, g (t - s) * (J s - j * Real.log (J s)) =
      (∫ s in a..t, g (t - s) * J s) - j * ∫ s in a..t, g (t - s) * Real.log (J s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 (hi2.const_mul j)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [h3]
  have h4 : ∫ s in a..t, g (t - s) * Real.log (J s) ≤ Real.log N + (1 - μ) * (1 + |Real.log N|) := by
    have h5 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log N)) (sub_nonneg.2 hμ)
    linarith
  linarith [mul_le_mul_of_nonneg_left h4 hj]

theorem intervalIntegrable_of_le_continuous {f G : ℝ → ℝ} (hf : Measurable f) {a t : ℝ} (hat : a ≤ t)
    (hG : Continuous G) (h : ∀ s ∈ Icc a t, |f s| ≤ G s) : IntervalIntegrable f volume a t := by
  refine (hG.intervalIntegrable a t).mono_fun' hf.aestronglyMeasurable ?_
  rw [uIoc_of_le hat]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using h s (Ioc_subset_Icc_self hs)

/-- A function with bounded derivative is Lipschitz. -/
theorem abs_sub_le_of_deriv {f f' : ℝ → ℝ} {a b L : ℝ} (H : AEDeriv f f' a b) (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, |f' t| ≤ L) : |f b - f a| ≤ L * (b - a) := by
  have h1 := ((AEDeriv.id_mul L a b).sub H).le_of_nonneg hab
    (ae_of_all _ fun t ht => by linarith [(abs_le.1 (h t ht)).2])
  have h2 := ((AEDeriv.id_mul L a b).add H).le_of_nonneg hab
    (ae_of_all _ fun t ht => by linarith [(abs_le.1 (h t ht)).1])
  rw [abs_le]
  constructor <;> linarith

/-- A linear function times a decaying exponential decays, at half the rate. -/
theorem linear_mul_exp_le {A B κ x : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) :
    (A + B * x) * Real.exp (-(κ * x)) ≤ (A + B * (2 / κ)) * Real.exp (-(κ / 2 * x)) := by
  have h1 : x ≤ 2 / κ * Real.exp (κ / 2 * x) := by
    have := Real.add_one_le_exp (κ / 2 * x)
    calc x = 2 / κ * (κ / 2 * x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 1 ≤ Real.exp (κ / 2 * x) := Real.one_le_exp (by positivity)
  have e : Real.exp (-(κ / 2 * x)) = Real.exp (κ / 2 * x) * Real.exp (-(κ * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left h1 hB, mul_le_mul_of_nonneg_left h2 hA]

theorem integral_exp_le {κ D a t : ℝ} (hκ : 0 < κ) (hD : 0 ≤ D) :
    ∫ s in a..t, D * Real.exp (-(κ * (s - a))) ≤ D / κ := by
  have h1 : ∀ s, HasDerivAt (fun s => -(D / κ) * Real.exp (-(κ * (s - a)))) (D * Real.exp (-(κ * (s - a)))) s := by
    intro s
    have h2 := ((((hasDerivAt_id s).sub_const a).const_mul κ).neg.exp).const_mul (-(D / κ))
    refine h2.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
    ((by fun_prop : Continuous fun s => D * Real.exp (-(κ * (s - a)))).intervalIntegrable _ _)]
  have h3 : 0 ≤ D / κ * Real.exp (-(κ * (t - a))) := by positivity
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  linarith

theorem integral_exp_le' {κ D a t : ℝ} (hκ : 0 < κ) (hD : 0 ≤ D) :
    ∫ s in a..t, D * Real.exp (-(κ * (t - s))) ≤ D / κ := by
  have h1 := intervalIntegral.integral_comp_sub_left (fun s => D * Real.exp (-(κ * (s - a)))) (t + a) (a := a) (b := t)
  have h2 := integral_exp_le (a := a) (t := t) hκ hD
  rw [show t + a - t = a by ring, show t + a - a = t by ring] at h1
  rw [← h1] at h2
  refine le_of_eq_of_le (intervalIntegral.integral_congr fun s _ => ?_) h2
  rw [show t - s = t + a - s - a by ring]

theorem state_tendsto {c d m ρ a κ C C₁ C₂ M : ℝ} {g S z F J E : ℝ → ℝ} (hc : 0 < c) (hd : 0 < d) (hm : 0 ≤ m)
    (h0 : 0 < ρ) (h1 : ρ < 1) (hg : Integrable g) (hg0 : ∀ u, 0 ≤ g u) (hgn : ∀ u < 0, g u = 0) (hκ : 0 < κ)
    (hC : 0 ≤ C) (htail : ∀ u, 0 ≤ u → 0 ≤ 1 - ∫ v in 0..u, g v ∧ 1 - ∫ v in 0..u, g v ≤ C * Real.exp (-(κ * u)))
    (hS : ∀ b, a ≤ b → AEDeriv S (fun t => m * (1 - S t) + d * z t - S t * F t) a b)
    (hz : ∀ b, a ≤ b → AEDeriv z (fun t => c * (1 - S t) - (c + d + m) * z t) a b)
    (hS0 : ∀ t, a ≤ t → 0 < S t ∧ S t ≤ 1) (hz0 : ∀ t, a ≤ t → 0 < z t ∧ z t ≤ 1)
    (hF : ∀ t, a ≤ t → 0 < F t ∧ F t ≤ M) (hJm : Measurable J) (hJ : ∀ t, a ≤ t → J t = S t * F t)
    (hlog : ∀ t, a ≤ t → -Real.log (J t) ≤ C₁ + C₂ * t) (hE : IntegrableOn E (Ioi a))
    (hpast : ∀ t, a ≤ t → 0 ≤ ρ * F t - ∫ s in a..t, g (t - s) * J s ∧
      ρ * F t - ∫ s in a..t, g (t - s) * J s ≤ E t) :
    Tendsto (fun t => (S t, z t)) atTop (𝓝 (ρ, c * (1 - ρ) / (c + d + m))) := by
  have hsum : 0 < c + d + m := by linarith
  have hρ : 0 < 1 - ρ := by linarith
  set j := (1 - ρ) * (m + c * d / (c + d + m)) with hj
  have hj0 : 0 ≤ j := by positivity
  have hM : 0 < M := (hF a le_rfl).1.trans_le (hF a le_rfl).2
  have hJ0 : ∀ t, a ≤ t → 0 < J t ∧ J t ≤ F t ∧ J t ≤ M := fun t ht => by
    have h2 := hS0 t ht
    have h3 := hF t ht
    rw [hJ t ht]
    have h4 : S t * F t ≤ F t := mul_le_of_le_one_left h3.1.le h2.2
    exact ⟨mul_pos h2.1 h3.1, h4, h4.trans h3.2⟩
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
  -- the balance
  have hcont : ∀ t, a ≤ t → ContinuousOn S (Icc a t) ∧ ContinuousOn z (Icc a t) := fun t ht =>
    ⟨(hS t ht).continuousOn ht, (hz t ht).continuousOn ht⟩
  have hlossi : ∀ t, a ≤ t → IntervalIntegrable (fun s => loss c d m ρ (S s) (z s)) volume a t := fun t ht => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (loss_continuousOn c d m h0).comp ((hcont t ht).1.prodMk (hcont t ht).2) fun s hs =>
      ⟨(hS0 s hs.1).1, (hz0 s hs.1).1⟩
  set B := energy c d m ρ (S a) (z a) + H * C / κ + (∫ s in Ioi a, E s) + D / (κ / 2) with hB
  have hE0 : ∀ s, a ≤ s → 0 ≤ E s := fun s hs => (hpast s hs).1.trans (hpast s hs).2
  have hbal : ∀ t, a ≤ t → energy c d m ρ (S t) (z t) + ∫ s in a..t, loss c d m ρ (S s) (z s) ≤ B := by
    intro t ht
    have hU := energy_deriv (ρ := ρ) ht (hS t ht) (hz t ht) (fun s hs => (hS0 s hs.1).1) (fun s hs => (hz0 s hs.1).1)
    have h2 := hU.integral_eq ht
    have hUi := hU.intervalIntegrable ht
    have hEi : IntervalIntegrable E volume a t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]; exact hE.mono_set Ioc_subset_Ioi_self
    have hxi : IntervalIntegrable (fun s => D * Real.exp (-(κ / 2 * (s - a)))) volume a t :=
      (by fun_prop : Continuous fun s => D * Real.exp (-(κ / 2 * (s - a)))).intervalIntegrable _ _
    have hpi := (integral_past hg hgn ht (hhi t ht)).1
    have h3 : ∫ s in a..t, ((1 - ρ) * (m + c * d / (c + d + m)) * Real.log (S s / ρ) - S s * F s + ρ * F s -
        loss c d m ρ (S s) (z s)) ≤ ∫ s in a..t, ((∫ q in a..s, g (s - q) * h q) - h s + E s +
          D * Real.exp (-(κ / 2 * (s - a))) - loss c d m ρ (S s) (z s)) := by
      refine intervalIntegral.integral_mono_on ht hUi
        ((((hpi.sub (hhi t ht)).add hEi).add hxi).sub (hlossi t ht)) fun s hs => ?_
      have h4 := hmem s hs.1
      have h5 : Real.log (S s / ρ) = Real.log (J s) - Real.log (ρ * F s) := by
        have h6 := (hF s hs.1).1.ne'
        have h7 := (hS0 s hs.1).1.ne'
        rw [hJ s hs.1, Real.log_div h7 h0.ne', Real.log_mul h7 h6, Real.log_mul h0.ne' h6]
        ring
      rw [h5, ← hJ s hs.1, ← hj]
      simp only [hh] at h4 ⊢
      linarith
    rw [h2, intervalIntegral.integral_sub (((hpi.sub (hhi t ht)).add hEi).add hxi) (hlossi t ht),
      intervalIntegral.integral_add ((hpi.sub (hhi t ht)).add hEi) hxi,
      intervalIntegral.integral_add (hpi.sub (hhi t ht)) hEi, intervalIntegral.integral_sub hpi (hhi t ht)] at h3
    have h4 := hstore t ht
    have h5 := integral_exp_le (a := a) (t := t) (half_pos hκ) hD0
    have h6 : ∫ s in a..t, E s ≤ ∫ s in Ioi a, E s := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_mono_set hE ?_ (ae_of_all _ Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hE0 s (le_of_lt hs)
    linarith
  have hl0 : ∀ s, a ≤ s → 0 ≤ loss c d m ρ (S s) (z s) := fun s hs =>
    loss_nonneg hc hd hm h0 h1 (hS0 s hs).1 (hS0 s hs).2 (hz0 s hs).1
  obtain ⟨ε, hε, hlow⟩ := exists_lower_bound hc hd hm h0 h1 B
  have hin : ∀ t, a ≤ t → (S t, z t) ∈ Icc ε 1 ×ˢ Icc ε 1 := fun t ht => by
    have h2 : 0 ≤ ∫ s in a..t, loss c d m ρ (S s) (z s) := intervalIntegral.integral_nonneg ht fun s hs => hl0 s hs.1
    have h3 := hlow (S t) (z t) (hS0 t ht).1 (hS0 t ht).2 (hz0 t ht).1 (hz0 t ht).2 (by linarith [hbal t ht])
    exact ⟨⟨h3.1, (hS0 t ht).2⟩, ⟨h3.2, (hz0 t ht).2⟩⟩
  have hsub : (Icc ε 1 ×ˢ Icc ε 1 : Set (ℝ × ℝ)) ⊆ Ioi 0 ×ˢ Ioi 0 :=
    prod_mono (fun x hx => hε.trans_le hx.1) fun x hx => hε.trans_le hx.1
  refine tendsto_of_integral_bounded (a := a) (L := c + d + m + M) (B := B) (isCompact_Icc.prod isCompact_Icc)
    ((loss_continuousOn c d m h0).mono hsub)
    (fun p hp => loss_nonneg hc hd hm h0 h1 (hsub hp).1 hp.1.2 (hsub hp).2)
    (fun p hp hp0 => Prod.ext_iff.2 (eq_of_loss_eq_zero hc hd hm h0 h1 (hsub hp).1 hp.1.2 (hsub hp).2 hp0)) hin
    (fun s t hs hst => ?_) fun t ht => ?_
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_sub_le_of_deriv ((hS t (hs.trans hst)).mono hs hst le_rfl) hst fun r hr => ?_)
      (abs_sub_le_of_deriv ((hz t (hs.trans hst)).mono hs hst le_rfl) hst fun r hr => ?_)
    · have ha : a ≤ r := hs.trans hr.1.le
      have h2 := hS0 r ha
      have h3 := hz0 r ha
      have h4 := hJ0 r ha
      rw [hJ r ha] at h4
      have h5 := mul_le_mul_of_nonneg_left h3.2 hd.le
      have h6 := mul_le_mul_of_nonneg_left (show 1 - S r ≤ 1 by linarith) hm
      have h7 := mul_nonneg hd.le h3.1.le
      have h8 := mul_nonneg hm (show 0 ≤ 1 - S r by linarith)
      rw [abs_le]
      constructor <;> linarith
    · have ha : a ≤ r := hs.trans hr.1.le
      have h2 := hS0 r ha
      have h3 := hz0 r ha
      have h5 := mul_le_mul_of_nonneg_left h3.2 hsum.le
      have h6 := mul_le_mul_of_nonneg_left (show 1 - S r ≤ 1 by linarith) hc.le
      have h7 := mul_nonneg hsum.le h3.1.le
      have h8 := mul_nonneg hc.le (show 0 ≤ 1 - S r by linarith)
      rw [abs_le]
      constructor <;> linarith
  · have h2 := energy_nonneg hc hd hm h0 h1 (hS0 t ht).1 (hS0 t ht).2 (hz0 t ht).1 (hz0 t ht).2
    linarith [hbal t ht]

end SIRS.InfectionAge
