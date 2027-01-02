module

public import SIRS.MixedProtection.Key
public import SIRS.MixedProtection.Protection
public import SIRS.MixedProtection.Course

@[expose] public section

/-!
# The energy estimate

`Flow` collects what is needed of the course with the virtual past: the numbers `v` and `u i`, which are the infectious and those with
protection of type `i` divided by their values at the equilibrium. `Flow.gap` turns the pointwise inequality `mixture` into an
estimate for the integrals, and `gap` applies it to the model.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.AgeStructure SIRS.InfectionAge SIRS.GammaProtection

theorem aederiv_sum {ι : Type*} (s : Finset ι) {f f' : ι → ℝ → ℝ} {a b : ℝ} (h : ∀ i, AEDeriv (f i) (f' i) a b) :
    AEDeriv (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, f' i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AEDeriv.const 0 a b
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

/-- The primitive of `hfun`. -/
noncomputable def pfun (β x : ℝ) : ℝ := (3 / (3 + β) - 3 / 20) * ((x - 1) ^ 2 / 2) + 3 / 20 * (x - 1 - Real.log x)

theorem pfun_deriv (β : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (pfun β) (hfun β x) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / 2) (x - 1) x :=
    ((((hasDerivAt_id x).sub_const 1).pow 2).div_const 2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun x : ℝ => x - 1 - Real.log x) (1 - 1 / x) x :=
    (((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx.ne')).congr_deriv (by rw [one_div])
  exact (h1.const_mul _).add (h2.const_mul _)

theorem hfun_continuousOn (β : ℝ) : ContinuousOn (hfun β) (Ioi 0) := by
  have h2 : ContinuousOn (fun s : ℝ => 1 / s) (Ioi 0) := continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx
  unfold hfun
  fun_prop

theorem pfun_nonneg {β x : ℝ} (hκ : 0 ≤ 3 / (3 + β) - 3 / 20) (hx : 0 < x) : 0 ≤ pfun β x := by
  have h1 := Real.log_le_sub_one_of_pos hx
  exact add_nonneg (mul_nonneg hκ (by positivity)) (mul_nonneg (by norm_num) (by linarith))

/-- The course in the variables of the inequality. Type `i` has the probability `p i`, its protection ends with rate `g i`, and the
infectious stage with rate `κ`. -/
structure Flow {n : ℕ} (p g : Fin n → ℝ) (κ β U a : ℝ) (v : ℝ → ℝ) (u : Fin n → ℝ → ℝ) : Prop where
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i ≤ 1
  g_pos : ∀ i, 0 < g i
  κ_pos : 0 < κ
  β_pos : 0 < β
  le_nine : β + β * ∑ i, p i * (κ / g i) ≤ 9
  longest : ∀ i, 0 < p i → β * (κ / g i) ≤ β * (∑ i, p i * (κ / g i)) + 9
  v_pos : ∀ t, a ≤ t → 0 < v t
  u_pos : ∀ i t, a ≤ t → 0 < u i t
  u_le : ∀ i t, a ≤ t → u i t ≤ U
  u_deriv : ∀ i t, a ≤ t → AEDeriv (u i) (fun t => g i * (v t - u i t)) a t

namespace Flow

variable {n : ℕ} {p g : Fin n → ℝ} {κ β U a : ℝ} {v : ℝ → ℝ} {u : Fin n → ℝ → ℝ}

/-- The deviation of those protected after the infectious stage. -/
noncomputable def dev (p g : Fin n → ℝ) (κ : ℝ) (u : Fin n → ℝ → ℝ) (t : ℝ) : ℝ := ∑ i, p i * (κ / g i) * (u i t - 1)

/-- The mean of `v` and `u i`. -/
noncomputable def avg (p : Fin n → ℝ) (v : ℝ → ℝ) (u : Fin n → ℝ → ℝ) (t : ℝ) : ℝ := (1 - ∑ i, p i) * v t + ∑ i, p i * u i t

/-- The derivative of the energy. -/
noncomputable def rate (p g : Fin n → ℝ) (κ β : ℝ) (v : ℝ → ℝ) (u : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  β * ∑ i, p i * (hfun β (u i t) * (v t - u i t)) + β * ∑ i, p i * (κ / g i) * ((u i t - 1) * (v t - u i t)) -
    β * dev p g κ u t * (v t - avg p v u t)

/-- The energy. -/
noncomputable def energy (p g : Fin n → ℝ) (κ β : ℝ) (u : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  β * ∑ i, p i / g i * pfun β (u i t) + β * ∑ i, p i * (κ / g i) / g i * ((u i t - 1) ^ 2 / 2) -
    β / κ * (dev p g κ u t ^ 2 / 2)

theorem kappa_one (H : Flow p g κ β U a v u) : 0 ≤ 3 / (3 + β) - 3 / 20 := by
  have h1 : 0 ≤ ∑ i, p i * (κ / g i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (H.p_nonneg i) (div_pos H.κ_pos (H.g_pos i)).le
  have h2 := H.β_pos
  rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith [H.le_nine, mul_nonneg h2.le h1]

theorem sq_deriv {f f' : ℝ → ℝ} {a b : ℝ} (h : AEDeriv f f' a b) (hab : a ≤ b) :
    AEDeriv (fun t => f t ^ 2 / 2) (fun t => f t * f' t) a b :=
  h.comp hab isOpen_univ (F := fun x => x ^ 2 / 2) (F' := fun x => x)
    (fun x _ => ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by simp)) continuousOn_id fun _ _ => mem_univ _

theorem energy_deriv (H : Flow p g κ β U a v u) {t : ℝ} (ht : a ≤ t) :
    AEDeriv (energy p g κ β u) (rate p g κ β v u) a t := by
  have hg := fun i => (H.g_pos i).ne'
  have hκ := H.κ_pos.ne'
  have h1 : AEDeriv (fun t => ∑ i, p i / g i * pfun β (u i t))
      (fun t => ∑ i, p i / g i * (hfun β (u i t) * (g i * (v t - u i t)))) a t := aederiv_sum _ fun i =>
    ((H.u_deriv i t ht).comp ht isOpen_Ioi (fun x hx => pfun_deriv β hx) (hfun_continuousOn β)
      fun s hs => H.u_pos i s hs.1).const_mul _
  have hu1 : ∀ i, AEDeriv (fun t => u i t - 1) (fun t => g i * (v t - u i t)) a t := fun i =>
    ((H.u_deriv i t ht).sub (AEDeriv.const 1 a t)).congr_deriv fun t => by ring
  have h2 : AEDeriv (fun t => ∑ i, p i * (κ / g i) / g i * ((u i t - 1) ^ 2 / 2))
      (fun t => ∑ i, p i * (κ / g i) / g i * ((u i t - 1) * (g i * (v t - u i t)))) a t := aederiv_sum _ fun i =>
    (sq_deriv (hu1 i) ht).const_mul _
  have h3 : AEDeriv (dev p g κ u) (fun t => ∑ i, p i * (κ / g i) * (g i * (v t - u i t))) a t :=
    aederiv_sum _ fun i => (hu1 i).const_mul _
  refine (((h1.const_mul β).add (h2.const_mul β)).sub ((sq_deriv h3 ht).const_mul (β / κ))).congr_deriv fun t => ?_
  have e1 : ∑ i, p i / g i * (hfun β (u i t) * (g i * (v t - u i t))) = ∑ i, p i * (hfun β (u i t) * (v t - u i t)) :=
    Finset.sum_congr rfl fun i _ => by have := hg i; field_simp
  have e2 : ∑ i, p i * (κ / g i) / g i * ((u i t - 1) * (g i * (v t - u i t))) =
      ∑ i, p i * (κ / g i) * ((u i t - 1) * (v t - u i t)) :=
    Finset.sum_congr rfl fun i _ => by have := hg i; field_simp
  have e3 : ∑ i, p i * (κ / g i) * (g i * (v t - u i t)) = κ * (v t - avg p v u t) := by
    have e4 : v t - avg p v u t = ∑ i, p i * (v t - u i t) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, avg]; ring
    rw [e4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by have := hg i; field_simp
  have e4 : β / κ * (dev p g κ u t * (κ * (v t - avg p v u t))) = β * dev p g κ u t * (v t - avg p v u t) := by field_simp
  rw [e1, e2, e3, rate, e4]

theorem energy_ge (H : Flow p g κ β U a v u) : ∃ K, ∀ t, a ≤ t → -K ≤ energy p g κ β u t := by
  have hβ := H.β_pos
  have hκ := H.κ_pos
  have hσ : ∀ i, 0 ≤ p i * (κ / g i) := fun i => mul_nonneg (H.p_nonneg i) (div_pos hκ (H.g_pos i)).le
  refine ⟨β / κ * ((∑ i, p i * (κ / g i) * (1 + |U|)) ^ 2 / 2), fun t ht => ?_⟩
  have h1 : 0 ≤ ∑ i, p i / g i * pfun β (u i t) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (H.p_nonneg i) (H.g_pos i).le) (pfun_nonneg H.kappa_one (H.u_pos i t ht))
  have h2 : 0 ≤ ∑ i, p i * (κ / g i) / g i * ((u i t - 1) ^ 2 / 2) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hσ i) (H.g_pos i).le) (by positivity)
  have h3 : |dev p g κ u t| ≤ ∑ i, p i * (κ / g i) * (1 + |U|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hσ i)]
    refine mul_le_mul_of_nonneg_left ?_ (hσ i)
    have h4 := H.u_pos i t ht
    have h5 := (H.u_le i t ht).trans (le_abs_self U)
    rw [abs_le]
    constructor <;> linarith
  have h4 : dev p g κ u t ^ 2 ≤ (∑ i, p i * (κ / g i) * (1 + |U|)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h5 : β / κ * (dev p g κ u t ^ 2 / 2) ≤ β / κ * ((∑ i, p i * (κ / g i) * (1 + |U|)) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [energy]
  linarith [mul_nonneg hβ.le h1, mul_nonneg hβ.le h2]

/-- **The estimate for the integrals.** -/
theorem gap (H : Flow p g κ β U a v u) {s : ℝ → ℝ} (hs : ∀ t, a ≤ t → s t = 1 + β * (1 - v t - dev p g κ u t))
    (hs0 : ∀ t, a ≤ t → 0 < s t) (hs9 : ∀ t, a ≤ t → s t - 1 ≤ 9) (hsc : ContinuousOn s (Ici a))
    (hmc : ContinuousOn (avg p v u) (Ici a)) :
    ∃ K, ∀ t, a ≤ t → ∫ τ in a..t, gain (s τ) ≤ K + ∫ τ in a..t, (Real.log (s τ) - avg p v u τ * (1 - 1 / s τ)) := by
  obtain ⟨K, hK⟩ := H.energy_ge
  refine ⟨K + energy p g κ β u a, fun t ht => ?_⟩
  have hE := H.energy_deriv ht
  have hsc' : ContinuousOn s (uIcc a t) := hsc.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
  have hmc' : ContinuousOn (avg p v u) (uIcc a t) := hmc.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
  have hpos : ∀ τ ∈ uIcc a t, 0 < s τ := fun τ hτ => by rw [uIcc_of_le ht] at hτ; exact hs0 τ hτ.1
  have i1 : IntervalIntegrable (fun τ => gain (s τ)) volume a t :=
    (gain_continuousOn.comp hsc' fun τ hτ => hpos τ hτ).intervalIntegrable
  have i2 : IntervalIntegrable (fun τ => Real.log (s τ) - avg p v u τ * (1 - 1 / s τ)) volume a t :=
    ((hsc'.log fun τ hτ => (hpos τ hτ).ne').sub (hmc'.mul (continuousOn_const.sub (continuousOn_const.div hsc'
      fun τ hτ => (hpos τ hτ).ne')))).intervalIntegrable
  have h1 : ∫ τ in a..t, gain (s τ) ≤ ∫ τ in a..t, (Real.log (s τ) - avg p v u τ * (1 - 1 / s τ) - rate p g κ β v u τ) := by
    refine intervalIntegral.integral_mono_on ht i1 (i2.sub (hE.intervalIntegrable ht)) fun τ hτ => ?_
    exact mixture H.p_nonneg H.p_sum (fun i => (div_pos H.κ_pos (H.g_pos i)).le) H.β_pos (H.v_pos τ hτ.1)
      (fun i => H.u_pos i τ hτ.1) H.le_nine H.longest rfl rfl (hs τ hτ.1) (hs0 τ hτ.1) (hs9 τ hτ.1)
  rw [intervalIntegral.integral_sub i2 (hE.intervalIntegrable ht), hE.integral_eq ht] at h1
  linarith [hK t ht]

end Flow

/-! ## The model -/

/-- A kernel that is positive after time `0`, applied to a course with infections during the whole past. -/
theorem conv_pos {q V : ℝ → ℝ} {M a t j₀ : ℝ} (hq : Integrable q) (hq0 : ∀ u, 0 ≤ q u) (hqp : ∀ u, 0 < u → 0 < q u)
    (hVm : Measurable V) (hV : ∀ s, 0 ≤ V s) (hVM : ∀ s, |V s| ≤ M) (hj : 0 < j₀) (hVj : ∀ s ≤ a, V s = j₀) (ht : a ≤ t) :
    0 < conv q V t := by
  rw [conv, integral_pos_iff_support_of_nonneg (fun s => mul_nonneg (hq0 _) (hV s))
    (conv_integrable hq hVm.aestronglyMeasurable hVM t)]
  have h1 : Iio a ⊆ Function.support fun s => q (t - s) * V s := fun s hs => by
    have hs' : s < a := hs
    rw [Function.mem_support, hVj s hs'.le]
    exact (mul_pos (hqp _ (by linarith)) hj).ne'
  exact lt_of_lt_of_le (by rw [Real.volume_Iio]; exact ENNReal.zero_lt_top) (measure_mono h1)

variable {n : ℕ} {P : Params n}

theorem conv_still (h : P.Valid) {V : ℝ → ℝ} {M : ℝ} (hVm : Measurable V) (hVM : ∀ s, |V s| ≤ M) (t : ℝ) :
    conv P.still V t = conv (expo (P.c + P.m)) V t +
      ∑ i, P.c * P.w i * conv (later (P.c + P.m) (P.γ i + P.m)) V t := by
  have i1 := conv_integrable (expo_ker h.rate_pos).K_int hVm.aestronglyMeasurable hVM t
  have i2 := fun i => conv_integrable (h.later_int i) hVm.aestronglyMeasurable hVM t
  simp only [conv, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (i2 i).const_mul _, ← integral_add i1 (integrable_finsetSum _ fun i _ => (i2 i).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [Params.still, add_mul, Finset.sum_mul, mul_assoc]

theorem conv_dens (h : P.Valid) {V : ℝ → ℝ} {M : ℝ} (hVm : Measurable V) (hVM : ∀ s, |V s| ≤ M) (t : ℝ) :
    conv P.dens V t = (P.c + P.m) * conv (expo (P.c + P.m)) V t +
      ∑ i, P.c * P.w i * ((P.γ i + P.m) * conv (later (P.c + P.m) (P.γ i + P.m)) V t - conv (expo (P.c + P.m)) V t) := by
  have i1 := conv_integrable (expo_ker h.rate_pos).K_int hVm.aestronglyMeasurable hVM t
  have i2 := fun i => conv_integrable (h.later_int i) hVm.aestronglyMeasurable hVM t
  have i3 : ∀ i, Integrable fun s => P.c * P.w i * ((P.γ i + P.m) * (later (P.c + P.m) (P.γ i + P.m) (t - s) * V s) -
      expo (P.c + P.m) (t - s) * V s) := fun i => (((i2 i).const_mul _).sub i1).const_mul _
  have e : ∀ i, P.c * P.w i * ((P.γ i + P.m) * conv (later (P.c + P.m) (P.γ i + P.m)) V t - conv (expo (P.c + P.m)) V t) =
      ∫ s, P.c * P.w i * ((P.γ i + P.m) * (later (P.c + P.m) (P.γ i + P.m) (t - s) * V s) -
        expo (P.c + P.m) (t - s) * V s) := fun i => by
    rw [integral_const_mul, integral_sub ((i2 i).const_mul _) i1, integral_const_mul, conv, conv]
  simp only [e]
  rw [← integral_finsetSum _ fun i _ => i3 i, conv, conv, ← integral_const_mul,
    ← integral_add (i1.const_mul _) (integrable_finsetSum _ fun i _ => i3 i)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only []
  rw [Params.dens, add_mul, Finset.sum_mul, mul_assoc (P.c + P.m)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The gap condition** for the mixed protection. -/
theorem gap (h : P.Valid) {C l : ℝ} (L : Law P.dens P.still P.duration C l) {g j S F : ℝ → ℝ} {B M a s₀ R j₀ : ℝ}
    (Rg : Regular P.still g j S F B M) (hR : 1 < R) (hR10 : R ≤ 10) (hlong : P.LongestBounded R) (hs₀ : 0 < s₀)
    (hS : ∀ t, a ≤ t → s₀ ≤ S t) (hj₀ : 0 < j₀) (hj : P.duration * j₀ ≤ s₀ / 2) :
    Gap P.dens P.still P.duration a j₀ (1 / R) j fun x => (1 - 1 / R) / P.duration * gain (x / (1 / R)) := by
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
  set J := (1 - 1 / R) / T with hJ
  have hJ0 : 0 < J := div_pos (by rw [sub_pos, div_lt_one hR0]; exact hR) hT
  set β := (R - 1) / (κ * T) with hβd
  have hβ : 0 < β := div_pos (by linarith) (by positivity)
  set p : Fin n → ℝ := fun i => P.c * P.w i / κ with hp
  set γ : Fin n → ℝ := fun i => P.γ i + P.m with hγ
  have hγ0 : ∀ i, 0 < γ i := h.ends
  set v : ℝ → ℝ := fun t => κ * conv (expo κ) V t / J with hv
  set u : Fin n → ℝ → ℝ := fun i t => κ * γ i * conv (later κ (γ i)) V t / J with hu
  have hθ : κ * T = 1 + ∑ i, p i * (κ / γ i) := by
    have e : T = 1 / κ + ∑ i, P.c / κ * P.w i * (1 / γ i) := rfl
    rw [e, mul_add, Finset.mul_sum]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      have := (hγ0 i).ne'
      simp only [hp]
      field_simp
  have hβθ : β + β * ∑ i, p i * (κ / γ i) = R - 1 := by
    have : β * (κ * T) = R - 1 := by rw [hβd]; field_simp
    rw [hθ] at this
    linarith
  have hE := expo_decays hκ le_rfl
  have hL := fun i => later_ker hκ (hγ0 i)
  have hLn : ∀ i w, 0 ≤ later κ (γ i) w := fun i w => indicator_nonneg (fun w hw => laterFun_nonneg κ (γ i) hw) w
  have hflow : Flow p γ κ β ((M + j₀) / J) a v u := by
    refine ⟨fun i => div_nonneg (h.cw_nonneg i) hκ.le, ?_, hγ0, hκ, hβ, by rw [hβθ]; linarith, fun i hi => ?_, fun t ht => ?_,
      fun i t ht => ?_, fun i t ht => ?_, fun i t ht => ?_⟩
    · simp only [hp]
      rw [← Finset.sum_div, ← Finset.mul_sum, div_le_one hκ]
      have := mul_le_mul_of_nonneg_left h.w_sum h.c_pos.le
      linarith [h.m_nonneg]
    · have hw : 0 < P.w i := by
        by_contra hno
        have h1 : P.w i = 0 := le_antisymm (not_lt.1 hno) (h.w_nonneg i)
        simp [hp, h1] at hi
      have h1 := hlong i hw
      have h2 : P.groupDuration i / T * (R - 1) = β * (κ / γ i) + β := by
        have := (hγ0 i).ne'
        have e : P.groupDuration i = 1 / κ + 1 / γ i := rfl
        rw [e, hβd]
        field_simp
        ring
      rw [sub_mul, h2] at h1
      linarith
    · exact div_pos (mul_pos hκ (conv_pos hE.integrable hE.nonneg (fun w hw => by rw [expo_eq hw.le]; positivity) hVm hV0 hVM
        hj₀ hVj ht)) hJ0
    · exact div_pos (mul_pos (mul_pos hκ (hγ0 i)) (conv_pos (hL i).K_int (hLn i)
        (fun w hw => by rw [later_eq hw.le]; exact laterFun_pos _ _ hw) hVm hV0 hVM hj₀ hVj ht)) hJ0
    · have h1 := (le_abs_self _).trans (abs_conv_le (hL i).K_int (hLn i) hVM t)
      rw [later_integral hκ (hγ0 i)] at h1
      refine div_le_div_of_nonneg_right ?_ hJ0.le
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hκ (hγ0 i)).le
      have h3 : κ * γ i * ((M + j₀) * (1 / (κ * γ i))) = M + j₀ := by have := (hγ0 i).ne'; field_simp
      rwa [h3] at h2
    · refine (((hL i).deriv hVm hVM ht).const_mul (κ * γ i / J)).congr_deriv (fun s => ?_) |>.congr_fun ht fun s _ => ?_
      · have e : conv (fun w => γ i * later κ (γ i) w - expo κ w) V s = γ i * conv (later κ (γ i)) V s - conv (expo κ) V s := by
          simp only [conv]
          rw [← integral_const_mul, ← integral_sub ((conv_integrable (hL i).K_int hVm.aestronglyMeasurable hVM s).const_mul _)
            (conv_integrable hE.integrable hVm.aestronglyMeasurable hVM s)]
          exact integral_congr_ae (ae_of_all _ fun w => by ring)
        rw [e, hv, hu]
        field_simp
        ring
      · simp only [hu]; ring
  -- the susceptible fraction and the force of the return
  have hcE : ∀ t, conv (expo κ) V t = J / κ * v t := fun t => by simp only [hv]; field_simp
  have hcL : ∀ i t, conv (later κ (γ i)) V t = J / (κ * γ i) * u i t := fun i t => by
    have := (hγ0 i).ne'
    simp only [hu]; field_simp
  have hcoef : R * (J / κ) = β := by rw [hJ, hβd]; field_simp
  have hs : ∀ t, a ≤ t → (1 - conv P.still V t) / (1 / R) = 1 + β * (1 - v t - Flow.dev p γ κ u t) := fun t _ => by
    have e1 : conv P.still V t = J / κ * (v t + ∑ i, p i * (κ / γ i) * u i t) := by
      have := conv_still h hVm hVM t
      change _ = conv (expo κ) V t + ∑ i, P.c * P.w i * conv (later κ (γ i)) V t at this
      rw [this, hcE, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hγ0 i).ne'
      rw [hcL]; simp only [hp]; field_simp
    have e2 : Flow.dev p γ κ u t = ∑ i, p i * (κ / γ i) * u i t - ∑ i, p i * (κ / γ i) := by
      rw [Flow.dev, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, div_div_eq_mul_div, div_one]
    linear_combination (-(v t + ∑ i, p i * (κ / γ i) * u i t)) * hcoef - hβθ
  have hm : ∀ t, conv P.dens V t = J * Flow.avg p v u t := fun t => by
    have := conv_dens h hVm hVM t
    change _ = κ * conv (expo κ) V t + ∑ i, P.c * P.w i * (γ i * conv (later κ (γ i)) V t - conv (expo κ) V t) at this
    have e1 : ∑ i, P.c * P.w i * (γ i * conv (later κ (γ i)) V t - conv (expo κ) V t) =
        J * (∑ i, p i * u i t - (∑ i, p i) * v t) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (hγ0 i).ne'
      rw [hcL, hcE]; simp only [hp]; field_simp
    have e2 : κ * conv (expo κ) V t = J * v t := by rw [hcE]; field_simp
    rw [this, e1, e2, Flow.avg]; ring
  have hb : ∀ t, a ≤ t → s₀ / 2 ≤ 1 - conv P.still V t ∧ 1 - conv P.still V t ≤ 1 := fun t ht =>
    Rg.v_bounds L hj₀.le hj (hS t ht)
  have hcont : ∀ {q : ℝ → ℝ}, Integrable q → Continuous (conv q V) := fun hq => (conv_uc hq hVm hVM).continuous
  obtain ⟨K, hK⟩ := hflow.gap (s := fun t => (1 - conv P.still V t) / (1 / R)) hs
    (fun t ht => div_pos (by linarith [(hb t ht).1]) (by positivity))
    (fun t ht => by
      have h1 := (hb t ht).2
      have h2 : (1 - conv P.still V t) / (1 / R) ≤ R := by
        rw [div_div_eq_mul_div, div_one]; exact mul_le_of_le_one_left hR0.le h1
      linarith)
    ((continuous_const.sub (hcont L.P_int)).div_const _).continuousOn
    (by
      have hcv : Continuous v := (continuous_const.mul (hcont hE.integrable)).div_const _
      have hcu : ∀ i, Continuous (u i) := fun i => (continuous_const.mul (hcont (hL i).K_int)).div_const _
      unfold Flow.avg
      exact ((continuous_const.mul hcv).add (continuous_finsetSum _ fun i _ => continuous_const.mul (hcu i))).continuousOn)
  refine ⟨J * K, fun t ht => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hK t ht) hJ0.le
  rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [← hV]
  rw [hm τ, one_div_div]
  ring

end SIRS.MixedProtection
