module

public import SIRS.AgeStructure.AEDeriv

@[expose] public section

/-!
# The integral equation along the people born at each time

A state `q = (s, i, r)` consists of the shares of susceptible, infected and immune people of one age. `Mild v u`
says that `u t a` solves the integral equation: the people who have age `x` at time `0` start with the shares
`v x`, and at time `t`, at age `x + t`, their shares are `v x + ∫ τ in 0..t, rhs u τ (x + τ)`. People who are
born after time `0` have `x < 0`; the rates vanish outside the ages between `0` and `ω`.

In the right-hand side the shares are cut off at `0` and `1` (`cl`). This makes it bounded and Lipschitz
continuous. Solutions have shares between `0` and `1`, so nothing is changed for them.

`Mild.unique`: solutions with the same start agree, also if the starts differ on a null set. `exists_mild`:
there is a solution, by Picard iteration.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- The shares of the susceptible, the infected and the immune. -/
abbrev Shares := ℝ × ℝ × ℝ

/-- Cut off at `0` and `1`. -/
noncomputable def cl (x : ℝ) : ℝ := max 0 (min 1 x)

theorem cl_mem (x : ℝ) : cl x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cl_eq {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : cl x = x := by
  rw [cl, min_eq_right h.2, max_eq_right h.1]

theorem cl_neg {x : ℝ} (h : x < 0) : cl x = 0 := by
  rw [cl, min_eq_right (by linarith), max_eq_left h.le]

theorem cl_continuous : Continuous cl := by unfold cl; fun_prop

theorem cl_lip (x y : ℝ) : |cl x - cl y| ≤ |x - y| := by
  unfold cl
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

/-- The right-hand side of the equations for the force of infection `p`, the recovery rate `g` and the rate `w`
at which immunity is lost. -/
noncomputable def field (p g w : ℝ) (q : Shares) : Shares :=
  (-(p * cl q.1) + w * cl q.2.2, p * cl q.1 - g * cl q.2.1, g * cl q.2.1 - w * cl q.2.2)

theorem shares_norm_le {q : Shares} {c : ℝ} (h1 : |q.1| ≤ c) (h2 : |q.2.1| ≤ c) (h3 : |q.2.2| ≤ c) : ‖q‖ ≤ c := by
  rw [Prod.norm_def, Prod.norm_def]; exact max_le h1 (max_le h2 h3)

theorem abs_fst_le (q : Shares) : |q.1| ≤ ‖q‖ := norm_fst_le q
theorem abs_snd_le (q : Shares) : |q.2.1| ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
theorem abs_trd_le (q : Shares) : |q.2.2| ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)

theorem mul_cl_le {A c x : ℝ} (h0 : 0 ≤ c) (h : c ≤ A) : 0 ≤ c * cl x ∧ c * cl x ≤ A :=
  ⟨mul_nonneg h0 (cl_mem x).1, (mul_le_of_le_one_right h0 (cl_mem x).2).trans h⟩

theorem field_norm {A C p g w : ℝ} (hp : p ∈ Icc 0 A) (hg : g ∈ Icc 0 C) (hw : w ∈ Icc 0 C) (q : Shares) :
    ‖field p g w q‖ ≤ A + C := by
  have h1 := mul_cl_le (x := q.1) hp.1 hp.2
  have h2 := mul_cl_le (x := q.2.1) hg.1 hg.2
  have h3 := mul_cl_le (x := q.2.2) hw.1 hw.2
  refine shares_norm_le ?_ ?_ ?_ <;> simp only [field] <;> rw [abs_le] <;> constructor <;> linarith

theorem mul_cl_sub {A c x y d : ℝ} (h0 : 0 ≤ c) (h : c ≤ A) (hd : |x - y| ≤ d) :
    |c * cl x - c * cl y| ≤ A * d := by
  rw [← mul_sub, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul h ((cl_lip x y).trans hd) (abs_nonneg _) (h0.trans h)

theorem field_lip {A C p p' g w d : ℝ} (hp : p ∈ Icc 0 A) (hg : g ∈ Icc 0 C) (hw : w ∈ Icc 0 C)
    {q q' : Shares} (hd : ‖q - q'‖ ≤ d) :
    ‖field p g w q - field p' g w q'‖ ≤ |p - p'| + (A + 2 * C) * d := by
  have h1 := abs_le.1 (mul_cl_sub hp.1 hp.2 ((abs_fst_le (q - q')).trans hd))
  have h2 := abs_le.1 (mul_cl_sub hg.1 hg.2 ((abs_snd_le (q - q')).trans hd))
  have h3 := abs_le.1 (mul_cl_sub hw.1 hw.2 ((abs_trd_le (q - q')).trans hd))
  have h4 : |(p - p') * cl q'.1| ≤ |p - p'| := by
    rw [abs_mul, abs_of_nonneg (cl_mem _).1]; exact mul_le_of_le_one_right (abs_nonneg _) (cl_mem _).2
  have h4 := abs_le.1 h4
  have h5 := abs_nonneg (p - p')
  have hd0 := (norm_nonneg _).trans hd
  have h6 := mul_nonneg (hp.1.trans hp.2) hd0
  have h7 := mul_nonneg (hg.1.trans hg.2) hd0
  refine shares_norm_le ?_ ?_ ?_ <;> simp only [field, Prod.fst_sub, Prod.snd_sub] <;> rw [abs_le] <;>
    constructor <;> linarith

/-- The rates of the model, set to `0` outside the ages between `0` and `ω`. The force of infection on people of
age `a` is the integral of `k a σ` times the share of infected people of age `σ`. -/
structure Rates (ω C : ℝ) (g w : ℝ → ℝ) (k : ℝ → ℝ → ℝ) : Prop where
  ω_pos : 0 < ω
  hg : Rate C g
  hw : Rate C w
  k_measurable : Measurable (Function.uncurry k)
  k_mem : ∀ a σ, k a σ ∈ Icc 0 C
  out : ∀ a, a ∉ Ioo 0 ω → g a = 0 ∧ w a = 0 ∧ ∀ σ, k a σ = 0

/-- The force of infection at time `t` on people of age `a`. -/
noncomputable def press (ω : ℝ) (k : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Shares) (t a : ℝ) : ℝ :=
  ∫ σ in Ioo 0 ω, k a σ * cl (u t σ).2.1

/-- The right-hand side at time `t` and age `a`. -/
noncomputable def rhs (ω : ℝ) (g w : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Shares) (t a : ℝ) : Shares :=
  field (press ω k u t a) (g a) (w a) (u t a)

/-- `u` solves the integral equation for the times `t ≥ 0` with the start `v`. -/
structure Mild (ω : ℝ) (g w : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (v : ℝ → Shares) (u : ℝ → ℝ → Shares) : Prop where
  measurable : ∀ t > 0, AEMeasurable (u t) (volume.restrict (Ioo 0 ω))
  integrable : ∀ x, ∀ t ≥ 0, IntervalIntegrable (fun τ => rhs ω g w k u τ (x + τ)) volume 0 t
  eq : ∀ x, ∀ t ≥ 0, u t (x + t) = v x + ∫ τ in 0..t, rhs ω g w k u τ (x + τ)

variable {ω C : ℝ} {g w : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {u u' : ℝ → ℝ → Shares} {v v' : ℝ → Shares}

namespace Rates

theorem C_nonneg (S : Rates ω C g w k) : 0 ≤ C := (S.hg.nonneg 0).trans (S.hg.le 0)

theorem press_integrable (S : Rates ω C g w k) {t : ℝ} (hu : AEMeasurable (u t) (volume.restrict (Ioo 0 ω)))
    (a : ℝ) : Integrable (fun σ => k a σ * cl (u t σ).2.1) (volume.restrict (Ioo 0 ω)) := by
  have hk : Measurable (k a) := S.k_measurable.comp measurable_prodMk_left
  refine Integrable.of_bound (C := C)
    (hk.aemeasurable.mul (cl_continuous.measurable.comp_aemeasurable hu.snd.fst)).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_)
  have := mul_cl_le (x := (u t σ).2.1) (S.k_mem a σ).1 (S.k_mem a σ).2
  rw [Real.norm_of_nonneg this.1]; exact this.2

theorem press_mem (S : Rates ω C g w k) (u : ℝ → ℝ → Shares) (t a : ℝ) : press ω k u t a ∈ Icc 0 (C * ω) := by
  have h : ∀ σ, 0 ≤ k a σ * cl (u t σ).2.1 ∧ k a σ * cl (u t σ).2.1 ≤ C := fun σ =>
    mul_cl_le (S.k_mem a σ).1 (S.k_mem a σ).2
  refine ⟨integral_nonneg fun σ => (h σ).1, ?_⟩
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 ω) (C := C) (by simp)
    (f := fun σ => k a σ * cl (u t σ).2.1) fun σ _ => by rw [Real.norm_of_nonneg (h σ).1]; exact (h σ).2
  rw [Real.volume_real_Ioo_of_le S.ω_pos.le, sub_zero] at this
  exact (le_abs_self _).trans this

theorem press_sub (S : Rates ω C g w k) {t d : ℝ} (hu : AEMeasurable (u t) (volume.restrict (Ioo 0 ω)))
    (hu' : AEMeasurable (u' t) (volume.restrict (Ioo 0 ω)))
    (hd : ∀ᵐ σ ∂volume.restrict (Ioo 0 ω), ‖u t σ - u' t σ‖ ≤ d) (a : ℝ) :
    |press ω k u t a - press ω k u' t a| ≤ C * ω * d := by
  rw [press, press, ← integral_sub (S.press_integrable hu a) (S.press_integrable hu' a)]
  have := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := Ioo 0 ω) (C := C * d) (by simp)
    (f := fun σ => k a σ * cl (u t σ).2.1 - k a σ * cl (u' t σ).2.1) (hd.mono fun σ h =>
      mul_cl_sub (S.k_mem a σ).1 (S.k_mem a σ).2 ((abs_snd_le _).trans h))
  rw [Real.volume_real_Ioo_of_le S.ω_pos.le, sub_zero] at this
  rw [← Real.norm_eq_abs]; linarith

/-- A bound for the right-hand side. -/
theorem rhs_norm (S : Rates ω C g w k) (u : ℝ → ℝ → Shares) (t a : ℝ) : ‖rhs ω g w k u t a‖ ≤ C * ω + C :=
  field_norm (S.press_mem u t a) ⟨S.hg.nonneg a, S.hg.le a⟩ ⟨S.hw.nonneg a, S.hw.le a⟩ _

theorem rhs_out (S : Rates ω C g w k) (u : ℝ → ℝ → Shares) (t : ℝ) {a : ℝ} (ha : a ∉ Ioo 0 ω) :
    rhs ω g w k u t a = 0 := by
  obtain ⟨h1, h2, h3⟩ := S.out a ha
  simp [rhs, field, press, h1, h2, h3]

theorem rhs_sub (S : Rates ω C g w k) {t d : ℝ} (hu : AEMeasurable (u t) (volume.restrict (Ioo 0 ω)))
    (hu' : AEMeasurable (u' t) (volume.restrict (Ioo 0 ω)))
    (hd : ∀ᵐ σ ∂volume.restrict (Ioo 0 ω), ‖u t σ - u' t σ‖ ≤ d) {a : ℝ} (ha : ‖u t a - u' t a‖ ≤ d) :
    ‖rhs ω g w k u t a - rhs ω g w k u' t a‖ ≤ (2 * (C * ω + C)) * d := by
  have h1 := S.press_sub hu hu' hd a
  have h2 := field_lip (p' := press ω k u' t a) (S.press_mem u t a) ⟨S.hg.nonneg a, S.hg.le a⟩
    ⟨S.hw.nonneg a, S.hw.le a⟩ ha
  exact h2.trans (by linarith)

/-- The right-hand side depends only on the values at almost every age and at the age itself. -/
theorem rhs_congr {t a : ℝ} (hd : ∀ᵐ σ ∂volume.restrict (Ioo 0 ω), u t σ = u' t σ) (ha : u t a = u' t a) :
    rhs ω g w k u t a = rhs ω g w k u' t a := by
  have : press ω k u t a = press ω k u' t a := integral_congr_ae (hd.mono fun σ h => by simp only [h])
  rw [rhs, rhs, this, ha]

/-- The growth rate in the weight `exp (rate * t)` for which the iteration contracts. -/
noncomputable def rate (ω C : ℝ) : ℝ := 4 * (C * ω + C) + 1

theorem bound_nonneg (S : Rates ω C g w k) : 0 ≤ C * ω + C :=
  add_nonneg (mul_nonneg S.C_nonneg S.ω_pos.le) S.C_nonneg

theorem integral_half (S : Rates ω C g w k) {f : ℝ → Shares} {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t)
    (h : ∀ τ ∈ Ioc 0 t, ‖f τ‖ ≤ (2 * (C * ω + C)) * (D * Real.exp (rate ω C * τ))) :
    ‖∫ τ in 0..t, f τ‖ ≤ D / 2 * Real.exp (rate ω C * t) := by
  have hB := S.bound_nonneg
  have hr : 0 < rate ω C := by unfold rate; linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ h)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hr.ne', integral_exp, smul_eq_mul, mul_zero,
    Real.exp_zero]
  have e := Real.exp_pos (rate ω C * t)
  set E := Real.exp (rate ω C * t)
  have h1 : 2 * (C * ω + C) * (rate ω C)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr]; unfold rate; linarith
  have h2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * (C * ω + C)) (inv_nonneg.2 hr.le)) hD
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hD e.le)
  calc _ = 2 * (C * ω + C) * (rate ω C)⁻¹ * (D * E) - 2 * (C * ω + C) * (rate ω C)⁻¹ * D := by ring
    _ ≤ _ := by linarith

theorem le_exp (S : Rates ω C g w k) {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.exp (rate ω C * t) := by
  have h1 := Real.add_one_le_exp (rate ω C * t)
  have h2 := mul_nonneg S.bound_nonneg ht
  unfold rate at *; nlinarith

end Rates

/-- **Uniqueness.** Let two starts agree at almost every age. Then the solutions agree for all people for whom
the starts agree. -/
theorem Mild.unique (S : Rates ω C g w k) (H : Mild ω g w k v u) (H' : Mild ω g w k v' u')
    (hv : ∀ᵐ x, v x = v' x) {x : ℝ} (hx : v x = v' x) {t : ℝ} (ht : 0 ≤ t) : u t (x + t) = u' t (x + t) := by
  have hB := S.bound_nonneg
  have key : ∀ n : ℕ, ∀ x, v x = v' x → ∀ t ≥ 0,
      ‖u t (x + t) - u' t (x + t)‖ ≤ 2 * (C * ω + C) / 2 ^ n * Real.exp (Rates.rate ω C * t) := by
    intro n
    induction n with
    | zero =>
      intro x hx t ht
      rw [H.eq x t ht, H'.eq x t ht, hx, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (H.integrable x t ht) (H'.integrable x t ht)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun τ => rhs ω g w k u τ (x + τ) - rhs ω g w k u' τ (x + τ)) (C := 2 * (C * ω + C)) fun τ _ =>
          (norm_sub_le _ _).trans (by linarith [S.rhs_norm u τ (x + τ), S.rhs_norm u' τ (x + τ)])
      rw [sub_zero, abs_of_nonneg ht] at h1
      have h2 := mul_le_mul_of_nonneg_left (S.le_exp ht) (by linarith : 0 ≤ 2 * (C * ω + C))
      simpa using h1.trans h2
    | succ n ih =>
      intro x hx t ht
      rw [H.eq x t ht, H'.eq x t ht, hx, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (H.integrable x t ht) (H'.integrable x t ht)]
      rw [pow_succ, ← div_div]
      refine S.integral_half (by positivity) ht fun τ hτ => S.rhs_sub (H.measurable τ hτ.1)
        (H'.measurable τ hτ.1) (ae_restrict_of_ae ?_) (ih x hx τ hτ.1.le)
      have h1 := (measurePreserving_add_right volume (-τ)).quasiMeasurePreserving.ae hv
      filter_upwards [h1] with σ h2
      simpa using ih (σ + -τ) h2 τ hτ.1.le
  have h0 : ‖u t (x + t) - u' t (x + t)‖ ≤ 0 := by
    refine ge_of_tendsto' (x := atTop) ?_ fun n => key n x hx t ht
    have := (tendsto_const_nhds (x := 2 * (C * ω + C))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    simpa using this.mul_const (Real.exp (Rates.rate ω C * t))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! ### Existence -/

namespace Rates

theorem press_measurable (S : Rates ω C g w k) (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (press ω k u)) := by
  have h : Measurable fun p : (ℝ × ℝ) × ℝ => k p.1.2 p.2 * cl (u p.1.1 p.2).2.1 := by
    have h1 : Measurable fun p : (ℝ × ℝ) × ℝ => k p.1.2 p.2 :=
      S.k_measurable.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2))
    have h2 : Measurable fun p : (ℝ × ℝ) × ℝ => u p.1.1 p.2 :=
      hu.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2))
    exact h1.mul (cl_continuous.measurable.comp h2.snd.fst)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo 0 ω))).measurable

theorem rhs_measurable (S : Rates ω C g w k) (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (rhs ω g w k u)) := by
  have hp := S.press_measurable hu
  have hc := cl_continuous.measurable
  have hg : Measurable fun p : ℝ × ℝ => g p.2 := S.hg.measurable.comp measurable_snd
  have hw : Measurable fun p : ℝ × ℝ => w p.2 := S.hw.measurable.comp measurable_snd
  have h1 := hp.mul (hc.comp hu.fst)
  have h2 := hg.mul (hc.comp hu.snd.fst)
  have h3 := hw.mul (hc.comp hu.snd.snd)
  exact (h1.neg.add h3).prodMk ((h1.sub h2).prodMk (h2.sub h3))

theorem rhs_integrable (S : Rates ω C g w k) (hu : Measurable (Function.uncurry u)) (x a b : ℝ) :
    IntervalIntegrable (fun τ => rhs ω g w k u τ (x + τ)) volume a b := by
  have h : Measurable fun τ => rhs ω g w k u τ (x + τ) :=
    (S.rhs_measurable hu).comp (by fun_prop : Measurable fun τ : ℝ => (τ, x + τ))
  exact (intervalIntegrable_const (c := C * ω + C)).mono_fun h.aestronglyMeasurable (ae_of_all _ fun τ => by
    rw [Real.norm_of_nonneg S.bound_nonneg]; exact S.rhs_norm u τ _)

/-- One step of the iteration. -/
noncomputable def step (ω : ℝ) (g w : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (v : ℝ → Shares) (u : ℝ → ℝ → Shares) (t a : ℝ) :
    Shares := v (a - t) + ∫ τ in 0..t, rhs ω g w k u τ (a - t + τ)

theorem step_measurable (S : Rates ω C g w k) (hv : Measurable v) (hu : Measurable (Function.uncurry u)) :
    Measurable (Function.uncurry (step ω g w k v u)) := by
  have h1 : Measurable fun p : (ℝ × ℝ) × ℝ => rhs ω g w k u p.2 (p.1.2 - p.1.1 + p.2) :=
    (S.rhs_measurable hu).comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2 - p.1.1 + p.2))
  have h2 : ∀ s : Set ((ℝ × ℝ) × ℝ), MeasurableSet s →
      Measurable fun p : ℝ × ℝ => ∫ τ, s.indicator (fun p => rhs ω g w k u p.2 (p.1.2 - p.1.1 + p.2)) (p, τ) :=
    fun s hs => ((h1.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have h3 := h2 {p | p.2 ∈ Ioc 0 p.1.1} ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst))
  have h4 := h2 {p | p.2 ∈ Ioc p.1.1 0} ((measurableSet_lt measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const))
  refine (hv.comp (by fun_prop : Measurable fun p : ℝ × ℝ => p.2 - p.1)).add ?_
  convert h3.sub h4 using 1
  funext p
  simp only [intervalIntegral]
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  rfl

theorem exists_mild (S : Rates ω C g w k) (hv : Measurable v) (hv1 : ∀ x, ‖v x‖ ≤ 1) :
    ∃ u, Measurable (Function.uncurry u) ∧ Mild ω g w k v u := by
  have hB := S.bound_nonneg
  let U : ℕ → ℝ → ℝ → Shares := fun n => (step ω g w k v)^[n] fun _ _ => 0
  have hU : ∀ n, U (n + 1) = step ω g w k v (U n) := fun n => Function.iterate_succ_apply' _ _ _
  have hUm : ∀ n, Measurable (Function.uncurry (U n)) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih => rw [hU]; exact S.step_measurable hv ih
  have contr : ∀ {u u' : ℝ → ℝ → Shares} {D : ℝ}, Measurable (Function.uncurry u) →
      Measurable (Function.uncurry u') → 0 ≤ D →
      (∀ t ≥ 0, ∀ a, ‖u t a - u' t a‖ ≤ D * Real.exp (rate ω C * t)) → ∀ t ≥ 0, ∀ a,
        ‖step ω g w k v u t a - step ω g w k v u' t a‖ ≤ D / 2 * Real.exp (rate ω C * t) := by
    intro u u' D hu hu' hD h t ht a
    rw [step, step, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (S.rhs_integrable hu _ _ _) (S.rhs_integrable hu' _ _ _)]
    exact S.integral_half hD ht fun τ hτ => S.rhs_sub (hu.comp measurable_prodMk_left).aemeasurable
      (hu'.comp measurable_prodMk_left).aemeasurable (ae_of_all _ fun σ => h τ hτ.1.le σ) (h τ hτ.1.le _)
  set D := 1 + (C * ω + C) with hD
  have hD0 : 0 ≤ D := by linarith
  have hstep : ∀ n, ∀ t ≥ 0, ∀ a, ‖U (n + 1) t a - U n t a‖ ≤ D / 2 ^ n * Real.exp (rate ω C * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht a
      rw [hU]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun τ => rhs ω g w k (U 0) τ (a - t + τ)) (C := C * ω + C) fun τ _ => S.rhs_norm _ τ _
      rw [sub_zero, abs_of_nonneg ht] at h1
      have h2 := mul_le_mul_of_nonneg_left (S.le_exp ht) hB
      have h3 : 1 ≤ Real.exp (rate ω C * t) :=
        Real.one_le_exp (mul_nonneg (by unfold rate; linarith) ht)
      have h4 := norm_add_le (v (a - t)) (∫ τ in 0..t, rhs ω g w k (U 0) τ (a - t + τ))
      have h5 : U 0 t a = 0 := rfl
      rw [h5, sub_zero, pow_zero, div_one, step]
      linarith [hv1 (a - t)]
    | succ n ih =>
      intro t ht a
      have h1 := contr (hUm (n + 1)) (hUm n) (by positivity) ih t ht a
      rw [← hU, ← hU] at h1
      rwa [pow_succ, ← div_div]
  let u : ℝ → ℝ → Shares := fun t a => limUnder atTop fun n => U n t a
  have hum : Measurable (Function.uncurry u) :=
    (StronglyMeasurable.limUnder (l := atTop) (f := fun n => Function.uncurry (U n)) fun n =>
      (hUm n).stronglyMeasurable).measurable
  have hgeo : ∀ t ≥ 0, ∀ a n, dist (U n t a) (U (n + 1) t a)
      ≤ 2 * (D * Real.exp (rate ω C * t)) / 2 / 2 ^ n := fun t ht a n => by
    rw [dist_comm, dist_eq_norm]
    exact (hstep n t ht a).trans (le_of_eq (by ring))
  have hlim : ∀ t ≥ 0, ∀ a, Tendsto (fun n => U n t a) atTop (𝓝 (u t a)) := fun t ht a =>
    (cauchySeq_of_le_geometric_two (hgeo t ht a)).tendsto_limUnder
  have hdist : ∀ n, ∀ t ≥ 0, ∀ a, ‖U n t a - u t a‖ ≤ 2 * D / 2 ^ n * Real.exp (rate ω C * t) :=
    fun n t ht a => by
      rw [← dist_eq_norm]
      exact (dist_le_of_le_geometric_two_of_tendsto (hgeo t ht a) (hlim t ht a) n).trans (le_of_eq (by ring))
  have hfix : ∀ t ≥ 0, ∀ a, u t a = step ω g w k v u t a := by
    intro t ht a
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlim t ht a)) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => 2 * D / 2 ^ n / 2 * Real.exp (rate ω C * t)) (fun _ => norm_nonneg _) (fun n => by
      rw [hU]; exact contr (hUm n) hum (by positivity) (hdist n) t ht a) ?_
    have := (tendsto_const_nhds (x := 2 * D)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    simpa using (this.div_const 2).mul_const (Real.exp (rate ω C * t))
  exact ⟨u, hum, fun t _ => (hum.comp measurable_prodMk_left).aemeasurable,
    fun x t _ => S.rhs_integrable hum x 0 t, fun x t ht => by rw [hfix t ht, step, add_sub_cancel_right]⟩

/-- Existence for starts that are measurable up to a null set. The pressure is measurable in time and age. -/
theorem exists_mild' (S : Rates ω C g w k) {q : ℝ → Shares} (hq : AEMeasurable q) (hq1 : ∀ x, ‖q x‖ ≤ 1) :
    ∃ u p, Mild ω g w k q u ∧ Measurable (Function.uncurry p) ∧ ∀ t ≥ 0, ∀ a, press ω k u t a = p t a := by
  classical
  -- a measurable start that agrees with `q` at almost every age, and also at `x`
  let v : ℝ → Shares := fun y => if ‖hq.mk q y‖ ≤ 1 then hq.mk q y else 0
  have hvm : Measurable v := Measurable.ite (measurableSet_le hq.measurable_mk.norm measurable_const)
    hq.measurable_mk measurable_const
  have hv1 : ∀ y, ‖v y‖ ≤ 1 := fun y => by simp only [v]; split_ifs with h <;> simp [h]
  have hvq : ∀ᵐ y, v y = q y := hq.ae_eq_mk.mono fun y h => by simp only [v, ← h, hq1 y, ite_true]
  let V : ℝ → ℝ → Shares := fun x y => if y = x then q x else v y
  have hV : ∀ x, ∀ y, v y = q y → V x y = q y := fun x y h => by
    simp only [V]; split_ifs with h1
    · rw [h1]
    · exact h
  have hVx : ∀ x, V x x = q x := fun x => ite_eq_left rfl
  choose U hUm hU using fun x => S.exists_mild (v := V x)
    (Measurable.ite (measurableSet_singleton x) measurable_const hvm)
    fun y => by simp only [V]; split_ifs <;> [exact hq1 x; exact hv1 y]
  let u : ℝ → ℝ → Shares := fun t a => U (a - t) t a
  -- the choice of `x` matters only on a null set
  have hae : ∀ x, ∀ t ≥ 0, ∀ᵐ σ, u t σ = U x t σ := by
    intro x t ht
    have h1 := (measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae hvq
    filter_upwards [h1] with σ h2
    rw [← sub_eq_add_neg] at h2
    have h3 := (hU (σ - t)).unique S (hU x) (hvq.mono fun y h => by rw [hV _ y h, hV _ y h]) (x := σ - t)
      (by rw [hVx, hV _ _ h2]) ht
    simpa only [sub_add_cancel] using h3
  have hr : ∀ x, ∀ t ≥ 0, rhs ω g w k u t (x + t) = rhs ω g w k (U x) t (x + t) := fun x t ht =>
    rhs_congr (ae_restrict_of_ae (hae x t ht)) (by simp only [u, add_sub_cancel_right])
  refine ⟨u, press ω k (U 0), ⟨fun t ht => ?_, fun x t ht => ?_, fun x t ht => ?_⟩, S.press_measurable (hUm 0),
    fun t ht a => integral_congr_ae ((ae_restrict_of_ae (hae 0 t ht)).mono fun σ h => by simp only [h])⟩
  · exact ((hU 0).measurable t ht).congr ((ae_restrict_of_ae (hae 0 t ht.le)).mono fun σ h => h.symm)
  · refine ((hU x).integrable x t ht).congr fun τ hτ => ?_
    rw [uIoc_of_le ht] at hτ
    exact (hr x τ hτ.1.le).symm
  · have h1 := (hU x).eq x t ht
    rw [hVx] at h1
    simp only [u, add_sub_cancel_right]
    rw [h1]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le ht] at hτ
    exact (hr x τ hτ.1).symm

end Rates

end SIRS.AgeStructure
