module

public import SIRS.AgeStructure.AEDeriv

@[expose] public section

/-!
# How the infected respond to a change of the infection pressure

One cohort is followed from birth. `g`, `w`, `l` are the rates of recovery, of loss of immunity and of
infection at each age; `i`, `r` and `s = 1 - i - r` are the shares of the infected, immune and susceptible.
If `l` is perturbed in the direction `σ * l` with `|σ| ≤ 1`, the shares change in the direction `j`, `ρ`,
`-(j + ρ)`. The key lemma `Response.abs_lt` says: if `g ≤ 2 * w`, then `|j| < i`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- The shares of the infected and immune in a cohort, everybody being susceptible at birth. -/
abbrev Cohort (g w l : ℝ → ℝ) (T : ℝ) (i r : ℝ → ℝ) : Prop := Sys g w l l T i r

theorem hasDerivAt_min_sq (x : ℝ) : HasDerivAt (fun x : ℝ => min x 0 ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    rw [min_eq_left h.le]
    refine h1.congr_of_eventuallyEq (mem_of_superset (Iio_mem_nhds h) fun y (hy : y < 0) => ?_)
    simp [min_eq_left hy.le]
  · have : HasDerivAt (fun x : ℝ => min x 0 ^ 2) 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun x : ℝ => x ^ 2) ?_ ?_
      · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
        simp only [min_self, smul_zero, sub_zero, one_mul, Real.norm_eq_abs, abs_pow, sq_abs]
        rcases le_total x 0 with h | h
        · simp [h]
        · simp [h]
      · simpa using (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (one_lt_two))
    simpa using this
  · rw [min_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (mem_of_superset (Ioi_mem_nhds h) fun y (hy : 0 < y) => ?_)
    simp [hy.le]

theorem AEDeriv.min_sq {f f' : ℝ → ℝ} {a b : ℝ} (H : AEDeriv f f' a b) (hab : a ≤ b) :
    AEDeriv (fun t => min (f t) 0 ^ 2) (fun t => 2 * min (f t) 0 * f' t) a b :=
  H.comp (F := fun x => min x 0 ^ 2) (F' := fun x => 2 * min x 0) hab isOpen_univ
    (fun x _ => hasDerivAt_min_sq x) (by fun_prop) (mapsTo_univ _ _)

theorem exists_of_ae {P : ℝ → Prop} {a b : ℝ} (hab : a < b) (h : ∀ᵐ t, t ∈ Ioo a b → P t) :
    ∃ t ∈ Ioo a b, P t := by
  have h1 : ∀ᵐ t ∂volume.restrict (Ioo a b), P t := (ae_restrict_iff' measurableSet_Ioo).2 h
  have : (ae (volume.restrict (Ioo a b))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simpa using hab
  obtain ⟨t, h2, h3⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨t, h3, h2⟩

section cohort

variable {C T : ℝ} {g w l i r : ℝ → ℝ}

/-- The equation of the susceptible. -/
theorem Sys.ds {φ : ℝ → ℝ} (h : Sys g w l φ T i r) : AEDeriv (fun t => 1 - i t - r t)
    (fun t => -(φ t - l t * (i t + r t)) + w t * r t) 0 T :=
  (((AEDeriv.const 1 0 T).sub h.dx).sub h.dy).congr_deriv fun t => by ring

theorem min_mul_le (x y : ℝ) : 2 * (min x 0 * y) ≤ min x 0 ^ 2 + min y 0 ^ 2 := by
  have h1 : min x 0 * y ≤ min x 0 * min y 0 :=
    mul_le_mul_of_nonpos_left (min_le_left _ _) (min_le_right _ _)
  nlinarith [sq_nonneg (min x 0 - min y 0)]

theorem min_mul_self (x : ℝ) : min x 0 * x = min x 0 ^ 2 := by
  rcases le_total x 0 with h | h <;> simp [h, sq]

/-- The shares are nonnegative. -/
theorem Sys.shares_nonneg (h : Cohort g w l T i r) (hg : Rate C g) (hw : Rate C w) (hl : Rate C l)
    {a : ℝ} (ha : a ∈ Icc 0 T) : 0 ≤ i a ∧ 0 ≤ r a ∧ 0 ≤ 1 - i a - r a := by
  have hi := (h.dx.mono le_rfl ha.1 ha.2).min_sq ha.1
  have hr := (h.dy.mono le_rfl ha.1 ha.2).min_sq ha.1
  have hs := (h.ds.mono le_rfl ha.1 ha.2).min_sq ha.1
  have H := (((hi.add hr).add hs).const_mul (-1)).nonneg_of_nonneg ha.1 (K := -(2 * C))
    (ae_of_all _ fun t _ => ?_) (by simp [h.x_zero, h.y_zero])
  · have h1 := sq_nonneg (min (i a) 0)
    have h2 := sq_nonneg (min (r a) 0)
    have h3 := sq_nonneg (min (1 - i a - r a) 0)
    have key : ∀ x : ℝ, min x 0 ^ 2 ≤ 0 → 0 ≤ x := fun x hx => by
      have : min x 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hx (sq_nonneg _))
      exact min_eq_right_iff.1 this
    exact ⟨key _ (by linarith), key _ (by linarith), key _ (by linarith)⟩
  · have hl0 := hl.nonneg t
    have hg0 := hg.nonneg t
    have hw0 := hw.nonneg t
    set s := 1 - i t - r t with hs
    have b1 := mul_le_mul_of_nonneg_left (min_mul_le (i t) s) hl0
    have b2 := mul_le_mul_of_nonneg_left (min_mul_le (r t) (i t)) hg0
    have b3 := mul_le_mul_of_nonneg_left (min_mul_le s (r t)) hw0
    have e1 := min_mul_self (i t)
    have e2 := min_mul_self (r t)
    have e3 := min_mul_self s
    have n1 := sq_nonneg (min (i t) 0)
    have n2 := sq_nonneg (min (r t) 0)
    have n3 := sq_nonneg (min s 0)
    have c1 := mul_le_mul_of_nonneg_right (hl.le t) (add_nonneg n1 n3)
    have c2 := mul_le_mul_of_nonneg_right (hg.le t) (add_nonneg n2 n1)
    have c3 := mul_le_mul_of_nonneg_right (hw.le t) (add_nonneg n3 n2)
    have d1 := mul_nonneg hg0 n1
    have d2 := mul_nonneg hw0 n2
    have d3 := mul_nonneg hl0 n3
    have f1 : 2 * min (i t) 0 * (l t - l t * (i t + r t) - g t * i t)
        = l t * (2 * (min (i t) 0 * s)) - 2 * (g t * min (i t) 0 ^ 2) := by
      rw [← e1, hs]; ring
    have f2 : 2 * min (r t) 0 * (g t * i t - w t * r t)
        = g t * (2 * (min (r t) 0 * i t)) - 2 * (w t * min (r t) 0 ^ 2) := by rw [← e2]; ring
    have f3 : 2 * min s 0 * (-(l t - l t * (i t + r t)) + w t * r t)
        = w t * (2 * (min s 0 * r t)) - 2 * (l t * min s 0 ^ 2) := by
      rw [← e3]; simp only [hs]; ring
    rw [f1, f2, f3]
    linarith

/-- The susceptible stay above a positive bound. -/
theorem Sys.sus_ge (h : Cohort g w l T i r) (hg : Rate C g) (hw : Rate C w) (hl : Rate C l)
    {a : ℝ} (ha : a ∈ Icc 0 T) : Real.exp (-(C * a)) ≤ 1 - i a - r a := by
  have H := (h.ds.mono le_rfl ha.1 ha.2).exp_le ha.1 (K := C) (ae_of_all _ fun t ht => by
    obtain ⟨-, h2, h3⟩ := h.shares_nonneg hg hw hl ⟨ht.1.le, ht.2.le.trans ha.2⟩
    have h4 := mul_le_mul_of_nonneg_right (hl.le t) h3
    have h5 := mul_nonneg (hw.nonneg t) h2
    linarith)
  simp only [h.x_zero, h.y_zero, sub_zero, mul_zero, Real.exp_zero, mul_one] at H
  rw [Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2 H

theorem Sys.sus_pos (h : Cohort g w l T i r) (hg : Rate C g) (hw : Rate C w) (hl : Rate C l)
    {a : ℝ} (ha : a ∈ Icc 0 T) : 0 < 1 - i a - r a :=
  (Real.exp_pos _).trans_le (h.sus_ge hg hw hl ha)

end cohort

/-! ### The response -/

/-- A cohort `i`, `r` under the pressure `l`, and the first-order change `j`, `ρ` of its shares if `l` is
perturbed in the direction `σ * l`, where `|σ| ≤ q`. The recovery rate `g` is at most `2 * w`. -/
structure Response (C T q : ℝ) (g w l σ i r j ρ : ℝ → ℝ) : Prop where
  T_nonneg : 0 ≤ T
  hg : Rate C g
  hw : Rate C w
  hl : Rate C l
  slow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t
  cohort : Cohort g w l T i r
  hσ : ∀ t, |σ t| ≤ q
  change : Sys g w l (fun t => σ t * l t * (1 - i t - r t)) T j ρ

namespace Response

variable {C T q : ℝ} {g w l σ i r j ρ : ℝ → ℝ}

theorem neg (h : Response C T q g w l σ i r j ρ) :
    Response C T q g w l (fun t => -σ t) i r (fun t => -j t) (fun t => -ρ t) where
  T_nonneg := h.T_nonneg
  hg := h.hg
  hw := h.hw
  hl := h.hl
  slow := h.slow
  cohort := h.cohort
  hσ := fun t => by rw [abs_neg]; exact h.hσ t
  change := ⟨by simp [h.change.x_zero], by simp [h.change.y_zero],
    (h.change.dx.const_mul (-1)).congr_deriv (fun t => by ring) |> fun H => by simpa using H,
    (h.change.dy.const_mul (-1)).congr_deriv (fun t => by ring) |> fun H => by simpa using H⟩

theorem scale (h : Response C T q g w l σ i r j ρ) {c : ℝ} (hc : 0 ≤ c) :
    Response C T (c * q) g w l (fun t => c * σ t) i r (fun t => c * j t) (fun t => c * ρ t) where
  T_nonneg := h.T_nonneg
  hg := h.hg
  hw := h.hw
  hl := h.hl
  slow := h.slow
  cohort := h.cohort
  hσ := fun t => by rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (h.hσ t) hc
  change := ⟨by simp [h.change.x_zero], by simp [h.change.y_zero],
    (h.change.dx.const_mul c).congr_deriv (fun t => by ring),
    (h.change.dy.const_mul c).congr_deriv (fun t => by ring)⟩

/-- If `|j| ≤ i` up to age `a`, then `|ρ| ≤ r` up to age `a`. -/
theorem immune_le (h : Response C T q g w l σ i r j ρ) {a : ℝ} (ha : a ∈ Icc 0 T)
    (hj : ∀ t ∈ Icc 0 a, |j t| ≤ i t) : ∀ t ∈ Icc 0 a, |ρ t| ≤ r t := by
  have one : ∀ {σ j ρ : ℝ → ℝ}, Response C T q g w l σ i r j ρ → (∀ t ∈ Icc 0 a, |j t| ≤ i t) →
      ∀ t ∈ Icc 0 a, ρ t ≤ r t := by
    intro σ j ρ h hj t ht
    have H := ((h.cohort.dy.sub h.change.dy).mono le_rfl ht.1 (ht.2.trans ha.2)).nonneg_of_neg ht.1
      (K := 0) (ae_of_all _ fun τ hτ hneg => by
        have h1 := (le_abs_self _).trans (hj τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)
        have h2 := mul_nonneg (h.hg.nonneg τ) (sub_nonneg.2 h1)
        have h3 := mul_nonneg (h.hw.nonneg τ) (neg_nonneg.2 hneg.le)
        linarith) (by simp [h.cohort.y_zero, h.change.y_zero])
    linarith
  intro t ht
  have h1 := one h hj t ht
  have h2 := one h.neg (fun t ht => by rw [abs_neg]; exact hj t ht) t ht
  exact abs_le.2 ⟨by linarith, h1⟩

theorem exp_quadratic {y : ℝ} (hy : 2 ≤ y) : 2 + y ^ 2 ≤ 6 * Real.exp (y - 2) := by
  have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y - 2 by linarith)
  nlinarith

/-- The bound (5) of the proof on paper for the negative values of `p = j + ρ`. -/
theorem neg_bound (h : Response C T q g w l σ i r j ρ) (hq : q ≤ 1) {a : ℝ} (ha : a ∈ Icc 0 T)
    (hj : ∀ t ∈ Icc 0 a, |j t| ≤ i t) {t : ℝ} (ht : t ∈ Icc 0 a) (hp : j t + ρ t < 0) :
    (j t + ρ t) ^ 2 ≤ -(r t * (j t + ρ t)) + 2 * i t * (1 - i t - r t) := by
  have hρ := h.immune_le ha hj
  have hsT : ∀ x ∈ Icc 0 a, 0 < 1 - i x - r x := fun x hx =>
    h.cohort.sus_pos h.hg h.hw h.hl ⟨hx.1, hx.2.trans ha.2⟩
  have hs := hsT t ht
  obtain ⟨hi0, hr0, -⟩ := h.cohort.shares_nonneg h.hg h.hw h.hl ⟨ht.1, ht.2.trans ha.2⟩
  have a1 := abs_le.1 (hj t ht)
  have a2 := abs_le.1 (hρ t ht)
  have hP : -(j t + ρ t) ≤ i t + r t := by linarith
  set y : ℝ → ℝ := fun x => -(j x + ρ x) / (1 - i x - r x) with hy
  rcases le_or_gt (y t) 2 with h2 | h2
  · have h3 : -(j t + ρ t) ≤ 2 * (1 - i t - r t) := by
      rwa [hy, div_le_iff₀ hs] at h2
    nlinarith
  -- the last age before `t` with `y = 2`
  have dp := (h.change.dx.add h.change.dy).mono le_rfl ht.1 (ht.2.trans ha.2)
  have ds := h.cohort.ds.mono le_rfl ht.1 (ht.2.trans ha.2)
  have sub : ∀ x ∈ Icc 0 t, x ∈ Icc 0 a := fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
  have hyc : ContinuousOn y (Icc 0 t) := (dp.continuousOn ht.1).neg.div (ds.continuousOn ht.1)
    fun x hx => (hsT x (sub x hx)).ne'
  obtain ⟨c, hc, hc2, hlt⟩ := exists_last ht.1 hyc (c := 2)
    (by simp [hy, h.change.x_zero, h.change.y_zero]) h2
  have hca := sub c ⟨hc.1, hc.2.le⟩
  have hsc := hsT c hca
  have hsc3 : 1 - i c - r c ≤ 1 / 3 := by
    have b1 := abs_le.1 (hj c hca)
    have b2 := abs_le.1 (hρ c hca)
    have h3 : -(j c + ρ c) = 2 * (1 - i c - r c) := by
      have := hc2; rw [hy] at this; exact (div_eq_iff hsc.ne').1 this
    linarith
  -- `s * exp y` does not increase from `c` to `t`
  have dsc := ds.mono hc.1 hc.2.le le_rfl
  have dpc := dp.mono hc.1 hc.2.le le_rfl
  have dinv := dsc.comp hc.2.le isOpen_Ioi (F := fun x => x⁻¹) (F' := fun x => -(x ^ 2)⁻¹)
    (fun x hx => hasDerivAt_inv (ne_of_gt hx))
    ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (ne_of_gt hx)).neg
    (fun x hx => hsT x (sub x ⟨hc.1.trans hx.1, hx.2⟩))
  have dF := (dsc.mul ((((dpc.const_mul (-1)).mul dinv)).exp hc.2.le)).const_mul (-1)
  have H := dF.le_of_nonneg hc.2.le (ae_of_all _ fun x hx => by
    have hxa := sub x ⟨hc.1.trans hx.1.le, hx.2.le⟩
    have hsx := hsT x hxa
    have hxy : 2 < y x := hlt x ⟨hx.1, hx.2.le⟩
    have hrx := (h.cohort.shares_nonneg h.hg h.hw h.hl ⟨hxa.1, hxa.2.trans ha.2⟩).2.1
    have b2 := abs_le.1 (hρ x hxa)
    have b3 := abs_le.1 (h.hσ x)
    have hye : -(j x + ρ x) = y x * (1 - i x - r x) := (div_mul_cancel₀ _ hsx.ne').symm
    have key : (-(l x - l x * (i x + r x)) + w x * r x) + (1 - i x - r x) *
        ((-1 * (σ x * l x * (1 - i x - r x) - l x * (j x + ρ x) - g x * j x
          + (g x * j x - w x * ρ x))) * (1 - i x - r x)⁻¹
          + (-1 * (j x + ρ x)) * (-((1 - i x - r x) ^ 2)⁻¹ * (-(l x - l x * (i x + r x)) + w x * r x)))
        = -(l x * (1 - i x - r x) * (1 + σ x)) + w x * (r x + ρ x - y x * r x) := by
      have e1 : y x = -(j x + ρ x) * (1 - i x - r x)⁻¹ := by rw [hy]; exact div_eq_mul_inv _ _
      rw [e1]
      field_simp
      ring
    have n1 : 0 ≤ l x * (1 - i x - r x) * (1 + σ x) :=
      mul_nonneg (mul_nonneg (h.hl.nonneg x) hsx.le) (by linarith)
    have n2 : 0 ≤ w x * (y x * r x - r x - ρ x) :=
      mul_nonneg (h.hw.nonneg x) (by nlinarith)
    have n3 := Real.exp_pos (-1 * (j x + ρ x) * (1 - i x - r x)⁻¹)
    have n4 := mul_nonneg n3.le (add_nonneg n1 n2)
    linear_combination n4 + Real.exp (-1 * (j x + ρ x) * (1 - i x - r x)⁻¹) * key)
  have ey : ∀ x, -1 * (j x + ρ x) * (1 - i x - r x)⁻¹ = y x := fun x => by
    rw [hy]; simp only [div_eq_mul_inv]; ring
  simp only [ey, hc2] at H
  -- so `s * (2 + y ^ 2) ≤ 2`
  have h4 := exp_quadratic h2.le
  have h5 : (1 - i t - r t) * Real.exp (y t - 2) ≤ 1 / 3 := by
    have e : Real.exp (y t) = Real.exp (y t - 2) * Real.exp 2 := by rw [← Real.exp_add]; ring_nf
    rw [e] at H
    have h6 : (1 - i t - r t) * Real.exp (y t - 2) * Real.exp 2 ≤ (1 / 3) * Real.exp 2 := by
      have := mul_le_mul_of_nonneg_right hsc3 (Real.exp_pos 2).le
      linarith
    exact le_of_mul_le_mul_right h6 (Real.exp_pos 2)
  have h6 : (1 - i t - r t) * (2 + y t ^ 2) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left h4 hs.le; linarith
  have hye : -(j t + ρ t) = y t * (1 - i t - r t) := (div_mul_cancel₀ _ hs.ne').symm
  have e1 : (j t + ρ t) ^ 2 = (y t * (1 - i t - r t)) ^ 2 := by rw [← hye]; ring
  have e2 : -(r t * (j t + ρ t)) = r t * (y t * (1 - i t - r t)) := by rw [← hye]; ring
  rw [e1, e2]
  have n1 := mul_nonneg hs.le (mul_nonneg hr0 (sub_nonneg.2 h2.le))
  have n2 := mul_nonneg hs.le (sub_nonneg.2 h6)
  nlinarith

/-! ### The quantity `Q` -/

/-- `Q = 2 * s * (i - j) - min (j + ρ) 0 ^ 2`. -/
def Q (i r j ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ((1 - i t - r t) * (i t - j t)) - min (j t + ρ t) 0 ^ 2

/-- What the pressure contributes to the growth of `Q`. -/
noncomputable def push (l σ i r j ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if j t + ρ t < 0 then
    l t * ((j t + ρ t) ^ 2 + 2 * (1 - i t - r t) * (1 - σ t) * ((1 - i t - r t) + (j t + ρ t)))
  else 2 * (1 - i t - r t) * l t * ((1 - i t - r t) * (1 - σ t) + (j t + ρ t))

theorem push_nonneg (h : Response C T q g w l σ i r j ρ) (hq : q ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ push l σ i r j ρ t := by
  have hs := h.cohort.sus_pos h.hg h.hw h.hl ht
  have b := abs_le.1 (h.hσ t)
  unfold push
  split_ifs with hp
  · refine mul_nonneg (h.hl.nonneg t) ?_
    have e : (j t + ρ t) ^ 2 + 2 * (1 - i t - r t) * (1 - σ t) * ((1 - i t - r t) + (j t + ρ t))
        = (1 + σ t) / 2 * (j t + ρ t) ^ 2
          + (1 - σ t) / 2 * ((j t + ρ t) + 2 * (1 - i t - r t)) ^ 2 := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _))
  · exact mul_nonneg (mul_nonneg (by linarith) (h.hl.nonneg t))
      (add_nonneg (mul_nonneg hs.le (by linarith)) (not_lt.1 hp))

/-- The constant in `Q_deriv`. -/
noncomputable def rateQ (C T : ℝ) : ℝ := 2 * C + 2 * C * Real.exp (C * T)

/-- `Q` has a derivative, and it is at least `-K * |Q|` plus the contribution of the pressure. -/
theorem Q_deriv (h : Response C T q g w l σ i r j ρ) (hq : q ≤ 1) {a : ℝ} (ha : a ∈ Icc 0 T)
    (hj : ∀ t ∈ Icc 0 a, |j t| ≤ i t) : ∃ Q', AEDeriv (Q i r j ρ) Q' 0 a ∧
      ∀ᵐ t, t ∈ Ioo 0 a → -rateQ C T * |Q i r j ρ t| + push l σ i r j ρ t ≤ Q' t := by
  have hρ := h.immune_le ha hj
  have dp := (h.change.dx.add h.change.dy).mono le_rfl ha.1 ha.2
  have ds := h.cohort.ds.mono le_rfl ha.1 ha.2
  have dD := (h.cohort.dx.sub h.change.dx).mono le_rfl ha.1 ha.2
  refine ⟨_, ((ds.mul dD).const_mul 2).sub (dp.min_sq ha.1), ?_⟩
  filter_upwards [h.slow] with t hslow ht
  have hta : t ∈ Icc 0 a := ⟨ht.1.le, ht.2.le⟩
  have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans ha.2⟩
  have hs := h.cohort.sus_pos h.hg h.hw h.hl htT
  obtain ⟨hi0, hr0, -⟩ := h.cohort.shares_nonneg h.hg h.hw h.hl htT
  have a1 := abs_le.1 (hj t hta)
  have a2 := abs_le.1 (hρ t hta)
  have hg0 := h.hg.nonneg t
  have hw0 := h.hw.nonneg t
  have hl0 := h.hl.nonneg t
  have hC : 0 ≤ C := hl0.trans (h.hl.le t)
  have hsl := hslow ⟨ht.1, ht.2.trans_le ha.2⟩
  have hsinv : (1 - i t - r t)⁻¹ ≤ Real.exp (C * T) := by
    have h1 := h.cohort.sus_ge h.hg h.hw h.hl htT
    have h2 : Real.exp (-(C * T)) ≤ Real.exp (-(C * t)) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left htT.2 hC])
    rw [inv_le_comm₀ hs (Real.exp_pos _), ← Real.exp_neg]
    linarith
  have hsi0 : 0 < (1 - i t - r t)⁻¹ := inv_pos.2 hs
  have hE : 0 ≤ 2 * C * Real.exp (C * T) := by positivity
  by_cases hp : j t + ρ t < 0
  · have hb := h.neg_bound hq ha hj hta hp
    have hm : min (j t + ρ t) 0 = j t + ρ t := min_eq_left hp.le
    simp only [push, hp, ite_true, hm]
    have hQ : Q i r j ρ t = 2 * ((1 - i t - r t) * (i t - j t)) - (j t + ρ t) ^ 2 := by rw [Q, hm]
    set κ : ℝ := -l t - g t + w t * (r t + (j t + ρ t)) * (1 - i t - r t)⁻¹ with hκ
    have hκb : |κ| ≤ rateQ C T := by
      have c1 : |w t * (r t + (j t + ρ t)) * (1 - i t - r t)⁻¹| ≤ C * 2 * Real.exp (C * T) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_pos hsi0]
        refine mul_le_mul (mul_le_mul (h.hw.le t) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hC)
          hsinv hsi0.le (by positivity)
      have c2 := abs_le.1 c1
      rw [hκ, rateQ]
      exact abs_le.2 ⟨by linarith [h.hl.le t, h.hg.le t], by linarith⟩
    have hκQ : -rateQ C T * |Q i r j ρ t| ≤ κ * Q i r j ρ t := by
      have c1 := neg_abs_le (κ * Q i r j ρ t)
      rw [abs_mul] at c1
      have c2 := mul_le_mul_of_nonneg_right hκb (abs_nonneg (Q i r j ρ t))
      linarith
    have n1 : 0 ≤ (2 * w t - g t) * (j t + ρ t) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have n2 : 0 ≤ w t * (-(j t + ρ t)) * (1 - i t - r t)⁻¹ *
        (-(r t * (j t + ρ t)) + 2 * i t * (1 - i t - r t) - (j t + ρ t) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hw0 (by linarith)) hsi0.le) (by linarith)
    refine (add_le_add_left hκQ _).trans ?_
    rw [hQ, hκ]
    refine le_of_sub_nonneg ((add_nonneg n1 n2).trans_eq ?_)
    field_simp
    ring
  · have hm : min (j t + ρ t) 0 = 0 := min_eq_right (not_lt.1 hp)
    simp only [push, hp, ite_false, hm]
    have hQ : Q i r j ρ t = 2 * ((1 - i t - r t) * (i t - j t)) := by rw [Q, hm]; ring
    have hD : 0 ≤ i t - j t := by linarith
    have hQ0 : 0 ≤ Q i r j ρ t := by rw [hQ]; exact mul_nonneg two_pos.le (mul_nonneg hs.le hD)
    rw [abs_of_nonneg hQ0]
    have c1 : 0 ≤ (rateQ C T - l t - g t) * Q i r j ρ t :=
      mul_nonneg (by rw [rateQ]; linarith [h.hl.le t, h.hg.le t]) hQ0
    have c2 := mul_nonneg (mul_nonneg hw0 hr0) hD
    rw [hQ] at c1 ⊢
    nlinarith

theorem Q_zero (h : Response C T q g w l σ i r j ρ) : Q i r j ρ 0 = 0 := by
  simp [Q, h.cohort.x_zero, h.change.x_zero, h.change.y_zero]

theorem Q_nonneg (h : Response C T q g w l σ i r j ρ) (hq : q ≤ 1) {a : ℝ} (ha : a ∈ Icc 0 T)
    (hj : ∀ t ∈ Icc 0 a, |j t| ≤ i t) : 0 ≤ Q i r j ρ a := by
  obtain ⟨Q', dQ, hQ⟩ := h.Q_deriv hq ha hj
  refine dQ.nonneg_of_neg ha.1 (K := rateQ C T) ?_ h.Q_zero.ge
  filter_upwards [hQ] with t h1 ht hneg
  have h2 := h1 ht
  rw [abs_of_neg hneg] at h2
  have := h.push_nonneg hq ⟨ht.1.le, ht.2.le.trans ha.2⟩
  linarith

/-- If `|j| ≤ i` up to age `a < T`, then `j ≤ i` a little longer, if `|σ| ≤ q < 1`. -/
theorem extend (h : Response C T q g w l σ i r j ρ) (hq : q < 1) {a : ℝ} (ha : a ∈ Ico 0 T)
    (hj : ∀ t ∈ Icc 0 a, |j t| ≤ i t) : ∀ᶠ t in 𝓝[>] a, j t ≤ i t := by
  have ha' : a ∈ Icc 0 T := ⟨ha.1, ha.2.le⟩
  have hsub : 𝓝[>] a ≤ 𝓝[Icc 0 T] a := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT ha.2]
    exact nhdsWithin_mono _ fun x hx => ⟨ha.1.trans hx.1.le, hx.2⟩
  have dD := h.cohort.dx.sub h.change.dx
  have hDc := ((dD.continuousOn h.T_nonneg) a ha').mono_left hsub
  have hDa : 0 ≤ i a - j a := by linarith [(abs_le.1 (hj a ⟨ha.1, le_rfl⟩)).2]
  rcases hDa.lt_or_eq with hpos | h0
  · filter_upwards [hDc.eventually (lt_mem_nhds hpos)] with t ht
    linarith
  have hs := h.cohort.sus_pos h.hg h.hw h.hl ha'
  have hp : 0 ≤ j a + ρ a := by
    have h1 := h.Q_nonneg hq.le ha' hj
    rw [Q, ← h0, mul_zero, mul_zero, zero_sub] at h1
    by_contra hneg
    push Not at hneg
    rw [min_eq_left hneg.le] at h1
    nlinarith
  have hc := ((((h.cohort.ds.continuousOn h.T_nonneg).mul_const (1 - q)).add
    ((h.change.dx.add h.change.dy).continuousOn h.T_nonneg)) a ha').mono_left hsub
  have hpos : 0 < (1 - i a - r a) * (1 - q) + (j a + ρ a) :=
    add_pos_of_pos_of_nonneg (mul_pos hs (by linarith)) hp
  have hev := hc.eventually (lt_mem_nhds hpos)
  obtain ⟨b, hab, hb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hab' : a < b := hab
  filter_upwards [Ioo_mem_nhdsGT (lt_min hab' ha.2)] with t ht
  have htT : t ≤ T := (ht.2.le).trans (min_le_right _ _)
  have H := (dD.mono ha.1 ht.1.le htT).nonneg_of_neg ht.1.le (K := 0) (ae_of_all _ fun x hx hneg => by
    have h1 : 0 < (1 - i x - r x) * (1 - q) + (j x + ρ x) :=
      hb ⟨hx.1, hx.2.trans (ht.2.trans_le (min_le_left _ _))⟩
    have hsx := h.cohort.sus_pos h.hg h.hw h.hl ⟨ha.1.trans hx.1.le, hx.2.le.trans htT⟩
    have b := abs_le.1 (h.hσ x)
    have h2 := mul_nonneg hsx.le (sub_nonneg.2 b.2)
    have h3 := mul_nonneg (h.hl.nonneg x) (add_nonneg h2 h1.le)
    have h4 := mul_nonneg (h.hg.nonneg x) (neg_nonneg.2 hneg.le)
    nlinarith) h0.le
  linarith

/-- The key lemma for `|σ| ≤ q < 1`. -/
theorem abs_le_of_lt (h : Response C T q g w l σ i r j ρ) (hq : q < 1) :
    ∀ t ∈ Icc 0 T, |j t| ≤ i t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb, hbad⟩ := hcon
  set A := {t ∈ Icc 0 T | i t < |j t|} with hA
  have hbA : b ∈ A := ⟨hb, hbad⟩
  have hbd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  set a := sInf A with haA
  have ha0 : 0 ≤ a := le_csInf ⟨b, hbA⟩ fun x hx => hx.1.1
  have hab : a ≤ b := csInf_le hbd hbA
  have haT : a ∈ Icc 0 T := ⟨ha0, hab.trans hb.2⟩
  have hlt : ∀ t ∈ Ico 0 a, |j t| ≤ i t := fun t ht => by
    by_contra h1
    exact absurd (csInf_le hbd ⟨⟨ht.1, ht.2.le.trans haT.2⟩, not_le.1 h1⟩) (not_le.2 ht.2)
  have hci := h.cohort.dx.continuousOn h.T_nonneg
  have hcj := (h.change.dx.continuousOn h.T_nonneg).abs
  have haa : |j a| ≤ i a := by
    rcases ha0.eq_or_lt with h0 | h0
    · rw [← h0, h.change.x_zero, h.cohort.x_zero, abs_zero]
    · have hne : (𝓝[Ico 0 a] a).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT h0]; infer_instance
      have hm : Ico 0 a ⊆ Icc 0 T := fun x hx => ⟨hx.1, hx.2.le.trans haT.2⟩
      exact le_of_tendsto_of_tendsto ((hcj a haT).mono hm) ((hci a haT).mono hm)
        (eventually_mem_nhdsWithin.mono hlt)
  have hle : ∀ t ∈ Icc 0 a, |j t| ≤ i t := fun t ht => by
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1]; exact haa
    · exact hlt t ⟨ht.1, h1⟩
  have haT' : a < T := by
    rcases haT.2.eq_or_lt with h1 | h1
    · exact absurd (hle b ⟨hb.1, by rw [h1]; exact hb.2⟩) (not_le.2 hbad)
    · exact h1
  have e1 := h.extend hq ⟨ha0, haT'⟩ hle
  have e2 := h.neg.extend hq ⟨ha0, haT'⟩ (fun t ht => by rw [abs_neg]; exact hle t ht)
  obtain ⟨c, hac, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (e1.and e2)
  have hac' : a < c := hac
  obtain ⟨x, hxA, hxc⟩ := exists_lt_of_csInf_lt ⟨b, hbA⟩ hac'
  have hax : a ≤ x := csInf_le hbd hxA
  rcases hax.eq_or_lt with h1 | h1
  · exact absurd (h1 ▸ haa) (not_le.2 hxA.2)
  · have h2 := hc ⟨h1, hxc⟩
    exact absurd (abs_le.2 ⟨by linarith [h2.2], h2.1⟩) (not_le.2 hxA.2)

/-- **The key lemma**, not strict. -/
theorem abs_le_inf (h : Response C T 1 g w l σ i r j ρ) : ∀ t ∈ Icc 0 T, |j t| ≤ i t := by
  intro t ht
  have h1 : ∀ᶠ c in 𝓝[<] (1 : ℝ), c * |j t| ≤ i t := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with c hc
    have := (h.scale hc.1.le).abs_le_of_lt (by linarith [hc.2]) t ht
    rwa [abs_mul, abs_of_nonneg hc.1.le] at this
  have h2 : Tendsto (fun c : ℝ => c * |j t|) (𝓝[<] 1) (𝓝 (1 * |j t|)) :=
    ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_mul] at h2
  exact le_of_tendsto h2 h1

theorem Q_pos (h : Response C T 1 g w l σ i r j ρ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlow : ∀ᵐ t, t ∈ Ioo 0 T → ℓ ≤ l t) {a : ℝ} (ha : a ∈ Ioc 0 T) : 0 < Q i r j ρ a := by
  have hj := h.abs_le_inf
  have haT : a ∈ Icc 0 T := ⟨ha.1.le, ha.2⟩
  have hj' : ∀ t ∈ Icc 0 a, |j t| ≤ i t := fun t ht => hj t ⟨ht.1, ht.2.trans ha.2⟩
  have hQ0 : ∀ t ∈ Icc 0 T, 0 ≤ Q i r j ρ t := fun t ht =>
    h.Q_nonneg le_rfl ht fun x hx => hj x ⟨hx.1, hx.2.trans ht.2⟩
  by_contra hcon
  obtain ⟨Q', dQ, hQ⟩ := h.Q_deriv le_rfl haT hj'
  -- then `Q = 0` up to age `a`
  have hz : ∀ t ∈ Icc 0 a, Q i r j ρ t = 0 := fun t ht => by
    by_contra h1
    have h2 := lt_of_le_of_ne (hQ0 t ⟨ht.1, ht.2.trans ha.2⟩) (Ne.symm h1)
    refine hcon ((dQ.mono ht.1 ht.2 le_rfl).pos_of_pos ht.2 (K := rateQ C T) ?_ h2)
    filter_upwards [hQ] with x h3 hx
    have hxT : x ∈ Icc 0 T := ⟨ht.1.trans hx.1.le, hx.2.le.trans ha.2⟩
    have h4 := h3 ⟨ht.1.trans_lt hx.1, hx.2⟩
    rw [abs_of_nonneg (hQ0 x hxT)] at h4
    linarith [h.push_nonneg le_rfl hxT]
  -- near birth `p` is small
  have dp := h.change.dx.add h.change.dy
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (1 - i t - r t) + (j t + ρ t) ∧
      0 < ℓ * (1 - i t - r t) - C * |ρ t| := by
    have hT : 0 < T := ha.1.trans_le ha.2
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hT]; exact nhdsWithin_mono _ Ioc_subset_Icc_self
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have cs := h.cohort.ds.continuousOn hT.le
    have c1 := ((cs.add (dp.continuousOn hT.le)) 0 h0).mono_left hsub
    have c2 := (((cs.const_mul ℓ).sub ((h.change.dy.continuousOn hT.le).abs.const_mul C)) 0
      h0).mono_left hsub
    refine (c1.eventually (lt_mem_nhds ?_)).and (c2.eventually (lt_mem_nhds ?_))
    · simp [h.cohort.x_zero, h.cohort.y_zero, h.change.x_zero, h.change.y_zero]
    · simpa [h.cohort.x_zero, h.cohort.y_zero, h.change.y_zero] using hℓ
  obtain ⟨b, hb0, hb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hb.and (Ioo_mem_nhdsGT ha.1))
  have hb0' : 0 < b := hb0
  -- so the pressure contributes nothing, that is `p = 0` and `σ = 1`
  have hp : ∀ᵐ t, t ∈ Ioo 0 b → j t + ρ t = 0 ∧ σ t = 1 := by
    filter_upwards [hQ, dQ.2, hlow] with t h1 h2 h3 htb
    obtain ⟨⟨hsp, -⟩, ht⟩ := hb htb
    have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans ha.2⟩
    have hQ't : Q' t = 0 := by
      refine (h2 ht).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
      exact mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun x hx => hz x ⟨hx.1.le, hx.2.le⟩
    have h4 := h1 ht
    rw [hQ't, hz t ⟨ht.1.le, ht.2.le⟩, abs_zero, mul_zero, zero_add] at h4
    have hlt : 0 < l t := hℓ.trans_le (h3 ⟨ht.1, ht.2.trans_le ha.2⟩)
    have hs := h.cohort.sus_pos h.hg h.hw h.hl htT
    have b := abs_le.1 (h.hσ t)
    unfold push at h4
    split_ifs at h4 with hneg
    · exfalso
      have h5 := nonpos_of_mul_nonpos_right h4 hlt
      have n1 := mul_nonneg (mul_nonneg hs.le (sub_nonneg.2 b.2)) hsp.le
      nlinarith [sq_pos_of_neg hneg]
    · have h5 := nonpos_of_mul_nonpos_right h4 (mul_pos (by linarith) hlt)
      have n1 := mul_nonneg hs.le (sub_nonneg.2 b.2)
      have h6 := not_lt.1 hneg
      refine ⟨by linarith, ?_⟩
      have h7 : (1 - i t - r t) * (1 - σ t) = 0 := by linarith
      rcases mul_eq_zero.1 h7 with h8 | h8 <;> linarith
  -- but then `p` grows at the start
  have hbT : Ioo 0 b ⊆ Icc 0 T := fun t ht => ⟨ht.1.le, (hb ht).2.2.le.trans ha.2⟩
  have hp0 : EqOn (fun t => j t + ρ t) (fun _ => 0) (Ioo 0 b) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      ((dp.continuousOn h.T_nonneg).mono hbT) continuousOn_const
    exact (ae_restrict_iff' measurableSet_Ioo).2 (hp.mono fun t h1 ht => (h1 ht).1)
  obtain ⟨t, ht, h1, h2, h3⟩ := exists_of_ae hb0' (P := fun t => σ t = 1 ∧ ℓ ≤ l t ∧ HasDerivAt _ _ t) (by
    filter_upwards [hp, hlow, dp.2] with t h1 h2 h3 ht
    have h4 := (hb ht).2
    have h5 : t ∈ Ioo 0 T := ⟨h4.1, h4.2.trans_le ha.2⟩
    exact ⟨(h1 ht).2, h2 h5, h3 h5⟩)
  have h4 := h3.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) hp0))
  have h5 : j t + ρ t = 0 := hp0 ht
  have h6 := (hb ht).1.2
  have hs := h.cohort.sus_pos h.hg h.hw h.hl (hbT ht)
  have h7 := mul_le_mul_of_nonneg_right h2 hs.le
  have h8 : w t * ρ t ≤ C * |ρ t| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (h.hw.nonneg t)).trans
      (mul_le_mul_of_nonneg_right (h.hw.le t) (abs_nonneg _))
  rw [h1, h5] at h4
  linarith

/-- **The key lemma**: if `g ≤ 2 * w`, `|σ| ≤ 1` and the pressure stays above a positive bound, the
relative change of the infected is smaller than that of the pressure. -/
theorem abs_lt (h : Response C T 1 g w l σ i r j ρ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlow : ∀ᵐ t, t ∈ Ioo 0 T → ℓ ≤ l t) {a : ℝ} (ha : a ∈ Ioc 0 T) : |j a| < i a := by
  have one : ∀ {σ j ρ : ℝ → ℝ}, Response C T 1 g w l σ i r j ρ → j a < i a := by
    intro σ j ρ h
    have h1 := h.Q_pos hℓ hlow ha
    have hs := h.cohort.sus_pos h.hg h.hw h.hl ⟨ha.1.le, ha.2⟩
    have h2 : 0 < (1 - i a - r a) * (i a - j a) := by
      rw [Q] at h1; nlinarith [sq_nonneg (min (j a + ρ a) 0)]
    have := pos_of_mul_pos_right h2 hs.le
    linarith
  exact _root_.abs_lt.2 ⟨by linarith [one h.neg], one h⟩

end Response

end SIRS.AgeStructure
