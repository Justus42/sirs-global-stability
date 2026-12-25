module

public import SIRS.AgeStructure.Response

@[expose] public section

/-!
# Two infection pressures

`exists_cohort`: a cohort exists for every bounded measurable pressure. `Sys.close`: the shares depend on the
pressure in a Lipschitz way. `compare`: if `g ≤ 2 * w` and the logarithms of two pressures differ by at most
`d > 0` at every age, the logarithms of the shares of the infected differ by less than `d`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

variable {C T : ℝ} {g w l l' i r i' r' : ℝ → ℝ}

theorem exists_cohort (hT : 0 ≤ T) (hg : Rate C g) (hw : Rate C w) (hl : Rate C l) :
    ∃ i r, Cohort g w l T i r :=
  exists_sys hT ((hg.nonneg 0).trans (hg.le 0)) hg hw hl hl.measurable
    (fun t => by rw [abs_of_nonneg (hl.nonneg t)]; exact hl.le t)

/-- The difference of two cohorts solves the linear system. -/
theorem Sys.sub_cohort (h : Cohort g w l T i r) (h' : Cohort g w l' T i' r') :
    Sys g w l' (fun t => (l' t - l t) * (1 - i t - r t)) T (fun t => i' t - i t)
      (fun t => r' t - r t) :=
  ⟨by simp [h.x_zero, h'.x_zero], by simp [h.y_zero, h'.y_zero],
    (h'.dx.sub h.dx).congr_deriv fun t => by ring, (h'.dy.sub h.dy).congr_deriv fun t => by ring⟩

theorem Sys.sus_le_one (h : Cohort g w l T i r) (hg : Rate C g) (hw : Rate C w) (hl : Rate C l)
    {a : ℝ} (ha : a ∈ Icc 0 T) : 1 - i a - r a ≤ 1 := by
  obtain ⟨h1, h2, -⟩ := h.shares_nonneg hg hw hl ha
  linarith

theorem Sys.close (h : Cohort g w l T i r) (h' : Cohort g w l' T i' r') (hg : Rate C g) (hw : Rate C w)
    (hl : Rate C l) (hl' : Rate C l') {ε : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ᵐ t, t ∈ Ioo 0 T → |l' t - l t| ≤ ε) {a : ℝ} (ha : a ∈ Icc 0 T) :
    |i' a - i a| ≤ sysBound C T * ε ∧ |r' a - r a| ≤ sysBound C T * ε := by
  refine (h.sub_cohort h').bound hg hw hl' hε ?_ ha
  filter_upwards [hd] with t h1 ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have h2 := h.shares_nonneg hg hw hl ht'
  rw [abs_mul, abs_of_nonneg h2.2.2]
  exact (mul_le_of_le_one_right (abs_nonneg _) (h.sus_le_one hg hw hl ht')).trans (h1 ht)

/-- Two cohorts with the same pressure at almost every age are equal. -/
theorem Sys.unique (h : Cohort g w l T i r) (h' : Cohort g w l' T i' r') (hg : Rate C g) (hw : Rate C w)
    (hl : Rate C l) (hl' : Rate C l') (hd : ∀ᵐ t, t ∈ Ioo 0 T → l' t = l t) {a : ℝ} (ha : a ∈ Icc 0 T) :
    i' a = i a ∧ r' a = r a := by
  have h1 := h.close h' hg hw hl hl' le_rfl (hd.mono fun t h2 ht => by rw [h2 ht]; simp) ha
  simp only [mul_zero, abs_nonpos_iff, sub_eq_zero] at h1
  exact h1

/-! ### Differentiating along a family of pressures -/

/-- The pressures `l₀ * exp (θ * u)`. -/
noncomputable def path (l₀ u : ℝ → ℝ) (θ t : ℝ) : ℝ := l₀ t * Real.exp (θ * u t)

theorem exp_taylor {x M : ℝ} (hx : |x| ≤ M) : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp M := by
  have h1 : |Real.exp x - (1 + x)| ≤ x ^ 2 * Real.exp |x| := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp x 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial, Nat.cast_one,
      div_one, zero_add, pow_one, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    exact_mod_cast this
  have h2 : Real.exp |x| ≤ Real.exp M := Real.exp_le_exp.2 hx
  calc |Real.exp x - 1 - x| = |Real.exp x - (1 + x)| := by ring_nf
    _ ≤ x ^ 2 * Real.exp |x| := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)

/-- The infected at age `a` are differentiable along the family; the derivative is the response. -/
theorem hasDerivAt_path {l₀ u : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C) (hg : Rate C g) (hw : Rate C w)
    (hu : ∀ t, |u t| ≤ d) (hl : ∀ θ ∈ Icc (-1 : ℝ) 2, Rate C (path l₀ u θ))
    {I R : ℝ → ℝ → ℝ} (hI : ∀ θ ∈ Icc (-1 : ℝ) 2, Cohort g w (path l₀ u θ) T (I θ) (R θ))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {j ρ : ℝ → ℝ}
    (hj : Sys g w (path l₀ u θ) (fun t => u t * path l₀ u θ t * (1 - I θ t - R θ t)) T j ρ)
    {a : ℝ} (ha : a ∈ Icc 0 T) : HasDerivAt (fun θ => I θ a) (j a) θ := by
  set M := C * (d ^ 2 * Real.exp d) with hM
  set B := sysBound C T with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hθ' : θ ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  set L := C * d + M with hL
  have hM0 : 0 ≤ M := by positivity
  have hL0 : 0 ≤ L := by positivity
  -- the remainder is quadratic
  have key : ∀ h : ℝ, |h| ≤ 1 → |I (θ + h) a - I θ a - h * j a| ≤ B * (2 * L * (B * L) + M) * h ^ 2 := by
    intro h hh
    have hh' := abs_le.1 hh
    have hθh : θ + h ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h0 := hI θ hθ'
    have h1 := hI _ hθh
    have hsub := h0.sub_cohort h1
    -- the pressure to first and second order
    have q2 : ∀ t, |path l₀ u (θ + h) t - path l₀ u θ t - h * (u t * path l₀ u θ t)| ≤ M * h ^ 2 := by
      intro t
      have e : path l₀ u (θ + h) t - path l₀ u θ t - h * (u t * path l₀ u θ t)
          = path l₀ u θ t * (Real.exp (h * u t) - 1 - h * u t) := by
        simp only [path]; rw [add_mul, Real.exp_add]; ring
      have b1 : |h * u t| ≤ d := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (hu t)
      have b2 := exp_taylor b1
      have b3 : (h * u t) ^ 2 ≤ d ^ 2 * h ^ 2 := by
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [(abs_le.1 (hu t)).1])
          (abs_le.1 (hu t)).2) (sq_nonneg h)
      have b4 := (hl θ hθ').le t
      have b5 := (hl θ hθ').nonneg t
      rw [e, abs_mul, abs_of_nonneg b5]
      calc _ ≤ C * (d ^ 2 * h ^ 2 * Real.exp d) :=
            mul_le_mul b4 (b2.trans (mul_le_mul_of_nonneg_right b3 (Real.exp_pos _).le)) (abs_nonneg _) hC
        _ = _ := by rw [hM]; ring
    have q1 : ∀ t, |path l₀ u (θ + h) t - path l₀ u θ t| ≤ L * |h| := by
      intro t
      have b1 := q2 t
      have b2 : |h * (u t * path l₀ u θ t)| ≤ C * d * |h| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ((hl θ hθ').nonneg t)]
        have := mul_le_mul (hu t) ((hl θ hθ').le t) ((hl θ hθ').nonneg t) hd
        nlinarith [abs_nonneg h]
      have b3 : h ^ 2 ≤ |h| := by rw [← sq_abs]; nlinarith [abs_nonneg h]
      have b4 := abs_add_le (path l₀ u (θ + h) t - path l₀ u θ t - h * (u t * path l₀ u θ t))
        (h * (u t * path l₀ u θ t))
      rw [sub_add_cancel] at b4
      have b5 := mul_le_mul_of_nonneg_left b3 hM0
      rw [hL]; linarith
    have hLh : 0 ≤ L * |h| := mul_nonneg hL0 (abs_nonneg h)
    have hz : Sys g w (path l₀ u θ) (fun t => -((path l₀ u (θ + h) t - path l₀ u θ t) *
          ((I (θ + h) t - I θ t) + (R (θ + h) t - R θ t)))
          + (path l₀ u (θ + h) t - path l₀ u θ t - h * (u t * path l₀ u θ t)) * (1 - I θ t - R θ t)) T
        (fun t => I (θ + h) t - I θ t - h * j t) (fun t => R (θ + h) t - R θ t - h * ρ t) :=
      ⟨by simp [h0.x_zero, h1.x_zero, hj.x_zero], by simp [h0.y_zero, h1.y_zero, hj.y_zero],
        (hsub.dx.sub (hj.dx.const_mul h)).congr_deriv fun t => by ring,
        (hsub.dy.sub (hj.dy.const_mul h)).congr_deriv fun t => by ring⟩
    have hε : 0 ≤ (2 * L * (B * L) + M) * h ^ 2 := by positivity
    have := (hz.bound hg hw (hl θ hθ') hε (ae_of_all _ fun t ht => ?_) ha).1
    · rw [mul_assoc]; exact this
    · have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have c1 := h0.close h1 hg hw (hl θ hθ') (hl _ hθh) hLh (ae_of_all _ fun t _ => q1 t) ht'
      have c2 := h0.shares_nonneg hg hw (hl θ hθ') ht'
      have c3 := h0.sus_le_one hg hw (hl θ hθ') ht'
      have c4 : |(I (θ + h) t - I θ t) + (R (θ + h) t - R θ t)| ≤ 2 * (B * (L * |h|)) :=
        (abs_add_le _ _).trans (by linarith [c1.1, c1.2])
      have c5 := mul_le_mul (q1 t) c4 (abs_nonneg _) hLh
      have c6 := mul_le_mul (q2 t) c3 c2.2.2 (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg c2.2.2]
      have c7 : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
      calc _ ≤ L * |h| * (2 * (B * (L * |h|))) + M * h ^ 2 * 1 := add_le_add c5 c6
        _ = 2 * L * (B * L) * (|h| * |h|) + M * h ^ 2 := by ring
        _ = _ := by rw [c7]; ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (B * (2 * L * (B * L) + M)) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
    have := key h (by simpa using hh)
    simpa [abs_of_nonneg (sq_nonneg h)] using this
  · simpa using (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (one_lt_two))

/-- **Comparison.** If `g ≤ 2 * w` and the pressures satisfy `l' = l * exp u` with `|u| ≤ d`, the shares of
the infected at every age `a > 0` satisfy `exp (-d) * i < i' < exp d * i`. -/
theorem compare (hT : 0 ≤ T) {d ℓ : ℝ} (hd : 0 < d) (hℓ : 0 < ℓ) {u : ℝ → ℝ} (hg : Rate C g)
    (hw : Rate C w) (hl : Rate C l) (hu : Measurable u) (hud : ∀ t, |u t| ≤ d)
    (hslow : ∀ᵐ t, t ∈ Ioo 0 T → g t ≤ 2 * w t) (hlow : ∀ᵐ t, t ∈ Ioo 0 T → ℓ ≤ l t)
    (h : Cohort g w l T i r) (h' : Cohort g w (fun t => l t * Real.exp (u t)) T i' r')
    {a : ℝ} (ha : a ∈ Ioc 0 T) :
    Real.exp (-d) * i a < i' a ∧ i' a < Real.exp d * i a := by
  have hC : 0 ≤ C := (hg.nonneg 0).trans (hg.le 0)
  have haT : a ∈ Icc 0 T := ⟨ha.1.le, ha.2⟩
  -- a common bound for all rates
  set C' := C * Real.exp (2 * d) with hC'
  have hCC : C ≤ C' := le_mul_of_one_le_right hC (Real.one_le_exp (by linarith))
  have hC0 : 0 ≤ C' := hC.trans hCC
  have up : ∀ {f}, Rate C f → Rate C' f := fun hf => ⟨hf.measurable, hf.nonneg, fun t => (hf.le t).trans hCC⟩
  have hg' := up hg
  have hw' := up hw
  have hp : ∀ θ ∈ Icc (-1 : ℝ) 2, Rate C' (path l u θ) := fun θ hθ => by
    refine ⟨?_, fun t => mul_nonneg (hl.nonneg t) (Real.exp_pos _).le, fun t => ?_⟩
    · have := hl.measurable; unfold path; fun_prop
    · refine mul_le_mul (hl.le t) (Real.exp_le_exp.2 ((le_abs_self _).trans ?_)) (Real.exp_pos _).le hC
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩) (hud t) (abs_nonneg _) two_pos.le
  have hex : ∀ θ, ∃ i r, θ ∈ Icc (-1 : ℝ) 2 → Cohort g w (path l u θ) T i r := fun θ => by
    by_cases hθ : θ ∈ Icc (-1 : ℝ) 2
    · obtain ⟨i, r, h1⟩ := exists_cohort hT hg' hw' (hp θ hθ); exact ⟨i, r, fun _ => h1⟩
    · exact ⟨0, 0, fun h => absurd h hθ⟩
  choose I R hI using hex
  -- the logarithm of the infected changes at a speed below `d`
  have hder : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ v, HasDerivAt (fun θ => I θ a) v θ ∧ |v| < d * I θ a := by
    intro θ hθ
    have hθ' : θ ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h0 := hI θ hθ'
    have hr := hp θ hθ'
    -- bounded forcing
    have hdx := (h0.dx.continuousOn hT)
    have hdy := (h0.dy.continuousOn hT)
    -- the forcing outside `[0, T]` does not matter
    set s : ℝ → ℝ := fun t => 1 - I θ (projIcc 0 T hT t) - R θ (projIcc 0 T hT t) with hs
    have hsm : Measurable s := by
      have c1 : Continuous fun t : ℝ => I θ (projIcc 0 T hT t) :=
        (continuousOn_iff_continuous_domRestrict.1 hdx).comp continuous_projIcc
      have c2 : Continuous fun t : ℝ => R θ (projIcc 0 T hT t) :=
        (continuousOn_iff_continuous_domRestrict.1 hdy).comp continuous_projIcc
      exact ((continuous_const.sub c1).sub c2).measurable
    have hsb : ∀ t, |s t| ≤ 1 := fun t => by
      have m := (projIcc 0 T hT t).2
      exact abs_le.2 ⟨by linarith [(h0.shares_nonneg hg' hw' hr m).2.2], h0.sus_le_one hg' hw' hr m⟩
    have hsT : ∀ t ∈ Ioo 0 T, s t = 1 - I θ t - R θ t := fun t ht => by
      simp only [hs, projIcc_of_mem hT (Ioo_subset_Icc_self ht)]
    obtain ⟨j, ρ, hj⟩ := exists_sys (φ := fun t => u t * path l u θ t * s t) (D := d * C' * 1) hT hC0 hg'
      hw' hr ((hu.mul hr.measurable).mul hsm) (fun t => by
        rw [abs_mul, abs_mul, abs_of_nonneg (hr.nonneg t)]
        exact mul_le_mul (mul_le_mul (hud t) (hr.le t) (hr.nonneg t) hd.le) (hsb t) (abs_nonneg _)
          (mul_nonneg hd.le hC0))
    have hj' : Sys g w (path l u θ) (fun t => u t * path l u θ t * (1 - I θ t - R θ t)) T j ρ :=
      ⟨hj.x_zero, hj.y_zero, hj.dx.congr' (ae_of_all _ fun t ht => by simp only [hsT t ht]), hj.dy⟩
    refine ⟨j a, hasDerivAt_path hd.le hC0 hg' hw' hud hp hI hθ hj' haT, ?_⟩
    have hresp : Response C' T 1 g w (path l u θ) (fun t => d⁻¹ * u t) (I θ) (R θ)
        (fun t => d⁻¹ * j t) (fun t => d⁻¹ * ρ t) :=
      { T_nonneg := hT
        hg := hg'
        hw := hw'
        hl := hr
        slow := hslow
        cohort := h0
        hσ := fun t => by
          rw [abs_mul, abs_of_pos (inv_pos.2 hd), inv_mul_le_iff₀ hd, mul_one]; exact hud t
        change := ⟨by simp [hj'.x_zero], by simp [hj'.y_zero],
          (hj'.dx.const_mul d⁻¹).congr_deriv fun t => by ring,
          (hj'.dy.const_mul d⁻¹).congr_deriv fun t => by ring⟩ }
    have hlow' : ∀ᵐ t, t ∈ Ioo 0 T → ℓ * Real.exp (-(2 * d)) ≤ path l u θ t := by
      filter_upwards [hlow] with t h1 ht
      refine mul_le_mul (h1 ht) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hl.nonneg t)
      have : |θ * u t| ≤ 2 * d := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨hθ'.1.trans' (by norm_num), hθ'.2⟩) (hud t) (abs_nonneg _) two_pos.le
      linarith [(abs_le.1 this).1]
    have := hresp.abs_lt (mul_pos hℓ (Real.exp_pos _)) hlow' ha
    rwa [abs_mul, abs_of_pos (inv_pos.2 hd), inv_mul_lt_iff₀ hd] at this
  -- so `exp (d * θ) * I` increases and `exp (-(d * θ)) * I` decreases
  have hmono : StrictMonoOn (fun θ => Real.exp (d * θ) * I θ a) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun θ hθ => ?_) fun θ hθ => ?_
    · obtain ⟨v, hv, -⟩ := hder θ hθ
      exact ((by fun_prop : Continuous fun θ : ℝ => Real.exp (d * θ)).continuousAt.mul
        hv.continuousAt).continuousWithinAt
    · rw [interior_Icc] at hθ
      obtain ⟨v, hv, hvd⟩ := hder θ (Ioo_subset_Icc_self hθ)
      have h1 := (((hasDerivAt_id θ).const_mul d).exp).mul hv
      have h2 : HasDerivAt (fun θ => Real.exp (d * θ) * I θ a) _ θ := h1
      rw [h2.deriv]
      have := mul_pos (Real.exp_pos (d * θ)) (show 0 < d * I θ a + v by linarith [neg_abs_le v])
      simp only [id, mul_one]; linarith
  have hanti : StrictAntiOn (fun θ => Real.exp (-d * θ) * I θ a) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (fun θ hθ => ?_) fun θ hθ => ?_
    · obtain ⟨v, hv, -⟩ := hder θ hθ
      exact ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-d * θ)).continuousAt.mul
        hv.continuousAt).continuousWithinAt
    · rw [interior_Icc] at hθ
      obtain ⟨v, hv, hvd⟩ := hder θ (Ioo_subset_Icc_self hθ)
      have h1 := (((hasDerivAt_id θ).const_mul (-d)).exp).mul hv
      have h2 : HasDerivAt (fun θ => Real.exp (-d * θ) * I θ a) _ θ := h1
      rw [h2.deriv]
      have := mul_pos (Real.exp_pos (-d * θ)) (show 0 < d * I θ a - v by linarith [le_abs_self v])
      simp only [id, mul_one]; linarith
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e0 : I 0 a = i a := ((h.unique (hI 0 (by norm_num)) hg' hw' (up hl) (hp 0 (by norm_num))
    (ae_of_all _ fun t _ => by simp [path])) haT).1
  have hl1 : Rate C' (fun t => l t * Real.exp (u t)) := by
    have h1 := hp 1 (by norm_num)
    have h2 : path l u 1 = fun t => l t * Real.exp (u t) := by funext t; simp [path]
    rwa [h2] at h1
  have e1 : I 1 a = i' a := ((h'.unique (hI 1 (by norm_num)) hg' hw' hl1 (hp 1 (by norm_num))
    (ae_of_all _ fun t _ => by simp [path])) haT).1
  have k1 := hmono m0 m1 one_pos
  have k2 := hanti m0 m1 one_pos
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one, e0, e1] at k1 k2
  rw [Real.exp_neg] at k2 ⊢
  exact ⟨(inv_mul_lt_iff₀ (Real.exp_pos d)).2 k1, (inv_mul_lt_iff₀ (Real.exp_pos d)).1 k2⟩

end SIRS.AgeStructure
