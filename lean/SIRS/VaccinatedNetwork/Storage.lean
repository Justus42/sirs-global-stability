module

public import SIRS.Demography.LyapunovV

@[expose] public section

/-!
# A storage function of the immune people, without kinks

The plain-text proof (`verallgemeinerung/impfung-netz-langsam/SATZ.md`, section 5) uses a function
`S (z)` whose derivative jumps. `tendsto_of_strictLyapunov` needs a continuous derivative. This file
gives a function of class `C¹` that does the same job, so that theorem applies as it stands:

  `S z = w₀ * cutGoh m₀ z + w₁ * cutGoh m₁ z + ρ * ramp (z - m₀)`,

where `m₀` is the equilibrium value, `m₁ ≤ m₀`, and

* `cutGoh m z = z - m - m * log (z / m)` for `z ≤ m`, and `0` for `z ≥ m`,
* `ramp q` is `0` for `q ≤ 0`, `q ^ 2 / 2` for `0 ≤ q ≤ 1` and `q - 1 / 2` for `q ≥ 1`.

The derivative `slope` is continuous for `z > 0`. For `z < m₀` it is negative, for `z > m₀` it is
`ρ * min (z - m₀) 1`. The second term `cutGoh m₁` replaces the jump at `δ (z* - z) = 1`, and the linear
growth of `ramp` replaces the jump at `z = z* + 1`. That the inequality for one city still holds is
proved in `SIRS/VaccinatedNetwork/City.lean`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

/-- `z - m - m log (z / m)`, continued by `0` for `z ≥ m`. -/
noncomputable def cutGoh (m z : ℝ) : ℝ := min z m - m - m * Real.log (min z m / m)

/-- The integral of `min q 1` over the positive half-line. -/
noncomputable def ramp (q : ℝ) : ℝ := (max q 0 ^ 2 - max (q - 1) 0 ^ 2) / 2

/-- The storage function. -/
noncomputable def storage (w₀ w₁ ρ m₀ m₁ z : ℝ) : ℝ :=
  w₀ * cutGoh m₀ z + w₁ * cutGoh m₁ z + ρ * ramp (z - m₀)

/-- The derivative of the storage function. -/
noncomputable def slope (w₀ w₁ ρ m₀ m₁ z : ℝ) : ℝ :=
  w₀ * (1 - m₀ / min z m₀) + w₁ * (1 - m₁ / min z m₁) + ρ * min (max (z - m₀) 0) 1

/-- Two one-sided derivatives with the same value. -/
theorem hasDerivAt_of_sides {f g₁ g₂ : ℝ → ℝ} {a d : ℝ} (h₁ : HasDerivAt g₁ d a)
    (h₂ : HasDerivAt g₂ d a) (e₁ : ∀ x ≤ a, f x = g₁ x) (e₂ : ∀ x, a ≤ x → f x = g₂ x) :
    HasDerivAt f d a := by
  have h3 : HasDerivWithinAt f d (Iic a ∪ Ici a) a :=
    (h₁.hasDerivWithinAt.congr e₁ (e₁ a le_rfl)).union
      (h₂.hasDerivWithinAt.congr e₂ (e₂ a le_rfl))
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3

theorem hasDerivAt_cutGoh {m z : ℝ} (hm : 0 < m) (hz : 0 < z) :
    HasDerivAt (cutGoh m) (1 - m / min z m) z := by
  have h1 : ∀ {z : ℝ}, 0 < z →
      HasDerivAt (fun z => z - m - m * Real.log (z / m)) (1 - m / z) z := fun {z} hz => by
    have h2 := (((hasDerivAt_id z).div_const m).log (div_pos hz hm).ne').const_mul m
    refine (((hasDerivAt_id z).sub_const m).sub h2).congr_deriv ?_
    simp only [id]
    field_simp
  have hl : ∀ x ≤ m, cutGoh m x = x - m - m * Real.log (x / m) := fun x hx => by
    simp [cutGoh, min_eq_left hx]
  have hr : ∀ x, m ≤ x → cutGoh m x = 0 := fun x hx => by
    simp [cutGoh, min_eq_right hx, div_self hm.ne']
  rcases lt_trichotomy z m with h | rfl | h
  · rw [min_eq_left h.le]
    exact (h1 hz).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds h) fun x (hx : x < m) => hl x hx.le)
  · rw [min_self]
    refine hasDerivAt_of_sides (h1 hz) ?_ hl hr
    rw [div_self hz.ne', sub_self]
    exact hasDerivAt_const _ _
  · rw [min_eq_right h.le, div_self hm.ne', sub_self]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds h) fun x (hx : m < x) => hr x hx.le)

theorem hasDerivAt_sq_max (q : ℝ) : HasDerivAt (fun q : ℝ => max q 0 ^ 2 / 2) (max q 0) q := by
  have h1 : ∀ q : ℝ, HasDerivAt (fun q : ℝ => q ^ 2 / 2) q q := fun q =>
    ((hasDerivAt_pow 2 q).div_const 2).congr_deriv (by norm_num)
  have hl : ∀ x ≤ (0 : ℝ), max x 0 ^ 2 / 2 = 0 := fun x hx => by simp [max_eq_right hx]
  have hr : ∀ x, (0 : ℝ) ≤ x → max x 0 ^ 2 / 2 = x ^ 2 / 2 := fun x hx => by rw [max_eq_left hx]
  rcases lt_trichotomy q 0 with h | rfl | h
  · rw [max_eq_right h.le]
    exact (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds h) fun x (hx : x < 0) => hl x hx.le)
  · rw [max_self]
    exact hasDerivAt_of_sides (hasDerivAt_const _ _) (h1 0) hl hr
  · rw [max_eq_left h.le]
    exact (h1 q).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds h) fun x (hx : 0 < x) => hr x hx.le)

theorem hasDerivAt_ramp (q : ℝ) : HasDerivAt ramp (min (max q 0) 1) q := by
  have h2 : HasDerivAt (fun q : ℝ => max (q - 1) 0 ^ 2 / 2) (max (q - 1) 0) q :=
    (hasDerivAt_sq_max (q - 1)).comp_sub_const q 1
  have h3 : ramp = fun q => max q 0 ^ 2 / 2 - max (q - 1) 0 ^ 2 / 2 := by
    funext q; unfold ramp; ring
  rw [h3]
  refine ((hasDerivAt_sq_max q).sub h2).congr_deriv ?_
  rcases le_total q 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith), min_eq_left zero_le_one, sub_zero]
  · rw [max_eq_left h]
    rcases le_total q 1 with h' | h'
    · rw [max_eq_right (by linarith), min_eq_left h', sub_zero]
    · rw [max_eq_left (by linarith), min_eq_right h']; ring

section

variable {w₀ w₁ ρ m₀ m₁ z : ℝ}

/-- **No kinks**: `slope` is the derivative of `storage` at every `z > 0`. -/
theorem hasDerivAt_storage (h₀ : 0 < m₀) (h₁ : 0 < m₁) (hz : 0 < z) :
    HasDerivAt (storage w₀ w₁ ρ m₀ m₁) (slope w₀ w₁ ρ m₀ m₁ z) z := by
  have h3 : HasDerivAt (fun z => ramp (z - m₀)) (min (max (z - m₀) 0) 1) z :=
    (hasDerivAt_ramp (z - m₀)).comp_sub_const z m₀
  exact (((hasDerivAt_cutGoh h₀ hz).const_mul w₀).add
    ((hasDerivAt_cutGoh h₁ hz).const_mul w₁)).add (h3.const_mul ρ)

/-- **The derivative is continuous.** -/
theorem continuousOn_slope (h₀ : 0 < m₀) (h₁ : 0 < m₁) :
    ContinuousOn (slope w₀ w₁ ρ m₀ m₁) (Ioi 0) := by
  have h : ∀ {m : ℝ}, 0 < m → ContinuousOn (fun z => 1 - m / min z m) (Ioi 0) := fun hm =>
    continuousOn_const.sub (continuousOn_const.div (by fun_prop)
      fun z hz => (lt_min (mem_Ioi.1 hz) hm).ne')
  exact ((continuousOn_const.mul (h h₀)).add (continuousOn_const.mul (h h₁))).add
    (by fun_prop)

theorem continuousOn_storage (h₀ : 0 < m₀) (h₁ : 0 < m₁) :
    ContinuousOn (storage w₀ w₁ ρ m₀ m₁) (Ioi 0) := fun _ hz =>
  (hasDerivAt_storage h₀ h₁ hz).continuousAt.continuousWithinAt

theorem cutGoh_eq {m : ℝ} (hm : 0 < m) (z : ℝ) : cutGoh m z = m * hfun (min z m / m) := by
  unfold cutGoh hfun
  field_simp

theorem cutGoh_nonneg {m : ℝ} (hm : 0 < m) (hz : 0 < z) : 0 ≤ cutGoh m z := by
  rw [cutGoh_eq hm]
  exact mul_nonneg hm.le (hfun_nonneg (div_pos (lt_min hz hm) hm))

theorem cutGoh_pos {m : ℝ} (hz : 0 < z) (h : z < m) : 0 < cutGoh m z := by
  have hm := hz.trans h
  rw [cutGoh_eq hm, min_eq_left h.le]
  exact mul_pos hm (hfun_pos (div_pos hz hm) (div_lt_one hm |>.2 h).ne)

theorem ramp_nonneg (q : ℝ) : 0 ≤ ramp q := by
  have h1 : max (q - 1) 0 ≤ max q 0 := max_le_max (by linarith) le_rfl
  have h2 := pow_le_pow_left₀ (le_max_right (q - 1) 0) h1 2
  unfold ramp
  linarith

theorem ramp_pos {q : ℝ} (h : 0 < q) : 0 < ramp q := by
  have h1 : max (q - 1) 0 < q := max_lt (by linarith) h
  have h2 := pow_lt_pow_left₀ h1 (le_max_right (q - 1) 0) two_ne_zero
  unfold ramp
  rw [max_eq_left h.le]
  linarith

theorem storage_nonneg (h₀ : 0 < m₀) (h₁ : 0 < m₁) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hρ : 0 ≤ ρ)
    (hz : 0 < z) : 0 ≤ storage w₀ w₁ ρ m₀ m₁ z :=
  add_nonneg (add_nonneg (mul_nonneg hw₀ (cutGoh_nonneg h₀ hz))
    (mul_nonneg hw₁ (cutGoh_nonneg h₁ hz))) (mul_nonneg hρ (ramp_nonneg _))

/-- The minimum is strict. -/
theorem storage_pos (h₀ : 0 < m₀) (h₁ : 0 < m₁) (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) (hρ : 0 < ρ)
    (hz : 0 < z) (hne : z ≠ m₀) : 0 < storage w₀ w₁ ρ m₀ m₁ z := by
  have h1 := mul_nonneg hw₁ (cutGoh_nonneg h₁ hz)
  unfold storage
  rcases hne.lt_or_gt with h | h
  · have := mul_pos hw₀ (cutGoh_pos hz h)
    have := mul_nonneg hρ.le (ramp_nonneg (z - m₀))
    linarith
  · have := mul_nonneg hw₀.le (cutGoh_nonneg h₀ hz)
    have := mul_pos hρ (ramp_pos (sub_pos.2 h))
    linarith

theorem storage_self (h₀ : 0 < m₀) (h₁ : 0 < m₁) (h : m₁ ≤ m₀) : storage w₀ w₁ ρ m₀ m₁ m₀ = 0 := by
  simp [storage, cutGoh, ramp, min_eq_right h, div_self h₀.ne', div_self h₁.ne']

/-- **The function keeps `z` away from `0`.** Where it is at most `C`, `z` is at least a positive
number that depends only on `C`. -/
theorem storage_lower (h₀ : 0 < m₀) (h₁ : 0 < m₁) (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) (hρ : 0 ≤ ρ) (C : ℝ) :
    ∃ ε > 0, ∀ z, 0 < z → storage w₀ w₁ ρ m₀ m₁ z ≤ C → ε ≤ z := by
  refine ⟨min m₀ (m₀ * Real.exp (-(C / w₀ / m₀ + 1))), lt_min h₀ (mul_pos h₀ (Real.exp_pos _)),
    fun z hz hC => ?_⟩
  rcases le_total m₀ z with h | h
  · exact (min_le_left _ _).trans h
  · refine (min_le_right _ _).trans ?_
    have h1 : cutGoh m₀ z ≤ C / w₀ := by
      rw [le_div_iff₀' hw₀]
      have := mul_nonneg hw₁ (cutGoh_nonneg h₁ hz)
      have := mul_nonneg hρ (ramp_nonneg (z - m₀))
      unfold storage at hC
      linarith
    rw [cutGoh_eq h₀, min_eq_left h, ← le_div_iff₀' h₀] at h1
    unfold hfun at h1
    have h2 := div_pos hz h₀
    have h3 : -(C / w₀ / m₀ + 1) ≤ Real.log (z / m₀) := by linarith
    have h4 := (Real.le_log_iff_exp_le h2).1 h3
    rwa [le_div_iff₀' h₀] at h4

end

end SIRS.VaccinatedNetwork
