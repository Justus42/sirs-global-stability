module

public import SIRS.Unordered.DoubleCity
public import SIRS.Unordered.Persistence

@[expose] public section

/-!
# Solutions enter the region of `Num.exists_cityV` and stay there

`region_of_num`: the region `μS / (k q₁) ≤ P ≤ μS / q₁`, `P = x + y + τ z`, is not left, and every solution
with infection is in it from some time on if `1 < R0`.

If `P` stayed above, it would decrease at least linearly, because `x` stays above a positive constant. If
`P` stayed below, its derivative would be at least `(k - 1) q₁ y`, so `y` would have a finite total, against
`not_finiteTotal`.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered.Double

variable {γ δ ν μS μI μR X Y Z τ q₁ q₂ k T g gx κ c : ℝ}

/-- The equation for `P`, without the equilibrium. -/
theorem Num.size_deriv' (n : Num γ δ ν μS μI μR X Y Z τ q₁ q₂ k T g gx κ c) (x y z J : ℝ) :
    μS * (1 - x) - ν * x + δ * z - J + (J - (γ + μI) * y) + τ * (γ * y + ν * x - (δ + μR) * z)
      = μS - q₁ * (x + y + τ * z) - (k - 1) * q₁ * x := by
  linear_combination -x * n.eq_k + (y + τ * z) * n.eq_q₁ - z * n.root

variable {ι : Type*} [Fintype ι] {P : Params ι} {u : ℝ → State ι} {i : ι}

/-- The weighted size of city `i`. -/
def wsize (τ : ℝ) (s : State ι) (i : ι) : ℝ := s.x i + s.y i + τ * s.z i

section
variable (n : Num (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) X Y Z τ q₁ q₂ k T g gx κ c)
include n

theorem hasDeriv_wsize (hu : Solves P.field u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => wsize τ (u t) i)
      (P.μS i - q₁ * wsize τ (u t) i - (k - 1) * q₁ * (u t).x i) (Ici 0) t :=
  (((State.hasDerivWithinAt_x (hu t ht) i).add (State.hasDerivWithinAt_y (hu t ht) i)).add
    ((State.hasDerivWithinAt_z (hu t ht) i).const_mul τ)).congr_deriv
      (n.size_deriv' _ _ _ (P.newInfections (u t) i))

theorem stays_below (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (h : q₁ * wsize τ (u 0) i ≤ P.μS i) {t : ℝ} (ht : 0 ≤ t) : q₁ * wsize τ (u t) i ≤ P.μS i := by
  have hq := n.q1_pos
  refine sub_nonneg.1 (nonneg_of_deriv (f := fun t => P.μS i - q₁ * wsize τ (u t) i)
    (fun t ht => ((hasDeriv_wsize n hu ht).const_mul q₁).const_sub _) (sub_nonneg.2 h)
    (fun t ht h1 => ?_) ht)
  have h2 := mul_nonneg (mul_nonneg (by linarith [n.k_gt] : 0 ≤ k - 1) hq.le)
    (stays_admissible hP hu h0 ht i).1
  have h3 : P.μS i - q₁ * wsize τ (u t) i - (k - 1) * q₁ * (u t).x i ≤ 0 := by linarith
  linarith [mul_nonneg hq.le (neg_nonneg.2 h3)]

theorem stays_above (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (h : P.μS i ≤ k * q₁ * wsize τ (u 0) i) {t : ℝ} (ht : 0 ≤ t) :
    P.μS i ≤ k * q₁ * wsize τ (u t) i := by
  have hkq := mul_pos (by linarith [n.k_gt] : 0 < k) n.q1_pos
  refine sub_nonneg.1 (nonneg_of_deriv (f := fun t => k * q₁ * wsize τ (u t) i - P.μS i)
    (fun t ht => ((hasDeriv_wsize n hu ht).const_mul (k * q₁)).sub_const _) (sub_nonneg.2 h)
    (fun t ht h1 => mul_nonneg hkq.le ?_) ht)
  obtain ⟨-, h2, h3, -⟩ := stays_admissible hP hu h0 ht i
  have h4 := mul_nonneg (mul_nonneg (by linarith [n.k_gt] : 0 ≤ k - 1) n.q1_pos.le)
    (add_nonneg h2 (mul_nonneg n.τ_pos.le h3))
  unfold wsize at h1 ⊢
  linarith

theorem exists_below (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (hpos : u 0 ∈ Inner ι) : ∃ t, 0 ≤ t ∧ q₁ * wsize τ (u t) i ≤ P.μS i := by
  by_contra! h
  obtain ⟨b, hb, hx⟩ := exists_x_lower hP hu h0 hpos i
  obtain ⟨m, hm⟩ : ∃ m, m = (k - 1) * q₁ * b := ⟨_, rfl⟩
  have hkq := mul_pos (by linarith [n.k_gt] : 0 < k - 1) n.q1_pos
  have hm0 : 0 < m := hm ▸ mul_pos hkq hb
  have h1 : ∀ t, 0 ≤ t → 0 ≤ wsize τ (u 0) i - m * t - wsize τ (u t) i := fun t ht => by
    refine nonneg_of_deriv (f := fun t => wsize τ (u 0) i - m * t - wsize τ (u t) i)
      (fun t ht => (((hasDerivAt_id t).const_mul m).hasDerivWithinAt.const_sub _).sub
        (hasDeriv_wsize n hu ht)) (by simp) (fun t ht _ => ?_) ht
    have h2 := mul_le_mul_of_nonneg_left (hx t ht) hkq.le
    rw [← hm] at h2
    linarith [h t ht]
  have hw : ∀ t, 0 ≤ t → 0 ≤ wsize τ (u t) i := fun t ht => by
    obtain ⟨a1, a2, a3, -⟩ := stays_admissible hP hu h0 ht i
    exact add_nonneg (add_nonneg a1 a2) (mul_nonneg n.τ_pos.le a3)
  have ht : 0 ≤ (wsize τ (u 0) i + 1) / m := div_nonneg (by linarith [hw 0 le_rfl]) hm0.le
  have h2 := h1 _ ht
  rw [mul_div_cancel₀ _ hm0.ne'] at h2
  linarith [hw _ ht]

theorem exists_above [DecidableEq ι] (hP : Valid P) (hR : 1 < P.R0) (hu : Solves P.field u)
    (h0 : u 0 ∈ P.admissible) (hpos : u 0 ∈ Inner ι) :
    ∃ t, 0 ≤ t ∧ P.μS i ≤ k * q₁ * wsize τ (u t) i := by
  by_contra! h
  have hkq := mul_pos (by linarith [n.k_gt] : 0 < k - 1) n.q1_pos
  have hkq' := mul_pos (by linarith [n.k_gt] : 0 < k) n.q1_pos
  refine not_finiteTotal hP hR hu h0 hpos i ⟨fun t => wsize τ (u t) i / ((k - 1) * q₁),
    fun t => (P.μS i - q₁ * wsize τ (u t) i - (k - 1) * q₁ * (u t).x i) / ((k - 1) * q₁),
    P.μS i / (k * q₁) / ((k - 1) * q₁), fun t ht => ?_⟩
  obtain ⟨-, h2, h3, -⟩ := stays_admissible hP hu h0 ht i
  have h4 : (u t).y i ≤ (P.μS i - q₁ * wsize τ (u t) i - (k - 1) * q₁ * (u t).x i)
      / ((k - 1) * q₁) := by
    rw [le_div_iff₀ hkq]
    have h5 := h t ht
    have h6 := mul_nonneg hkq.le (mul_nonneg n.τ_pos.le h3)
    unfold wsize at h5 ⊢
    linarith
  refine ⟨(hasDeriv_wsize n hu ht).div_const _, h4, h2.trans h4,
    div_le_div_of_nonneg_right ?_ hkq.le⟩
  rw [le_div_iff₀' hkq']
  exact (h t ht).le

/-- **The region is not left and is reached.** -/
theorem region_of_num [DecidableEq ι] (hP : Valid P) (hR : 1 < P.R0) (hu : Solves P.field u)
    (h0 : u 0 ∈ P.admissible) (hI : u 0 ∈ infected ι) :
    (cityAt (u 0) i ∈ doubleDom (P.μS i) τ q₁ k →
      ∀ t, 0 ≤ t → cityAt (u t) i ∈ doubleDom (P.μS i) τ q₁ k) ∧
    ∃ T, ∀ t, T ≤ t → cityAt (u t) i ∈ doubleDom (P.μS i) τ q₁ k := by
  have hin := fun t (ht : 0 < t) => inner_of_infected hP hu h0 hI ht
  constructor
  · intro h t ht
    rcases ht.eq_or_lt with h1 | h1
    · rw [← h1]; exact h
    · exact ⟨(hin t h1 i).1, (hin t h1 i).2.1, (hin t h1 i).2.2,
        stays_above n hP hu h0 h.2.2.2.1 ht, stays_below n hP hu h0 h.2.2.2.2 ht⟩
  · have ha := fun t (ht : 0 ≤ t) => stays_admissible hP hu h0 ht
    have e : ∀ t, u (t + 0) = u t := fun t => by rw [add_zero]
    obtain ⟨t₁, ht₁, h1⟩ := exists_below n hP (solves_shift hu zero_le_one)
      (by rw [e]; exact ha 1 zero_le_one) (by rw [e]; exact hin 1 one_pos)
    obtain ⟨a, haa⟩ : ∃ a, a = 1 + t₁ := ⟨_, rfl⟩
    have ha0 : 0 < a := by linarith
    rw [← haa] at h1
    obtain ⟨t₂, ht₂, h2⟩ := exists_above n hP hR (solves_shift hu ha0.le)
      (by rw [e]; exact ha a ha0.le) (by rw [e]; exact hin a ha0)
    refine ⟨a + t₂, fun t ht => ?_⟩
    have ht0 : 0 < t := by linarith
    refine ⟨(hin t ht0 i).1, (hin t ht0 i).2.1, (hin t ht0 i).2.2, ?_, ?_⟩
    · have := stays_above n hP (solves_shift hu (by linarith : 0 ≤ a + t₂))
        (by rw [e]; exact ha _ (by linarith)) (by rw [e]; exact h2) (sub_nonneg.2 ht)
      rw [add_sub_cancel] at this
      exact this
    · have := stays_below n hP (solves_shift hu ha0.le)
        (by rw [e]; exact ha _ ha0.le) (by rw [e]; exact h1) (by linarith : 0 ≤ t - a)
      rw [add_sub_cancel] at this
      exact this

end

end SIRS.Unified.Unordered.Double
