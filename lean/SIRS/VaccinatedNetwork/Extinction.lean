module

public import SIRS.VaccinatedNetwork.Equilibrium
public import SIRS.VaccinatedNetwork.ThresholdStatement

@[expose] public section

/-!
# Cities with two infectious stages and vaccination: `R0 ≤ 1`

If `R0 ≤ 1`, there are `v i > 0` that the infection does not enlarge. Let `w i = α i * v i / (γ i + μ i)` and
`X = x - x₀`. For suitable positive constants of every city the largest of the numbers

  `a i * (1 + c i * a i) / v i`, `y i / w i`, `K i * (X i + η i * a i)`, `-k i * X i`

decreases as long as it is positive (`exists_barrier`, and `exists_barrier_zero` for lifelong immunity,
`δ i = 0`, where `η i = 1`). The general theorem `extinction` of
`SIRS/Demography/Fractions.lean` does the rest. All rates are admitted. This differs from the hand proof
(`verallgemeinerung/impfung/SATZ.md`, part C), which works on the limit set.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

/-- **The weights of one city.** Here `X = x - x₀`, and `f` is the force of infection. -/
theorem exists_barrier {A δ r g α x₀ v w : ℝ} (hδ : 0 < δ) (hA : δ ≤ A) (hr : 0 < r) (hα : 0 < α)
    (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ 1) (hv : 0 < v) (hw : 0 < w) (hgw : g * w = α * v) :
    ∃ c η K k : ℝ, 0 < c ∧ 0 < η ∧ 0 < K ∧ 0 < k ∧
      ∀ m X a y f : ℝ, 0 < m → 0 ≤ x₀ + X → 0 ≤ a → a ≤ 1 → 0 ≤ y → 0 ≤ f → x₀ * f ≤ r * v * m →
        a * (1 + c * a) ≤ v * m → y ≤ w * m → K * (X + η * a) ≤ m → -(k * X) ≤ m →
        (a * (1 + c * a) = v * m → (x₀ + X) * f - r * a < 0) ∧
        (y = w * m → α * a - g * y < 0) ∧
        (K * (X + η * a) = m →
          -A * X - δ * (a + y) - (x₀ + X) * f + η * ((x₀ + X) * f - r * a) < 0) ∧
        (-(k * X) = m → 0 < -A * X - δ * (a + y) - (x₀ + X) * f) := by
  have hA0 : 0 < A := hδ.trans_le hA
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η, 0 < η ∧ η ≤ 1 ∧ η * A = δ :=
    ⟨δ / A, by positivity, (div_le_one hA0).2 hA, div_mul_cancel₀ _ hA0.ne'⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 < K ∧ K * (η * v) = 4 :=
    ⟨4 / (η * v), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨k, hk0, hk⟩ : ∃ k, 0 < k ∧ k * (δ * (v + w) + r * v) < A := by
    have h1 : 0 < δ * (v + w) + r * v + 1 := by positivity
    refine ⟨A / (δ * (v + w) + r * v + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
    linarith
  refine ⟨η / 2, η, K, k, by positivity, hη0, hK0, hk0,
    fun m X a y f hm hx ha ha1 hy hf hxf h1 h2 h3 h4 => ⟨fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_⟩⟩
  · -- the first stage
    have hca : η / 2 * a ≤ 1 := by
      have := mul_le_mul hη1 ha1 ha zero_le_one
      linarith
    have ha0 : 0 < a := ha.lt_of_ne' fun h0 => by
      rw [h0, zero_mul] at h
      exact (mul_pos hv hm).ne h
    have hX : X ≤ -(η / 2 * a) := by
      have h5 : K * (X + η * a) ≤ K * (η * v * m / 4) := by
        calc _ ≤ m := h3
          _ = K * (η * v) * m / 4 := by rw [hK]; ring
          _ = _ := by ring
      have h6 := le_of_mul_le_mul_left h5 hK0
      have h7 : η * v * m = η * (a * (1 + η / 2 * a)) := by rw [h]; ring
      have h8 := mul_nonneg (mul_nonneg hη0.le ha) (sub_nonneg.2 hca)
      linarith
    have h5 : x₀ * f ≤ r * (a * (1 + η / 2 * a)) := by rw [h]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hx
    have hc0 : 0 < η / 2 * a := by positivity
    have h7 : (x₀ + X) * (r * (a * (1 + η / 2 * a)))
        ≤ (x₀ - η / 2 * a) * (r * (a * (1 + η / 2 * a))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h8 : 0 ≤ r * a * (η / 2 * a) * (1 - x₀) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hx₁)
    have h9 : 0 < r * a * (η / 2 * a) ^ 2 := by positivity
    have h10 : x₀ * ((x₀ + X) * f - r * a) < 0 := by linarith
    exact neg_of_mul_neg_right h10 hx₀.le
  · -- the second stage
    have h5 := mul_le_mul_of_nonneg_left h1 hα.le
    have h6 : g * y = α * v * m := by rw [h, ← mul_assoc, hgw]
    rcases ha.eq_or_lt with h0 | h0
    · rw [h6, ← h0, mul_zero, zero_sub]
      exact neg_neg_of_pos (by positivity)
    · have h7 : 0 < α * a * (η / 2 * a) := by positivity
      linarith
  · -- the upper bound for `X`
    have h5 : 0 < X + η * a := pos_of_mul_pos_right (h ▸ hm) hK0.le
    have h6 := mul_pos hA0 h5
    have h7 := mul_nonneg (sub_nonneg.2 hη1) (mul_nonneg hx hf)
    have h8 := mul_nonneg hδ.le hy
    have h9 := mul_nonneg hη0.le (mul_nonneg hr.le ha)
    have h10 : η * A * a = δ * a := by rw [hη]
    linarith
  · -- the lower bound for `X`
    have hX : X < 0 := by
      have : k * X < 0 := by linarith
      exact neg_of_mul_neg_right this hk0.le
    have h5 := mul_nonpos_of_nonpos_of_nonneg hX.le hf
    have h6 : a ≤ v * m := by
      have : 0 ≤ a * (η / 2 * a) := by positivity
      linarith
    have h7 := mul_le_mul_of_nonneg_left (add_le_add h6 h2) hδ.le
    have h8 := mul_lt_mul_of_pos_right hk hm
    have h9 : k * (δ * (v * m + w * m) + r * v * m) < k * (-A * X) := by
      have e1 : k * (-A * X) = A * m := by rw [← h]; ring
      rw [e1]; linarith
    have h10 := lt_of_mul_lt_mul_left h9 hk0.le
    linarith

/-- **The weights of one city with lifelong immunity**, `δ = 0`. Now `X + a` satisfies
`(X + a)' = -A * (X + a) + (A - r) * a`, so it stays below a fixed fraction of the largest `a`. -/
theorem exists_barrier_zero {A r g α x₀ v w : ℝ} (hA0 : 0 < A) (hr : 0 < r) (hα : 0 < α)
    (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ 1) (hv : 0 < v) (_hw : 0 < w) (hgw : g * w = α * v) :
    ∃ c η K k : ℝ, 0 < c ∧ 0 < η ∧ 0 < K ∧ 0 < k ∧
      ∀ m X a y f : ℝ, 0 < m → 0 ≤ x₀ + X → 0 ≤ a → a ≤ 1 → 0 ≤ y → 0 ≤ f → x₀ * f ≤ r * v * m →
        a * (1 + c * a) ≤ v * m → y ≤ w * m → K * (X + η * a) ≤ m → -(k * X) ≤ m →
        (a * (1 + c * a) = v * m → (x₀ + X) * f - r * a < 0) ∧
        (y = w * m → α * a - g * y < 0) ∧
        (K * (X + η * a) = m →
          -A * X - 0 * (a + y) - (x₀ + X) * f + η * ((x₀ + X) * f - r * a) < 0) ∧
        (-(k * X) = m → 0 < -A * X - 0 * (a + y) - (x₀ + X) * f) := by
  obtain ⟨p, hp0, hp1, hp⟩ : ∃ p, 0 < p ∧ p < 1 ∧ A - r < A * p := by
    refine ⟨A / (A + r), by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_⟩
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
    have := mul_pos hr hr
    linarith
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ p + 2 * c < 1 := ⟨(1 - p) / 3, by linarith, by linarith⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 < K ∧ K * (p * v) = 1 :=
    ⟨1 / (p * v), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨k, hk0, hk⟩ : ∃ k, 0 < k ∧ k * (r * v) < A := by
    refine ⟨A / (r * v + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨c, 1, K, k, hc0, one_pos, hK0, hk0,
    fun m X a y f hm hx ha ha1 hy hf hxf h1 h2 h3 h4 => ⟨fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_⟩⟩
  · -- the first stage
    have ha0 : 0 < a := ha.lt_of_ne' fun h0 => by
      rw [h0, zero_mul] at h
      exact (mul_pos hv hm).ne h
    have hX : X < -(c * a) := by
      have h5 : K * (X + 1 * a) ≤ K * (p * v * m) := by
        calc _ ≤ m := h3
          _ = K * (p * v) * m := by rw [hK, one_mul]
          _ = _ := by ring
      have h6 := le_of_mul_le_mul_left h5 hK0
      have h7 : p * v * m = p * (a * (1 + c * a)) := by rw [h]; ring
      have h8 : p * (c * a * a) ≤ 1 * (c * a * a) :=
        mul_le_mul_of_nonneg_right hp1.le (by positivity)
      have h9 : c * a * a ≤ c * a * 1 := mul_le_mul_of_nonneg_left ha1 (by positivity)
      have h10 := mul_pos ha0 (sub_pos.2 hc)
      linarith
    have h5 : x₀ * f ≤ r * (a * (1 + c * a)) := by rw [h]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hx
    have h7 : (x₀ + X) * (r * (a * (1 + c * a))) ≤ (x₀ - c * a) * (r * (a * (1 + c * a))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h8 : 0 ≤ r * a * (c * a) * (1 - x₀) := mul_nonneg (by positivity) (sub_nonneg.2 hx₁)
    have h9 : 0 < r * a * (c * a) ^ 2 := by positivity
    have h10 : x₀ * ((x₀ + X) * f - r * a) < 0 := by linarith
    exact neg_of_mul_neg_right h10 hx₀.le
  · -- the second stage
    have h5 := mul_le_mul_of_nonneg_left h1 hα.le
    have h6 : g * y = α * v * m := by rw [h, ← mul_assoc, hgw]
    rcases ha.eq_or_lt with h0 | h0
    · rw [h6, ← h0, mul_zero, zero_sub]
      exact neg_neg_of_pos (by positivity)
    · have h7 : 0 < α * a * (c * a) := by positivity
      linarith
  · -- the upper bound for `X`
    have h5 : X + a = p * v * m := by
      refine mul_left_cancel₀ hK0.ne' ?_
      calc K * (X + a) = m := by rw [← h, one_mul]
        _ = K * (p * v) * m := by rw [hK, one_mul]
        _ = _ := by ring
    have h6 : a ≤ v * m := by
      have : 0 ≤ a * (c * a) := by positivity
      linarith
    have h7 : A * (X + a) = A * p * (v * m) := by rw [h5]; ring
    have h8 := mul_lt_mul_of_pos_right hp (mul_pos hv hm)
    rcases le_total r A with h9 | h9
    · have := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h9)
      linarith
    · have h10 := mul_nonneg (sub_nonneg.2 h9) ha
      have h11 : 0 < A * p * (v * m) := by positivity
      linarith
  · -- the lower bound for `X`
    have hX : X < 0 := by
      have : k * X < 0 := by linarith
      exact neg_of_mul_neg_right this hk0.le
    have h5 := mul_nonpos_of_nonpos_of_nonneg hX.le hf
    have h8 := mul_lt_mul_of_pos_right hk hm
    have h9 : k * (r * v * m) < k * (-A * X) := by
      have e1 : k * (-A * X) = A * m := by rw [← h]; ring
      rw [e1]; linarith
    have h10 := lt_of_mul_lt_mul_left h9 hk0.le
    linarith

/-- The two cases `0 < δ` and `δ = 0` in one statement. -/
theorem exists_barrier_nonneg {A δ r g α x₀ v w : ℝ} (hδ : 0 ≤ δ) (hA0 : 0 < A) (hA : δ ≤ A)
    (hr : 0 < r) (hα : 0 < α) (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ 1) (hv : 0 < v) (hw : 0 < w)
    (hgw : g * w = α * v) :
    ∃ c η K k : ℝ, 0 < c ∧ 0 < η ∧ 0 < K ∧ 0 < k ∧
      ∀ m X a y f : ℝ, 0 < m → 0 ≤ x₀ + X → 0 ≤ a → a ≤ 1 → 0 ≤ y → 0 ≤ f → x₀ * f ≤ r * v * m →
        a * (1 + c * a) ≤ v * m → y ≤ w * m → K * (X + η * a) ≤ m → -(k * X) ≤ m →
        (a * (1 + c * a) = v * m → (x₀ + X) * f - r * a < 0) ∧
        (y = w * m → α * a - g * y < 0) ∧
        (K * (X + η * a) = m →
          -A * X - δ * (a + y) - (x₀ + X) * f + η * ((x₀ + X) * f - r * a) < 0) ∧
        (-(k * X) = m → 0 < -A * X - δ * (a + y) - (x₀ + X) * f) := by
  rcases hδ.eq_or_lt with rfl | h
  · exact exists_barrier_zero hA0 hr hα hx₀ hx₁ hv hw hgw
  · exact exists_barrier h hA hr hα hx₀ hx₁ hv hw hgw

variable {ι : Type*} {P : Params ι}

namespace Params.Basic

section

variable (hP : P.Basic)

include hP

theorem diseaseFree_x (i : ι) : P.diseaseFree.x i = P.x₀ i := by
  have := (hP.A_pos i).ne'
  change 1 - 0 - 0 - P.ν i / (P.δ i + P.μ i + P.ν i) = _
  rw [Params.x₀]
  field_simp
  ring

theorem x₀_le_one (i : ι) : P.x₀ i ≤ 1 :=
  (div_le_one (hP.A_pos i)).2 (by linarith [hP.ν_nonneg i])

theorem diseaseFree_mem : P.diseaseFree ∈ admissible ι := fun i =>
  ⟨by rw [hP.diseaseFree_x]; exact (hP.x₀_pos i).le, le_rfl, le_rfl,
    div_nonneg (hP.ν_nonneg i) (hP.A_pos i).le⟩

theorem state_eq_diseaseFree {s : State ι} (h : ∀ i, s.a i = 0 ∧ s.y i = 0 ∧ s.x i = P.x₀ i) :
    s = P.diseaseFree := by
  refine Prod.ext (funext fun i => (h i).1) (Prod.ext (funext fun i => (h i).2.1)
    (funext fun i => ?_))
  change s.z i = P.diseaseFree.z i
  have h1 := s.sum_eq_one i
  have h2 := P.diseaseFree.sum_eq_one i
  have h3 : P.diseaseFree.a i = 0 := rfl
  have h4 : P.diseaseFree.y i = 0 := rfl
  rw [hP.diseaseFree_x, h3, h4] at h2
  rw [(h i).1, (h i).2.1, (h i).2.2] at h1
  linarith

variable [Fintype ι]

/-- The general form: `K` is an invariant compact set of admissible states on which the infection does not
enlarge the weights `v`. -/
theorem extinction_on {K : Set (State ι)} (hK : IsCompact K) (hKA : K ⊆ admissible ι)
    (hinv : ∀ u, Solves P.field u → u 0 ∈ K → ∀ t, 0 ≤ t → u t ∈ K) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hvK : ∀ s ∈ K, ∀ m, 0 < m → (∀ j, s.a j ≤ v j * m) →
      (∀ j, s.y j ≤ P.α j / (P.γ j + P.μ j) * v j * m) → ∀ i,
        P.x₀ i * P.toParams.force s i ≤ (P.α i + P.κ i + P.μ i) * v i * m) :
    StableIn P.field K P.diseaseFree ∧
      ∀ u, Solves P.field u → u 0 ∈ K → Tendsto u atTop (𝓝 P.diseaseFree) := by
  let w : ι → ℝ := fun i => P.α i / (P.γ i + P.μ i) * v i
  have hw : ∀ i, 0 < w i := fun i => mul_pos (hP.quot_pos i) (hv i)
  choose c η B k hc hη hB hk hb using fun i => exists_barrier_nonneg (hP.δ_nonneg i) (hP.A_pos i)
    (by linarith [hP.μ_nonneg i, hP.ν_nonneg i] : P.δ i ≤ P.δ i + P.μ i + P.ν i) (hP.r_pos i)
    (hP.α_pos i) (hP.x₀_pos i) (hP.x₀_le_one i) (hv i) (hw i)
    (g := P.γ i + P.μ i) (by have := (hP.γμ_pos i).ne'; simp only [w]; field_simp)
  let dX : ι → State ι → ℝ := fun i s =>
    -(P.toParams.da s i + P.toParams.dy s i + P.dz s i)
  have eX : ∀ s i, dX i s = -(P.δ i + P.μ i + P.ν i) * (s.x i - P.x₀ i) - P.δ i * (s.a i + s.y i)
      - s.x i * P.toParams.force s i := fun s i => by
    simp only [dX]
    rw [P.dx_eq]
    have h1 := hP.x₀_eq i
    have h2 := s.sum_eq_one i
    linear_combination P.δ i * h2 - h1
  have cF := P.contDiff_field.continuous
  have ca : ∀ i, Continuous fun s => P.toParams.da s i := fun i =>
    (Latency.State.continuous_a i).comp cF
  have cy : ∀ i, Continuous fun s => P.toParams.dy s i := fun i =>
    (Latency.State.continuous_y i).comp cF
  have cz : ∀ i, Continuous fun s => P.dz s i := fun i => (Latency.State.continuous_z i).comp cF
  have cX : ∀ i, Continuous (dX i) := fun i => (((ca i).add (cy i)).add (cz i)).neg
  have ka := fun i => Latency.State.continuous_a (ι := ι) i
  have ky := fun i => Latency.State.continuous_y (ι := ι) i
  have kx := fun i => Latency.State.continuous_x (ι := ι) i
  refine extinction (κ := ι × Fin 4) hK
    (f := fun l s => ![s.a l.1 * (1 + c l.1 * s.a l.1) / v l.1, s.y l.1 / w l.1,
      B l.1 * (s.x l.1 - P.x₀ l.1 + η l.1 * s.a l.1), -(k l.1 * (s.x l.1 - P.x₀ l.1))] l.2)
    (d := fun l s => ![(P.toParams.da s l.1 * (1 + c l.1 * s.a l.1)
        + s.a l.1 * (c l.1 * P.toParams.da s l.1)) / v l.1, P.toParams.dy s l.1 / w l.1,
      B l.1 * (dX l.1 s + η l.1 * P.toParams.da s l.1), -(k l.1 * dX l.1 s)] l.2)
    ?_ ?_ ?_ ?_ ?_ ?_ hinv
  · rintro ⟨i, l⟩
    fin_cases l
    · exact ((ka i).mul (continuous_const.add (continuous_const.mul (ka i)))).div_const _
    · exact (ky i).div_const _
    · exact continuous_const.mul (((kx i).sub continuous_const).add (continuous_const.mul (ka i)))
    · exact (continuous_const.mul ((kx i).sub continuous_const)).neg
  · rintro ⟨i, l⟩
    fin_cases l
    · exact (((ca i).mul (continuous_const.add (continuous_const.mul (ka i)))).add
        ((ka i).mul (continuous_const.mul (ca i)))).div_const _
    · exact (cy i).div_const _
    · exact continuous_const.mul ((cX i).add (continuous_const.mul (ca i)))
    · exact (continuous_const.mul (cX i)).neg
  · rintro u hu ⟨i, l⟩ t ht
    have hx := Latency.State.hasDerivWithinAt_x (hu t ht) i
    have ha := Latency.State.hasDerivWithinAt_a (hu t ht) i
    have hy := Latency.State.hasDerivWithinAt_y (hu t ht) i
    fin_cases l
    · exact (ha.mul ((ha.const_mul (c i)).const_add 1)).div_const _
    · exact hy.div_const _
    · exact ((hx.sub_const _).add (ha.const_mul _)).const_mul _
    · exact ((hx.sub_const _).const_mul _).neg
  · rintro s hs ⟨i, l⟩ hpos hmax
    obtain ⟨m, hm⟩ : ∃ m, m = ![s.a i * (1 + c i * s.a i) / v i, s.y i / w i,
      B i * (s.x i - P.x₀ i + η i * s.a i), -(k i * (s.x i - P.x₀ i))] l := ⟨_, rfl⟩
    have hm0 : 0 < m := hm ▸ hpos
    have h0 : ∀ j, s.a j * (1 + c j * s.a j) ≤ v j * m := fun j => by
      have h1 : s.a j * (1 + c j * s.a j) / v j ≤ m := hm ▸ hmax (j, 0)
      rwa [div_le_iff₀' (hv j)] at h1
    have h1 : ∀ j, s.y j ≤ w j * m := fun j => by
      have h1 : s.y j / w j ≤ m := hm ▸ hmax (j, 1)
      rwa [div_le_iff₀' (hw j)] at h1
    have h2 : B i * (s.x i - P.x₀ i + η i * s.a i) ≤ m := hm ▸ hmax (i, 2)
    have h3 : -(k i * (s.x i - P.x₀ i)) ≤ m := hm ▸ hmax (i, 3)
    have hA := hKA hs
    have ha : ∀ j, s.a j ≤ v j * m := fun j => by
      have := mul_nonneg (hA j).2.1 (mul_nonneg (hc j).le (hA j).2.1)
      linarith [h0 j]
    have ha1 : s.a i ≤ 1 := by
      linarith [s.sum_eq_one i, (hA i).1, (hA i).2.2.1, (hA i).2.2.2]
    have hx0 : P.x₀ i + (s.x i - P.x₀ i) = s.x i := by ring
    have key := hb i m (s.x i - P.x₀ i) (s.a i) (s.y i) (P.toParams.force s i) hm0
      (by rw [hx0]; exact (hA i).1) (hA i).2.1 ha1 (hA i).2.2.1 (hP.force_nonneg hA i)
      (hvK s hs m hm0 ha h1 i) (h0 i) (h1 i) h2 h3
    rw [hx0, ← eX] at key
    obtain ⟨c0, c1, c2, c3⟩ := key
    fin_cases l
    · have h5 : m = s.a i * (1 + c i * s.a i) / v i := hm
      have h6 : P.toParams.da s i < 0 := c0 (by rw [h5, mul_div_cancel₀ _ (hv i).ne'])
      have h7 := mul_nonneg (hc i).le (hA i).2.1
      have h8 := mul_neg_of_neg_of_pos h6 (by linarith : 0 < 1 + 2 * (c i * s.a i))
      refine div_neg_of_neg_of_pos ?_ (hv i)
      change P.toParams.da s i * (1 + c i * s.a i) + s.a i * (c i * P.toParams.da s i) < 0
      linarith
    · have h5 : m = s.y i / w i := hm
      exact div_neg_of_neg_of_pos (c1 (by rw [h5, mul_div_cancel₀ _ (hw i).ne'])) (hw i)
    · exact mul_neg_of_pos_of_neg (hB i) (c2 hm.symm)
    · exact neg_neg_of_pos (mul_pos (hk i) (c3 hm.symm))
  · have h1 : ∀ i, P.diseaseFree.a i = 0 := fun i => rfl
    have h2 : ∀ i, P.diseaseFree.y i = 0 := fun i => rfl
    rintro ⟨i, l⟩
    fin_cases l <;> simp [h1, h2, hP.diseaseFree_x]
  · intro s hs h
    refine hP.state_eq_diseaseFree fun i => ?_
    have h0 : s.a i * (1 + c i * s.a i) / v i ≤ 0 := h (i, 0)
    have h1 : s.y i / w i ≤ 0 := h (i, 1)
    have h2 : B i * (s.x i - P.x₀ i + η i * s.a i) ≤ 0 := h (i, 2)
    have h3 : -(k i * (s.x i - P.x₀ i)) ≤ 0 := h (i, 3)
    obtain ⟨-, a0, y0, -⟩ := hKA hs i
    rw [div_le_iff₀ (hv i), zero_mul] at h0
    rw [div_le_iff₀ (hw i), zero_mul] at h1
    have ha : s.a i = 0 := le_antisymm
      (nonpos_of_mul_nonpos_left h0 (by have := mul_nonneg (hc i).le a0; linarith)) a0
    have h2 := nonpos_of_mul_nonpos_right h2 (hB i)
    have h3 : 0 ≤ s.x i - P.x₀ i := nonneg_of_mul_nonneg_right (by linarith) (hk i)
    rw [ha, mul_zero, add_zero] at h2
    exact ⟨ha, le_antisymm h1 y0, by linarith⟩

/-- **Extinction if `R0 ≤ 1`**, for all rates: the state without infection is stable and attracts every
admissible solution. -/
theorem extinction_of_R0_le_one [DecidableEq ι] (hR : P.R0 ≤ 1) :
    StableIn P.field (admissible ι) P.diseaseFree ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι →
        Tendsto u atTop (𝓝 P.diseaseFree) := by
  obtain ⟨v, hv, hvW⟩ := exists_subinvariant_vector hP.reduced_valid (hP.R0_eq ▸ hR)
  replace hvW : ∀ i, ∑ j, P.x₀ i * P.toParams.W i j * v j ≤ (P.α i + P.κ i + P.μ i) * v i := hvW
  refine hP.extinction_on Latency.isCompact_admissible subset_rfl
    (fun u hu h0 t ht => hP.stays_admissible hu h0 ht) hv fun s hs m hm ha hy i => ?_
  have h1 : P.toParams.force s i ≤ (∑ j, P.toParams.W i j * v j) * m := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (ha j) (hP.WA_nonneg i j)
    have h3 := mul_le_mul_of_nonneg_left (hy j) (hP.WI_nonneg i j)
    refine (add_le_add h2 h3).trans (le_of_eq ?_)
    simp only [TwoStage.Params.W, Matrix.of_apply]
    ring
  have h2 : ∑ j, P.x₀ i * P.toParams.W i j * v j = P.x₀ i * ∑ j, P.toParams.W i j * v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have h3 := mul_le_mul_of_nonneg_left h1 (hP.x₀_pos i).le
  have h4 := mul_le_mul_of_nonneg_right (h2 ▸ hvW i) hm.le
  linarith

/-- If `R0 ≤ 1`, there is no equilibrium with infection. -/
theorem not_isEndemic [DecidableEq ι] (hR : P.R0 ≤ 1) (e : State ι) : ¬ P.IsEndemic e := fun he => by
  have h1 := (hP.extinction_of_R0_le_one hR).2 _ (solves_const he.2.2) he.1
  obtain ⟨i, hi⟩ := he.2.1
  rw [tendsto_nhds_unique tendsto_const_nhds h1] at hi
  exact hi.elim (fun h => h rfl) fun h => h.1 rfl

/-! ### Starts without infection -/

omit [Fintype ι] hP in
theorem not_infected_iff [Fintype ι] (hWI : ∀ i j, 0 ≤ P.WI i j) {s : State ι} :
    s ∉ P.toParams.infected ↔ ∀ i, s.a i = 0 ∧ (∑ k, P.WI k i) * s.y i = 0 := by
  constructor
  · refine fun h i => ⟨by_contra fun h1 => h ⟨i, Or.inl h1⟩, by_contra fun h1 => ?_⟩
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h1
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    exact h ⟨i, Or.inr ⟨h3, k, (hWI k i).lt_of_ne' hk⟩⟩
  · rintro h ⟨i, hi | ⟨hi, k, hk⟩⟩
    · exact hi (h i).1
    · have : 0 < ∑ k, P.WI k i := Finset.sum_pos' (fun k _ => hWI k i) ⟨k, Finset.mem_univ k, hk⟩
      exact hi ((mul_eq_zero.1 (h i).2).resolve_left this.ne')

/-- **If nobody can infect others at time `0`, nobody can later.** -/
theorem no_infection {u : ℝ → State ι} (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∉ P.toParams.infected) {t : ℝ} (ht : 0 ≤ t) : u t ∉ P.toParams.infected := by
  rw [not_infected_iff hP.WI_nonneg] at hI ⊢
  let q : ι → ℝ := fun i => ∑ k, P.WI k i
  have hq : ∀ i, 0 ≤ q i := fun i => Finset.sum_nonneg fun k _ => hP.WI_nonneg k i
  let S : State ι → ℝ := fun s => ∑ i, (s.a i + q i * s.y i)
  let C : ℝ := ∑ i, ∑ j, P.WA i j + 1 + ∑ i, q i * P.α i
  have hterm : ∀ s ∈ admissible ι, ∀ i, 0 ≤ s.a i + q i * s.y i := fun s hs i =>
    add_nonneg (hs i).2.1 (mul_nonneg (hq i) (hs i).2.2.1)
  have hS : ∀ t, 0 ≤ t → HasDerivWithinAt (fun τ => S (u τ))
      (∑ i, (P.toParams.da (u t) i + q i * P.toParams.dy (u t) i)) (Ici 0) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun i _ => (Latency.State.hasDerivWithinAt_a (hu t ht) i).add
      ((Latency.State.hasDerivWithinAt_y (hu t ht) i).const_mul (q i))
  have hbound : ∀ s ∈ admissible ι,
      ∑ i, (P.toParams.da s i + q i * P.toParams.dy s i) ≤ C * S s := fun s hs => by
    have hS0 : 0 ≤ S s := Finset.sum_nonneg fun i _ => hterm s hs i
    have ha : ∀ j, s.a j ≤ S s := fun j =>
      (le_add_of_nonneg_right (mul_nonneg (hq j) (hs j).2.2.1)).trans
        (Finset.single_le_sum (f := fun i => s.a i + q i * s.y i) (fun i _ => hterm s hs i)
          (Finset.mem_univ j))
    have h1 : ∀ i, P.toParams.da s i + q i * P.toParams.dy s i
        ≤ ∑ j, P.WA i j * S s + ∑ j, P.WI i j * s.y j + q i * P.α i * S s := fun i => by
      have h2 := mul_le_mul_of_nonneg_right (show s.x i ≤ 1 by
        linarith [s.sum_eq_one i, (hs i).2.1, (hs i).2.2.1, (hs i).2.2.2]) (hP.force_nonneg hs i)
      have h3 : P.toParams.force s i ≤ ∑ j, P.WA i j * S s + ∑ j, P.WI i j * s.y j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ =>
          add_le_add (mul_le_mul_of_nonneg_left (ha j) (hP.WA_nonneg i j)) le_rfl
      have h4 := mul_nonneg (hP.r_pos i).le (hs i).2.1
      have h5 := mul_nonneg (hq i) (mul_nonneg (hP.γμ_pos i).le (hs i).2.2.1)
      have h6 := mul_le_mul_of_nonneg_left (ha i) (mul_nonneg (hq i) (hP.α_pos i).le)
      simp only [TwoStage.Params.da, TwoStage.Params.dy]
      linarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    have h2 : ∑ i, ∑ j, P.WI i j * s.y j = ∑ j, q j * s.y j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    have h3 : ∑ j, q j * s.y j ≤ S s :=
      Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (hs j).2.1
    simp only [Finset.sum_add_distrib, h2, ← Finset.sum_mul]
    simp only [C]
    linarith
  have hle := le_exp_of_deriv_le (t₀ := 0) (c := -C) (a := 0) hS (fun t ht => by
    have := hbound _ (hP.stays_admissible hu h0 ht)
    linarith) ht
  have hS0 : S (u 0) = 0 := Finset.sum_eq_zero fun i _ => by rw [(hI i).1, zero_add]; exact (hI i).2
  rw [hS0, sub_zero, zero_mul, add_zero] at hle
  have hadm := hP.stays_admissible hu h0 ht
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm _ hadm i).1
    (le_antisymm hle (Finset.sum_nonneg fun i _ => hterm _ hadm i))
  intro i
  have h2 := h1 i (Finset.mem_univ i)
  have h3 := (hadm i).2.1
  have h4 := mul_nonneg (hq i) (hadm i).2.2.1
  exact ⟨by linarith, by change q i * _ = 0; linarith⟩

/-- **Without infection at time `0`** every solution converges to the state without infection, also if
`1 < R0`. -/
theorem tendsto_of_not_infected {u : ℝ → State ι} (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∉ P.toParams.infected) : Tendsto u atTop (𝓝 P.diseaseFree) := by
  have hset : {s : State ι | s ∈ admissible ι ∧ s ∉ P.toParams.infected}
      = admissible ι ∩ ⋂ i, ({s | s.a i = 0} ∩ {s | (∑ k, P.WI k i) * s.y i = 0}) := by
    ext s
    change s ∈ admissible ι ∧ s ∉ P.toParams.infected ↔ _
    rw [not_infected_iff hP.WI_nonneg, mem_inter_iff, mem_iInter]
    rfl
  have hK : IsCompact {s : State ι | s ∈ admissible ι ∧ s ∉ P.toParams.infected} := by
    rw [hset]
    exact Latency.isCompact_admissible.inter_right (isClosed_iInter fun i =>
      (isClosed_eq (Latency.State.continuous_a i) continuous_const).inter
        (isClosed_eq (continuous_const.mul (Latency.State.continuous_y i)) continuous_const))
  refine (hP.extinction_on hK (fun s hs => hs.1) (fun u hu h0 t ht =>
    ⟨hP.stays_admissible hu h0.1 ht, hP.no_infection hu h0.1 h0.2 ht⟩) (v := fun _ => 1)
    (fun _ => one_pos) fun s hs m hm _ _ i => ?_).2 u hu ⟨h0, hI⟩
  have h1 := (not_infected_iff hP.WI_nonneg).1 hs.2
  have h2 : P.toParams.force s i = 0 := Finset.sum_eq_zero fun j _ => by
    have h3 := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun k => P.WI k j)
      (fun k _ => hP.WI_nonneg k j) (Finset.mem_univ i)) (hs.1 j).2.2.1
    have h4 := mul_nonneg (hP.WI_nonneg i j) (hs.1 j).2.2.1
    simp only [(h1 j).2] at h3
    rw [(h1 j).1, mul_zero, zero_add]
    exact le_antisymm h3 h4
  rw [h2, mul_zero, mul_one]
  exact (mul_pos (hP.r_pos i) hm).le

end

end Params.Basic

end SIRS.VaccinatedNetwork
