module

public import SIRS.LateWaning.City
public import SIRS.LateWaning.Dynamics

@[expose] public section

/-!
# Two states of protection: the function `V`

`V = ∑ i, c i * cityV i`, where `c i > 0` is chosen such that the matrix `c i * x* i * W i j * y* j`
has equal row and column sums. With `G r = r - r* - r* * log (r / r*)` the function `cityV i` is

* for `ε i < δ₂ i` a sum of `G (x i)`, `G (y i)`, `G (z₁ i)`, `G (z₂ i)` with positive weights;
* for `δ₂ i ≤ ε i` the function `earlyV` of `SIRS/LateWaning/City.lean`. It is defined only if two
  numbers are less than `x* i`: `z₁ i + z₂ i - z₁* i - z₂* i` and
  `(δ₁ i + δ₂ i) / δ₁ i * (z₂ i - z₂* i)`.

`region P e h k` is the set of states where these two numbers are at most `h i` and `k i`.
`Vdot_neg`: on such a set the derivative of `V` is negative except at the equilibrium.
-/

open Set Filter Topology

namespace SIRS.LateWaning

open ImmuneStages (admissible infected fractions adm_eq mem_inner)
open ImmuneStages.State (sum_eq_one continuous_y continuous_z₁ continuous_z₂ hasDerivWithinAt_y
  hasDerivWithinAt_z₁ hasDerivWithinAt_z₂)
open Stages (goh)

variable {ι : Type*}

theorem continuous_x (i : ι) : Continuous fun s : State ι => s.x i :=
  ((continuous_const.sub (continuous_y i)).sub (continuous_z₁ i)).sub (continuous_z₂ i)

/-! ### Definitions -/

/-- The surplus of protected people compared with the equilibrium. -/
def surplus (e s : State ι) (i : ι) : ℝ := s.z₁ i + s.z₂ i - (e.z₁ i + e.z₂ i)

/-- The surplus in the second state, multiplied by `(δ₁ + δ₂) / δ₁`. -/
noncomputable def surplus₂ (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  (P.δ₁ i + P.δ₂ i) / P.δ₁ i * (s.z₂ i - e.z₂ i)

/-- The function of a city with `ε i < δ₂ i`. -/
noncomputable def lateV (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  (e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i) * goh (e.x i) (s.x i) + goh (e.y i) (s.y i)
    + (1 - share (P.ε i) (P.δ₁ i) (P.δ₂ i)) * (e.y i * e.z₁ i / (e.z₁ i + e.z₂ i))
      * goh (e.z₁ i) (s.z₁ i)
    + e.z₁ i * ((P.δ₂ i - P.ε i) / P.δ₂ i) * goh (e.z₂ i) (s.z₂ i)

/-- The function of one city. -/
noncomputable def cityV (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  if P.δ₂ i ≤ P.ε i then
    earlyV (P.ε i / (P.δ₁ i + P.δ₂ i)) (e.x i) (e.y i) (s.x i) (s.y i) (e.x i - surplus₂ P e s i)
  else lateV P e s i

/-- States in which `V` is defined and well behaved. -/
def region (P : Params ι) (e : State ι) (h k : ι → ℝ) : Set (State ι) :=
  {s | s ∈ admissible ι ∧ ∀ i, 0 < s.x i ∧ 0 < s.y i ∧
    (P.δ₂ i ≤ P.ε i → surplus e s i ≤ h i ∧ surplus₂ P e s i ≤ k i) ∧
    (P.ε i < P.δ₂ i → 0 < s.z₁ i ∧ 0 < s.z₂ i)}

variable [Fintype ι]

/-- Right-hand side of the equation for `x i`. -/
def dx (P : Params ι) (s : State ι) (i : ι) : ℝ := -(P.dy s i + P.dz₁ s i + P.dz₂ s i)

/-- The derivative of `lateV` along the model. -/
noncomputable def lateVdot (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  (e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i) * ((1 - e.x i / s.x i) * dx P s i)
    + (1 - e.y i / s.y i) * P.dy s i
    + (1 - share (P.ε i) (P.δ₁ i) (P.δ₂ i)) * (e.y i * e.z₁ i / (e.z₁ i + e.z₂ i))
      * ((1 - e.z₁ i / s.z₁ i) * P.dz₁ s i)
    + e.z₁ i * ((P.δ₂ i - P.ε i) / P.δ₂ i) * ((1 - e.z₂ i / s.z₂ i) * P.dz₂ s i)

/-- The derivative of `cityV` along the model. -/
noncomputable def cityVdot (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  if P.δ₂ i ≤ P.ε i then
    earlyRate (P.ε i / (P.δ₁ i + P.δ₂ i)) (e.x i) (e.y i) (s.x i) (s.y i) (e.x i - surplus₂ P e s i)
      (dx P s i) (P.dy s i) (-((P.δ₁ i + P.δ₂ i) / P.δ₁ i * P.dz₂ s i))
  else lateVdot P e s i

/-- The function `V`. -/
noncomputable def V (P : Params ι) (c : ι → ℝ) (e s : State ι) : ℝ := ∑ i, c i * cityV P e s i

/-- The derivative of `V` along the model. -/
noncomputable def Vdot (P : Params ι) (c : ι → ℝ) (e s : State ι) : ℝ :=
  ∑ i, c i * cityVdot P e s i

/-! ### One city -/

section City

variable {P : Params ι} {e s : State ι} {h k : ι → ℝ} {c : ι → ℝ}

omit [Fintype ι] in
theorem add_sub_eq (e s : State ι) (i : ι) : s.x i + s.y i - e.y i = e.x i - surplus e s i := by
  unfold surplus
  linarith [sum_eq_one e i, sum_eq_one s i]

omit [Fintype ι] in
/-- The two numbers `P` and `R` of `earlyV` are positive. -/
theorem region_pos (hh : ∀ i, h i < e.x i) (hk : ∀ i, k i < e.x i) (hs : s ∈ region P e h k)
    {i : ι} (hi : P.δ₂ i ≤ P.ε i) :
    e.x i - h i ≤ s.x i + s.y i - e.y i ∧ 0 < s.x i + s.y i - e.y i ∧
      0 < e.x i - surplus₂ P e s i := by
  obtain ⟨h1, h2⟩ := (hs.2 i).2.2.1 hi
  have := hh i
  have := hk i
  rw [add_sub_eq]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem late_weights (hP : P.Valid) (he : e ∈ (fractions ι).inner) {i : ι}
    (hi : P.ε i < P.δ₂ i) : 0 < (e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i) ∧
      0 < (1 - share (P.ε i) (P.δ₁ i) (P.δ₂ i)) * (e.y i * e.z₁ i / (e.z₁ i + e.z₂ i)) ∧
      0 < e.z₁ i * ((P.δ₂ i - P.ε i) / P.δ₂ i) := by
  obtain ⟨-, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  exact ⟨by positivity, mul_pos (share_lt_one (hP.ε_nonneg i) (hP.δ₁_pos i) (hP.δ₂_pos i) hi)
    (by positivity), mul_pos Z₁0 (div_pos (sub_pos.2 hi) (hP.δ₂_pos i))⟩

omit [Fintype ι] in
theorem early_pos (hP : P.Valid) {i : ι} (hi : P.δ₂ i ≤ P.ε i) :
    0 < P.ε i / (P.δ₁ i + P.δ₂ i) :=
  div_pos ((hP.δ₂_pos i).trans_le hi) (add_pos (hP.δ₁_pos i) (hP.δ₂_pos i))

/-- `cityV` is nonnegative, and zero only at the equilibrium. -/
theorem cityV_pos (hP : P.Valid) (he : e ∈ (fractions ι).inner) (hh : ∀ i, h i < e.x i)
    (hk : ∀ i, k i < e.x i) (hs : s ∈ region P e h k) (i : ι) :
    0 ≤ cityV P e s i ∧ (cityV P e s i = 0 →
      s.x i = e.x i ∧ s.y i = e.y i ∧ s.z₁ i = e.z₁ i ∧ s.z₂ i = e.z₂ i) := by
  obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  obtain ⟨x0, y0, -, hl⟩ := hs.2 i
  have hSe := sum_eq_one e i
  have hSs := sum_eq_one s i
  unfold cityV
  split_ifs with hi
  · obtain ⟨-, P0, R0⟩ := region_pos hh hk hs hi
    obtain ⟨h1, h2⟩ := earlyV_pos (early_pos hP hi) X0 Y0 x0 y0 P0 R0
    refine ⟨h1, fun h0 => ?_⟩
    obtain ⟨hx, hy, hR⟩ := h2 h0
    have h3 : (P.δ₁ i + P.δ₂ i) / P.δ₁ i * (s.z₂ i - e.z₂ i) = 0 := by
      unfold surplus₂ at hR; linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left
      (div_pos (add_pos (hP.δ₁_pos i) (hP.δ₂_pos i)) (hP.δ₁_pos i)).ne'
    exact ⟨hx, hy, by linarith, by linarith⟩
  · obtain ⟨z₁0, z₂0⟩ := hl (not_le.1 hi)
    obtain ⟨w0, w1, w2⟩ := late_weights hP he (not_le.1 hi)
    have h1 := mul_nonneg w0.le (goh_nonneg X0 x0)
    have h2 := goh_nonneg Y0 y0
    have h3 := mul_nonneg w1.le (goh_nonneg Z₁0 z₁0)
    have h4 := mul_nonneg w2.le (goh_nonneg Z₂0 z₂0)
    unfold lateV goh
    refine ⟨by linarith, fun h0 => ⟨?_, ?_, ?_, ?_⟩⟩ <;> by_contra hne
    · linarith [mul_pos w0 (goh_pos X0 x0 hne)]
    · linarith [goh_pos Y0 y0 hne]
    · linarith [mul_pos w1 (goh_pos Z₁0 z₁0 hne)]
    · linarith [mul_pos w2 (goh_pos Z₂0 z₂0 hne)]

/-- **The inequality for one city.** -/
theorem cityVdot_lt (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner)
    (hh : ∀ i, h i < e.x i) (hk : ∀ i, k i < e.x i) (hs : s ∈ region P e h k) (i : ι) :
    ∃ L > 0, cityVdot P e s i ≤ e.x i * (∑ j, P.W i j * s.y j) * (1 - L / (s.y i / e.y i))
          + P.γ i * e.y i * (1 - s.y i / e.y i + Real.log L) ∧
      (¬(s.x i = e.x i ∧ s.y i = e.y i ∧ s.z₁ i = e.z₁ i ∧ s.z₂ i = e.z₂ i) →
        cityVdot P e s i < e.x i * (∑ j, P.W i j * s.y j) * (1 - L / (s.y i / e.y i))
          + P.γ i * e.y i * (1 - s.y i / e.y i + Real.log L)) := by
  obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  obtain ⟨x0, y0, -, hl⟩ := hs.2 i
  obtain ⟨-, -, hz₁, hz₂⟩ := hs.1 i
  obtain ⟨-, k1, k2⟩ := Params.field_eq_zero_iff.1 hF i
  have hSe := sum_eq_one e i
  have hSs := sum_eq_one s i
  have hg := hP.γ_pos i
  have hc := hP.δ₁_pos i
  have hd := hP.δ₂_pos i
  have hε := hP.ε_nonneg i
  obtain ⟨f, hf⟩ : ∃ f, f = ∑ j, P.W i j * s.y j := ⟨_, rfl⟩
  have hdx : dx P s i = P.ε i * s.z₁ i + P.δ₂ i * s.z₂ i - s.x i * f := by
    rw [dx, Params.dx_eq, hf]
  have hdy : P.dy s i = s.x i * f - P.γ i * s.y i := by rw [Params.dy, hf]
  rw [← hf]
  unfold cityVdot
  split_ifs with hi
  · obtain ⟨-, P0, R0⟩ := region_pos hh hk hs hi
    refine ⟨1, one_pos, ?_⟩
    rw [hdx, hdy]
    exact earlyRate_lt hg hc hd hi X0 Y0 x0 y0 hz₁ hz₂ k1 k2 hSe hSs P0 R0
  · obtain ⟨z₁0, z₂0⟩ := hl (not_le.1 hi)
    have hs' := div_pos x0 X0
    have hv := div_pos y0 Y0
    have hu₁ := div_pos z₁0 Z₁0
    have hu := div_pos z₂0 Z₂0
    obtain ⟨hL, hloss⟩ := mixedLoss_pos (share_nonneg hε hc hd)
      (share_lt_one hε hc hd (not_le.1 hi)) X0 Y0 Z₁0 Z₂0 hs' hv hu₁ hu hSe (by
        rw [mul_div_cancel₀ _ X0.ne', mul_div_cancel₀ _ Y0.ne', mul_div_cancel₀ _ Z₁0.ne',
          mul_div_cancel₀ _ Z₂0.ne']
        exact hSs)
    have hid := mixed_identity (T := e.x i * f / (P.γ i * e.y i)) hε hc hd Y0 Z₁0 Z₂0 hs' hv hu₁ hu
      k2
    have hB : 0 < P.γ i * e.y i := mul_pos hg Y0
    have hce : 0 < P.δ₁ i + P.ε i := hP.out_pos i
    have key : lateVdot P e s i
        = e.x i * f * (1 - (1 + (s.x i / e.x i - 1)
            * (1 - e.y i * (s.y i / e.y i) / (e.y i + e.z₁ i + e.z₂ i))) / (s.y i / e.y i))
          + P.γ i * e.y i * (1 - s.y i / e.y i + Real.log (1 + (s.x i / e.x i - 1)
            * (1 - e.y i * (s.y i / e.y i) / (e.y i + e.z₁ i + e.z₂ i))))
          - P.γ i * e.y i * mixedLoss (share (P.ε i) (P.δ₁ i) (P.δ₂ i)) (e.y i) (e.z₁ i) (e.z₂ i)
            (s.x i / e.x i) (s.y i / e.y i) (s.z₁ i / e.z₁ i) (s.z₂ i / e.z₂ i) := by
      have g1 : dx P s i = P.γ i * e.y i * ((P.ε i * (s.z₁ i / e.z₁ i)
          + P.δ₁ i * (s.z₂ i / e.z₂ i)) / (P.δ₁ i + P.ε i)
            - s.x i / e.x i * (e.x i * f / (P.γ i * e.y i))) := by
        have h1 : P.δ₂ i * s.z₂ i = P.δ₁ i * e.z₁ i * (s.z₂ i / e.z₂ i) := by
          rw [k2]; field_simp
        rw [hdx, h1, mul_sub, k1]
        field_simp
      have g2 : P.dy s i = P.γ i * e.y i
          * (s.x i / e.x i * (e.x i * f / (P.γ i * e.y i)) - s.y i / e.y i) := by
        rw [hdy]; field_simp
      have g3 : P.dz₁ s i = P.γ i * e.y i * (s.y i / e.y i - s.z₁ i / e.z₁ i) := by
        have h1 : (P.δ₁ i + P.ε i) * s.z₁ i = P.γ i * e.y i * (s.z₁ i / e.z₁ i) := by
          rw [k1]; field_simp
        rw [Params.dz₁, h1]; field_simp
      have g4 : P.dz₂ s i = P.γ i * e.y i
          * (P.δ₁ i / (P.δ₁ i + P.ε i) * (s.z₁ i / e.z₁ i - s.z₂ i / e.z₂ i)) := by
        have h1 : P.δ₂ i * s.z₂ i = P.δ₁ i * e.z₁ i * (s.z₂ i / e.z₂ i) := by
          rw [k2]; field_simp
        rw [Params.dz₂, h1, k1]; field_simp
      have e1 : e.x i / s.x i = 1 / (s.x i / e.x i) := (one_div_div _ _).symm
      have e2 : e.y i / s.y i = 1 / (s.y i / e.y i) := (one_div_div _ _).symm
      have e3 : e.z₁ i / s.z₁ i = 1 / (s.z₁ i / e.z₁ i) := (one_div_div _ _).symm
      have e4 : e.z₂ i / s.z₂ i = 1 / (s.z₂ i / e.z₂ i) := (one_div_div _ _).symm
      have g5 : e.x i * f = P.γ i * e.y i * (e.x i * f / (P.γ i * e.y i)) := by field_simp
      unfold lateVdot
      rw [g1, g2, g3, g4, e1, e2, e3, e4]
      conv_rhs => rw [g5]
      linear_combination P.γ i * e.y i * hid
    refine ⟨_, hL, ?_, fun hne => ?_⟩
    · rw [key]
      by_cases hq : s.x i / e.x i = 1 ∧ s.y i / e.y i = 1 ∧ s.z₁ i / e.z₁ i = 1 ∧
          s.z₂ i / e.z₂ i = 1
      · rw [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
        simp [mixedLoss, singleLoss, ImmuneStages.cityLoss_one]
      · linarith [mul_pos hB (hloss hq)]
    · rw [key]
      refine sub_lt_self _ (mul_pos hB (hloss fun hq => hne ?_))
      exact ⟨(div_eq_one_iff_eq X0.ne').1 hq.1, (div_eq_one_iff_eq Y0.ne').1 hq.2.1,
        (div_eq_one_iff_eq Z₁0.ne').1 hq.2.2.1, (div_eq_one_iff_eq Z₂0.ne').1 hq.2.2.2⟩

end City

/-! ### All cities -/

section Network

variable {P : Params ι} {e s : State ι} {h k : ι → ℝ} {c : ι → ℝ}

/-- The infection terms of city `i`, compared with differences that cancel in the sum. -/
theorem infection_le (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner)
    (hy : ∀ i, 0 < s.y i) (i : ι) {L : ℝ} (hL : 0 < L) :
    e.x i * (∑ j, P.W i j * s.y j) * (1 - L / (s.y i / e.y i))
        + P.γ i * e.y i * (1 - s.y i / e.y i + Real.log L)
      ≤ ∑ j, e.x i * P.W i j * e.y j * ((s.y j / e.y j - Real.log (s.y j / e.y j))
          - (s.y i / e.y i - Real.log (s.y i / e.y i))) := by
  have he' := mem_inner.1 he
  obtain ⟨k1, -, -⟩ := Params.field_eq_zero_iff.1 hF i
  rw [← k1, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := div_pos (hy j) (he' j).2.1
  have hi := div_pos (hy i) (he' i).2.1
  have h1 := hfun_nonneg (mul_pos (div_pos hj hi) hL)
  unfold hfun at h1
  rw [Real.log_mul (div_pos hj hi).ne' hL.ne', Real.log_div hj.ne' hi.ne'] at h1
  have h2 : 0 ≤ e.x i * P.W i j * e.y j :=
    mul_nonneg (mul_nonneg (he' i).1.le (hP.W_nonneg i j)) (he' j).2.1.le
  have h3 := mul_nonneg h2 h1
  have h4 : e.x i * (P.W i j * s.y j) = e.x i * P.W i j * e.y j * (s.y j / e.y j) := by
    have := (he' j).2.1.ne'
    field_simp
  rw [h4]
  have h5 : s.y j / e.y j / (s.y i / e.y i) * L = s.y j / e.y j * (L / (s.y i / e.y i)) := by ring
  rw [h5] at h3
  linarith

omit [Fintype ι] in
theorem eq_of_forall (hall : ∀ i, s.x i = e.x i ∧ s.y i = e.y i ∧ s.z₁ i = e.z₁ i ∧
    s.z₂ i = e.z₂ i) : s = e :=
  Prod.ext (funext fun i => (hall i).2.1) (Prod.ext (funext fun i => (hall i).2.2.1)
    (funext fun i => (hall i).2.2.2))

theorem V_pos (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (he : e ∈ (fractions ι).inner)
    (hh : ∀ i, h i < e.x i) (hk : ∀ i, k i < e.x i) (hs : s ∈ region P e h k) (hne : s ≠ e) :
    0 < V P c e s := by
  obtain ⟨i, hi⟩ : ∃ i, cityV P e s i ≠ 0 := by
    by_contra! hall
    exact hne (eq_of_forall fun i => (cityV_pos hP he hh hk hs i).2 (hall i))
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hc0 i).le (cityV_pos hP he hh hk hs i).1)
    ⟨i, Finset.mem_univ i, mul_pos (hc0 i) ((cityV_pos hP he hh hk hs i).1.lt_of_ne' hi)⟩

theorem V_self (he : e ∈ (fractions ι).inner) : V P c e e = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨X0, Y0, -, -⟩ := mem_inner.1 he i
  unfold cityV
  split_ifs
  · simp [surplus₂, earlyV_self X0 Y0]
  · simp [lateV, Stages.goh_self]

/-- **`V` strictly decreases** except at the equilibrium. -/
theorem Vdot_neg (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hh : ∀ i, h i < e.x i) (hk : ∀ i, k i < e.x i)
    (hs : s ∈ region P e h k) : Vdot P c e s ≤ 0 ∧ (s ≠ e → Vdot P c e s < 0) := by
  have h0 := sum_balanced hc fun j => s.y j / e.y j - Real.log (s.y j / e.y j)
  have h1 : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) * ((s.y j / e.y j - Real.log (s.y j / e.y j))
        - (s.y i / e.y i - Real.log (s.y i / e.y i)))
      = c i * ∑ j, e.x i * P.W i j * e.y j * ((s.y j / e.y j - Real.log (s.y j / e.y j))
        - (s.y i / e.y i - Real.log (s.y i / e.y i))) := fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h1] at h0
  have hy := fun i => (hs.2 i).2.1
  have hle : ∀ i, c i * cityVdot P e s i ≤ c i * ∑ j, e.x i * P.W i j * e.y j
      * ((s.y j / e.y j - Real.log (s.y j / e.y j))
        - (s.y i / e.y i - Real.log (s.y i / e.y i))) := fun i => by
    obtain ⟨L, hL, h2, -⟩ := cityVdot_lt hP hF he hh hk hs i
    exact mul_le_mul_of_nonneg_left (h2.trans (infection_le hP hF he hy i hL)) (hc0 i).le
  refine ⟨h0 ▸ Finset.sum_le_sum fun i _ => hle i, fun hne => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, ¬(s.x i = e.x i ∧ s.y i = e.y i ∧ s.z₁ i = e.z₁ i ∧ s.z₂ i = e.z₂ i) := by
    by_contra! hall
    exact hne (eq_of_forall hall)
  obtain ⟨L, hL, -, h3⟩ := cityVdot_lt hP hF he hh hk hs i
  rw [← h0]
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i,
    mul_lt_mul_of_pos_left ((h3 hi).trans_le (infection_le hP hF he hy i hL)) (hc0 i)⟩

/-! ### Derivative and continuity -/

theorem hasDerivWithinAt_x {u : ℝ → State ι} (hu : Solves P.field u) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    HasDerivWithinAt (fun τ => (u τ).x i) (dx P (u t) i) (Ici 0) t := by
  refine ((((hasDerivWithinAt_y (hu t ht) i).const_sub 1).sub
    (hasDerivWithinAt_z₁ (hu t ht) i)).sub (hasDerivWithinAt_z₂ (hu t ht) i)).congr_deriv ?_
  change -P.dy (u t) i - P.dz₁ (u t) i - P.dz₂ (u t) i = _
  unfold dx
  ring

theorem hasDerivWithinAt_surplus₂ {u : ℝ → State ι} (hu : Solves P.field u) {t : ℝ} (ht : 0 ≤ t)
    (i : ι) : HasDerivWithinAt (fun τ => surplus₂ P e (u τ) i)
      ((P.δ₁ i + P.δ₂ i) / P.δ₁ i * P.dz₂ (u t) i) (Ici 0) t :=
  ((hasDerivWithinAt_z₂ (hu t ht) i).sub_const _).const_mul _

/-- `Vdot` is the derivative of `V` along solutions. -/
theorem hasDerivWithinAt_V {u : ℝ → State ι} (hu : Solves P.field u)
    (he : e ∈ (fractions ι).inner) (hh : ∀ i, h i < e.x i) (hk : ∀ i, k i < e.x i) {t : ℝ}
    (ht : 0 ≤ t) (hut : u t ∈ region P e h k) :
    HasDerivWithinAt (fun τ => V P c e (u τ)) (Vdot P c e (u t)) (Ici 0) t := by
  refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.const_mul _ ?_
  obtain ⟨x0, y0, -, hl⟩ := hut.2 i
  have hx := hasDerivWithinAt_x hu ht i
  have hy := hasDerivWithinAt_y (hu t ht) i
  unfold cityV cityVdot
  split_ifs with hi
  · obtain ⟨-, P0, R0⟩ := region_pos hh hk hut hi
    exact hasDerivWithinAt_earlyV hx hy ((hasDerivWithinAt_surplus₂ hu ht i).const_sub _)
      (mem_inner.1 he i).2.1 x0 y0 P0 R0
  · obtain ⟨z₁0, z₂0⟩ := hl (not_le.1 hi)
    exact ((((Stages.hasDerivWithinAt_goh hx fun _ => x0.ne').const_mul _).add
      (Stages.hasDerivWithinAt_goh hy fun _ => y0.ne')).add
      ((Stages.hasDerivWithinAt_goh (hasDerivWithinAt_z₁ (hu t ht) i)
        fun _ => z₁0.ne').const_mul _)).add
      ((Stages.hasDerivWithinAt_goh (hasDerivWithinAt_z₂ (hu t ht) i)
        fun _ => z₂0.ne').const_mul _)

omit [Fintype ι] in
theorem continuous_surplus (i : ι) : Continuous fun s : State ι => surplus e s i :=
  ((continuous_z₁ i).add (continuous_z₂ i)).sub continuous_const

omit [Fintype ι] in
theorem continuous_surplus₂ (i : ι) : Continuous fun s : State ι => surplus₂ P e s i :=
  continuous_const.mul ((continuous_z₂ i).sub continuous_const)

omit [Fintype ι] in
theorem continuousOn_goh {G : Set (State ι)} {a : ℝ} {f : State ι → ℝ} (ha : 0 < a)
    (hf : ContinuousOn f G) (h : ∀ s ∈ G, 0 < f s) : ContinuousOn (fun s => goh a (f s)) G :=
  (hf.sub continuousOn_const).sub (continuousOn_const.mul
    ((hf.div_const _).log fun s hs => (div_pos (h s hs) ha).ne'))

theorem continuousOn_V (he : e ∈ (fractions ι).inner) (hh : ∀ i, h i < e.x i)
    (hk : ∀ i, k i < e.x i) : ContinuousOn (V P c e) (region P e h k) := by
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
  obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  have hx := (continuous_x i).continuousOn (s := region P e h k)
  have hy := (continuous_y i).continuousOn (s := region P e h k)
  have hz₁ := (continuous_z₁ i).continuousOn (s := region P e h k)
  have hz₂ := (continuous_z₂ i).continuousOn (s := region P e h k)
  have x0 : ∀ s ∈ region P e h k, 0 < s.x i := fun s hs => (hs.2 i).1
  have y0 : ∀ s ∈ region P e h k, 0 < s.y i := fun s hs => (hs.2 i).2.1
  unfold cityV
  split_ifs with hi
  · have P0 := fun s (hs : s ∈ region P e h k) => (region_pos hh hk hs hi).2.1
    have R0 := fun s (hs : s ∈ region P e h k) => (region_pos hh hk hs hi).2.2
    have hN := hx.add hy
    have hP := hN.sub (continuousOn_const (c := e.y i))
    have hR := (continuousOn_const (c := e.x i)).sub
      (continuous_surplus₂ (P := P) (e := e) i).continuousOn (s := region P e h k)
    have l1 := (hy.div_const (e.y i)).log fun s hs => (div_pos (y0 s hs) Y0).ne'
    have l2 := (hx.div hP fun s hs => (P0 s hs).ne').log fun s hs =>
      (div_pos (x0 s hs) (P0 s hs)).ne'
    exact ((((continuousOn_const (c := e.x i)).div hN fun s hs =>
      (add_pos (x0 s hs) (y0 s hs)).ne').mul ((continuousOn_const.mul l1).add (hP.mul l2))).neg.add
      (continuousOn_goh X0 hP P0)).add (continuousOn_const.mul (continuousOn_goh X0 hR R0))
  · have z0 := fun s (hs : s ∈ region P e h k) => (hs.2 i).2.2.2 (not_le.1 hi)
    exact (((continuousOn_const.mul (continuousOn_goh X0 hx x0)).add
      (continuousOn_goh Y0 hy y0)).add
      (continuousOn_const.mul (continuousOn_goh Z₁0 hz₁ fun s hs => (z0 s hs).1))).add
      (continuousOn_const.mul (continuousOn_goh Z₂0 hz₂ fun s hs => (z0 s hs).2))

theorem continuousOn_Vdot (he : e ∈ (fractions ι).inner) (hh : ∀ i, h i < e.x i)
    (hk : ∀ i, k i < e.x i) : ContinuousOn (Vdot P c e) (region P e h k) := by
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
  obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  have hF := P.contDiff_field.continuous
  have hx := (continuous_x i).continuousOn (s := region P e h k)
  have hy := (continuous_y i).continuousOn (s := region P e h k)
  have hz₁ := (continuous_z₁ i).continuousOn (s := region P e h k)
  have hz₂ := (continuous_z₂ i).continuousOn (s := region P e h k)
  have cdy : Continuous fun s => P.dy s i := (continuous_y i).comp hF
  have cdz₁ : Continuous fun s => P.dz₁ s i := (continuous_z₁ i).comp hF
  have cdz₂ : Continuous fun s => P.dz₂ s i := (continuous_z₂ i).comp hF
  have cdx : Continuous fun s => dx P s i := ((cdy.add cdz₁).add cdz₂).neg
  have hdy := cdy.continuousOn (s := region P e h k)
  have hdz₁ := cdz₁.continuousOn (s := region P e h k)
  have hdz₂ := cdz₂.continuousOn (s := region P e h k)
  have hdx := cdx.continuousOn (s := region P e h k)
  have x0 : ∀ s ∈ region P e h k, s.x i ≠ 0 := fun s hs => (hs.2 i).1.ne'
  have y0 : ∀ s ∈ region P e h k, s.y i ≠ 0 := fun s hs => (hs.2 i).2.1.ne'
  have quot : ∀ {a : ℝ} {f : State ι → ℝ}, ContinuousOn f (region P e h k) →
      (∀ s ∈ region P e h k, f s ≠ 0) → ContinuousOn (fun s => 1 - a / f s) (region P e h k) :=
    fun hf h0 => continuousOn_const.sub (continuousOn_const.div hf h0)
  unfold cityVdot
  split_ifs with hi
  · have P0 := fun s (hs : s ∈ region P e h k) => (region_pos hh hk hs hi).2.1
    have R0 := fun s (hs : s ∈ region P e h k) => (region_pos hh hk hs hi).2.2
    have hN := hx.add hy
    have N0 : ∀ s ∈ region P e h k, s.x i + s.y i ≠ 0 := fun s hs =>
      (add_pos (hs.2 i).1 (hs.2 i).2.1).ne'
    have hP := hN.sub (continuousOn_const (c := e.y i))
    have hR := (continuousOn_const (c := e.x i)).sub
      (continuous_surplus₂ (P := P) (e := e) i).continuousOn (s := region P e h k)
    have l1 := (hy.div_const (e.y i)).log fun s hs => (div_pos (hs.2 i).2.1 Y0).ne'
    have l2 := (hx.div hP fun s hs => (P0 s hs).ne').log fun s hs =>
      (div_pos (hs.2 i).1 (P0 s hs)).ne'
    have hq := hy.sub (continuousOn_const (c := e.y i))
    exact ((continuousOn_const.mul ((((hq.div (hx.mul hy) fun s hs =>
      mul_ne_zero (x0 s hs) (y0 s hs)).mul hdy).sub
      (((hq.div (hN.mul hx) fun s hs => mul_ne_zero (N0 s hs) (x0 s hs)).sub
        (((continuousOn_const (c := e.y i)).div (hN.pow 2) fun s hs => pow_ne_zero 2 (N0 s hs)).mul
          (l1.sub l2))).mul (hdx.add hdy))))).add
      ((quot hP fun s hs => (P0 s hs).ne').mul (hdx.add hdy))).add
      (continuousOn_const.mul ((quot hR fun s hs => (R0 s hs).ne').mul
        (continuousOn_const.mul hdz₂).neg))
  · have z0 := fun s (hs : s ∈ region P e h k) => (hs.2 i).2.2.2 (not_le.1 hi)
    exact (((continuousOn_const.mul ((quot hx x0).mul hdx)).add ((quot hy y0).mul hdy)).add
      (continuousOn_const.mul ((quot hz₁ fun s hs => (z0 s hs).1.ne').mul hdz₁))).add
      (continuousOn_const.mul ((quot hz₂ fun s hs => (z0 s hs).2.ne').mul hdz₂))

/-- The sets `V ≤ C` keep away from the states where `V` is not defined. -/
theorem exists_compact_sublevel (hP : P.Valid) (hc0 : ∀ i, 0 < c i)
    (he : e ∈ (fractions ι).inner) (hh : ∀ i, h i < e.x i) (hk : ∀ i, k i < e.x i) (C : ℝ) :
    ∃ K ⊆ region P e h k, IsCompact K ∧ ∀ s ∈ region P e h k, V P c e s ≤ C → s ∈ K := by
  -- lower bounds for the fractions of one city
  have hb : ∀ i, ∃ η > 0, ∀ s ∈ region P e h k, V P c e s ≤ C → η ≤ s.x i ∧ η ≤ s.y i ∧
      (P.ε i < P.δ₂ i → η ≤ s.z₁ i ∧ η ≤ s.z₂ i) := fun i => by
    obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
    obtain ⟨C', hC'⟩ : ∃ C', C' = max (C / c i) 0 := ⟨_, rfl⟩
    have hle : ∀ s ∈ region P e h k, V P c e s ≤ C → cityV P e s i ≤ C' := fun s hs hC => by
      rw [hC']
      refine le_max_of_le_left ((le_div_iff₀' (hc0 i)).2 (le_trans ?_ hC))
      exact Finset.single_le_sum (f := fun i => c i * cityV P e s i) (fun j _ =>
        mul_nonneg (hc0 j).le (cityV_pos hP he hh hk hs j).1) (Finset.mem_univ i)
    unfold cityV at hle
    by_cases hi : P.δ₂ i ≤ P.ε i
    · simp only [ite_eq_left hi] at hle
      have p0 : 0 < e.x i - h i := sub_pos.2 (hh i)
      refine ⟨min (e.y i * Real.exp (-((C' / e.x i + 1) / e.y i)))
        ((e.x i - h i) * Real.exp (-((C' / e.x i + 1) / (e.x i - h i)))),
        lt_min (mul_pos Y0 (Real.exp_pos _)) (mul_pos p0 (Real.exp_pos _)), fun s hs hC => ?_⟩
      obtain ⟨h1, -, R0⟩ := region_pos hh hk hs hi
      obtain ⟨h2, h3⟩ := earlyV_lower (early_pos hP hi) X0 Y0 (hs.2 i).1 (hs.2 i).2.1
        (by linarith [sum_eq_one s i, (hs.1 i).2.2.1, (hs.1 i).2.2.2]) p0 h1 R0
        (hC' ▸ le_max_right _ _) (hle s hs hC)
      exact ⟨(min_le_right _ _).trans h3, (min_le_left _ _).trans h2,
        fun h4 => absurd hi (not_le.2 h4)⟩
    · simp only [ite_eq_right hi] at hle
      obtain ⟨w0, w1, w2⟩ := late_weights hP he (not_le.1 hi)
      generalize hW0 : (e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i) = W0 at w0
      generalize hW1 : (1 - share (P.ε i) (P.δ₁ i) (P.δ₂ i)) * (e.y i * e.z₁ i / (e.z₁ i + e.z₂ i))
        = W1 at w1
      generalize hW2 : e.z₁ i * ((P.δ₂ i - P.ε i) / P.δ₂ i) = W2 at w2
      let q : ℝ → ℝ → ℝ := fun w a => a * Real.exp (-(C' / w / a + 1))
      have hq : ∀ w a, 0 < a → 0 < q w a := fun w a ha => mul_pos ha (Real.exp_pos _)
      refine ⟨min (min (q W0 (e.x i)) (q 1 (e.y i))) (min (q W1 (e.z₁ i)) (q W2 (e.z₂ i))),
        lt_min (lt_min (hq _ _ X0) (hq _ _ Y0)) (lt_min (hq _ _ Z₁0) (hq _ _ Z₂0)),
        fun s hs hC => ?_⟩
      have h0 := hle s hs hC
      obtain ⟨z₁0, z₂0⟩ := (hs.2 i).2.2.2 (not_le.1 hi)
      have h1 := mul_nonneg w0.le (goh_nonneg X0 (hs.2 i).1)
      have h2 := goh_nonneg Y0 (hs.2 i).2.1
      have h3 := mul_nonneg w1.le (goh_nonneg Z₁0 z₁0)
      have h4 := mul_nonneg w2.le (goh_nonneg Z₂0 z₂0)
      unfold lateV goh at h0
      rw [hW0, hW1, hW2] at h0
      have k1 : q W0 (e.x i) ≤ s.x i := goh_lower X0 (hs.2 i).1
        ((le_div_iff₀' w0).2 (by linarith))
      have k2 : q 1 (e.y i) ≤ s.y i := goh_lower Y0 (hs.2 i).2.1
        ((le_div_iff₀' one_pos).2 (by linarith))
      have k3 : q W1 (e.z₁ i) ≤ s.z₁ i := goh_lower Z₁0 z₁0 ((le_div_iff₀' w1).2 (by linarith))
      have k4 : q W2 (e.z₂ i) ≤ s.z₂ i := goh_lower Z₂0 z₂0 ((le_div_iff₀' w2).2 (by linarith))
      exact ⟨((min_le_left _ _).trans (min_le_left _ _)).trans k1,
        ((min_le_left _ _).trans (min_le_right _ _)).trans k2,
        fun _ => ⟨((min_le_right _ _).trans (min_le_left _ _)).trans k3,
          ((min_le_right _ _).trans (min_le_right _ _)).trans k4⟩⟩
  choose η hη hlow using hb
  refine ⟨admissible ι ∩ ⋂ i, ({s | η i ≤ s.x i} ∩ ({s | η i ≤ s.y i} ∩
    ({s | P.δ₂ i ≤ P.ε i → surplus e s i ≤ h i ∧ surplus₂ P e s i ≤ k i} ∩
      {s | P.ε i < P.δ₂ i → η i ≤ s.z₁ i ∧ η i ≤ s.z₂ i}))), ?_, ?_, ?_⟩
  · rintro s ⟨hs, hs'⟩
    refine ⟨hs, fun i => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := mem_iInter.1 hs' i
    exact ⟨(hη i).trans_le h1, (hη i).trans_le h2, h3,
      fun hi => ⟨(hη i).trans_le (h4 hi).1, (hη i).trans_le (h4 hi).2⟩⟩
  · refine ImmuneStages.isCompact_admissible.inter_right (isClosed_iInter fun i => ?_)
    refine (isClosed_le continuous_const (continuous_x i)).inter
      ((isClosed_le continuous_const (continuous_y i)).inter (IsClosed.inter ?_ ?_))
    · by_cases hi : P.δ₂ i ≤ P.ε i
      · simp only [hi, true_imp_iff]
        exact (isClosed_le (continuous_surplus i) continuous_const).inter
          (isClosed_le (continuous_surplus₂ i) continuous_const)
      · simp only [hi, false_imp_iff]
        exact isClosed_univ
    · by_cases hi : P.ε i < P.δ₂ i
      · simp only [hi, true_imp_iff]
        exact (isClosed_le continuous_const (continuous_z₁ i)).inter
          (isClosed_le continuous_const (continuous_z₂ i))
      · simp only [hi, false_imp_iff]
        exact isClosed_univ
  · intro s hs hC
    refine ⟨hs.1, mem_iInter.2 fun i => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hlow i s hs hC
    exact ⟨h1, h2, (hs.2 i).2.2.1, h3⟩

end Network

end SIRS.LateWaning
