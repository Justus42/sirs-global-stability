module

public import SIRS.FatalNetwork.NetPos
public import SIRS.VaccinatedNetwork.Threshold

@[expose] public section

/-!
# The equilibrium with infection

At an equilibrium `y i` and `z i` are determined by `a i`, and `x i = x₀ i - drop i * a i` with a number
`drop i > x₀ i`. So `a` is the infected fraction at an endemic equilibrium of the model of `SIRS/Model.lean` with the
infection rates `x₀ i * W i j` (`Net.reduced`), and conversely. Both models have the same `R0`. This gives existence for `1 < R0`
(`Valid.exists_isEndemic`), uniqueness (`Valid.isEndemic_unique`) and nonexistence for `R0 ≤ 1` (`Valid.not_isEndemic`), for all
rates.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.Net

variable {ι : Type*} (N : Net ι)

/-- The ratio of `y` and `a` at an equilibrium. -/
noncomputable def q (i : ι) : ℝ := N.α i / N.g i

/-- The infection rates of a person over both stages, times `r`. -/
noncomputable def W : Matrix ι ι ℝ := Matrix.of fun i j => N.WA i j + N.WI i j * N.q j

/-- `x₀ i - x i = drop i * a i` at an equilibrium. -/
noncomputable def drop (i : ι) : ℝ :=
  if N.μ i = 0 then (N.δ i * (1 + N.q i) + N.κ i + N.γ i * N.q i) / (N.δ i + N.ν i)
  else (N.r i * N.e i - N.δ i * (N.κ i + N.γ i * N.q i)) / (N.μ i * N.e i + N.ν i * (N.μ i + N.dZ i))

/-- The model with one stage that has the same `R0` and the same `a`. -/
noncomputable def reduced : SIRS.Params ι :=
  ⟨Matrix.of fun i j => N.x₀ i * N.W i j, N.r, fun i => N.r i / (N.drop i / N.x₀ i - 1)⟩

/-- The next-generation matrix. -/
noncomputable def nextGen : Matrix ι ι ℝ := Matrix.of fun i j => N.x₀ i * N.W i j / N.r j

/-- The basic reproduction number. -/
noncomputable def R0 [Fintype ι] [DecidableEq ι] : ENNReal := spectralRadius ℂ (N.nextGen.map (algebraMap ℝ ℂ))

/-- An equilibrium with infection. -/
structure IsEndemic [Fintype ι] (s : State ι) : Prop where
  mem : s ∈ N.adm
  infected : s ∈ N.infected
  eq : N.field s = 0

variable {N}

namespace Valid

variable (hN : N.Valid)

include hN

theorem q_pos (i : ι) : 0 < N.q i := div_pos (hN.α_pos i) (hN.g_pos i)

theorem g_mul_q (i : ι) : N.g i * N.q i = N.α i := mul_div_cancel₀ _ (hN.g_pos i).ne'

theorem γq_le (i : ι) : N.γ i * N.q i ≤ N.α i := by
  rw [← hN.g_mul_q i]
  have := hN.μ_nonneg i; have := hN.dY_nonneg i
  exact mul_le_mul_of_nonneg_right (by unfold g; linarith) (hN.q_pos i).le

/-- The number of the susceptible that belongs to `a` at an equilibrium. -/
theorem drop_iff (i : ι) (a x z : ℝ) (hz : N.κ i * a + N.γ i * (N.q i * a) + N.ν i * x = N.e i * z) :
    (N.μ i * (1 - x) + N.δ i * z - N.ν i * x = N.r i * a ∧ (N.μ i = 0 → x + a + N.q i * a + z = 1)) ↔
      x = N.x₀ i - N.drop i * a := by
  have hν := hN.ν_nonneg i
  have he := hN.e_pos i
  have hd := hN.dZ_nonneg i
  unfold drop x₀
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := hN.closed i h
    have hδ : 0 < N.δ i := by linarith [hN.δμ_pos i]
    have h4 : N.δ i + N.ν i ≠ 0 := by positivity
    have h5 : N.e i = N.δ i := by rw [e, h, h3]; ring
    have h6 : N.γ i * N.q i = N.α i := by rw [← hN.g_mul_q i, g, h, h2]; ring
    have h7 : N.r i = N.α i + N.κ i := by rw [r, h, h1]; ring
    rw [h5] at hz
    rw [h, h7, div_mul_eq_mul_div, ← sub_div, eq_div_iff h4]
    constructor
    · rintro ⟨k1, k2⟩
      linear_combination N.δ i * (k2 rfl) + hz
    · intro k1
      have k2 : N.δ i * (x + a + N.q i * a + z - 1) = 0 := by linear_combination k1 - hz
      exact ⟨by linear_combination -hz + a * h6, fun _ => by linarith [(mul_eq_zero.1 k2).resolve_left hδ.ne']⟩
  · have hμ : 0 < N.μ i := (hN.μ_nonneg i).lt_of_ne' h
    have h4 : N.μ i * N.e i + N.ν i * (N.μ i + N.dZ i) ≠ 0 := by positivity
    have h5 : N.e i = N.δ i + N.μ i + N.dZ i := rfl
    rw [div_mul_eq_mul_div, ← sub_div, eq_div_iff h4]
    have key : N.e i * (N.μ i * (1 - x) + N.δ i * z - N.ν i * x - N.r i * a)
        = N.μ i * N.e i - (N.r i * N.e i - N.δ i * (N.κ i + N.γ i * N.q i)) * a
          - x * (N.μ i * N.e i + N.ν i * (N.μ i + N.dZ i)) := by
      linear_combination -N.δ i * hz - N.ν i * x * h5
    constructor
    · rintro ⟨k1, -⟩
      rw [k1, sub_self, mul_zero] at key
      linarith
    · intro k1
      rw [k1, sub_self] at key
      exact ⟨by linarith [(mul_eq_zero.1 key).resolve_left he.ne'], fun h' => absurd h' h⟩

theorem drop_gt (i : ι) : 0 < N.drop i / N.x₀ i - 1 := by
  have hx := hN.x₀_pos i
  have hν := hN.ν_nonneg i
  have he := hN.e_pos i
  have hd := hN.dZ_nonneg i
  have hq := hN.q_pos i
  have hκ := hN.κ_nonneg i
  have hγ := mul_nonneg (hN.γ_nonneg i) hq.le
  have hα := hN.α_pos i
  have hδ' := hN.δ_nonneg i
  rw [sub_pos, one_lt_div hx]
  unfold drop x₀
  split_ifs with h
  · have hδ : 0 < N.δ i := by linarith [hN.δμ_pos i]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have := mul_pos hδ hq
    linarith
  · have hμ : 0 < N.μ i := (hN.μ_nonneg i).lt_of_ne' h
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_right (hN.γq_le i) (N.κ i)) hδ'
    have h2 := mul_nonneg (hN.dA_nonneg i) he.le
    have h3 := mul_pos (add_pos_of_nonneg_of_pos hκ hα) (add_pos_of_pos_of_nonneg hμ hd)
    have h4 : N.r i * N.e i = N.μ i * N.e i + N.dA i * N.e i + N.δ i * (N.κ i + N.α i)
        + (N.κ i + N.α i) * (N.μ i + N.dZ i) := by unfold r e; ring
    linarith

theorem W_isIrreducible : N.W.IsIrreducible :=
  TwoStage.isIrreducible_of_pos hN.irreducible
    (fun i j => add_nonneg (hN.WA_nonneg i j) (mul_nonneg (hN.WI_nonneg i j) (hN.q_pos j).le))
    fun i j h => by
      have h' : 0 < N.WA i j + N.WI i j := h
      change 0 < N.WA i j + N.WI i j * N.q j
      have hq := hN.q_pos j
      rcases (hN.WA_nonneg i j).eq_or_lt with h1 | h1
      · rw [← h1, zero_add]
        exact mul_pos (by linarith) hq
      · exact add_pos_of_pos_of_nonneg h1 (mul_nonneg (hN.WI_nonneg i j) hq.le)

theorem reduced_valid : N.reduced.Valid where
  irreducible := TwoStage.isIrreducible_of_pos hN.W_isIrreducible
    (fun i j => mul_nonneg (hN.x₀_pos i).le (hN.W_isIrreducible.nonneg i j))
    fun i _ h => mul_pos (hN.x₀_pos i) h
  γ_pos := hN.r_pos
  δ_pos i := div_pos (hN.r_pos i) (hN.drop_gt i)

variable [Fintype ι]

theorem R0_eq [DecidableEq ι] : N.R0 = N.reduced.R0 := by
  have h : N.nextGen = Matrix.of fun i j => (Matrix.of fun i j => N.x₀ i * N.W i j) i j / N.r j := rfl
  rw [R0, h]
  exact spectralRadius_div_eq_R0 _ (fun i => (hN.r_pos i).ne') _

omit hN in
theorem force_eq {s : State ι} (h : ∀ j, s.y j = N.q j * s.a j) (i : ι) : N.force s i = ∑ j, N.W i j * s.a j :=
  Finset.sum_congr rfl fun j _ => by rw [h j]; simp only [W, Matrix.of_apply]; ring

omit hN in
/-- The four equations of an equilibrium. -/
theorem field_eq_zero_iff {s : State ι} : N.field s = 0 ↔ ∀ i,
    N.μ i * (1 - s.x i) + N.δ i * s.z i - N.ν i * s.x i = s.x i * N.force s i ∧
    s.x i * N.force s i = N.r i * s.a i ∧ N.α i * s.a i = N.g i * s.y i ∧
    N.κ i * s.a i + N.γ i * s.y i + N.ν i * s.x i = N.e i * s.z i := by
  simp only [field, Prod.mk_eq_zero, funext_iff, Pi.zero_apply, sub_eq_zero, ← forall_and]

/-- `y`, `x` and `z` at an equilibrium. -/
theorem coords {s : State ι} (hs : s ∈ N.adm) (hF : N.field s = 0) (i : ι) :
    s.y i = N.q i * s.a i ∧ s.x i = N.x₀ i - N.drop i * s.a i ∧
      N.κ i * s.a i + N.γ i * (N.q i * s.a i) + N.ν i * s.x i = N.e i * s.z i := by
  obtain ⟨h1, h2, h3, h4⟩ := field_eq_zero_iff.1 hF i
  have hy : s.y i = N.q i * s.a i := by
    refine mul_left_cancel₀ (hN.g_pos i).ne' ?_
    rw [← h3, ← mul_assoc, hN.g_mul_q]
  rw [hy] at h4
  refine ⟨hy, (hN.drop_iff i (s.a i) (s.x i) (s.z i) h4).1 ⟨h1.trans h2, fun h => ?_⟩, h4⟩
  have := (hs i).2.2.2.2 h
  unfold size at this
  rwa [hy] at this

theorem pos_of_isEndemic {s : State ι} (hs : N.IsEndemic s) (i : ι) :
    0 < s.x i ∧ 0 < s.a i ∧ 0 < s.y i ∧ 0 ≤ s.z i := by
  have h1 := solves_const hs.eq
  obtain ⟨h2, h3⟩ := hN.pos_of_infected h1 hs.mem hs.infected one_pos i
  have h4 := hN.x_pos h1 hs.mem one_pos i
  refine ⟨h4, h2, h3, ?_⟩
  have h5 := (field_eq_zero_iff.1 hs.eq i).2.2.2
  have := mul_nonneg (hN.κ_nonneg i) h2.le
  have := mul_nonneg (hN.γ_nonneg i) h3.le
  have := mul_nonneg (hN.ν_nonneg i) h4.le
  exact nonneg_of_mul_nonneg_right (by linarith) (hN.e_pos i)

/-- `x i < x₀ i` at an equilibrium with infection. -/
theorem x_lt_x₀ {s : State ι} (hs : N.IsEndemic s) (i : ι) : s.x i < N.x₀ i := by
  rw [(hN.coords hs.mem hs.eq i).2.1]
  have h1 := hN.drop_gt i
  have h2 : 0 < N.drop i := by
    have := (one_lt_div (hN.x₀_pos i)).1 (sub_pos.1 h1)
    exact (hN.x₀_pos i).trans this
  linarith [mul_pos h2 (hN.pos_of_isEndemic hs i).2.1]

/-- **If `1 < R0`, there is an equilibrium with infection.** -/
theorem exists_isEndemic [DecidableEq ι] (hR : 1 < N.R0) : ∃ s, N.IsEndemic s := by
  obtain ⟨d, hd⟩ := SIRS.exists_isEndemic hN.reduced_valid (hN.R0_eq ▸ hR)
  have ha := hd.admissible.y_nonneg
  have hdx : ∀ i, N.x₀ i * d.x i = N.x₀ i - N.drop i * d.y i := fun i => by
    have h1 : N.r i * d.y i - N.r i / (N.drop i / N.x₀ i - 1) * d.z i = 0 := hd.dz_eq_zero i
    have h2 := (hN.r_pos i).ne'
    have h3 := (hN.drop_gt i).ne'
    have h4 : N.r i * ((N.drop i / N.x₀ i - 1) * d.y i - d.z i) = 0 := by
      field_simp at h1 ⊢
      linear_combination h1
    have h5 := (mul_eq_zero.1 h4).resolve_left h2
    have h6 : d.x i = 1 - d.y i - d.z i := rfl
    have h7 : N.x₀ i * (N.drop i / N.x₀ i) = N.drop i := by
      have := (hN.x₀_pos i).ne'; field_simp
    rw [h6]
    linear_combination N.x₀ i * h5 - d.y i * h7
  let x : ι → ℝ := fun i => N.x₀ i * d.x i
  let z : ι → ℝ := fun i => (N.κ i * d.y i + N.γ i * (N.q i * d.y i) + N.ν i * x i) / N.e i
  let s : State ι := (x, d.y, fun i => N.q i * d.y i, z)
  have hx0 : ∀ i, 0 ≤ x i := fun i => mul_nonneg (hN.x₀_pos i).le (hd.admissible.x_nonneg i)
  have hzi : ∀ i, N.κ i * d.y i + N.γ i * (N.q i * d.y i) + N.ν i * x i = N.e i * z i := fun i =>
    (mul_div_cancel₀ _ (hN.e_pos i).ne').symm
  have hqa : ∀ i, 0 ≤ N.q i * d.y i := fun i => mul_nonneg (hN.q_pos i).le (ha i)
  have hz0 : ∀ i, 0 ≤ z i := fun i => div_nonneg (add_nonneg (add_nonneg (mul_nonneg (hN.κ_nonneg i) (ha i))
    (mul_nonneg (hN.γ_nonneg i) (hqa i))) (mul_nonneg (hN.ν_nonneg i) (hx0 i))) (hN.e_pos i).le
  have key := fun i => (hN.drop_iff i (d.y i) (x i) (z i) (hzi i)).2 (hdx i)
  have hforce : ∀ i, x i * N.force s i = N.r i * d.y i := fun i => by
    rw [force_eq (s := s) fun j => rfl]
    have h1 : d.x i * ∑ j, N.x₀ i * N.W i j * d.y j - N.r i * d.y i = 0 := hd.dy_eq_zero i
    have h2 : ∑ j, N.x₀ i * N.W i j * d.y j = N.x₀ i * ∑ j, N.W i j * d.y j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [h2] at h1
    change N.x₀ i * d.x i * ∑ j, N.W i j * d.y j = _
    linear_combination h1
  refine ⟨s, fun i => ⟨hx0 i, ha i, hqa i, by linarith [hN.ζ_nonneg i, show 0 ≤ s.z i from hz0 i], (key i).2⟩, ?_,
    field_eq_zero_iff.2 fun i => ⟨(key i).1.trans (hforce i).symm, hforce i, ?_, hzi i⟩⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hd.y_ne_zero
    exact ⟨i, Or.inl hi⟩
  · change N.α i * d.y i = N.g i * (N.q i * d.y i)
    rw [← mul_assoc, hN.g_mul_q]

/-- An equilibrium with infection gives an endemic equilibrium of the reduced model. -/
theorem isEndemic_reduced {s : State ι} (hs : N.IsEndemic s) :
    N.reduced.IsEndemic (s.a, fun i => (N.drop i / N.x₀ i - 1) * s.a i) := by
  have hF := field_eq_zero_iff.1 hs.eq
  have hd := hN.pos_of_isEndemic hs
  have hc := hN.coords hs.mem hs.eq
  have hx : ∀ i, SIRS.State.x (s.a, fun i => (N.drop i / N.x₀ i - 1) * s.a i) i = s.x i / N.x₀ i := fun i => by
    change 1 - s.a i - (N.drop i / N.x₀ i - 1) * s.a i = _
    have h1 := (hN.x₀_pos i).ne'
    rw [(hc i).2.1]
    field_simp
    ring
  have : Nonempty ι := ⟨hs.infected.choose⟩
  refine ⟨⟨fun i => ?_, fun i => (hd i).2.1.le,
    fun i => mul_nonneg (hN.drop_gt i).le (hd i).2.1.le⟩, fun h => ?_, ?_⟩
  · rw [hx]
    exact div_nonneg (hd i).1.le (hN.x₀_pos i).le
  · obtain ⟨i⟩ := this
    exact (hd i).2.1.ne' (congrFun h i)
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change SIRS.State.x (s.a, fun i => (N.drop i / N.x₀ i - 1) * s.a i) i
        * ∑ j, N.x₀ i * N.W i j * s.a j - N.r i * s.a i = 0
      have h1 : ∑ j, N.x₀ i * N.W i j * s.a j = N.x₀ i * N.force s i := by
        rw [force_eq fun j => (hc j).1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      have h2 := (hN.x₀_pos i).ne'
      rw [hx, h1, ← (hF i).2.1]
      field_simp
      ring
    · change N.r i * s.a i - N.r i / (N.drop i / N.x₀ i - 1) * ((N.drop i / N.x₀ i - 1) * s.a i) = 0
      have := (hN.drop_gt i).ne'
      field_simp
      ring

/-- **There is at most one equilibrium with infection**, for all rates. -/
theorem isEndemic_unique [DecidableEq ι] {s s' : State ι} (hs : N.IsEndemic s) (hs' : N.IsEndemic s') :
    s' = s := by
  have h1 := hN.isEndemic_reduced hs
  have h1' := hN.isEndemic_reduced hs'
  have hR : 1 < N.reduced.R0 := by
    by_contra! h
    exact SIRS.not_isEndemic hN.reduced_valid h _ h1
  obtain ⟨d, -, hd, -⟩ := SIRS.exists_solution_tendsto hN.reduced_valid hR
  have h2 := (hd _ h1').trans (hd _ h1).symm
  have ha : ∀ i, s'.a i = s.a i := fun i => congrFun (congrArg Prod.fst h2) i
  refine State.ext' fun i => ?_
  obtain ⟨k1, k2, k3⟩ := hN.coords hs.mem hs.eq i
  obtain ⟨k1', k2', k3'⟩ := hN.coords hs'.mem hs'.eq i
  have hx : s'.x i = s.x i := by rw [k2, k2', ha]
  refine ⟨hx, ha i, by rw [k1, k1', ha], mul_left_cancel₀ (hN.e_pos i).ne' ?_⟩
  rw [← k3, ← k3', ha, hx]

/-- **If `R0 ≤ 1`, there is no equilibrium with infection**, for all rates. -/
theorem not_isEndemic [DecidableEq ι] (hR : N.R0 ≤ 1) (s : State ι) : ¬ N.IsEndemic s := fun hs =>
  SIRS.not_isEndemic hN.reduced_valid (hN.R0_eq ▸ hR) _ (hN.isEndemic_reduced hs)

end Valid

end SIRS.FatalNetwork.Net
