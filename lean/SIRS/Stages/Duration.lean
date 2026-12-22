module

public import SIRS.Stages.Statement

@[expose] public section

/-!
# The matrix of expected times

Facts about `Params.time`, for one city at a time. All of them come from one observation: the row
sums of `diag(outRate) - T` are `r + μ > 0`, so a vector that this matrix maps to a nonnegative
vector is nonnegative.
-/

namespace SIRS.Stages.Params

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {P : Params κ}

theorem Valid.rμ_pos (hP : P.Valid) (i : ι) : 0 < P.r i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.r_pos i) (hP.μ_nonneg i)

theorem Valid.δμ_pos (hP : P.Valid) (i : ι) : 0 < P.δ i + P.μ i :=
  add_pos_of_pos_of_nonneg (hP.δ_pos i) (hP.μ_nonneg i)

theorem Valid.outRate_pos (hP : P.Valid) (i : ι) (q : κ i) : 0 < P.outRate i q :=
  add_pos_of_pos_of_nonneg (hP.rμ_pos i) (Finset.sum_nonneg fun p _ => hP.T_nonneg i q p)

/-- If `outRate q * v q ≥ ∑ p, T q p * v p` for all `q`, then `v ≥ 0`. -/
theorem Valid.nonneg_of_le (hP : P.Valid) {i : ι} {v : κ i → ℝ}
    (h : ∀ q, ∑ p, P.T i q p * v p ≤ P.outRate i q * v q) (q : κ i) : 0 ≤ v q := by
  have : Nonempty (κ i) := ⟨q⟩
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min v
  refine le_trans ?_ (hq₀ q)
  by_contra! hneg
  have h1 : (∑ p, P.T i q₀ p) * v q₀ ≤ ∑ p, P.T i q₀ p * v p := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hq₀ p) (hP.T_nonneg i q₀ p)
  have h2 := h q₀
  have h3 := mul_neg_of_pos_of_neg (hP.rμ_pos i) hneg
  rw [outRate, add_mul] at h2
  linarith

theorem mulVec_apply (P : Params κ) (i : ι) (v : κ i → ℝ) (q : κ i) :
    ((Matrix.diagonal (P.outRate i) - P.T i).mulVec v) q
      = P.outRate i q * v q - ∑ p, P.T i q p * v p := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  rfl

theorem Valid.isUnit_det (hP : P.Valid) (i : ι) :
    IsUnit (Matrix.diagonal (P.outRate i) - P.T i).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : ∀ q, P.outRate i q * v q - ∑ p, P.T i q p * v p = 0 := fun q => by
    rw [← mulVec_apply, hv]; rfl
  refine hv0 (funext fun q => le_antisymm ?_ ?_)
  · have := hP.nonneg_of_le (v := fun q => -v q) (fun q => by
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith [h1 q]) q
    simpa using this
  · exact hP.nonneg_of_le (fun q => by linarith [h1 q]) q

/-- **The times `time i p q`, first step.** A person in stage `p` spends the mean time
`1 / outRate i p` there and then moves on; so `outRate i p * time i p q` is `1` if `p = q`, plus the
sum over the next stages. -/
theorem Valid.outRate_mul_time (hP : P.Valid) (i : ι) (p q : κ i) :
    P.outRate i p * P.time i p q
      = (if p = q then 1 else 0) + ∑ k, P.T i p k * P.time i k q := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ (hP.isUnit_det i)) p) q
  rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.one_apply] at h
  rw [← h, Matrix.mul_apply]
  simp only [time]
  ring

/-- The same, last step. -/
theorem Valid.time_mul_outRate (hP : P.Valid) (i : ι) (p q : κ i) :
    P.time i p q * P.outRate i q
      = (if p = q then 1 else 0) + ∑ k, P.time i p k * P.T i k q := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ (hP.isUnit_det i)) p) q
  rw [Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.one_apply] at h
  rw [← h, Matrix.mul_apply]
  simp only [time]
  ring

theorem Valid.time_nonneg (hP : P.Valid) (i : ι) (p q : κ i) : 0 ≤ P.time i p q :=
  hP.nonneg_of_le (v := fun p => P.time i p q) (fun p => by
    rw [hP.outRate_mul_time]
    have : (0 : ℝ) ≤ if p = q then 1 else 0 := by split_ifs <;> norm_num
    linarith) p

theorem Valid.time_self_pos (hP : P.Valid) (i : ι) (q : κ i) : 0 < P.time i q q := by
  have h1 := hP.outRate_mul_time i q q
  rw [ite_eq_left rfl] at h1
  have h2 : 0 ≤ ∑ k, P.T i q k * P.time i k q :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hP.T_nonneg i q k) (hP.time_nonneg i k q)
  exact pos_of_mul_pos_right (by linarith) (hP.outRate_pos i q).le

/-- Solving for a vector on the right. -/
theorem Valid.time_mul_right (hP : P.Valid) {i : ι} (f : κ i → ℝ) (p : κ i) :
    P.outRate i p * ∑ q, P.time i p q * f q
      = f p + ∑ k, P.T i p k * ∑ q, P.time i k q * f q := by
  simp only [Finset.mul_sum, ← mul_assoc, hP.outRate_mul_time, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Solving for a vector on the left. -/
theorem Valid.time_mul_left (hP : P.Valid) {i : ι} (f : κ i → ℝ) (q : κ i) :
    P.outRate i q * ∑ p, f p * P.time i p q
      = f q + ∑ k, P.T i k q * ∑ p, f p * P.time i p k := by
  rw [mul_comm, Finset.sum_mul]
  simp only [mul_assoc, hP.time_mul_outRate, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring

/-- The solution of the equations of a balance of stages is unique. -/
theorem Valid.eq_of_balance (hP : P.Valid) {i : ι} {f v : κ i → ℝ}
    (h : ∀ q, P.outRate i q * v q = f q + ∑ k, P.T i k q * v k) (q : κ i) :
    v q = ∑ p, f p * P.time i p q := by
  have h1 : ∀ p, f p = P.outRate i p * v p - ∑ k, P.T i k p * v k := fun p => by
    linarith [h p]
  simp only [h1, sub_mul, Finset.sum_sub_distrib]
  have h2 : ∀ p, P.outRate i p * v p * P.time i p q = v p * (if p = q then 1 else 0)
      + ∑ k, P.T i p k * v p * P.time i k q := fun p => by
    rw [mul_comm (P.outRate i p), mul_assoc, hP.outRate_mul_time, mul_add, Finset.mul_sum]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ => by ring)
  simp only [h2, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun p k => P.T i p k * v p * P.time i k q)]
  ring

/-- The expected number of infections, first step: those caused in the present stage and those caused
later. -/
theorem Valid.outRate_mul_offspring (hP : P.Valid) (i j : ι) (p : κ j) :
    P.outRate j p * P.offspring i j p = P.W i j p + ∑ q, P.T j p q * P.offspring i j q :=
  hP.time_mul_right _ p

theorem Valid.offspring_nonneg (hP : P.Valid) (i j : ι) (p : κ j) : 0 ≤ P.offspring i j p :=
  Finset.sum_nonneg fun q _ => mul_nonneg (hP.time_nonneg j p q) (hP.W_nonneg i j q)

/-- Let `Z` be a set of stages such that whoever can move into `Z` is in `Z`. From outside, `Z` is
never reached. -/
theorem Valid.mem_of_time_pos (hP : P.Valid) {i : ι} {Z : Set (κ i)}
    (hZ : ∀ p q, q ∈ Z → 0 < P.T i p q → p ∈ Z) {p q : κ i} (hq : q ∈ Z) (h : 0 < P.time i p q) :
    p ∈ Z := by
  classical
  by_contra hp
  have h0 := hP.nonneg_of_le (i := i) (v := fun p => if p ∈ Z then 0 else -P.time i p q)
    (fun p => ?_) p
  · rw [ite_eq_right hp] at h0
    linarith
  by_cases hpZ : p ∈ Z
  · rw [ite_eq_left hpZ, mul_zero]
    refine Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hP.T_nonneg i p k) ?_
    split_ifs
    · exact le_rfl
    · linarith [hP.time_nonneg i k q]
  · rw [ite_eq_right hpZ, mul_neg, hP.outRate_mul_time, ite_eq_right fun h : p = q => hpZ (h ▸ hq), zero_add,
      ← Finset.sum_neg_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    split_ifs with hk
    · rw [(hP.T_nonneg i p k).antisymm' (not_lt.1 fun h => hpZ (hZ p k hk h))]
      ring
    · ring

/-! ### A newly infected person -/

/-- `stay i q`: the expected total time that a newly infected person of city `i` spends in stage `q`.
-/
noncomputable def stay (P : Params κ) (i : ι) (q : κ i) : ℝ := ∑ p, P.b i p * P.time i p q

theorem Valid.stay_nonneg (hP : P.Valid) (i : ι) (q : κ i) : 0 ≤ P.stay i q :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hP.b_nonneg i p) (hP.time_nonneg i p q)

/-- The mean duration of an infection is `1 / (r i + μ i)`. -/
theorem Valid.sum_stay (hP : P.Valid) (i : ι) : ∑ q, P.stay i q = 1 / (P.r i + P.μ i) := by
  have h : ∀ p, ∑ q, P.time i p q = 1 / (P.r i + P.μ i) := by
    have hne := (hP.rμ_pos i).ne'
    have h1 : ∀ p, P.outRate i p * ∑ q, P.time i p q
        = 1 + ∑ k, P.T i p k * ∑ q, P.time i k q := fun p => by
      simpa using hP.time_mul_right (fun _ => 1) p
    have h2 : ∀ p, P.outRate i p * (1 / (P.r i + P.μ i))
        = 1 + ∑ k, P.T i p k * (1 / (P.r i + P.μ i)) := fun p => by
      rw [← Finset.sum_mul, outRate, add_mul, mul_one_div_cancel hne]
    refine fun p => le_antisymm (sub_nonneg.1 ?_) (sub_nonneg.1 ?_)
    · refine hP.nonneg_of_le (v := fun p => 1 / (P.r i + P.μ i) - ∑ q, P.time i p q)
        (fun p => le_of_eq ?_) p
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
      ring
    · refine hP.nonneg_of_le (v := fun p => ∑ q, P.time i p q - 1 / (P.r i + P.μ i))
        (fun p => le_of_eq ?_) p
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
      ring
  simp only [stay]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h, ← Finset.sum_mul, hP.b_sum, one_mul]

theorem nextGen_eq (P : Params κ) (i j : ι) : P.nextGen i j = ∑ q, P.stay j q * P.W i j q := by
  simp only [nextGen, offspring, stay, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end SIRS.Stages.Params
