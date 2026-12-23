module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Curves glued from eight pieces

`glue f` runs through `f 0, …, f 7`, each on an eighth of `[0, 1]`.
-/

@[expose] public section

open Set Filter Topology Finset

namespace SIRS.Unified.Unordered.Counterexample.Cert

/-- The number of the piece. -/
noncomputable def pc (s : ℝ) : ℕ := min ⌊8 * s⌋₊ 7
/-- The time on the piece. -/
noncomputable def lt (s : ℝ) : ℝ := 8 * s - pc s
noncomputable def glue (f : ℕ → ℝ → ℝ) (s : ℝ) : ℝ := f (pc s) (lt s)

theorem pc_lt (s : ℝ) : pc s < 8 := by unfold pc; omega

theorem lt_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : lt s ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ 8 * s := by linarith [hs.1]
  have h1 := Nat.floor_le h0; have h2 := Nat.lt_floor_add_one (8 * s)
  unfold lt pc
  rcases le_total ⌊8 * s⌋₊ 7 with h | h
  · rw [min_eq_left h]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h]
    have : (7 : ℝ) ≤ ⌊8 * s⌋₊ := by exact_mod_cast h
    push_cast; exact ⟨by linarith, by linarith [hs.2]⟩

theorem pc_eq {s : ℝ} {k : ℕ} (hk : k < 8) (h1 : k ≤ 8 * s) (h2 : 8 * s < k + 1) : pc s = k := by
  unfold pc; rw [(Nat.floor_eq_iff ((Nat.cast_nonneg k).trans h1)).2 ⟨h1, h2⟩]; omega

theorem pc_zero : pc 0 = 0 ∧ lt 0 = 0 := by
  have : pc 0 = 0 := pc_eq (by norm_num) (by simp) (by simp)
  exact ⟨this, by simp [lt, this]⟩

theorem pc_one : pc 1 = 7 ∧ lt 1 = 1 := by
  have : pc 1 = 7 := by
    have : ⌊(8 : ℝ) * 1⌋₊ = 8 := by rw [mul_one]; exact_mod_cast Nat.floor_natCast 8
    unfold pc; rw [this]; rfl
  exact ⟨this, by rw [lt, this]; norm_num⟩

theorem glue_deriv {f f' : ℕ → ℝ → ℝ} (hf : ∀ k < 8, ∀ t, HasDerivAt (f k) (f' k t) t) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : HasDerivWithinAt (glue f) (8 * f' (pc s) (lt s)) (Ici s) s := by
  have hl : lt s < 1 := by
    have h2 := Nat.lt_floor_add_one (8 * s)
    have h3 : ⌊8 * s⌋₊ < 8 := (Nat.floor_lt (by linarith [hs.1])).2 (by push_cast; linarith [hs.2])
    unfold lt pc; rw [min_eq_left (by omega)]; linarith
  have h0 := (lt_mem ⟨hs.1, hs.2.le⟩).1
  have h1 : HasDerivAt (fun x => f (pc s) (8 * x - pc s)) (f' (pc s) (lt s) * (8 * 1)) s :=
    HasDerivAt.comp s (hf _ (pc_lt s) (lt s)) (((hasDerivAt_id s).const_mul 8).sub_const _)
  rw [mul_one, mul_comm] at h1
  refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ rfl
  have hn : Iio (s + (1 - lt s) / 8) ∈ 𝓝 s := Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with x hx1 hx2
  have hx1 : s ≤ x := hx1
  have hx2 : x < s + (1 - lt s) / 8 := hx2
  have e : pc x = pc s := by
    unfold lt at *
    exact pc_eq (pc_lt s) (by linarith) (by linarith)
  simp [glue, lt, e]

theorem glue_cont {f : ℕ → ℝ → ℝ} (hf : ∀ k < 8, Continuous (f k)) (hm : ∀ k < 7, f k 1 = f (k + 1) 0) :
    ContinuousOn (glue f) (Icc 0 1) := by
  have hc : Continuous fun s : ℝ => f 0 0 + ∑ i ∈ Finset.range 8, (f i (max 0 (min (8 * s - i) 1)) - f i 0) := by
    refine continuous_const.add (continuous_finsetSum _ fun i hi => ?_)
    exact ((hf i (Finset.mem_range.1 hi)).comp (by fun_prop)).sub continuous_const
  refine hc.continuousOn.congr fun s hs => ?_
  have hl := lt_mem hs
  have e : (8 : ℝ) * s = lt s + pc s := by unfold lt; ring
  have h1 : ∀ i, i < pc s → max 0 (min (8 * s - i) 1) = (1 : ℝ) := fun i hi => by
    have : (i : ℝ) + 1 ≤ pc s := by exact_mod_cast hi
    rw [min_eq_right (by linarith [hl.1]), max_eq_right zero_le_one]
  have h2 : max 0 (min (8 * s - (pc s : ℝ)) 1) = lt s := by
    rw [min_eq_left (by linarith [hl.2]), max_eq_right (by linarith [hl.1])]; unfold lt; ring
  have h3 : ∀ i, pc s < i → max 0 (min (8 * s - i) 1) = (0 : ℝ) := fun i hi => by
    have : (pc s : ℝ) + 1 ≤ i := by exact_mod_cast hi
    rw [max_eq_left]; exact (min_le_left _ _).trans (by linarith [hl.2])
  have hk := pc_lt s
  change f (pc s) (lt s) = f 0 0 + ∑ i ∈ Finset.range 8, (f i (max 0 (min (8 * s - i) 1)) - f i 0)
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show pc s + 1 ≤ 8 by omega)) (fun i _ hi => by
      rw [h3 i (by simpa using hi)]; simp), Finset.sum_range_succ, h2,
    Finset.sum_congr rfl (g := fun i => f (i + 1) 0 - f i 0) (fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [h1 i hi, hm i (by omega)]), Finset.sum_range_sub (fun i => f i 0)]
  ring

end SIRS.Unified.Unordered.Counterexample.Cert
