module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue

/-!
# First exit: finitely many functions cannot leave a box whose walls push inwards

If each of finitely many functions starts between `-b i` and `b i`, and if at every moment at which all of
them are still inside, a function that touches its wall moves inwards faster than the wall, then all of them
stay inside. This replaces every comparison theorem in the counterexample.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.Unified.Unordered.Counterexample

/-- One function, one wall: if `g x = 0` and `g` has a positive right derivative at `x`, or if `0 < g x`,
then `g` is nonnegative shortly after `x`. -/
theorem eventually_nonneg {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivWithinAt g g' (Ici x) x) (h0 : 0 ≤ g x)
    (h : g x = 0 → 0 < g') : ∀ᶠ t in 𝓝[>] x, 0 ≤ g t := by
  rcases h0.eq_or_lt with h1 | h1
  · have h2 := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi)).1 (hg.mono Ioi_subset_Ici_self)
    filter_upwards [h2.eventually (lt_mem_nhds (h h1.symm)), self_mem_nhdsWithin] with t ht hxt
    rw [slope_def_field, ← h1, sub_zero] at ht
    have hpos : 0 < t - x := sub_pos.2 hxt
    exact ((div_pos_iff_of_pos_right hpos).1 ht).le
  · have h2 : ContinuousWithinAt g (Ioi x) x := hg.continuousWithinAt.mono Ioi_subset_Ici_self
    filter_upwards [h2.eventually (lt_mem_nhds h1)] with t ht using ht.le

theorem first_exit {ι : Type*} [Finite ι] {f f' b b' : ι → ℝ → ℝ} {T : ℝ}
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 T)) (hb : ∀ i, ContinuousOn (b i) (Icc 0 T))
    (hf' : ∀ i, ∀ s ∈ Ico 0 T, HasDerivWithinAt (f i) (f' i s) (Ici s) s)
    (hb' : ∀ i, ∀ s ∈ Ico 0 T, HasDerivWithinAt (b i) (b' i s) (Ici s) s)
    (h0 : ∀ i, |f i 0| ≤ b i 0)
    (H : ∀ s ∈ Ico 0 T, (∀ k, |f k s| ≤ b k s) → ∀ i,
      (f i s = b i s → f' i s < b' i s) ∧ (f i s = -b i s → -b' i s < f' i s)) :
    ∀ s ∈ Icc 0 T, ∀ i, |f i s| ≤ b i s := by
  have key : Icc 0 T ⊆ {s | ∀ i, |f i s| ≤ b i s} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ h0 ?_
    · have h1 : {s | ∀ i, |f i s| ≤ b i s} ∩ Icc 0 T = Icc 0 T ∩ {s | ∀ i, |f i s| ≤ b i s} := inter_comm _ _
      have h2 : Icc 0 T ∩ {s | ∀ i, |f i s| ≤ b i s} =
          (⋂ i, (Icc 0 T ∩ {s | |f i s| ≤ b i s})) ∩ Icc 0 T := by
        ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
        exact ⟨fun h => ⟨fun i => ⟨h.1, h.2 i⟩, h.1⟩, fun h => ⟨h.2, fun i => (h.1 i).2⟩⟩
      rw [h1, h2]
      exact (isClosed_iInter fun i => isClosed_Icc.isClosed_le (hf i).abs (hb i)).inter isClosed_Icc
    · rintro x ⟨hx, hxT⟩ y hy
      have h1 : ∀ i, ∀ᶠ t in 𝓝[>] x, |f i t| ≤ b i t := fun i => by
        have hH := H x hxT hx i
        have hi := abs_le.1 (hx i)
        have h2 := eventually_nonneg ((hb' i x hxT).sub (hf' i x hxT)) (by simpa using hi.2)
          (fun h => by have := hH.1 (by simp only [Pi.sub_apply] at h; linarith); linarith)
        have h3 := eventually_nonneg ((hb' i x hxT).add (hf' i x hxT)) (by simp only [Pi.add_apply]; linarith)
          (fun h => by have := hH.2 (by simp only [Pi.add_apply] at h; linarith); linarith)
        filter_upwards [h2, h3] with t h4 h5
        simp only [Pi.sub_apply, Pi.add_apply] at h4 h5
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : ∀ᶠ t in 𝓝[>] x, t ∈ Ioc x y := Ioc_mem_nhdsGT hy
      obtain ⟨t, h3, h4⟩ := ((eventually_all.2 h1).and h2).exists
      exact ⟨t, h3, h4⟩
  exact fun s hs => key hs

end SIRS.Unified.Unordered.Counterexample
