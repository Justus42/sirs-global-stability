module

public import SIRS.Demography.Statement

@[expose] public section

/-!
# Upper bounds for the left derivative

The function of a city with deaths is a supremum over a parameter and need not be differentiable. `LDini f t d`
says that the slopes of `f` from the left at `t` are at most `d` in the limit. This is enough for monotonicity
(`antitoneOn_of_lDini`), and the bound is easy to show for a supremum: compare with the parameter that is best at
the time `t`.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

/-- The upper left derivative of `f` at `t` is at most `d`. -/
def LDini (f : ℝ → ℝ) (t d : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝[<] t, f t - f s ≤ (t - s) * (d + ε)

namespace LDini

variable {f g : ℝ → ℝ} {t d d' : ℝ}

theorem mono (h : LDini f t d) (hd : d ≤ d') : LDini f t d' := fun ε hε => by
  filter_upwards [h ε hε, self_mem_nhdsWithin] with s h1 h2
  have : 0 < t - s := sub_pos.2 h2
  nlinarith

theorem of_deriv (h : HasDerivWithinAt f d (Iic t) t) : LDini f t d := fun ε hε => by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 h)
  have h2 : Iic t \ {t} = Iio t := by ext s; simp [lt_iff_le_and_ne]
  rw [h2] at h1
  filter_upwards [h1.eventually (gt_mem_nhds (show d < d + ε by linarith)), self_mem_nhdsWithin] with s h3 h4
  have h5 : 0 < t - s := sub_pos.2 h4
  rw [slope_def_field, div_lt_iff_of_neg (by linarith)] at h3
  linarith

theorem add (hf : LDini f t d) (hg : LDini g t d') : LDini (fun s => f s + g s) t (d + d') :=
  fun ε hε => by
    filter_upwards [hf (ε / 2) (by linarith), hg (ε / 2) (by linarith)] with s h1 h2
    linarith

theorem const_mul {c : ℝ} (hc : 0 ≤ c) (hf : LDini f t d) : LDini (fun s => c * f s) t (c * d) :=
  fun ε hε => by
    filter_upwards [hf (ε / (c + 1)) (by positivity), self_mem_nhdsWithin] with s h1 h2
    have h3 : 0 < t - s := sub_pos.2 h2
    have h4 := mul_le_mul_of_nonneg_left h1 hc
    have h5 : c * (ε / (c + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h5 h3.le]

theorem const (c : ℝ) : LDini (fun _ => c) t 0 := fun ε hε => by
  filter_upwards [self_mem_nhdsWithin] with s h
  have h3 : 0 < t - s := sub_pos.2 h
  have := mul_pos h3 hε
  simpa using this.le

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} {D : ι → ℝ} (h : ∀ i ∈ s, LDini (F i) t (D i)) :
    LDini (fun τ => ∑ i ∈ s, F i τ) t (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (t := t) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- It is enough to know the function near `t`. -/
theorem congr (h : LDini f t d) (h1 : ∀ᶠ s in 𝓝[<] t, g s = f s) (h2 : g t = f t) : LDini g t d :=
  fun ε hε => by
    filter_upwards [h ε hε, h1] with s h3 h4
    rwa [h2, h4]

/-- A supremum: compare with a function that lies below and touches at `t`. -/
theorem of_touch (h : LDini f t d) (h1 : ∀ᶠ s in 𝓝[<] t, f s ≤ g s) (h2 : g t = f t) : LDini g t d :=
  fun ε hε => by
    filter_upwards [h ε hε, h1] with s h3 h4
    linarith

/-- If the function does not change before `t`, the bound is not negative. -/
theorem nonneg_of_const (h : LDini f t d) (h1 : ∀ᶠ s in 𝓝[<] t, f s = f t) : 0 ≤ d := by
  by_contra! hd
  obtain ⟨s, h2, h3, h4⟩ := ((h (-d / 2) (by linarith)).and (h1.and self_mem_nhdsWithin)).exists
  have h5 : 0 < t - s := sub_pos.2 h4
  rw [h3] at h2
  nlinarith

/-- The absolute value of a solution of `m' = -μ * m`. -/
theorem abs {m : ℝ → ℝ} {μ : ℝ} (h : HasDerivWithinAt m (-(μ * m t)) (Iic t) t) :
    LDini (fun s => |m s|) t (-(μ * |m t|)) := by
  rcases lt_trichotomy (m t) 0 with h0 | h0 | h0
  · have h1 : LDini (fun s => -m s) t (-(μ * |m t|)) := by
      refine (of_deriv h.neg).mono ?_
      rw [abs_of_neg h0]; linarith
    exact h1.of_touch (Eventually.of_forall fun s => neg_le_abs _) (abs_of_neg h0)
  · have h1 : LDini (fun _ => (0 : ℝ)) t (-(μ * |m t|)) := by
      rw [h0]; simpa using const (t := t) 0
    exact h1.of_touch (Eventually.of_forall fun s => abs_nonneg _) (by rw [h0]; simp)
  · have h1 : LDini m t (-(μ * |m t|)) := by
      refine (of_deriv h).mono ?_
      rw [abs_of_pos h0]
    exact h1.of_touch (Eventually.of_forall fun s => le_abs_self _) (abs_of_pos h0)

end LDini

/-- **Monotonicity.** -/
theorem le_of_lDini {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ t, a < t → t ≤ b → LDini f t 0) : f b ≤ f a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- the infimum of the times from which on the bound with slope `ε'` holds
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, η * (b - a) ≤ ε :=
    ⟨ε / (b - a + 1), div_pos hε (by linarith), by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith⟩
  let S : Set ℝ := Icc a b ∩ {s | f b ≤ f s + η * (b - s)}
  have hS : IsClosed S := by
    have : ContinuousOn (fun s => f s + η * (b - s)) (Icc a b) := hf.add (by fun_prop)
    exact isClosed_Icc.isClosed_le continuousOn_const this
  have hbS : b ∈ S := ⟨right_mem_Icc.2 hab, by simp⟩
  have hbdd : BddBelow S := ⟨a, fun s hs => hs.1.1⟩
  have hm := hS.csInf_mem ⟨b, hbS⟩ hbdd
  set m := sInf S with hm'
  rcases hm.1.1.eq_or_lt with h1 | h1
  · have := hm.2
    rw [mem_ofPred_eq, ← h1] at this
    linarith
  · exfalso
    have h2 := h m h1 hm.1.2 η hη
    have h3 : ∀ᶠ s in 𝓝[<] m, s ∈ Ioo a m := Ioo_mem_nhdsLT h1
    obtain ⟨s, h4, h5⟩ := (h2.and h3).exists
    have h6 : s ∈ S := ⟨⟨h5.1.le, h5.2.le.trans hm.1.2⟩, by
      have := hm.2
      simp only [mem_ofPred_eq] at this ⊢
      nlinarith⟩
    exact absurd (csInf_le hbdd h6) (not_le.2 h5.2)

theorem antitoneOn_of_lDini {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f (Ici a))
    (h : ∀ t, a < t → LDini f t 0) : AntitoneOn f (Ici a) := fun _ hs _ _ hst =>
  le_of_lDini hst (hf.mono fun _ hx => (mem_Ici.1 hs).trans hx.1) fun τ hτ _ =>
    h τ ((mem_Ici.1 hs).trans_lt hτ)

end SIRS.FatalNetwork
