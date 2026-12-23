module

public import SIRS.Unordered.Counterexample.FastSlow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The limit model in logarithmic coordinates

The coordinates are `X (inl j) = log ζ j` and `X (inr j) = 20 * log P j`; the factor `20` balances the two
kinds. The limit model is `X' = τ * h X`. This file contains the error of the linearisation `lin` along a
curve (`taylor`) and the growth of a perturbation (`growth`): it is at most `exp (8 / 5) < 5` over the whole
step.
-/

@[expose] public section

open Set Filter Topology Real

namespace SIRS.Unified.Unordered.Counterexample

variable {ι : Type*} (pr : ι → ι)

/-- The right-hand side of the limit model for `ζ = z` and `P = q`, in logarithmic coordinates. -/
noncomputable def rhs (z q : ι → ℝ) : ι ⊕ ι → ℝ
  | .inl j => m * (1 / z j - 1 / (q (pr j) * z (pr j)))
  | .inr j => 20 * c * (1 / q j - z j)

/-- The same as a function of the logarithmic coordinates. -/
noncomputable def h (X : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ :=
  rhs pr (fun j => exp (X (.inl j))) (fun j => exp (X (.inr j) / 20))

/-- The derivative of `h` where `ζ = z` and `P = q`, applied to `v`. -/
noncomputable def lin (z q : ι → ℝ) (v : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ
  | .inl j => m * ((v (.inl (pr j)) + v (.inr (pr j)) / 20) / (q (pr j) * z (pr j)) - v (.inl j) / z j)
  | .inr j => -c * (v (.inr j) / q j) - 20 * c * (z j * v (.inl j))

/-- Logarithmic coordinates. -/
noncomputable def logs (z q : ι → ℝ) : ι ⊕ ι → ℝ
  | .inl j => log (z j)
  | .inr j => 20 * log (q j)

/-- The range in which the certified curve lies. -/
structure InRange (z q : ι → ℝ) : Prop where
  z_ge : ∀ j, 8 / 100 ≤ z j
  z_le : ∀ j, z j ≤ 155 / 100
  q_ge : ∀ j, 92 / 100 ≤ q j
  q_le : ∀ j, q j ≤ 108 / 100

variable {pr} {z q : ι → ℝ}

theorem h_logs (hr : InRange z q) : h pr (logs z q) = rhs pr z q := by
  have h1 : (fun j => exp (logs z q (.inl j))) = z := funext fun j => exp_log (by linarith [hr.z_ge j])
  have h2 : (fun j => exp (logs z q (.inr j) / 20)) = q := funext fun j => by
    simp only [logs]; rw [mul_div_cancel_left₀ _ (by norm_num : (20 : ℝ) ≠ 0)]
    exact exp_log (by linarith [hr.q_ge j])
  unfold h; rw [h1, h2]

theorem exp_taylor {a b t : ℝ} (ha : |a| ≤ t) (hb : |b| ≤ t) (ht : t ≤ 1) :
    |exp a - exp b - (a - b)| ≤ 2 * t * |a - b| := by
  have h1 : ∀ x ∈ Icc (-t) t, HasDerivWithinAt (fun x => exp x - x) (exp x - 1) (Icc (-t) t) x :=
    fun x _ => ((hasDerivAt_exp x).sub (hasDerivAt_id x)).hasDerivWithinAt
  have h2 : ∀ x ∈ Icc (-t) t, ‖exp x - 1‖ ≤ 2 * t := fun x hx => by
    have hx' : |x| ≤ t := abs_le.2 hx
    exact (abs_exp_sub_one_le (hx'.trans ht)).trans (by linarith)
  have := (convex_Icc (-t) t).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 (abs_le.1 hb) (abs_le.1 ha)
  simp only [norm_eq_abs] at this
  convert this using 2; ring

/-- `exp (-x)` near `z = exp w`. -/
theorem inv_taylor {w x y t : ℝ} (hx : |x - w| ≤ t) (hy : |y - w| ≤ t) (ht : t ≤ 1) :
    |1 / exp x - 1 / exp y + (x - y) / exp w| ≤ 1 / exp w * (2 * t * |x - y|) := by
  have h1 := exp_taylor (a := w - x) (b := w - y) (abs_sub_comm x w ▸ hx) (abs_sub_comm y w ▸ hy) ht
  rw [show w - x - (w - y) = -(x - y) by ring, abs_neg] at h1
  have h2 : 1 / exp x - 1 / exp y + (x - y) / exp w =
      1 / exp w * (exp (w - x) - exp (w - y) - -(x - y)) := by
    rw [exp_sub, exp_sub]; field_simp; ring
  rw [h2, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem inv_bd {a b : ℝ} (hb : 0 < b) (h : b ≤ a) : 0 < 1 / a ∧ 1 / a ≤ 1 / b :=
  ⟨by have := hb.trans_le h; positivity, one_div_le_one_div_of_le hb h⟩

theorem InRange.inv (hr : InRange z q) (j : ι) : (0 < 1 / z j ∧ 1 / z j ≤ 125 / 10) ∧
    (0 < 1 / q j ∧ 1 / q j ≤ 109 / 100) ∧ (0 < 1 / (q j * z j) ∧ 1 / (q j * z j) ≤ 136 / 10) := by
  have h1 := inv_bd (by norm_num) (hr.z_ge j); have h2 := inv_bd (by norm_num) (hr.q_ge j)
  have h3 := inv_bd (b := 736 / 10000) (by norm_num)
    (show _ ≤ q j * z j by nlinarith [hr.z_ge j, hr.q_ge j])
  exact ⟨⟨h1.1, h1.2.trans (by norm_num)⟩, ⟨h2.1, h2.2.trans (by norm_num)⟩, h3.1, h3.2.trans (by norm_num)⟩

/-- **Error of the linearisation** for two points at distance at most `t` from the curve. -/
theorem taylor (hr : InRange z q) {X Y : ι ⊕ ι → ℝ} {t d : ℝ} (ht : t ≤ 1 / 2)
    (hX : ∀ i, |X i - logs z q i| ≤ t) (hY : ∀ i, |Y i - logs z q i| ≤ t) (hd : ∀ i, |X i - Y i| ≤ d)
    (i : ι ⊕ ι) : |h pr X i - h pr Y i - lin pr z q (fun i => X i - Y i) i| ≤ 12 * (t * d) := by
  have t0 : 0 ≤ t := (abs_nonneg _).trans (hX i)
  have d0 : 0 ≤ d := (abs_nonneg _).trans (hd i)
  have td : 0 ≤ t * d := mul_nonneg t0 d0
  rcases i with j | j
  · obtain ⟨⟨a1, a2⟩, -, -⟩ := hr.inv j
    obtain ⟨-, -, b1, b2⟩ := hr.inv (pr j)
    have hz : exp (log (z j)) = z j := exp_log (by linarith [hr.z_ge j])
    have hqz : exp (log (z (pr j)) + log (q (pr j))) = q (pr j) * z (pr j) := by
      rw [exp_add, exp_log (by linarith [hr.z_ge (pr j)]), exp_log (by linarith [hr.q_ge (pr j)]), mul_comm]
    have h1 := inv_taylor (hX (.inl j)) (hY (.inl j)) (by linarith)
    have e1 := abs_le.1 (hX (.inl (pr j))); have e2 := abs_le.1 (hX (.inr (pr j)))
    have e3 := abs_le.1 (hY (.inl (pr j))); have e4 := abs_le.1 (hY (.inr (pr j)))
    have e5 := abs_le.1 (hd (.inl (pr j))); have e6 := abs_le.1 (hd (.inr (pr j)))
    have h2 := inv_taylor (w := log (z (pr j)) + log (q (pr j))) (t := 105 / 100 * t)
      (x := X (.inl (pr j)) + X (.inr (pr j)) / 20) (y := Y (.inl (pr j)) + Y (.inr (pr j)) / 20)
      (by simp only [logs] at *; exact abs_le.2 ⟨by linarith, by linarith⟩)
      (by simp only [logs] at *; exact abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    simp only [logs] at h1
    rw [hz] at h1; rw [hqz] at h2
    have h3 : |X (.inl (pr j)) + X (.inr (pr j)) / 20 - (Y (.inl (pr j)) + Y (.inr (pr j)) / 20)| ≤ 105 / 100 * d :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : 1 / z j * (2 * t * |X (.inl j) - Y (.inl j)|) ≤ 125 / 10 * (2 * (t * d)) := by
      have : 2 * t * |X (.inl j) - Y (.inl j)| ≤ 2 * (t * d) := by
        rw [mul_assoc]; gcongr; exact hd _
      exact mul_le_mul a2 this (by positivity) (by norm_num)
    have h5 : 1 / (q (pr j) * z (pr j)) * (2 * (105 / 100 * t) *
        |X (.inl (pr j)) + X (.inr (pr j)) / 20 - (Y (.inl (pr j)) + Y (.inr (pr j)) / 20)|) ≤
        136 / 10 * (2205 / 1000 * (t * d)) := by
      refine mul_le_mul b2 ?_ (by positivity) (by norm_num)
      calc _ ≤ 2 * (105 / 100 * t) * (105 / 100 * d) := by gcongr
        _ = _ := by ring
    have h6 := abs_le.1 (h1.trans h4); have h7 := abs_le.1 (h2.trans h5)
    have h8 : h pr X (.inl j) - h pr Y (.inl j) - lin pr z q (fun i => X i - Y i) (.inl j) =
        m * ((1 / exp (X (.inl j)) - 1 / exp (Y (.inl j)) + (X (.inl j) - Y (.inl j)) / z j) -
          (1 / exp (X (.inl (pr j)) + X (.inr (pr j)) / 20) - 1 / exp (Y (.inl (pr j)) + Y (.inr (pr j)) / 20) +
            (X (.inl (pr j)) + X (.inr (pr j)) / 20 - (Y (.inl (pr j)) + Y (.inr (pr j)) / 20)) /
              (q (pr j) * z (pr j)))) := by
      simp only [h, rhs, lin, exp_add]; ring
    rw [h8]; unfold m; exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨-, ⟨a1, a2⟩, -⟩ := hr.inv j
    have hz : exp (log (z j)) = z j := exp_log (by linarith [hr.z_ge j])
    have hq : exp (log (q j)) = q j := exp_log (by linarith [hr.q_ge j])
    have e1 := abs_le.1 (hX (.inr j)); have e2 := abs_le.1 (hY (.inr j)); have e3 := abs_le.1 (hd (.inr j))
    have h1 := inv_taylor (w := log (q j)) (t := t) (x := X (.inr j) / 20) (y := Y (.inr j) / 20)
      (by simp only [logs] at *; exact abs_le.2 ⟨by linarith, by linarith⟩)
      (by simp only [logs] at *; exact abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
    have h2 := exp_taylor (hX (.inl j)) (hY (.inl j)) (by linarith)
    simp only [logs] at h2
    rw [hq] at h1
    have h3 : 1 / q j * (2 * t * |X (.inr j) / 20 - Y (.inr j) / 20|) ≤ 109 / 100 * (2 * (t * d)) := by
      refine mul_le_mul a2 ?_ (by positivity) (by norm_num)
      rw [mul_assoc]; gcongr; exact abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : 2 * t * |X (.inl j) - log (z j) - (Y (.inl j) - log (z j))| ≤ 2 * (t * d) := by
      rw [sub_sub_sub_cancel_right, mul_assoc]; gcongr; exact hd _
    have h5 := mul_bd (a := z j) (A := 155 / 100) (abs_le.2 ⟨by linarith [hr.z_ge j], hr.z_le j⟩) (h2.trans h4)
    have h6 := abs_le.1 (h1.trans h3)
    have h7 : h pr X (.inr j) - h pr Y (.inr j) - lin pr z q (fun i => X i - Y i) (.inr j) =
        20 * c * ((1 / exp (X (.inr j) / 20) - 1 / exp (Y (.inr j) / 20) + (X (.inr j) / 20 - Y (.inr j) / 20) / q j) -
          z j * (exp (X (.inl j) - log (z j)) - exp (Y (.inl j) - log (z j)) -
            (X (.inl j) - log (z j) - (Y (.inl j) - log (z j))))) := by
      have : z j ≠ 0 := by linarith [hr.z_ge j]
      simp only [h, rhs, lin, exp_sub, hz]; field_simp; ring
    rw [h7]; unfold c; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Size of the derivative of `h`. -/
theorem lin_le (hr : InRange z q) {v : ι ⊕ ι → ℝ} {d : ℝ} (hd : ∀ i, |v i| ≤ d) (i : ι ⊕ ι) :
    |lin pr z q v i| ≤ 54 / 10 * d := by
  have d0 : 0 ≤ d := (abs_nonneg _).trans (hd i)
  rcases i with j | j
  · obtain ⟨⟨a1, a2⟩, -, -⟩ := hr.inv j
    obtain ⟨-, -, b1, b2⟩ := hr.inv (pr j)
    have e1 := abs_le.1 (hd (.inl (pr j))); have e2 := abs_le.1 (hd (.inr (pr j)))
    have h1 := mul_bd (hd (.inl j)) (abs_le.2 ⟨by linarith, a2⟩)
    have h2 := mul_bd (a := v (.inl (pr j)) + v (.inr (pr j)) / 20) (A := 105 / 100 * d)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, b2⟩)
    rw [mul_one_div] at h1 h2
    simp only [lin]; unfold m; exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨-, ⟨a1, a2⟩, -⟩ := hr.inv j
    have h1 := mul_bd (hd (.inr j)) (abs_le.2 ⟨by linarith, a2⟩)
    have h2 := mul_bd (a := z j) (A := 155 / 100) (abs_le.2 ⟨by linarith [hr.z_ge j], hr.z_le j⟩) (hd (.inl j))
    rw [mul_one_div] at h1
    simp only [lin]; unfold c; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem lin_add (v w : ι ⊕ ι → ℝ) (i : ι ⊕ ι) :
    lin pr z q (fun k => v k + w k) i = lin pr z q v i + lin pr z q w i := by
  rcases i with j | j <;> simp only [lin] <;> ring

theorem lin_smul (a : ℝ) (v : ι ⊕ ι → ℝ) (i : ι ⊕ ι) :
    lin pr z q (fun k => a * v k) i = a * lin pr z q v i := by
  rcases i with j | j <;> simp only [lin] <;> ring

theorem lin_neg (v : ι ⊕ ι → ℝ) (i : ι ⊕ ι) : lin pr z q (fun k => -v k) i = -lin pr z q v i := by
  rcases i with j | j <;> simp only [lin] <;> ring

/-- A coordinate of largest size grows at most at the rate `8 / 5`. -/
theorem lin_max {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 2) (hr : InRange z q)
    (hg : ∀ j, τ * (m * (21 / 20 / (q (pr j) * z (pr j)) - 1 / z j)) ≤ 8 / 5) {v : ι ⊕ ι → ℝ} {d : ℝ}
    (hd : ∀ i, |v i| ≤ d) (i : ι ⊕ ι) (hi : v i = d) : τ * lin pr z q v i ≤ 8 / 5 * d := by
  have d0 : 0 ≤ d := (abs_nonneg _).trans (hd i)
  rcases i with j | j
  · obtain ⟨-, -, b1, b2⟩ := hr.inv (pr j)
    have e1 := abs_le.1 (hd (.inl (pr j))); have e2 := abs_le.1 (hd (.inr (pr j)))
    have h1 : lin pr z q v (.inl j) ≤ m * (21 / 20 / (q (pr j) * z (pr j)) - 1 / z j) * d := by
      have : (v (.inl (pr j)) + v (.inr (pr j)) / 20) * (1 / (q (pr j) * z (pr j))) ≤
          21 / 20 * d * (1 / (q (pr j) * z (pr j))) := mul_le_mul_of_nonneg_right (by linarith) b1.le
      have hm : 0 < m := by unfold m; norm_num
      have := mul_le_mul_of_nonneg_left this hm.le
      simp only [lin, hi]
      calc _ = m * ((v (.inl (pr j)) + v (.inr (pr j)) / 20) * (1 / (q (pr j) * z (pr j)))) - m * d / z j := by ring
        _ ≤ m * (21 / 20 * d * (1 / (q (pr j) * z (pr j)))) - m * d / z j := by linarith
        _ = _ := by ring
    calc _ ≤ τ * (m * (21 / 20 / (q (pr j) * z (pr j)) - 1 / z j) * d) := mul_le_mul_of_nonneg_left h1 hτ.le
      _ = τ * (m * (21 / 20 / (q (pr j) * z (pr j)) - 1 / z j)) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hg j) d0
  · obtain ⟨-, ⟨a1, a2⟩, -⟩ := hr.inv j
    have h1 : 0 ≤ d * (1 / q j) := by positivity
    have h2 := mul_bd (a := z j) (A := 155 / 100) (abs_le.2 ⟨by linarith [hr.z_ge j], hr.z_le j⟩) (hd (.inl j))
    have h3 : lin pr z q v (.inr j) ≤ 1 / 10 * d := by
      rw [mul_one_div] at h1; simp only [lin, hi]; unfold c; linarith
    nlinarith

theorem exp_le_five {s : ℝ} (hs : s ≤ 1) : exp (8 / 5 * s) ≤ 5 := by
  have h1 : exp (8 / 5) ^ 5 = exp 1 ^ 8 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
  have h2 : exp 1 ^ 8 ≤ (5 : ℝ) ^ 5 := by
    calc exp 1 ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 := by gcongr; exact exp_one_lt_d9.le
      _ ≤ _ := by norm_num
  have h3 : exp (8 / 5) ≤ 5 := by
    by_contra hc
    have := pow_lt_pow_left₀ (not_le.1 hc) (by norm_num) (n := 5) (by norm_num)
    linarith
  exact (exp_le_exp.2 (by linarith)).trans h3

/-- **Growth of a perturbation.** If `e' = τ lin e + β`, `|β| < g'` and `|e 0| ≤ g 0`, then `|e| ≤ 5 g`. -/
theorem growth [Finite ι] {T τ : ℝ} (hT : T ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 2) {z q : ℝ → ι → ℝ}
    (hr : ∀ s ∈ Ico 0 T, InRange (z s) (q s))
    (hg : ∀ s ∈ Ico 0 T, ∀ j, τ * (m * (21 / 20 / (q s (pr j) * z s (pr j)) - 1 / z s j)) ≤ 8 / 5)
    {e β : ι ⊕ ι → ℝ → ℝ} {g g' : ℝ → ℝ} (hec : ∀ i, ContinuousOn (e i) (Icc 0 T))
    (hed : ∀ i, ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (e i) (τ * lin pr (z s) (q s) (fun k => e k s) i + β i s) (Ici s) s)
    (hβ : ∀ i, ∀ s ∈ Ico 0 T, |β i s| < g' s) (hgd : ∀ s, HasDerivAt g (g' s) s)
    (hg0 : ∀ s ∈ Icc 0 T, 0 ≤ g s) (h0 : ∀ i, |e i 0| ≤ g 0) :
    ∀ s ∈ Icc 0 T, ∀ i, |e i s| ≤ 5 * g s := by
  have hE : ∀ s, HasDerivAt (fun s => exp (8 / 5 * s) * g s)
      (8 / 5 * (exp (8 / 5 * s) * g s) + exp (8 / 5 * s) * g' s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => 8 / 5 * s) (8 / 5) s := by simpa using (hasDerivAt_id s).const_mul (8 / 5 : ℝ)
    exact (h1.exp.mul (hgd s)).congr_deriv (by ring)
  have key := first_exit (T := T) hec (b := fun _ s => exp (8 / 5 * s) * g s)
    (fun _ s _ => (hE s).continuousAt.continuousWithinAt) hed (fun _ s _ => (hE s).hasDerivWithinAt)
    (by simpa using h0) ?_
  · intro s hs i
    exact (key s hs i).trans (mul_le_mul_of_nonneg_right (exp_le_five (hs.2.trans hT)) (hg0 s hs))
  · intro s hs hf i
    have hβ' := abs_lt.1 (hβ i s hs)
    have hpos : g' s ≤ exp (8 / 5 * s) * g' s :=
      le_mul_of_one_le_left (by linarith) (one_le_exp (by linarith [hs.1]))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · linarith [lin_max hτ hτ' (hr s hs) (hg s hs) hf i h]
    · have := lin_max hτ hτ' (hr s hs) (hg s hs) (v := fun k => -e k s) (fun k => (abs_neg _).trans_le (hf k)) i
        (by rw [h, neg_neg])
      rw [lin_neg] at this; linarith

end SIRS.Unified.Unordered.Counterexample
