module

public import SIRS.AgeStructure.Flow

@[expose] public section

/-!
# One stage of life

`Chain g w l φ a b s i r`: between the ages `a` and `b` the functions `s`, `i`, `r` solve the equations of the
susceptible, infected and immune shares, with an additional flow `φ` from `s` to `i`. The shares of a
cohort form a chain with `φ = 0`, and so does the difference of two cohorts under the same pressure. For
different pressures `φ` is the difference of the pressures times the susceptible.

In each stage of life of `levelRates` at most one of the three rates matters. The lemmas of this file say what
happens to `s`, `i` and `r` then. All of them come from `AEDeriv.decay`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- If `f'` is `-p * f` up to an error `c`, then `f` decays by the factor `exp (-∫ p)`, up to `c * (b - a)`. -/
theorem AEDeriv.decay {f f' p : ℝ → ℝ} {a b c m : ℝ} (H : AEDeriv f f' a b) (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (h0 : ∀ t ∈ Ioo a b, 0 ≤ p t) (hm : m ≤ ∫ t in a..b, p t)
    (hc : ∀ᵐ t, t ∈ Ioo a b → |f' t + p t * f t| ≤ c) (hc0 : 0 ≤ c) :
    |f b| ≤ Real.exp (-m) * |f a| + c * (b - a) := by
  set Q : ℝ → ℝ := fun t => ∫ τ in a..t, p τ with hQ
  have dQ : AEDeriv Q p a b := AEDeriv.integral hp hab
  have hQb : ∀ t ∈ Ioo a b, Q t ≤ Q b := fun t ht =>
    (dQ.mono ht.1.le ht.2.le le_rfl).le_of_nonneg ht.2.le (ae_of_all _ fun x hx => h0 x ⟨ht.1.trans hx.1, hx.2⟩)
  have hQa : Q a = 0 := by simp [hQ]
  have dF := H.mul (dQ.exp hab)
  set K := c * Real.exp (Q b) with hK
  have key : ∀ t ∈ Ioo a b, |f' t + p t * f t| ≤ c →
      |f' t * Real.exp (Q t) + f t * (Real.exp (Q t) * p t)| ≤ K := fun t ht h => by
    rw [show f' t * Real.exp (Q t) + f t * (Real.exp (Q t) * p t)
      = (f' t + p t * f t) * Real.exp (Q t) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul h (Real.exp_le_exp.2 (hQb t ht)) (Real.exp_pos _).le hc0
  have u1 := ((AEDeriv.id_mul K a b).sub dF).le_of_nonneg hab (by
    filter_upwards [hc] with t h ht
    exact sub_nonneg.2 (abs_le.1 (key t ht (h ht))).2)
  have u2 := ((AEDeriv.id_mul K a b).add dF).le_of_nonneg hab (by
    filter_upwards [hc] with t h ht
    linarith [(abs_le.1 (key t ht (h ht))).1])
  simp only [hQa, Real.exp_zero, mul_one] at u1 u2
  have u3 : |f b * Real.exp (Q b)| ≤ |f a| + K * (b - a) := by
    rw [abs_le]; constructor <;> nlinarith [le_abs_self (f a), neg_abs_le (f a)]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at u3
  have e1 : Real.exp (-Q b) * Real.exp (Q b) = 1 := by rw [← Real.exp_add]; simp
  have u4 := mul_le_mul_of_nonneg_left u3 (Real.exp_pos (-Q b)).le
  have e2 : Real.exp (-Q b) * (|f b| * Real.exp (Q b)) = |f b| := by linear_combination |f b| * e1
  have e3 : Real.exp (-Q b) * (|f a| + K * (b - a)) = Real.exp (-Q b) * |f a| + c * (b - a) := by
    rw [hK]; linear_combination (c * (b - a)) * e1
  rw [e2, e3] at u4
  have u5 : Real.exp (-Q b) ≤ Real.exp (-m) := Real.exp_le_exp.2 (neg_le_neg hm)
  linarith [mul_le_mul_of_nonneg_right u5 (abs_nonneg (f a))]

/-- If `f' = -p * f`, then `f` decays exactly by the factor `exp (-∫ p)`. -/
theorem AEDeriv.decay_eq {f f' p : ℝ → ℝ} {a b : ℝ} (H : AEDeriv f f' a b) (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (hc : ∀ᵐ t, t ∈ Ioo a b → f' t = -(p t * f t)) :
    f b = f a * Real.exp (-∫ t in a..b, p t) := by
  have dQ : AEDeriv (fun t => ∫ τ in a..t, p τ) p a b := AEDeriv.integral hp hab
  have h1 := (H.mul (dQ.exp hab)).eq_of_zero hab (by
    filter_upwards [hc] with t h ht
    rw [h ht]; ring)
  simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at h1
  rw [← h1, mul_assoc, ← Real.exp_add]; simp

theorem integral_ge {p : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hp : IntervalIntegrable p volume a b)
    (h : ∀ t ∈ Ioo a b, m ≤ p t) : m * (b - a) ≤ ∫ t in a..b, p t := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab (intervalIntegrable_const (c := m)) hp h
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this

theorem integral_le {p : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hp : IntervalIntegrable p volume a b)
    (h : ∀ t ∈ Ioo a b, p t ≤ m) : ∫ t in a..b, p t ≤ m * (b - a) := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hab hp (intervalIntegrable_const (c := m)) h
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] at this

/-- `|exp (-x) - exp (-y)| ≤ exp (-L) * |x - y|` for `x, y ≥ L`. -/
theorem exp_diff_le {L x y : ℝ} (hx : L ≤ x) (hy : L ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ Real.exp (-L) * |x - y| := by
  have key : ∀ {x y : ℝ}, L ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ Real.exp (-L) * |x - y| := by
    intro x y hx hxy
    have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by rw [← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp (-(y - x))
    have h3 : Real.exp (-x) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)
    have h4 := Real.exp_pos (-x)
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))), abs_sub_comm x y,
      abs_of_nonneg (by linarith), h1]
    nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ y - x)]
  rcases le_total x y with h | h
  · exact key hx h
  · rw [abs_sub_comm, abs_sub_comm x y]; exact key hy h

/-- The equations of the shares with an additional flow `φ` from `s` to `i`. -/
structure Chain (g w l φ : ℝ → ℝ) (a b : ℝ) (s i r : ℝ → ℝ) : Prop where
  ds : AEDeriv s (fun t => -(l t * s t) + w t * r t - φ t) a b
  di : AEDeriv i (fun t => l t * s t - g t * i t + φ t) a b
  dr : AEDeriv r (fun t => g t * i t - w t * r t) a b

/-- The shares of a cohort. -/
theorem Sys.chain {g w l : ℝ → ℝ} {T : ℝ} {i r : ℝ → ℝ} (h : Cohort g w l T i r) :
    Chain g w l (fun _ => 0) 0 T (fun t => 1 - i t - r t) i r :=
  ⟨h.ds.congr_deriv fun t => by ring, h.dx.congr_deriv fun t => by ring, h.dy⟩

namespace Chain

variable {g w l l' φ : ℝ → ℝ} {a b c d : ℝ} {s i r s' i' r' : ℝ → ℝ}

theorem mono (H : Chain g w l φ a b s i r) (h1 : a ≤ c) (h2 : c ≤ d) (h3 : d ≤ b) :
    Chain g w l φ c d s i r :=
  ⟨H.ds.mono h1 h2 h3, H.di.mono h1 h2 h3, H.dr.mono h1 h2 h3⟩

/-- The difference of two chains without additional flow. -/
theorem sub (H : Chain g w l (fun _ => 0) a b s i r) (H' : Chain g w l' (fun _ => 0) a b s' i' r') :
    Chain g w l' (fun t => (l' t - l t) * s t) a b (fun t => s' t - s t) (fun t => i' t - i t)
      (fun t => r' t - r t) :=
  ⟨(H'.ds.sub H.ds).congr_deriv fun t => by ring, (H'.di.sub H.di).congr_deriv fun t => by ring,
    (H'.dr.sub H.dr).congr_deriv fun t => by ring⟩

theorem congr_flow {ψ : ℝ → ℝ} (H : Chain g w l φ a b s i r) (e : ∀ t ∈ Ioo a b, φ t = ψ t) :
    Chain g w l ψ a b s i r :=
  ⟨H.ds.congr' (ae_of_all _ fun t ht => by rw [e t ht]), H.di.congr' (ae_of_all _ fun t ht => by rw [e t ht]),
    H.dr⟩

theorem congr_pressure (H : Chain g w l φ a b s i r) (e : ∀ t ∈ Ioo a b, l t = l' t) :
    Chain g w l' φ a b s i r :=
  ⟨H.ds.congr' (ae_of_all _ fun t ht => by rw [e t ht]), H.di.congr' (ae_of_all _ fun t ht => by rw [e t ht]),
    H.dr⟩

theorem sum_eq (H : Chain g w l φ a b s i r) (hab : a ≤ b) : s b + i b + r b = s a + i a + r a :=
  ((H.ds.add H.di).add H.dr).eq_of_zero hab (ae_of_all _ fun t _ => by ring)

variable {K : ℝ}

/-! ### Without loss of immunity -/

/-- The susceptible decay exactly. -/
theorem s_eq (H : Chain g w l (fun _ => 0) a b s i r) (hab : a ≤ b) (hl : IntervalIntegrable l volume a b)
    (hw : ∀ t ∈ Ioo a b, w t = 0) : s b = s a * Real.exp (-∫ t in a..b, l t) :=
  H.ds.decay_eq hab hl (ae_of_all _ fun t ht => by rw [hw t ht]; ring)

theorem s_le (H : Chain g w l φ a b s i r) (hab : a ≤ b) (hl : IntervalIntegrable l volume a b)
    (hl0 : ∀ t ∈ Ioo a b, 0 ≤ l t) (hw : ∀ t ∈ Ioo a b, w t = 0) (hc : ∀ t ∈ Ioo a b, |φ t| ≤ K)
    (hK : 0 ≤ K) : |s b| ≤ |s a| + K * (b - a) := by
  have := H.ds.decay hab hl hl0 (m := 0) (c := K) (by simpa using integral_ge hab hl hl0)
    (ae_of_all _ fun t ht => by
      rw [hw t ht, show -(l t * s t) + 0 * r t - φ t + l t * s t = -φ t by ring, abs_neg]; exact hc t ht) hK
  simpa using this

/-- Neither recovery nor loss of immunity. -/
theorem r_eq (H : Chain g w l φ a b s i r) (hab : a ≤ b) (hg : ∀ t ∈ Ioo a b, g t = 0)
    (hw : ∀ t ∈ Ioo a b, w t = 0) : r b = r a :=
  H.dr.eq_of_zero hab (ae_of_all _ fun t ht => by rw [hw t ht, hg t ht]; ring)

/-- Recovery at rate `8`, with a small pressure. -/
theorem i_recover (H : Chain g w l φ a b s i r) (hab : a ≤ b) (hg : ∀ t ∈ Ioo a b, g t = 8)
    (hc : ∀ t ∈ Ioo a b, |l t * s t + φ t| ≤ K) (hK : 0 ≤ K) :
    |i b| ≤ Real.exp (-(8 * (b - a))) * |i a| + K * (b - a) :=
  H.di.decay (p := fun _ => 8) hab intervalIntegrable_const (fun _ _ => by norm_num)
    (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]) (ae_of_all _ fun t ht => by
      rw [hg t ht, show l t * s t - 8 * i t + φ t + 8 * i t = l t * s t + φ t by ring]; exact hc t ht) hK

/-- Loss of immunity at rate `8`. -/
theorem r_wane (H : Chain g w l φ a b s i r) (hab : a ≤ b) (hg : ∀ t ∈ Ioo a b, g t = 0)
    (hw : ∀ t ∈ Ioo a b, w t = 8) : |r b| ≤ Real.exp (-(8 * (b - a))) * |r a| := by
  have := H.dr.decay (p := fun _ => 8) (c := 0) hab intervalIntegrable_const (fun _ _ => by norm_num)
    (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]) (ae_of_all _ fun t ht => by
      rw [hg t ht, hw t ht, show 0 * i t - 8 * r t + 8 * r t = 0 by ring, abs_zero]) le_rfl
  simpa using this

/-- The infected change little without recovery and with a small pressure. -/
theorem i_hold (H : Chain g w l φ a b s i r) (hab : a ≤ b) (hg : ∀ t ∈ Ioo a b, g t = 0)
    (hc : ∀ t ∈ Ioo a b, |l t * s t + φ t| ≤ K) (hK : 0 ≤ K) : |i b - i a| ≤ K * (b - a) := by
  have := (H.di.sub (AEDeriv.const (i a) a b)).decay (p := fun _ => 0) (c := K) (m := 0) hab
    intervalIntegrable_const (fun _ _ => le_rfl) (by simp) (ae_of_all _ fun t ht => by
      rw [hg t ht, show l t * s t - 0 * i t + φ t - 0 + 0 * (i t - i a) = l t * s t + φ t by ring]
      exact hc t ht) hK
  simpa using this

/-! ### A bound for the difference of two cohorts under the same pressure -/

/-- If `s + i + r = 0` and the three functions are between `-ε` and `ε` at first, they remain so. -/
theorem abs_le (H : Chain g w l (fun _ => 0) a b s i r) (hab : a ≤ b) {C ε : ℝ} (hg : Rate C g) (hw : Rate C w)
    (hl : ∀ t ∈ Ioo a b, 0 ≤ l t ∧ l t ≤ C) (h0 : s a + i a + r a = 0) (hs : |s a| ≤ ε) (hi : |i a| ≤ ε)
    (hr : |r a| ≤ ε) : |s b| ≤ ε ∧ |i b| ≤ ε ∧ |r b| ≤ ε := by
  have hsum : ∀ t ∈ Icc a b, s t + i t + r t = 0 := fun t ht => by
    rw [(H.mono le_rfl ht.1 ht.2).sum_eq ht.1, h0]
  -- the squares of the violations
  have up : ∀ {f f' : ℝ → ℝ}, AEDeriv f f' a b → AEDeriv (fun t => min (ε - f t) 0 ^ 2)
      (fun t => 2 * min (ε - f t) 0 * -f' t) a b := fun hf =>
    (((AEDeriv.const ε a b).sub hf).min_sq hab).congr_deriv fun t => by ring
  have lo : ∀ {f f' : ℝ → ℝ}, AEDeriv f f' a b → AEDeriv (fun t => min (ε + f t) 0 ^ 2)
      (fun t => 2 * min (ε + f t) 0 * f' t) a b := fun hf =>
    (((AEDeriv.const ε a b).add hf).min_sq hab).congr_deriv fun t => by ring
  have z : ∀ x : ℝ, |x| ≤ ε → min (ε - x) 0 = 0 ∧ min (ε + x) 0 = 0 := fun x hx =>
    ⟨min_eq_right (by linarith [le_abs_self x]), min_eq_right (by linarith [neg_abs_le x])⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans hs
  -- one transfer at rate `k` from `u` to `v`; `z` is the third function
  have tr : ∀ k u v z : ℝ, 0 ≤ k → k ≤ C → u + v + z = 0 →
      2 * min (ε - u) 0 * (k * u) + 2 * min (ε + u) 0 * -(k * u) + 2 * min (ε - v) 0 * -(k * u)
        + 2 * min (ε + v) 0 * (k * u) ≤
        C * (min (ε - v) 0 ^ 2 + min (ε + v) 0 ^ 2 + min (ε - z) 0 ^ 2 + min (ε + z) 0 ^ 2) := by
    intro k u v z hk hkC hz
    have a1 : min (ε - u) 0 * u ≤ 0 := by
      rcases le_total (ε - u) 0 with h | h
      · rw [min_eq_left h]; exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
      · rw [min_eq_right h, zero_mul]
    have a2 : 0 ≤ min (ε + u) 0 * u := by
      rcases le_total (ε + u) 0 with h | h
      · rw [min_eq_left h]; exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
      · rw [min_eq_right h, zero_mul]
    have a3 : -(2 * (min (ε - v) 0 * u)) ≤ min (ε - v) 0 ^ 2 + min (ε + z) 0 ^ 2 := by
      rcases le_total (ε - v) 0 with h | h
      · rw [min_eq_left h]
        have h1 : u ≤ -min (ε + z) 0 := by linarith [min_le_left (ε + z) 0]
        nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 h1), sq_nonneg (ε - v - min (ε + z) 0)]
      · rw [min_eq_right h]; nlinarith [sq_nonneg (min (ε + z) 0)]
    have a4 : 2 * (min (ε + v) 0 * u) ≤ min (ε + v) 0 ^ 2 + min (ε - z) 0 ^ 2 := by
      rcases le_total (ε + v) 0 with h | h
      · rw [min_eq_left h]
        have h1 : min (ε - z) 0 ≤ u := by linarith [min_le_left (ε - z) 0]
        nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 h1), sq_nonneg (ε + v - min (ε - z) 0)]
      · rw [min_eq_right h]; nlinarith [sq_nonneg (min (ε - z) 0)]
    have a5 := mul_nonneg hk (neg_nonneg.2 a1)
    have a6 := mul_nonneg hk a2
    have a7 := mul_le_mul_of_nonneg_left (add_le_add a3 a4) hk
    have a8 := mul_le_mul_of_nonneg_right hkC (by positivity :
      0 ≤ min (ε - v) 0 ^ 2 + min (ε + v) 0 ^ 2 + min (ε - z) 0 ^ 2 + min (ε + z) 0 ^ 2)
    nlinarith
  have hF := ((((((up H.ds).add (lo H.ds)).add (up H.di)).add (lo H.di)).add (up H.dr)).add
    (lo H.dr)).const_mul (-1)
  have := hF.nonneg_of_nonneg hab (K := -(2 * C)) (ae_of_all _ fun t ht => by
      have e := hsum t (Ioo_subset_Icc_self ht)
      have t1 := tr (l t) (s t) (i t) (r t) (hl t ht).1 (hl t ht).2 e
      have t2 := tr (g t) (i t) (r t) (s t) (hg.nonneg t) (hg.le t) (by linarith)
      have t3 := tr (w t) (r t) (s t) (i t) (hw.nonneg t) (hw.le t) (by linarith)
      linarith) (by simp [z _ hs, z _ hi, z _ hr])
  have q : ∀ x : ℝ, min (ε - x) 0 ^ 2 ≤ 0 → min (ε + x) 0 ^ 2 ≤ 0 → |x| ≤ ε := fun x h1 h2 => by
    have k : ∀ y : ℝ, min y 0 ^ 2 ≤ 0 → 0 ≤ y := fun y hy =>
      min_eq_right_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hy (sq_nonneg _)))
    exact _root_.abs_le.2 ⟨by linarith [k _ h2], by linarith [k _ h1]⟩
  have n := fun x : ℝ => sq_nonneg (min x 0)
  have n1 := n (ε - s b)
  have n2 := n (ε + s b)
  have n3 := n (ε - i b)
  have n4 := n (ε + i b)
  have n5 := n (ε - r b)
  have n6 := n (ε + r b)
  exact ⟨q _ (by linarith) (by linarith), q _ (by linarith) (by linarith), q _ (by linarith) (by linarith)⟩

end Chain

end SIRS.AgeStructure
