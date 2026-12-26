module

public import SIRS.AgeStructure.Compare

@[expose] public section

/-!
# Twice the pressure, more than twice the infected

Two cohorts with the same constant rates `g = c * w`, `c > 2`, live under the pressures `b` and `2 * b`.
`exists_stages` gives a pressure `b` with three steps after which the second cohort has more than twice as many
infected as the first: `1` up to the age `a₁`, then a large value `L` up to the age `a₂`, then a small value `ε`
for a long time.

Let `s`, `i`, `r` be the shares of the first cohort, `p` the loss of susceptible people by doubling the
pressure, `ρ` the gain of immune people, `D = 2 * i - i'` and `E = w * ρ - g * p`. Then

* `ρ' = -g * ρ - E`,
* `E' = -(2 * b + w) * E + b * (2 * w * ρ - g * s)`,
* `D' = 2 * b * p - g * D`.

After the first step `ρ > 0`. During the second step `s` becomes small, and so `E > 0` at some age. During the
third step `p` becomes negative and shrinks like `exp (-w * t)`, and `D`, which without new infections would
shrink like `exp (-g * t)`, is pushed down by about `ε * exp (-w * t)`. As `ε` may be as large as a multiple of
`exp (-w * t)`, this wins if `g > 2 * w`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- The integrating factor `exp (K * (t - a₀))`. -/
theorem AEDeriv.expd (K a₀ a b : ℝ) (hab : a ≤ b) : AEDeriv (fun t => Real.exp (K * (t - a₀)))
    (fun t => K * Real.exp (K * (t - a₀))) a b := by
  have h1 := ((AEDeriv.id_mul K a b).add (AEDeriv.const (-(K * a₀)) a b)).exp hab
  have e : (fun t => Real.exp (K * t + -(K * a₀))) = fun t => Real.exp (K * (t - a₀)) := by
    funext t; congr 1; ring
  rw [e] at h1
  exact h1.congr_deriv fun t => by rw [show K * t + -(K * a₀) = K * (t - a₀) by ring]; ring

/-- A lower bound for a function with `f' + K * f ≥ G' * exp (-K * (t - a₀))`. -/
theorem AEDeriv.grow {f f' G G' : ℝ → ℝ} {a b : ℝ} (H : AEDeriv f f' a b) (hG : AEDeriv G G' a b) (hab : a ≤ b)
    (K a₀ : ℝ) (h : ∀ᵐ t, t ∈ Ioo a b → G' t ≤ (f' t + K * f t) * Real.exp (K * (t - a₀))) :
    f a * Real.exp (K * (a - a₀)) + (G b - G a) ≤ f b * Real.exp (K * (b - a₀)) := by
  have := ((H.mul (AEDeriv.expd K a₀ a b hab)).sub hG).le_of_nonneg hab (by
    filter_upwards [h] with t h1 ht
    have := h1 ht
    nlinarith)
  linarith

/-- Two cohorts with constant rates under the pressures `b` and `2 * b`. -/
structure Pair (C g w : ℝ) (b : ℝ → ℝ) (T : ℝ) (i r i' r' : ℝ → ℝ) : Prop where
  g_nonneg : 0 ≤ g
  g_le : g ≤ C
  w_nonneg : 0 ≤ w
  w_le : w ≤ C
  hb : Rate C fun t => 2 * b t
  one : Cohort (fun _ => g) (fun _ => w) b T i r
  two : Cohort (fun _ => g) (fun _ => w) (fun t => 2 * b t) T i' r'

namespace Pair

variable {C g w T : ℝ} {b b' i r i' r' j q j' q' : ℝ → ℝ}

theorem rg (P : Pair C g w b T i r i' r') : Rate C fun _ => g :=
  ⟨measurable_const, fun _ => P.g_nonneg, fun _ => P.g_le⟩

theorem rw' (P : Pair C g w b T i r i' r') : Rate C fun _ => w :=
  ⟨measurable_const, fun _ => P.w_nonneg, fun _ => P.w_le⟩

theorem b_nonneg (P : Pair C g w b T i r i' r') (t : ℝ) : 0 ≤ b t := by linarith [P.hb.nonneg t]

theorem rb (P : Pair C g w b T i r i' r') : Rate C b :=
  ⟨by simpa using P.hb.measurable.const_mul (1 / 2), P.b_nonneg, fun t => by
    linarith [P.hb.le t, P.b_nonneg t]⟩

theorem mono (P : Pair C g w b T i r i' r') {a : ℝ} (ha : a ∈ Icc 0 T) : Pair C g w b a i r i' r' :=
  ⟨P.g_nonneg, P.g_le, P.w_nonneg, P.w_le, P.hb, P.one.mono ha, P.two.mono ha⟩

theorem exists_pair (hT : 0 ≤ T) (hg : 0 ≤ g) (hg' : g ≤ C) (hw : 0 ≤ w) (hw' : w ≤ C)
    (hb : Rate C fun t => 2 * b t) : ∃ i r i' r', Pair C g w b T i r i' r' := by
  have rg : Rate C fun _ => g := ⟨measurable_const, fun _ => hg, fun _ => hg'⟩
  have rw' : Rate C fun _ => w := ⟨measurable_const, fun _ => hw, fun _ => hw'⟩
  have hb0 : ∀ t, 0 ≤ b t := fun t => by linarith [hb.nonneg t]
  have rb : Rate C b := ⟨by simpa using hb.measurable.const_mul (1 / 2), hb0, fun t => by
    linarith [hb.le t, hb0 t]⟩
  obtain ⟨i, r, h⟩ := exists_cohort hT rg rw' rb
  obtain ⟨i', r', h'⟩ := exists_cohort hT rg rw' hb
  exact ⟨i, r, i', r', hg, hg', hw, hw', hb, h, h'⟩

/-- The shares only depend on the pressure. -/
theorem unique {C' : ℝ} (P : Pair C g w b T i r i' r') (Q : Pair C' g w b' T j q j' q')
    (e : ∀ t ∈ Ioo 0 T, b' t = b t) {a : ℝ} (ha : a ∈ Icc 0 T) :
    j a = i a ∧ q a = r a ∧ j' a = i' a ∧ q' a = r' a := by
  have up : ∀ {f : ℝ → ℝ}, Rate C f → Rate (max C C') f := fun h =>
    ⟨h.measurable, h.nonneg, fun t => (h.le t).trans (le_max_left _ _)⟩
  have up' : ∀ {f : ℝ → ℝ}, Rate C' f → Rate (max C C') f := fun h =>
    ⟨h.measurable, h.nonneg, fun t => (h.le t).trans (le_max_right _ _)⟩
  obtain ⟨h1, h2⟩ := P.one.unique Q.one (up P.rg) (up P.rw') (up P.rb) (up' Q.rb)
    (ae_of_all _ fun t ht => e t ht) ha
  obtain ⟨h3, h4⟩ := P.two.unique Q.two (up P.rg) (up P.rw') (up P.hb) (up' Q.hb)
    (ae_of_all _ fun t ht => by simp only [e t ht]) ha
  exact ⟨h1, h2, h3, h4⟩

/-- Everything lies between `0` and `1`. -/
theorem shares (P : Pair C g w b T i r i' r') {a : ℝ} (ha : a ∈ Icc 0 T) :
    (0 ≤ i a ∧ 0 ≤ r a ∧ 0 ≤ 1 - i a - r a) ∧ 0 ≤ i' a ∧ 0 ≤ r' a ∧ 0 ≤ 1 - i' a - r' a :=
  ⟨P.one.shares_nonneg P.rg P.rw' P.rb ha, P.two.shares_nonneg P.rg P.rw' P.hb ha⟩

/-- The susceptible. -/
theorem ds (P : Pair C g w b T i r i' r') : AEDeriv (fun t => 1 - i t - r t)
    (fun t => -b t * (1 - i t - r t) + w * r t) 0 T :=
  P.one.ds.congr_deriv fun t => by ring

/-- The loss `p` of susceptible people. -/
theorem dp (P : Pair C g w b T i r i' r') : AEDeriv (fun t => i' t + r' t - i t - r t)
    (fun t => b t * ((1 - i t - r t) - 2 * (i' t + r' t - i t - r t)) - w * (r' t - r t)) 0 T :=
  (((P.two.dx.add P.two.dy).sub P.one.dx).sub P.one.dy).congr_deriv fun t => by ring

/-- The gain `ρ` of immune people. -/
theorem dρ (P : Pair C g w b T i r i' r') : AEDeriv (fun t => r' t - r t)
    (fun t => g * ((i' t + r' t - i t - r t) - (r' t - r t)) - w * (r' t - r t)) 0 T :=
  (P.two.dy.sub P.one.dy).congr_deriv fun t => by ring

/-- `D = 2 * i - i'`. -/
theorem dD (P : Pair C g w b T i r i' r') : AEDeriv (fun t => 2 * i t - i' t)
    (fun t => 2 * b t * (i' t + r' t - i t - r t) - g * (2 * i t - i' t)) 0 T :=
  ((P.one.dx.const_mul 2).sub P.two.dx).congr_deriv fun t => by ring

/-- `E = w * ρ - g * p`. -/
theorem dE (P : Pair C g w b T i r i' r') :
    AEDeriv (fun t => w * (r' t - r t) - g * (i' t + r' t - i t - r t))
    (fun t => -w * (w * (r' t - r t) - g * (i' t + r' t - i t - r t))
      + g * b t * (2 * (i' t + r' t - i t - r t) - (1 - i t - r t))) 0 T :=
  ((P.dρ.const_mul w).sub (P.dp.const_mul g)).congr_deriv fun t => by ring

end Pair

/-! ### The first step -/

/-- Under the pressure `1` there are at first more immune people in the second cohort. -/
theorem stage_one {C g w : ℝ} (hg : 0 < g) {i r i' r' : ℝ → ℝ} (P : Pair C g w (fun _ => 1) 1 i r i' r') :
    ∃ a₁ ∈ Ioc (0 : ℝ) 1, 0 < r' a₁ - r a₁ := by
  have c1 := P.one.dx.continuousOn zero_le_one
  have c2 := P.one.dy.continuousOn zero_le_one
  have c3 := P.two.dx.continuousOn zero_le_one
  have c4 := P.two.dy.continuousOn zero_le_one
  have hc : ContinuousWithinAt (fun t => 1 * ((1 - i t - r t) - 2 * (i' t + r' t - i t - r t))
      - w * (r' t - r t)) (Icc 0 1) 0 :=
    ContinuousOn.continuousWithinAt (by fun_prop) (left_mem_Icc.2 zero_le_one)
  have h1 : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), 1 / 2 < 1 * ((1 - i t - r t) - 2 * (i' t + r' t - i t - r t))
      - w * (r' t - r t) := by
    refine hc.eventually (lt_mem_nhds ?_)
    simp only [P.one.x_zero, P.one.y_zero, P.two.x_zero, P.two.y_zero]; norm_num
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set a := min (η / 2) 1 with ha
  have ha0 : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have hd : ∀ t ∈ Icc 0 a, 1 / 2 < 1 * ((1 - i t - r t) - 2 * (i' t + r' t - i t - r t))
      - w * (r' t - r t) := fun t ht => hsub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [ht.2, min_le_left (η / 2) 1], ht.1, ht.2.trans ha1⟩
  -- `p` is at least `t / 2`
  have hp : ∀ t ∈ Icc 0 a, t / 2 ≤ i' t + r' t - i t - r t := fun t ht => by
    have := ((P.dp.mono le_rfl ht.1 (ht.2.trans ha1)).sub (AEDeriv.id_mul (1 / 2) 0 t)).le_of_nonneg ht.1
      (ae_of_all _ fun x hx => by linarith [hd x ⟨hx.1.le, hx.2.le.trans ht.2⟩])
    simp only [P.one.x_zero, P.one.y_zero, P.two.x_zero, P.two.y_zero] at this
    linarith
  refine ⟨a, ⟨ha0, ha1⟩, ?_⟩
  have hG : AEDeriv (fun t => g / 4 * (t * t)) (fun t => g / 2 * t) 0 a := by
    have h2 := AEDeriv.id_mul 1 0 a
    simp only [one_mul] at h2
    exact ((h2.mul h2).const_mul (g / 4)).congr_deriv fun t => by ring
  have h3 := (P.dρ.mono le_rfl ha0.le ha1).grow hG ha0.le (g + w) 0 (ae_of_all _ fun t ht => by
    have h4 := hp t ⟨ht.1.le, ht.2.le⟩
    have h5 : 1 ≤ Real.exp ((g + w) * (t - 0)) :=
      Real.one_le_exp (mul_nonneg (add_nonneg P.g_nonneg P.w_nonneg) (by linarith [ht.1]))
    have h6 : 0 ≤ g / 2 * t := mul_nonneg (by linarith) ht.1.le
    have h7 : g / 2 * t ≤ g * (i' t + r' t - i t - r t) := by nlinarith
    calc g / 2 * t ≤ g * (i' t + r' t - i t - r t) * 1 := by linarith
      _ ≤ g * (i' t + r' t - i t - r t) * Real.exp ((g + w) * (t - 0)) :=
          mul_le_mul_of_nonneg_left h5 (h6.trans h7)
      _ = _ := by ring)
  simp only [P.one.y_zero, P.two.y_zero, sub_self, zero_mul, zero_add, mul_zero, sub_zero] at h3
  exact pos_of_mul_pos_left ((by positivity : 0 < g / 4 * (a * a)).trans_le h3) (Real.exp_pos _).le

/-! ### The second step -/

/-- A large pressure `L` makes `E` positive at some age. -/
theorem stage_two {C g w L a₁ ρ₁ : ℝ} (hw : 0 < w) (hg : 0 < g) (h1 : 0 < a₁) (hρ : 0 < ρ₁)
    (hL : 1 ≤ L) (hL1 : g * (w + 2) ≤ w * (ρ₁ * Real.exp (-g)) * L)
    (hL2 : 2 * (w + g) < w * (ρ₁ * Real.exp (-g)) * L) {b i r i' r' : ℝ → ℝ}
    (P : Pair C g w b (a₁ + 1) i r i' r') (hb : ∀ t ∈ Ioo a₁ (a₁ + 1), b t = L)
    (hr : r' a₁ - r a₁ = ρ₁) :
    ∃ a₂ ∈ Ioc a₁ (a₁ + 1), 0 < w * (r' a₂ - r a₂) - g * (i' a₂ + r' a₂ - i a₂ - r a₂) := by
  by_contra hcon
  push Not at hcon
  set ρs := ρ₁ * Real.exp (-g) with hρs
  have hL0 : 0 < L := by linarith
  -- `ρ` stays large
  have hlarge : ∀ t ∈ Icc a₁ (a₁ + 1), ρs ≤ r' t - r t := fun t ht => by
    have h2 := (P.dρ.mono h1.le ht.1 ht.2).grow (AEDeriv.const 0 a₁ t) ht.1 g a₁ (ae_of_all _ fun x hx => by
      have := hcon x ⟨hx.1, hx.2.le.trans ht.2⟩
      refine mul_nonneg ?_ (Real.exp_pos _).le
      linarith)
    simp only [hr, sub_self, mul_zero, Real.exp_zero, mul_one, add_zero] at h2
    have h3 : Real.exp (g * (t - a₁)) ≤ Real.exp g := Real.exp_le_exp.2 (by nlinarith [ht.2])
    have h4 : 0 < r' t - r t := pos_of_mul_pos_left (hρ.trans_le h2) (Real.exp_pos _).le
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h3 h4.le)
    rw [hρs, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h5
  -- the susceptible become few
  have hfew : ∀ t ∈ Icc (a₁ + 1 / 2) (a₁ + 1), L * (1 - i t - r t) ≤ w + 2 := fun t ht => by
    have h0 : a₁ ≤ t := by linarith [ht.1]
    have hG : AEDeriv (fun x => w / L * Real.exp (L * (x - a₁))) (fun x => w * Real.exp (L * (x - a₁))) a₁ t :=
      ((AEDeriv.expd L a₁ a₁ t h0).const_mul (w / L)).congr_deriv fun x => by field_simp
    have h2 := ((P.ds.mono h1.le h0 ht.2).const_mul (-1)).grow (hG.const_mul (-1)) h0 L a₁
      (ae_of_all _ fun x hx => by
        have h3 := (P.shares ⟨h1.le.trans hx.1.le, hx.2.le.trans ht.2⟩).1
        have h4 : w * r x ≤ w := mul_le_of_le_one_right hw.le (by linarith)
        rw [hb x ⟨hx.1, hx.2.trans_le ht.2⟩]
        nlinarith [mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * (x - a₁))).le])
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h2
    have h3 := (P.shares ⟨h1.le, by linarith⟩).1
    have h4 : 0 ≤ w / L := by positivity
    have h5 : L / 2 + 1 ≤ Real.exp (L * (t - a₁)) :=
      (Real.add_one_le_exp (L / 2)).trans (Real.exp_le_exp.2 (by nlinarith [ht.1]))
    have h6 : (1 - i t - r t - w / L) * Real.exp (L * (t - a₁)) ≤ 1 := by nlinarith
    have h7 : 1 - i t - r t - w / L ≤ 2 / L := by
      rw [le_div_iff₀ hL0]
      by_contra h8
      push Not at h8
      have h9 : 0 < 1 - i t - r t - w / L := pos_of_mul_pos_left (by linarith) hL0.le
      nlinarith [mul_le_mul_of_nonneg_left h5 h9.le]
    have h8 : L * (1 - i t - r t - w / L) ≤ L * (2 / L) := mul_le_mul_of_nonneg_left h7 hL0.le
    have h9 : L * (w / L) = w := by field_simp
    have h10 : L * (2 / L) = 2 := by field_simp
    nlinarith
  -- so `E` grows fast
  have hρs0 : 0 < ρs := mul_pos hρ (Real.exp_pos _)
  have hhalf : a₁ + 1 / 2 ≤ a₁ + 1 := by linarith
  have h2 := ((P.dE.mono (by linarith) hhalf le_rfl).sub (AEDeriv.id_mul (w * ρs * L) _ _)).le_of_nonneg hhalf
    (ae_of_all _ fun t ht => by
      have ht0 : a₁ < t := by linarith [ht.1]
      have h3 := hcon t ⟨ht0, ht.2.le⟩
      have h4 := hlarge t ⟨ht0.le, ht.2.le⟩
      have h5 := hfew t ⟨ht.1.le, ht.2.le⟩
      rw [hb t ⟨ht0, ht.2⟩]
      have h6 : g * (L * (1 - i t - r t)) ≤ w * ρs * L := (mul_le_mul_of_nonneg_left h5 hg.le).trans hL1
      have h7 : w * ρs * L ≤ w * (r' t - r t) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hw.le) hL0.le
      have h8 : 0 ≤ -(w * (r' t - r t) - g * (i' t + r' t - i t - r t)) * (2 * L + w) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith)
  have h3 := hcon (a₁ + 1) ⟨by linarith, le_rfl⟩
  have h4 := P.shares (a := a₁ + 1 / 2) ⟨by linarith, hhalf⟩
  have h5 := hlarge (a₁ + 1 / 2) ⟨by linarith, hhalf⟩
  have h6 : g * (i' (a₁ + 1 / 2) + r' (a₁ + 1 / 2) - i (a₁ + 1 / 2) - r (a₁ + 1 / 2)) ≤ g :=
    mul_le_of_le_one_right hg.le (by linarith [h4.1.1, h4.1.2.1, h4.2.2.2])
  have h7 : 0 ≤ w * (r' (a₁ + 1 / 2) - r (a₁ + 1 / 2)) := mul_nonneg hw.le (hρs0.le.trans h5)
  linarith

/-! ### The third step -/

/-- The time of the third step: long enough that the push on `D` is above `1`. -/
theorem exists_time {w g m A κ : ℝ} (hw : 0 < w) (hg : 2 * w < g) (hm : 0 < m) (hA : 0 < A) (hκ : 0 < κ) :
    ∃ t > 0, ∃ ε > 0, ε ≤ κ ∧ ε * Real.exp (w * t) = κ ∧
      1 < ε * (A * (Real.exp ((g - w) * t) - 1) - (1 + m) * t) := by
  have hg2 : 0 < g - 2 * w := by linarith
  set N := (2 / κ + A + (1 + m) / w) / A with hN
  have hN0 : 0 < N := by positivity
  have hN1 : A * N = 2 / κ + A + (1 + m) / w := by rw [hN]; field_simp
  set t := N / (g - 2 * w) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : (g - 2 * w) * t = N := by rw [ht]; field_simp
  set ε := κ * Real.exp (-(w * t)) with hε
  have hε0 : 0 < ε := by positivity
  have e4 : ε ≤ κ := mul_le_of_le_one_right hκ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have e0 : ε * Real.exp (w * t) = κ := by rw [hε, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine ⟨t, ht0, ε, hε0, e4, e0, ?_⟩
  have e1 : ε * Real.exp ((g - w) * t) = κ * Real.exp N := by
    rw [hε, mul_assoc, ← Real.exp_add, ← ht1]; congr 2; ring
  have e2 : N ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
  have e3 : ε * t ≤ κ / w := by
    rw [le_div_iff₀ hw, ← e0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (w * t)]) hε0.le
  have e5 : κ * (A * N) = 2 + κ * A + (1 + m) * (κ / w) := by rw [hN1]; field_simp
  have e6 : κ * (A * N) ≤ A * (ε * Real.exp ((g - w) * t)) := by
    rw [e1]; linarith [mul_le_mul_of_nonneg_left e2 (mul_pos hκ hA).le]
  have e7 := mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ 1 + m)
  have e8 := mul_le_mul_of_nonneg_left e4 hA.le
  linarith

/-- After a long time under a small pressure `ε`, the second cohort has more than twice as many infected. -/
theorem stage_three {w g E₀ : ℝ} (hw : 0 < w) (hg : 2 * w < g) (hE : 0 < E₀) :
    ∃ t > 0, ∃ ε > 0, ε ≤ 1 ∧ ∀ (C a₂ : ℝ) (b i r i' r' : ℝ → ℝ), 0 ≤ a₂ → Pair C g w b (a₂ + t) i r i' r' →
      (∀ x ∈ Ioo a₂ (a₂ + t), b x = ε) →
      E₀ ≤ w * (r' a₂ - r a₂) - g * (i' a₂ + r' a₂ - i a₂ - r a₂) → 2 * i (a₂ + t) < i' (a₂ + t) := by
  have hg0 : 0 < g := by linarith
  have hgw : 0 < g - w := by linarith
  have hg2 : 0 < g - 2 * w := by linarith
  set κ := min 1 (min (w * E₀ / (6 * g)) (E₀ / 12)) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ * (6 * g) ≤ w * E₀ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hκ3 : κ ≤ E₀ / 12 := (min_le_right _ _).trans (min_le_right _ _)
  set m := E₀ / (4 * (g - w)) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m * (g - w) = E₀ / 4 := by rw [hm]; field_simp
  set A := m / (g - w) with hA
  have hA0 : 0 < A := by positivity
  have hA1 : A * (g - w) = m := by rw [hA]; field_simp
  obtain ⟨t, ht0, ε, hε0, hεκ, hε, hbig⟩ := exists_time hw hg hm0 hA0 hκ0
  refine ⟨t, ht0, ε, hε0, hεκ.trans hκ1, fun C a₂ b i r i' r' ha P hb hE' => ?_⟩
  have hend : a₂ ≤ a₂ + t := by linarith
  have hεx : ∀ x ∈ Icc a₂ (a₂ + t), ε * Real.exp (w * (x - a₂)) ≤ κ := fun x hx => by
    rw [← hε]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hw.le)) hε0.le
  -- `E` stays positive
  have h1 : ∀ x ∈ Icc a₂ (a₂ + t), E₀ / 2
      ≤ (w * (r' x - r x) - g * (i' x + r' x - i x - r x)) * Real.exp (w * (x - a₂)) := fun x hx => by
    have hG : AEDeriv (fun y => -(3 * g * ε / w) * Real.exp (w * (y - a₂)))
        (fun y => -(3 * g * ε) * Real.exp (w * (y - a₂))) a₂ x :=
      ((AEDeriv.expd w a₂ a₂ x hx.1).const_mul _).congr_deriv fun y => by field_simp
    have h2 := (P.dE.mono ha hx.1 hx.2).grow hG hx.1 w a₂ (ae_of_all _ fun y hy => by
      rw [hb y ⟨hy.1, hy.2.trans_le hx.2⟩]
      obtain ⟨⟨n1, n2, n3⟩, n4, n5, n6⟩ := P.shares ⟨ha.trans hy.1.le, hy.2.le.trans hx.2⟩
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have : 0 ≤ g * ε * (3 + (2 * (i' y + r' y - i y - r y) - (1 - i y - r y))) :=
        mul_nonneg (by positivity) (by linarith)
      linarith)
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h2
    have h3 : 3 * g * ε / w * Real.exp (w * (x - a₂)) ≤ E₀ / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hw]
      nlinarith [mul_le_mul_of_nonneg_left (hεx x hx) (by positivity : 0 ≤ 3 * g)]
    have h4 : 0 < 3 * g * ε / w := by positivity
    linarith
  -- `p` becomes negative
  have h2 : ∀ x ∈ Icc a₂ (a₂ + t), m * Real.exp ((g - w) * (x - a₂)) - (1 + m)
      ≤ -(i' x + r' x - i x - r x) * Real.exp (g * (x - a₂)) := fun x hx => by
    have hG : AEDeriv (fun y => m * Real.exp ((g - w) * (y - a₂)))
        (fun y => E₀ / 4 * Real.exp ((g - w) * (y - a₂))) a₂ x :=
      ((AEDeriv.expd (g - w) a₂ a₂ x hx.1).const_mul _).congr_deriv fun y => by rw [← hm1]; ring
    have h3 := ((P.dp.mono ha hx.1 hx.2).const_mul (-1)).grow hG hx.1 g a₂ (ae_of_all _ fun y hy => by
      have hy' : y ∈ Icc a₂ (a₂ + t) := ⟨hy.1.le, hy.2.le.trans hx.2⟩
      rw [hb y ⟨hy.1, hy.2.trans_le hx.2⟩]
      obtain ⟨⟨n1, n2, n3⟩, n4, n5, n6⟩ := P.shares ⟨ha.trans hy.1.le, hy'.2⟩
      have e : Real.exp (g * (y - a₂)) = Real.exp (w * (y - a₂)) * Real.exp ((g - w) * (y - a₂)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h4 := h1 y hy'
      have h5 := hεx y hy'
      have h6 : ε * ((1 - i y - r y) - 2 * (i' y + r' y - i y - r y)) ≤ ε * 3 :=
        mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (w * (y - a₂))).le
      nlinarith)
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h3
    obtain ⟨⟨n1, n2, n3⟩, n4, n5, n6⟩ := P.shares (a := a₂) ⟨ha, hend⟩
    linarith
  -- and pushes `D` down
  have hG : AEDeriv (fun y => 2 * ε * (A * Real.exp ((g - w) * (y - a₂)) - (1 + m) * y))
      (fun y => 2 * ε * (m * Real.exp ((g - w) * (y - a₂)) - (1 + m))) a₂ (a₂ + t) :=
    ((((AEDeriv.expd (g - w) a₂ a₂ _ hend).const_mul A).sub (AEDeriv.id_mul (1 + m) _ _)).const_mul
      (2 * ε)).congr_deriv fun y => by rw [← hA1]; ring
  have h3 := ((P.dD.mono ha hend le_rfl).const_mul (-1)).grow hG hend g a₂ (ae_of_all _ fun y hy => by
    rw [hb y hy]
    have := mul_le_mul_of_nonneg_left (h2 y ⟨hy.1.le, hy.2.le⟩) (by positivity : 0 ≤ 2 * ε)
    linarith)
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, add_sub_cancel_left] at h3
  obtain ⟨⟨n1, n2, n3⟩, n4, n5, n6⟩ := P.shares (a := a₂) ⟨ha, hend⟩
  have h4 : 0 < -1 * (2 * i (a₂ + t) - i' (a₂ + t)) * Real.exp (g * t) := by linarith
  have h5 := pos_of_mul_pos_left h4 (Real.exp_pos _).le
  linarith

/-! ### All three steps -/

/-- The pressure with three steps. -/
noncomputable def steps (a₁ a₂ L ε t : ℝ) : ℝ := if t < a₁ then 1 else if t < a₂ then L else ε

theorem steps_measurable (a₁ a₂ L ε : ℝ) : Measurable (steps a₁ a₂ L ε) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem steps_mem {a₁ a₂ L ε : ℝ} (hL : 1 ≤ L) (hε : ε ≤ 1) (t : ℝ) : steps a₁ a₂ L ε t ∈ Icc ε L := by
  unfold steps; split_ifs <;> constructor <;> linarith

theorem steps_rate {a₁ a₂ L ε C : ℝ} (hL : 1 ≤ L) (hε0 : 0 < ε) (hε : ε ≤ 1) (hC : 2 * L ≤ C) :
    Rate C fun t => 2 * steps a₁ a₂ L ε t :=
  ⟨(steps_measurable _ _ _ _).const_mul 2, fun t => by linarith [(steps_mem (a₁ := a₁) (a₂ := a₂) hL hε t).1],
    fun t => by linarith [(steps_mem (a₁ := a₁) (a₂ := a₂) hL hε t).2]⟩

/-- **Twice the pressure, more than twice the infected**, at all ages from `T` to `ω`. -/
theorem exists_stages {w g : ℝ} (hw : 0 < w) (hg : 2 * w < g) :
    ∃ a₁ a₂ T ω L ε : ℝ, 0 < a₁ ∧ a₁ < a₂ ∧ a₂ < T ∧ T < ω ∧ 1 ≤ L ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ (C : ℝ) (i r i' r' : ℝ → ℝ), Pair C g w (steps a₁ a₂ L ε) ω i r i' r' →
        ∀ t ∈ Icc T ω, 2 * i t < i' t := by
  have hg0 : 0 < g := by linarith
  -- the first step
  obtain ⟨i, r, i', r', P⟩ := Pair.exists_pair (C := g + w + 2) (b := fun _ => 1) zero_le_one hg0.le
    (by linarith) hw.le (by linarith) ⟨measurable_const, fun _ => by norm_num, fun _ => by linarith⟩
  obtain ⟨a₁, ha₁, hρ⟩ := stage_one hg0 P
  -- the second step
  set x := w * ((r' a₁ - r a₁) * Real.exp (-g)) with hx
  have hx0 : 0 < x := mul_pos hw (mul_pos hρ (Real.exp_pos _))
  set L := 1 + g * (w + 2) / x + 3 * (w + g) / x with hL
  have hL1 : 1 ≤ L := by
    have : 0 ≤ g * (w + 2) / x := by positivity
    have : 0 ≤ 3 * (w + g) / x := by positivity
    linarith
  have hxL : x * L = x + g * (w + 2) + 3 * (w + g) := by rw [hL]; field_simp
  have hgw : 0 < g * (w + 2) := by positivity
  obtain ⟨j, q, j', q', Q⟩ := Pair.exists_pair (C := g + w + 2 * L) (b := steps a₁ (a₁ + 1) L 1)
    (T := a₁ + 1) (by linarith [ha₁.1]) hg0.le (by linarith) hw.le (by linarith)
    (steps_rate hL1 one_pos le_rfl (by linarith))
  obtain ⟨-, e2, -, e4⟩ := (P.mono ⟨ha₁.1.le, ha₁.2⟩).unique (Q.mono ⟨ha₁.1.le, by linarith⟩)
    (fun t ht => by simp [steps, ht.2]) (right_mem_Icc.2 ha₁.1.le)
  obtain ⟨a₂, ha₂, hE⟩ := stage_two hw hg0 ha₁.1 hρ hL1 (by linarith) (by linarith) Q
    (fun t ht => by simp [steps, ht.1.le.not_gt, ht.2]) (by rw [e2, e4])
  -- the third step
  obtain ⟨t, ht, ε, hε0, hε1, h3⟩ := stage_three hw hg hE
  have h02 : 0 < a₂ := ha₁.1.trans ha₂.1
  obtain ⟨k, u, k', u', K⟩ := Pair.exists_pair (C := g + w + 2 * L) (b := steps a₁ a₂ L ε)
    (T := a₂ + t + 1) (by linarith) hg0.le (by linarith) hw.le (by linarith)
    (steps_rate hL1 hε0 hε1 (by linarith))
  obtain ⟨f1, f2, f3, f4⟩ := (Q.mono ⟨h02.le, ha₂.2⟩).unique (K.mono ⟨h02.le, by linarith⟩)
    (fun x hx => by simp [steps, hx.2, hx.2.trans_le ha₂.2]) (right_mem_Icc.2 h02.le)
  have hT := h3 _ a₂ _ _ _ _ _ h02.le (K.mono ⟨by linarith, by linarith⟩)
    (fun x hx => by simp [steps, hx.1.le.not_gt, (ha₂.1.trans hx.1).le.not_gt]) (by rw [f1, f2, f3, f4])
  -- a little longer
  have h0 : 0 ≤ a₂ + t + 1 := by linarith
  have hc : ContinuousWithinAt (fun x => k' x - 2 * k x) (Icc 0 (a₂ + t + 1)) (a₂ + t) :=
    ((K.two.dx.continuousOn h0).sub ((K.one.dx.continuousOn h0).const_mul 2)) _ ⟨by linarith, by linarith⟩
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (hc.eventually (lt_mem_nhds (show 0 < k' (a₂ + t) - 2 * k (a₂ + t) by linarith)))
  set d := min (η / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  refine ⟨a₁, a₂, a₂ + t, a₂ + t + d, L, ε, ha₁.1, ha₂.1, by linarith, by linarith, hL1, hε0, hε1,
    fun C i r i' r' M y hy => ?_⟩
  have hy0 : y ∈ Icc 0 (a₂ + t + d) := ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨m1, -, m3, -⟩ := (K.mono ⟨by linarith, by linarith⟩).unique M (fun _ _ => rfl) hy0
  have h5 : 0 < k' y - 2 * k y := hsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.2, min_le_left (η / 2) 1], hy0.1, by linarith [hy.2]⟩
  rw [m1, m3]; linarith

end SIRS.AgeStructure
