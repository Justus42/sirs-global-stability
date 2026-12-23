module

public import SIRS.VaccinatedStages.Inequality
public import SIRS.VaccinatedStages.Ratios
public import SIRS.Demography.LyapunovV

@[expose] public section

/-!
# Two infectious stages with vaccination: convergence from passivity

The Lyapunov function is `E h(e) + (q / γ) h(v) + X Ψ(s)` with `h r = r - 1 - log r`, plus two storage
functions, plus a decaying term. `good_of_storage` derives `Rates.Good` from two storage functions and
the inequality of `Inequality.lean`; `good_of_fast` applies it.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages

/-- The part of the Lyapunov function for the susceptible people. -/
noncomputable def Psi (δ s : ℝ) : ℝ :=
  (δ * (s - 1) ^ 2 / 2 + 4 / 3 * (s * √s) - 2 * s + 2 / 3) / (1 + δ)

theorem hasDerivAt_Psi (δ : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (Psi δ) (psi δ √s) s := by
  have h0 := Real.sqrt_pos.2 hs
  have h1 := Real.sq_sqrt hs.le
  have h2 := ((((((hasDerivAt_id s).sub_const 1).pow 2).const_mul δ).div_const 2).add
    (((hasDerivAt_id s).mul (Real.hasDerivAt_sqrt hs.ne')).const_mul (4 / 3))).sub
      ((hasDerivAt_id s).const_mul 2)
  refine ((h2.add_const (2 / 3)).div_const (1 + δ)).congr_deriv ?_
  unfold psi
  congr 1
  have h3 : s / (2 * √s) = √s / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    linear_combination -2 * h1
  simp only [id, h1]
  have h4 : s * (1 / (2 * √s)) = √s / 2 := by rw [← h3]; ring
  rw [h4]
  norm_num
  ring

theorem Psi_ge {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    δ * (s - 1) ^ 2 / (2 * (1 + δ)) ≤ Psi δ s := by
  obtain ⟨g, hg, rfl⟩ : ∃ g, 0 ≤ g ∧ s = g ^ 2 := ⟨√s, Real.sqrt_nonneg _, (Real.sq_sqrt hs).symm⟩
  have h1 : Psi δ (g ^ 2) - δ * (g ^ 2 - 1) ^ 2 / (2 * (1 + δ))
      = 2 / 3 * ((g - 1) ^ 2 * (2 * g + 1)) / (1 + δ) := by
    unfold Psi
    rw [Real.sqrt_sq hg]
    field_simp
    ring
  have h2 : 0 ≤ 2 / 3 * ((g - 1) ^ 2 * (2 * g + 1)) / (1 + δ) := by positivity
  linarith

theorem Psi_one (δ : ℝ) : Psi δ 1 = 0 := by simp [Psi]; norm_num

theorem hasDerivAt_hfun {r : ℝ} (hr : 0 < r) : HasDerivAt hfun (1 - 1 / r) r := by
  exact (((hasDerivAt_id r).sub_const 1).fun_sub (Real.hasDerivAt_log hr.ne')).congr_deriv
    (by rw [one_div])

theorem exp_le_of_hfun_le {r C : ℝ} (hr : 0 < r) (h : hfun r ≤ C) : Real.exp (-(C + 1)) ≤ r := by
  rw [← Real.le_log_iff_exp_le hr]
  unfold hfun at h
  linarith

namespace Rates

variable {R : Rates} {s e v : ℝ → ℝ}

/-- What a storage function gives back. -/
def out (R : Rates) (c₁ c₂ c₃ s e v : ℝ) : ℝ :=
  c₁ * R.zh s e v + c₂ * R.yh v + c₃ * (R.X * (s - 1))

/-- The derivative of the Lyapunov function, up to decaying terms. -/
noncomputable def loss (R : Rates) (c₁ c₂ c₃ d₁ d₂ d₃ s e v : ℝ) : ℝ :=
  (1 - R.q) * loss₀ R.δ R.ν R.X √s e (R.zh s e v) (R.out c₁ c₂ c₃ s e v)
    + R.q * loss₁ R.δ R.ν R.X √s e v (R.zh s e v) (R.out d₁ d₂ d₃ s e v)

/-- The derivative of the main part of the Lyapunov function. -/
theorem main_deriv (hR : R.Valid) (hr : (R.α + R.κ) * R.E = 1) {s e v : ℝ} (hs : 0 < s)
    (he : 0 < e) (hv : 0 < v) (c₁ c₂ c₃ d₁ d₂ d₃ : ℝ) :
    R.E * ((1 - 1 / e) * R.de s e v) + R.q / R.γ * ((1 - 1 / v) * R.dv e v)
        + R.X * (psi R.δ √s * R.ds s e v)
      = R.loss c₁ c₂ c₃ d₁ d₂ d₃ s e v + R.δ * (s - 1) * ((1 - R.q) * R.out c₁ c₂ c₃ s e v
        + R.q * R.out d₁ d₂ d₃ s e v) := by
  have h1 : R.E * ((1 - 1 / e) * R.de s e v) = (1 - 1 / e) * (R.inc s e v - e) := by
    unfold Rates.de
    linear_combination ((1 - 1 / e) * (R.inc s e v - e)) * hr
  have h2 : R.q / R.γ * ((1 - 1 / v) * R.dv e v) = R.q * ((1 - 1 / v) * (e - v)) := by
    have := hR.γ_pos.ne'
    unfold Rates.dv
    field_simp
  have h3 : R.X * (psi R.δ √s * R.ds s e v)
      = psi R.δ √s * (R.δ * R.zh s e v - R.ν * (R.X * (s - 1)) - (R.inc s e v - 1)) := by
    have h4 : R.X * R.ds s e v
        = R.δ * R.zh s e v - R.ν * (R.X * (s - 1)) - (R.inc s e v - 1) := by
      rw [Rates.ds, mul_div_cancel₀ _ hR.X_pos.ne', hr]
      unfold zh
      ring
    rw [← h4]; ring
  rw [h1, h2, h3]
  unfold loss loss₀ loss₁
  rw [Real.sq_sqrt hs.le]
  generalize R.out c₁ c₂ c₃ s e v = T₀
  generalize R.out d₁ d₂ d₃ s e v = T₁
  generalize psi R.δ √s = p
  generalize R.zh s e v = z
  unfold inc
  field_simp
  ring

/-- **The Lyapunov function along a solution.** -/
theorem exists_lyapunov (hR : R.Valid) (hr : (R.α + R.κ) * R.E = 1)
    (hγ : R.γ * (R.α + R.κ) = R.α + R.γ) {c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
    (hS₀ : IsStorage R.α R.κ R.γ R.ν R.δ c₁ c₂ c₃) (hS₁ : IsStorage R.α R.κ R.γ R.ν R.δ d₁ d₂ d₃) :
    ∃ C ≥ 0, ∃ w₁ > 0, ∃ w₂ > 0, ∀ s e v, R.Traj s e v → ∃ V V' : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt V (V' t) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → V' t ≤ R.loss c₁ c₂ c₃ d₁ d₂ d₃ (s t) (e t) (v t)) ∧
      (∀ t, 0 ≤ t → R.E * hfun (e t) + R.X * Psi R.δ (s t) ≤ V t) ∧
      V 0 = R.E * hfun (e 0) + R.q / R.γ * hfun (v 0) + R.X * Psi R.δ (s 0)
        + C * √(w₁ * R.zh (s 0) (e 0) (v 0) ^ 2 + w₂ * R.yh (v 0) ^ 2) := by
  obtain ⟨w₁, hw₁, w₂, hw₂, c, hc, K, hK, hdec⟩ :=
    exists_linear_decay R.ν hR.α_pos hR.γ_pos hR.δ_pos hR.γ_le_κ
  obtain ⟨B, hB0, hB⟩ := hR.exists_bound
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hδ := hR.δ_pos
  have hγ0 := hR.γ_pos
  have hq0 := hR.q_nonneg
  have hq1 : 0 ≤ 1 - R.q := sub_nonneg.2 hR.q_le_one
  obtain ⟨a, b, c', hS₀p, hS₀d⟩ := hS₀
  obtain ⟨a', b', c'', hS₁p, hS₁d⟩ := hS₁
  obtain ⟨k, hk⟩ : ∃ k, k = |c₁| + |c₂| + |d₁| + |d₂| := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = R.δ * (B + 1) * (k * (1 / √w₁ + 1 / √w₂)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨2 / c * C, by positivity, w₁, hw₁, w₂, hw₂, fun s e v h => ?_⟩
  -- the oscillator
  have hsc : ContinuousOn s (Ici 0) := fun t ht => (h.ds t ht).continuousWithinAt
  have hf : Continuous fun t => R.X * (s (max t 0) - 1) :=
    continuous_const.mul ((hsc.comp_continuous (continuous_id.max continuous_const)
      fun t => le_max_right _ _).sub continuous_const)
  obtain ⟨η₁, η₀, h10, h00, hη₀, hη₁'⟩ := exists_oscillator (R.α + R.γ + R.κ + R.δ)
    ((R.α + R.γ) * (1 + R.δ)) hf
  have hη₁ : ∀ t, 0 ≤ t → HasDerivAt η₁
      (osc R.α R.κ R.γ R.δ (R.X * (s t - 1)) (η₁ t) (η₀ t)) t := fun t ht => by
    have := hη₁' t
    rwa [max_eq_left ht] at this
  -- the decaying parts
  let r₁ : ℝ → ℝ := fun t => rest₁ R.α R.κ R.γ R.ν (R.zh (s t) (e t) (v t)) (η₁ t) (η₀ t)
  let r₂ : ℝ → ℝ := fun t => rest₂ R.α R.ν R.δ (R.yh (v t)) (η₁ t) (η₀ t)
  have hr₁ : ∀ t, 0 ≤ t → HasDerivWithinAt r₁
      ((R.γ - R.κ) * r₂ t + (R.ν - R.κ) * 0 - (R.κ + R.δ) * r₁ t) (Ici 0) t := fun t ht => by
    refine ((h.hasDeriv_zh hR ht).fun_sub (((hη₁ t ht).hasDerivWithinAt.const_mul (R.ν - R.κ)).fun_add
      ((hη₀ t).hasDerivWithinAt.const_mul ((R.α + R.γ) * (R.ν - 1))))).congr_deriv ?_
    simp only [r₁, r₂, rest₁, rest₂, osc]
    linear_combination (-(η₁ t) - (R.ν + R.δ) * η₀ t) * hγ
  have hr₂ : ∀ t, 0 ≤ t → HasDerivWithinAt r₂
      (-(R.α * (0 + r₁ t)) - (R.α + R.γ) * r₂ t) (Ici 0) t := fun t ht => by
    refine ((h.hasDeriv_yh hR ht).fun_add (((hη₁ t ht).hasDerivWithinAt.fun_add
      ((hη₀ t).hasDerivWithinAt.const_mul (R.ν + R.δ))).const_mul R.α)).congr_deriv ?_
    simp only [r₁, r₂, rest₁, rest₂, osc]
    ring
  obtain ⟨W, hW⟩ : ∃ W, W = w₁ * R.zh (s 0) (e 0) (v 0) ^ 2 + w₂ * R.yh (v 0) ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  let ω : ℝ → ℝ := fun t => √W * Real.exp (-(c / 2) * t)
  have hω0 : ∀ t, 0 ≤ ω t := fun t => by positivity
  have hdecay : ∀ t, 0 ≤ t → w₁ * r₁ t ^ 2 + w₂ * r₂ t ^ 2 ≤ ω t ^ 2 := fun t ht => by
    have h1 := le_exp_of_deriv_le (t₀ := 0) (c := c) (a := 0)
      (f := fun t => w₁ * r₁ t ^ 2 + w₂ * r₂ t ^ 2)
      (fun t ht => (((hr₁ t ht).fun_pow 2).const_mul w₁).fun_add (((hr₂ t ht).fun_pow 2).const_mul w₂))
      (fun t _ => by
        have := hdec 0 (r₁ t) (r₂ t)
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        linarith) ht
    have h2 : r₁ 0 = R.zh (s 0) (e 0) (v 0) := by simp [r₁, rest₁, h10, h00]
    have h3 : r₂ 0 = R.yh (v 0) := by simp [r₂, rest₂, h10, h00]
    have h4 : ω t ^ 2 = W * Real.exp (-c * (t - 0)) := by
      simp only [ω]
      rw [mul_pow, Real.sq_sqrt hW0, ← Real.exp_natCast_mul]
      congr 2
      push_cast
      ring
    simp only [h2, h3] at h1
    rw [h4, hW]
    linarith
  have hroot : ∀ {w x y : ℝ}, 0 < w → 0 ≤ y → w * x ^ 2 ≤ y ^ 2 → |x| ≤ 1 / √w * y :=
    fun {w x y} hw hy hle => by
      have h1 : |√w * x| ≤ y := abs_le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hw.le]; exact hle) hy
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.2 hw)] at h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.2 hw)]
      exact h1
  -- the disturbance
  have hdist : ∀ t, 0 ≤ t → R.δ * (s t - 1) * ((1 - R.q) * (c₁ * r₁ t + c₂ * r₂ t)
      + R.q * (d₁ * r₁ t + d₂ * r₂ t)) ≤ C * ω t := fun t ht => by
    have h1 := hdecay t ht
    have h2 : |r₁ t| ≤ 1 / √w₁ * ω t := hroot hw₁ (hω0 t) (by
      have : 0 ≤ w₂ * r₂ t ^ 2 := by positivity
      linarith)
    have h3 : |r₂ t| ≤ 1 / √w₂ * ω t := hroot hw₂ (hω0 t) (by
      have : 0 ≤ w₁ * r₁ t ^ 2 := by positivity
      linarith)
    obtain ⟨m, hm⟩ : ∃ m, m = |r₁ t| + |r₂ t| := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by rw [hm]; positivity
    have h4 : ∀ {x y : ℝ}, |x| + |y| ≤ k → |x * r₁ t + y * r₂ t| ≤ k * m := fun {x y} hxy => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (r₂ t)] : |r₁ t| ≤ m) (abs_nonneg x)
      have t2 := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (r₁ t)] : |r₂ t| ≤ m) (abs_nonneg y)
      have t3 := mul_le_mul_of_nonneg_right hxy hm0
      linarith
    have h5 := h4 (x := c₁) (y := c₂) (by rw [hk]; linarith [abs_nonneg d₁, abs_nonneg d₂])
    have h6 := h4 (x := d₁) (y := d₂) (by rw [hk]; linarith [abs_nonneg c₁, abs_nonneg c₂])
    have h7 : |(1 - R.q) * (c₁ * r₁ t + c₂ * r₂ t) + R.q * (d₁ * r₁ t + d₂ * r₂ t)| ≤ k * m := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hq1, abs_of_nonneg hq0]
      have t1 := mul_le_mul_of_nonneg_left h5 hq1
      have t2 := mul_le_mul_of_nonneg_left h6 hq0
      linarith
    have h8 : |R.δ * (s t - 1)| ≤ R.δ * (B + 1) := by
      rw [abs_mul, abs_of_pos hδ]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      have := (hB _ _ _ (h.ok t ht)).1
      have := (h.ok t ht).s_pos
      rw [abs_le]
      constructor <;> linarith
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul h8 h7 (abs_nonneg _) (by positivity)).trans ?_
    have h9 : m ≤ (1 / √w₁ + 1 / √w₂) * ω t := by rw [hm]; linarith
    calc R.δ * (B + 1) * (k * m) ≤ R.δ * (B + 1) * (k * ((1 / √w₁ + 1 / √w₂) * ω t)) := by gcongr
      _ = C * ω t := by rw [hC]; ring
  let S : ℝ → ℝ := fun t => (1 - R.q) * (a * η₁ t ^ 2 + b * (η₁ t * η₀ t) + c' * η₀ t ^ 2)
    + R.q * (a' * η₁ t ^ 2 + b' * (η₁ t * η₀ t) + c'' * η₀ t ^ 2)
  have hS0 : ∀ t, 0 ≤ S t := fun t => add_nonneg (mul_nonneg hq1 (hS₀p _ _)) (mul_nonneg hq0 (hS₁p _ _))
  let S' : ℝ → ℝ := fun t => 
    let o := osc R.α R.κ R.γ R.δ (R.X * (s t - 1)) (η₁ t) (η₀ t)
    (1 - R.q) * ((2 * a * η₁ t + b * η₀ t) * o + (b * η₁ t + 2 * c' * η₀ t) * η₁ t)
    + R.q * ((2 * a' * η₁ t + b' * η₀ t) * o + (b' * η₁ t + 2 * c'' * η₀ t) * η₁ t)
  have hSd : ∀ t, 0 ≤ t → HasDerivWithinAt S (S' t) (Ici 0) t := fun t ht => by
    have key : ∀ a b c : ℝ, HasDerivAt (fun t => a * η₁ t ^ 2 + b * (η₁ t * η₀ t) + c * η₀ t ^ 2)
        ((2 * a * η₁ t + b * η₀ t) * osc R.α R.κ R.γ R.δ (R.X * (s t - 1)) (η₁ t) (η₀ t)
          + (b * η₁ t + 2 * c * η₀ t) * η₁ t) t := fun a b c => by
      refine (((((hη₁ t ht).fun_pow 2).const_mul a).fun_add
        (((hη₁ t ht).fun_mul (hη₀ t)).const_mul b)).fun_add
          (((hη₀ t).fun_pow 2).const_mul c)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    exact (((key a b c').const_mul _).fun_add ((key a' b' c'').const_mul _)).hasDerivWithinAt
  refine ⟨fun t => R.E * hfun (e t) + R.q / R.γ * hfun (v t) + R.X * Psi R.δ (s t)
      + R.δ / R.X * S t + 2 / c * C * ω t,
    fun t => R.E * ((1 - 1 / e t) * R.de (s t) (e t) (v t))
      + R.q / R.γ * ((1 - 1 / v t) * R.dv (e t) (v t)) + R.X * (psi R.δ √(s t) * R.ds (s t) (e t) (v t))
      + R.δ / R.X * S' t - C * ω t, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨hs, he, hv, -, -⟩ := h.ok t ht
    have hωd : HasDerivAt ω (-(c / 2) * ω t) t := by
      have h1 : HasDerivAt (fun t : ℝ => -(c / 2) * t) (-(c / 2)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(c / 2))
      refine (h1.exp.const_mul √W).congr_deriv ?_
      simp only [ω]; ring
    refine ((((((hasDerivAt_hfun he).comp_hasDerivWithinAt t (h.de t ht)).const_mul R.E).fun_add
      (((hasDerivAt_hfun hv).comp_hasDerivWithinAt t (h.dv t ht)).const_mul (R.q / R.γ))).fun_add
      (((hasDerivAt_Psi R.δ hs).comp_hasDerivWithinAt t (h.ds t ht)).const_mul R.X)).fun_add
      ((hSd t ht).const_mul (R.δ / R.X))).fun_add (hωd.hasDerivWithinAt.const_mul (2 / c * C))
      |>.congr_deriv ?_
    field_simp
    ring
  · obtain ⟨hs, he, hv, -, -⟩ := h.ok t ht
    have h1 := hS₀d (R.X * (s t - 1)) (R.zh (s t) (e t) (v t)) (R.yh (v t)) (η₁ t) (η₀ t)
    have h2 := hS₁d (R.X * (s t - 1)) (R.zh (s t) (e t) (v t)) (R.yh (v t)) (η₁ t) (η₀ t)
    have h3 := hdist t ht
    have h4 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hq1)
      (mul_le_mul_of_nonneg_left h2 hq0)) (div_pos hδ hX).le
    have h5 := main_deriv hR hr hs he hv c₁ c₂ c₃ d₁ d₂ d₃
    simp only
    rw [h5]
    have h6 : R.δ / R.X * ((1 - R.q) * (-(R.X * (s t - 1)) * R.out c₁ c₂ c₃ (s t) (e t) (v t)
          + R.X * (s t - 1) * (c₁ * r₁ t + c₂ * r₂ t))
        + R.q * (-(R.X * (s t - 1)) * R.out d₁ d₂ d₃ (s t) (e t) (v t)
          + R.X * (s t - 1) * (d₁ * r₁ t + d₂ * r₂ t)))
        = -(R.δ * (s t - 1) * ((1 - R.q) * R.out c₁ c₂ c₃ (s t) (e t) (v t)
            + R.q * R.out d₁ d₂ d₃ (s t) (e t) (v t)))
          + R.δ * (s t - 1) * ((1 - R.q) * (c₁ * r₁ t + c₂ * r₂ t)
            + R.q * (d₁ * r₁ t + d₂ * r₂ t)) := by
      field_simp
      ring
    have h7 : R.δ / R.X * S' t ≤ _ := h4.trans_eq h6
    linarith
  · have h1 : 0 ≤ R.q / R.γ * hfun (v t) :=
      mul_nonneg (div_nonneg hq0 hγ0.le) (hfun_nonneg (h.ok t ht).v_pos)
    have h2 : 0 ≤ R.δ / R.X * S t := mul_nonneg (div_pos hδ hX).le (hS0 t)
    have h3 : 0 ≤ 2 / c * C * ω t := mul_nonneg (by positivity) (hω0 t)
    simp only
    linarith
  · simp [S, ω, h10, h00, ← hW]

/-- The infected people of both stages keep away from zero if those of the first stage do. -/
theorem Traj.v_ge (hγ : 0 < R.γ) (h : R.Traj s e v) {a : ℝ} (ha : ∀ t, 0 ≤ t → a ≤ e t) {t : ℝ}
    (ht : 0 ≤ t) : min a (v 0) ≤ v t := by
  have h1 := le_of_deriv_le (c := R.γ) (a := -min a (v 0)) (fun t ht => (h.dv t ht).fun_neg)
    (fun t ht => by
      have h2 := mul_le_mul_of_nonneg_left ((min_le_left a (v 0)).trans (ha t ht)) hγ.le
      unfold Rates.dv
      linarith) (neg_le_neg (min_le_right _ _)) ht
  linarith

/-- **`Good` from passivity.** -/
theorem good_of_storage (hR : R.Valid) (hr : (R.α + R.κ) * R.E = 1)
    (hγ : R.γ * (R.α + R.κ) = R.α + R.γ) {c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
    (hS₀ : IsStorage R.α R.κ R.γ R.ν R.δ c₁ c₂ c₃) (hS₁ : IsStorage R.α R.κ R.γ R.ν R.δ d₁ d₂ d₃)
    (hloss : ∀ s e v, 0 ≤ s → 0 < e → 0 < v →
      R.δ * (R.X * s + (R.E * e + R.Y * v)) ≤ (R.ν + R.δ) * R.X₀ → R.X * s ≤ R.X₀ →
      R.loss c₁ c₂ c₃ d₁ d₂ d₃ s e v ≤ 0 ∧ (s ≠ 1 → R.loss c₁ c₂ c₃ d₁ d₂ d₃ s e v < 0)) :
    R.Good := by
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hδ := hR.δ_pos
  obtain ⟨C, hC, w₁, hw₁, w₂, hw₂, hV⟩ := exists_lyapunov hR hr hγ hS₀ hS₁
  obtain ⟨B, hB0, hB⟩ := hR.exists_bound
  have hPsi : ∀ s, 0 < s → 0 ≤ R.X * Psi R.δ s := fun s hs =>
    mul_nonneg hX.le ((by positivity : 0 ≤ R.δ * (s - 1) ^ 2 / (2 * (1 + R.δ))).trans (Psi_ge hδ hs.le))
  refine ⟨fun s e v h => ?_, fun ε hε => ?_⟩
  · obtain ⟨V, V', hVd, hVl, hVge, -⟩ := hV s e v h
    have hl : ∀ t, 0 ≤ t → V' t ≤ 0 := fun t ht => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.ok t ht
      exact (hVl t ht).trans (hloss _ _ _ h1.le h2 h3 h4 h5.le).1
    -- lower bounds for the infected people
    obtain ⟨a, ha0, ha⟩ : ∃ a > 0, ∀ t, 0 ≤ t → a ≤ e t := by
      refine ⟨_, Real.exp_pos (-(V 0 / R.E + 1)), fun t ht => ?_⟩
      refine exp_le_of_hfun_le (h.ok t ht).e_pos ?_
      rw [le_div_iff₀' hE]
      linarith [hVge t ht, hPsi _ (h.ok t ht).s_pos, le_of_deriv_nonpos hVd hl le_rfl ht]
    obtain ⟨a', ha0', ha'⟩ : ∃ a' > 0, ∀ t, 0 ≤ t → a' ≤ v t :=
      ⟨_, lt_min ha0 (h.ok 0 le_rfl).v_pos, fun t ht => h.v_ge hR.γ_pos ha ht⟩
    refine tendsto_of_loss (B := 0) hVd hl (fun t ht => ?_) h.ds
      (fun t ht => (hB _ _ _ (h.ok t ht)).2.2.2) fun ε hε => ?_
    · have := mul_nonneg hE.le (hfun_nonneg (h.ok t ht).e_pos)
      linarith [hVge t ht, hPsi _ (h.ok t ht).s_pos]
    · -- the loss on a compact set
      let K : Set (ℝ × ℝ × ℝ) := Icc (0, a, a') (B, B, B) ∩ ({p | R.δ * (R.X * p.1 + (R.E * p.2.1
        + R.Y * p.2.2)) ≤ (R.ν + R.δ) * R.X₀} ∩ ({p | R.X * p.1 ≤ R.X₀} ∩ {p | ε ≤ |p.1 - 1|}))
      have hK : IsCompact K := isCompact_Icc.inter_right
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))
      have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => R.loss c₁ c₂ c₃ d₁ d₂ d₃ p.1 p.2.1 p.2.2) K := by
        have he : ∀ p ∈ K, p.2.1 ≠ 0 := fun p hp => (ha0.trans_le hp.1.1.2.1).ne'
        have hv : ∀ p ∈ K, p.2.2 ≠ 0 := fun p hp => (ha0'.trans_le hp.1.1.2.2).ne'
        unfold loss loss₀ loss₁ psi out zh yh
        fun_prop (disch := assumption)
      have hmem : ∀ t, 0 ≤ t → ε ≤ |s t - 1| → (s t, e t, v t) ∈ K := fun t ht hεt => by
        have h1 := h.ok t ht
        obtain ⟨h2, h3, h4, -⟩ := hB _ _ _ h1
        exact ⟨⟨⟨h1.s_pos.le, ha t ht, ha' t ht⟩, h2, h3, h4⟩, h1.total, h1.s_lt.le, hεt⟩
      rcases K.eq_empty_or_nonempty with hK0 | hK0
      · exact ⟨1, one_pos, fun t ht hεt => absurd (hmem t ht hεt) (hK0 ▸ notMem_empty _)⟩
      · obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hK0 hcont
        have h1 : R.loss c₁ c₂ c₃ d₁ d₂ d₃ p.1 p.2.1 p.2.2 < 0 :=
          (hloss _ _ _ hp.1.1.1 (ha0.trans_le hp.1.1.2.1) (ha0'.trans_le hp.1.1.2.2) hp.2.1
            hp.2.2.1).2 fun h2 => by
              have h3 : ε ≤ |p.1 - 1| := hp.2.2.2
              rw [h2, sub_self, abs_zero] at h3
              linarith
        refine ⟨_, neg_pos.2 h1, fun t ht hεt => ?_⟩
        rw [neg_neg]
        exact (hVl t ht).trans (hmax (hmem t ht hεt))
  · obtain ⟨a, ha⟩ : ∃ a, a = R.X * (R.δ * ε ^ 2 / (2 * (1 + R.δ))) := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [ha]; positivity
    -- the start value of the Lyapunov function is small near the equilibrium
    let f : ℝ × ℝ × ℝ → ℝ := fun p => R.E * hfun p.2.1 + R.q / R.γ * hfun p.2.2 + R.X * Psi R.δ p.1
      + C * √(w₁ * R.zh p.1 p.2.1 p.2.2 ^ 2 + w₂ * R.yh p.2.2 ^ 2)
    have hf1 : f (1, 1, 1) = 0 := by simp [f, hfun, Psi_one, zh, yh]
    have hfc : ContinuousAt f (1, 1, 1) := by
      have h1 : ((1, 1, 1) : ℝ × ℝ × ℝ).2.1 ≠ 0 := one_ne_zero
      have h2 : ((1, 1, 1) : ℝ × ℝ × ℝ).2.2 ≠ 0 := one_ne_zero
      unfold f hfun Psi zh yh
      fun_prop (disch := assumption)
    have h1 := hfc.tendsto
    rw [hf1] at h1
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const ha0)
    refine ⟨η, hη, fun s e v h hs he hv t ht => ?_⟩
    obtain ⟨V, V', hVd, hVl, hVge, hV0⟩ := hV s e v h
    have hl : ∀ t, 0 ≤ t → V' t ≤ 0 := fun t ht => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.ok t ht
      exact (hVl t ht).trans (hloss _ _ _ h1.le h2 h3 h4 h5.le).1
    have h3 : V 0 < a := by
      rw [hV0]
      refine h2 (y := (s 0, e 0, v 0)) ?_
      simp only [Prod.dist_eq, Real.dist_eq]
      exact max_lt hs (max_lt he hv)
    have h4 := le_of_deriv_nonpos hVd hl le_rfl ht
    have h5 := mul_nonneg hE.le (hfun_nonneg (h.ok t ht).e_pos)
    have h6 := mul_le_mul_of_nonneg_left (Psi_ge hδ (h.ok t ht).s_pos.le) hX.le
    have h7 : R.X * (R.δ * (s t - 1) ^ 2 / (2 * (1 + R.δ))) < a := by linarith [hVge t ht]
    rw [ha] at h7
    have h8 := lt_of_mul_lt_mul_left h7 hX.le
    rw [div_lt_div_iff_of_pos_right (by positivity)] at h8
    exact abs_lt_of_sq_lt_sq (lt_of_mul_lt_mul_left h8 hδ.le) hε.le

end Rates

end SIRS.VaccinatedStages
