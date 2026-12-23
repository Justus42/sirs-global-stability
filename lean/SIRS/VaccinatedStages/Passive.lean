module

public import SIRS.VaccinatedStages.Inequality
public import SIRS.VaccinatedStages.Ratios
public import SIRS.Demography.LyapunovV

@[expose] public section

/-!
# Two infectious stages with vaccination: convergence from passivity

The Lyapunov function is `E h(e) + (q / γ) h(v) + X Ψ(s)` with `h r = r - 1 - log r` and `Ψ' = ψ`, plus
a storage function, plus a decaying term.

* `Rates.good_of_form`: `Rates.Good` from any function `ψ` with the sign of `s - 1` (or zero), a storage
  function, and an inequality between real numbers.
* `Rates.good_of_storage`: the special case for `Inequality.lean`; `good_of_fast` applies it.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages

theorem hasDerivAt_hfun {r : ℝ} (hr : 0 < r) : HasDerivAt hfun (1 - 1 / r) r := by
  exact (((hasDerivAt_id r).sub_const 1).fun_sub (Real.hasDerivAt_log hr.ne')).congr_deriv
    (by rw [one_div])

theorem exp_le_of_hfun_le {r C : ℝ} (hr : 0 < r) (h : hfun r ≤ C) : Real.exp (-(C + 1)) ≤ r := by
  rw [← Real.le_log_iff_exp_le hr]
  unfold hfun at h
  linarith

/-- `h r` controls the distance of `r` from `1`. -/
theorem abs_lt_of_hfun_lt {r a ε : ℝ} (hr : 0 < r) (ha0 : 0 < a) (ha : a * (a + 2) ≤ ε)
    (h : hfun r < a ^ 2) : |r - 1| < ε := by
  obtain ⟨p, hp0, rfl⟩ : ∃ p, 0 < p ∧ r = p ^ 2 :=
    ⟨√r, Real.sqrt_pos.2 hr, (Real.sq_sqrt hr.le).symm⟩
  have h1 := Real.log_le_sub_one_of_pos hp0
  unfold hfun at h
  rw [Real.log_pow] at h
  push_cast at h
  have h2 : |p - 1| < a := abs_lt_of_sq_lt_sq (by linarith) ha0.le
  have h3 : p ^ 2 - 1 = (p - 1) * (p + 1) := by ring
  rw [h3, abs_mul, abs_of_pos (by linarith : 0 < p + 1)]
  have h4 := abs_lt.1 h2
  exact (mul_lt_mul'' h2 (by linarith : p + 1 < a + 2) (abs_nonneg _) (by linarith)).trans_le ha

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
theorem main_deriv (hR : R.Valid) (hr : (R.α + R.κ) * R.E = 1) (p s e v : ℝ) :
    R.E * ((1 - 1 / e) * R.de s e v) + R.q / R.γ * ((1 - 1 / v) * R.dv e v)
        + R.X * (p * R.ds s e v)
      = (1 - 1 / e) * (R.inc s e v - e) + R.q * ((1 - 1 / v) * (e - v))
        + p * (R.δ * R.zh s e v - R.ν * (R.X * (s - 1)) - (R.inc s e v - 1)) := by
  have h1 : R.E * ((1 - 1 / e) * R.de s e v) = (1 - 1 / e) * (R.inc s e v - e) := by
    unfold Rates.de
    linear_combination ((1 - 1 / e) * (R.inc s e v - e)) * hr
  have h2 : R.q / R.γ * ((1 - 1 / v) * R.dv e v) = R.q * ((1 - 1 / v) * (e - v)) := by
    have := hR.γ_pos.ne'
    unfold Rates.dv
    field_simp
  have h4 : R.X * R.ds s e v
      = R.δ * R.zh s e v - R.ν * (R.X * (s - 1)) - (R.inc s e v - 1) := by
    rw [Rates.ds, mul_div_cancel₀ _ hR.X_pos.ne', hr]
    unfold zh
    ring
  rw [h1, h2, ← h4]
  ring

/-- `loss` in terms of the model. -/
theorem loss_eq (hR : R.Valid) {s e v : ℝ} (hs : 0 ≤ s) (he : 0 < e) (hv : 0 < v)
    (c₁ c₂ c₃ d₁ d₂ d₃ : ℝ) :
    R.loss c₁ c₂ c₃ d₁ d₂ d₃ s e v = (1 - 1 / e) * (R.inc s e v - e) + R.q * ((1 - 1 / v) * (e - v))
        + psi R.δ √s * (R.δ * R.zh s e v - R.ν * (R.X * (s - 1)) - (R.inc s e v - 1))
        - R.δ * (s - 1) * ((1 - R.q) * R.out c₁ c₂ c₃ s e v + R.q * R.out d₁ d₂ d₃ s e v) := by
  unfold loss loss₀ loss₁
  rw [Real.sq_sqrt hs]
  generalize R.out c₁ c₂ c₃ s e v = T₀
  generalize R.out d₁ d₂ d₃ s e v = T₁
  generalize psi R.δ √s = p
  generalize R.zh s e v = z
  unfold inc
  field_simp
  ring

/-- `F xh zh yh` is supplied to a quadratic form `S ≥ 0` in `η₁, η₀` that stores it: up to decaying
terms, `S' ≤ - F xh zh yh`. -/
def Stores (R : Rates) (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, (∀ η₁ η₀ : ℝ, 0 ≤ a * η₁ ^ 2 + b * (η₁ * η₀) + c * η₀ ^ 2) ∧
    ∀ xh η₁ η₀ : ℝ, (2 * a * η₁ + b * η₀) * osc R.α R.κ R.γ R.δ xh η₁ η₀
        + (b * η₁ + 2 * c * η₀) * η₁
      ≤ -F xh ((R.ν - R.κ) * η₁ + (R.α + R.γ) * (R.ν - 1) * η₀) (-(R.α * (η₁ + (R.ν + R.δ) * η₀)))

/-- The derivative of the Lyapunov function, up to decaying terms. -/
noncomputable def rate (R : Rates) (ψ : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ) (s e v : ℝ) : ℝ :=
  (1 - 1 / e) * (R.inc s e v - e) + R.q * ((1 - 1 / v) * (e - v))
    + ψ s * (R.δ * R.zh s e v - R.ν * (R.X * (s - 1)) - (R.inc s e v - 1))
    - F (R.X * (s - 1)) (R.zh s e v) (R.yh v)

/-- **The Lyapunov function along a solution.** -/
theorem exists_lyapunov (hR : R.Valid) (hδ : 0 < R.δ) (hr : (R.α + R.κ) * R.E = 1)
    (hγ : R.γ * (R.α + R.κ) = R.α + R.γ) {ψ Ψ : ℝ → ℝ} (hΨ : ∀ s, HasDerivAt Ψ (ψ s) s)
    {F : ℝ → ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hS : R.Stores F) :
    ∃ C ≥ 0, ∃ w₁ w₂ w₃ : ℝ, ∀ s e v, R.Traj s e v → ∃ V V' : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt V (V' t) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → V' t ≤ R.rate ψ F (s t) (e t) (v t)) ∧
      (∀ t, 0 ≤ t → R.E * hfun (e t) + R.X * Ψ (s t) ≤ V t) ∧
      V 0 = R.E * hfun (e 0) + R.q / R.γ * hfun (v 0) + R.X * Ψ (s 0)
        + C * √(w₁ * R.zh (s 0) (e 0) (v 0) ^ 2 + w₂ * (R.zh (s 0) (e 0) (v 0) * R.yh (v 0))
          + w₃ * R.yh (v 0) ^ 2) := by
  obtain ⟨w₁, w₂, w₃, k, hk, c, hc, K, hK, hlow, hdec⟩ :=
    exists_linear_decay R.ν hR.α_pos hR.γ_pos hR.δ_nonneg hR.κ_nonneg
  obtain ⟨B, hB0, hB⟩ := hR.exists_bound hδ
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hγ0 := hR.γ_pos
  have hq0 := hR.q_nonneg
  obtain ⟨a, b, c', hSp, hSd⟩ := hS
  -- all deviations are bounded, uniformly
  obtain ⟨M, hM0, hM⟩ : ∃ M > 0, ∀ s e v, R.Ok s e v →
      |R.X * (s - 1)| ≤ M ∧ |R.zh s e v| ≤ M ∧ |R.yh v| ≤ M ∧
      √(w₁ * R.zh s e v ^ 2 + w₂ * (R.zh s e v * R.yh v) + w₃ * R.yh v ^ 2) / √k ≤ M := by
    have hc : ∀ f : ℝ × ℝ × ℝ → ℝ, Continuous f → ∃ M, ∀ s e v, R.Ok s e v → |f (s, e, v)| ≤ M :=
      fun f hf => by
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := ((0, 0, 0) : ℝ × ℝ × ℝ))
          (b := (B, B, B))).exists_bound_of_continuousOn hf.continuousOn
        refine ⟨M, fun s e v h => ?_⟩
        obtain ⟨h1, h2, h3, -⟩ := hB s e v h
        exact hM (s, e, v) ⟨⟨h.s_pos.le, h.e_pos.le, h.v_pos.le⟩, h1, h2, h3⟩
    obtain ⟨M₁, h1⟩ := hc (fun p => R.X * (p.1 - 1)) (by fun_prop)
    obtain ⟨M₂, h2⟩ := hc (fun p => R.zh p.1 p.2.1 p.2.2) (by unfold zh; fun_prop)
    obtain ⟨M₃, h3⟩ := hc (fun p => R.yh p.2.2) (by unfold yh; fun_prop)
    obtain ⟨M₄, h4⟩ := hc (fun p => √(w₁ * R.zh p.1 p.2.1 p.2.2 ^ 2
      + w₂ * (R.zh p.1 p.2.1 p.2.2 * R.yh p.2.2) + w₃ * R.yh p.2.2 ^ 2) / √k)
      (by unfold zh yh; fun_prop)
    refine ⟨|M₁| + |M₂| + |M₃| + |M₄| + 1, by positivity, fun s e v h => ?_⟩
    have := h1 s e v h; have := h2 s e v h; have := h3 s e v h
    have := (le_abs_self _).trans (h4 s e v h)
    have := le_abs_self M₁; have := le_abs_self M₂; have := le_abs_self M₃
    have := le_abs_self M₄
    have := abs_nonneg M₁; have := abs_nonneg M₂; have := abs_nonneg M₃; have := abs_nonneg M₄
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  -- so `F` changes little if the deviations change little
  obtain ⟨L, hL⟩ : ∃ L : NNReal, LipschitzOnWith L (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
      (Icc (-(2 * M), -(2 * M), -(2 * M)) (2 * M, 2 * M, 2 * M)) :=
    hF.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨C, hC⟩ : ∃ C, C = (L : ℝ) / √k := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨2 / c * C, by positivity, w₁, w₂, w₃, fun s e v h => ?_⟩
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
  obtain ⟨W, hW⟩ : ∃ W, W = w₁ * R.zh (s 0) (e 0) (v 0) ^ 2
    + w₂ * (R.zh (s 0) (e 0) (v 0) * R.yh (v 0)) + w₃ * R.yh (v 0) ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := hW ▸ le_trans (by positivity) (hlow _ _)
  have hWM : √W / √k ≤ M := hW ▸ (hM _ _ _ (h.ok 0 le_rfl)).2.2.2
  let ω : ℝ → ℝ := fun t => √W * Real.exp (-(c / 2) * t)
  have hω0 : ∀ t, 0 ≤ ω t := fun t => by positivity
  have hωW : ∀ t, 0 ≤ t → ω t ≤ √W := fun t ht =>
    mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.2 (by
      have := mul_nonneg hc.le ht
      linarith))
  have hdecay : ∀ t, 0 ≤ t → k * (r₁ t ^ 2 + r₂ t ^ 2) ≤ ω t ^ 2 := fun t ht => by
    have h1 := le_exp_of_deriv_le (t₀ := 0) (c := c) (a := 0)
      (fun t ht => hasDeriv_form w₁ w₂ w₃ (hr₁ t ht) (hr₂ t ht))
      (fun t _ => by
        have := hdec 0 (r₁ t) (r₂ t)
        linarith) ht
    have h2 : r₁ 0 = R.zh (s 0) (e 0) (v 0) := by simp [r₁, rest₁, h10, h00]
    have h3 : r₂ 0 = R.yh (v 0) := by simp [r₂, rest₂, h10, h00]
    have h4 : ω t ^ 2 = W * Real.exp (-c * (t - 0)) := by
      simp only [ω]
      rw [mul_pow, Real.sq_sqrt hW0, ← Real.exp_natCast_mul]
      congr 2
      push_cast
      ring
    rw [h2, h3, ← hW] at h1
    rw [h4]
    linarith [hlow (r₁ t) (r₂ t)]
  have hroot : ∀ {x y : ℝ}, 0 ≤ y → k * x ^ 2 ≤ y ^ 2 → |x| ≤ y / √k :=
    fun {x y} hy hle => by
      have h1 : |√k * x| ≤ y := abs_le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hk.le]; exact hle) hy
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.2 hk)] at h1
      rwa [le_div_iff₀' (Real.sqrt_pos.2 hk)]
  -- the disturbance
  have hdist : ∀ t, 0 ≤ t → F (R.X * (s t - 1)) (R.zh (s t) (e t) (v t)) (R.yh (v t))
      - F (R.X * (s t - 1)) ((R.ν - R.κ) * η₁ t + (R.α + R.γ) * (R.ν - 1) * η₀ t)
        (-(R.α * (η₁ t + (R.ν + R.δ) * η₀ t))) ≤ C * ω t := fun t ht => by
    have h1 := hdecay t ht
    have h2 : |r₁ t| ≤ ω t / √k := hroot (hω0 t) (by
      have : 0 ≤ k * r₂ t ^ 2 := by positivity
      linarith)
    have h3 : |r₂ t| ≤ ω t / √k := hroot (hω0 t) (by
      have : 0 ≤ k * r₁ t ^ 2 := by positivity
      linarith)
    have h4 : ω t / √k ≤ M := (div_le_div_of_nonneg_right (hωW t ht) (Real.sqrt_nonneg _)).trans hWM
    obtain ⟨m1, m2, m3, -⟩ := hM _ _ _ (h.ok t ht)
    have e1 : (R.ν - R.κ) * η₁ t + (R.α + R.γ) * (R.ν - 1) * η₀ t
        = R.zh (s t) (e t) (v t) - r₁ t := by simp only [r₁, rest₁]; ring
    have e2 : -(R.α * (η₁ t + (R.ν + R.δ) * η₀ t)) = R.yh (v t) - r₂ t := by
      simp only [r₂, rest₂]; ring
    rw [e1, e2]
    generalize R.X * (s t - 1) = x at *
    generalize R.zh (s t) (e t) (v t) = z at *
    generalize R.yh (v t) = y at *
    have n1 := abs_le.1 m1
    have n2 := abs_le.1 m2
    have n3 := abs_le.1 m3
    have n4 := abs_le.1 (h2.trans h4)
    have n5 := abs_le.1 (h3.trans h4)
    have h5 := hL.dist_le_mul (x, z, y)
      ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
      (x, z - r₁ t, y - r₂ t)
      ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
    rw [Real.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq,
      sub_sub_cancel, sub_sub_cancel] at h5
    have h6 : max 0 (max |r₁ t| |r₂ t|) ≤ ω t / √k :=
      max_le ((abs_nonneg _).trans h2) (max_le h2 h3)
    refine (le_abs_self _).trans (h5.trans ((mul_le_mul_of_nonneg_left h6 L.2).trans_eq ?_))
    rw [hC]
    change (L : ℝ) * (ω t / √k) = (L : ℝ) / √k * ω t
    ring
  let S : ℝ → ℝ := fun t => a * η₁ t ^ 2 + b * (η₁ t * η₀ t) + c' * η₀ t ^ 2
  have hSder : ∀ t, 0 ≤ t → HasDerivWithinAt S
      ((2 * a * η₁ t + b * η₀ t) * osc R.α R.κ R.γ R.δ (R.X * (s t - 1)) (η₁ t) (η₀ t)
        + (b * η₁ t + 2 * c' * η₀ t) * η₁ t) (Ici 0) t := fun t ht =>
    hasDeriv_form a b c' (hη₁ t ht).hasDerivWithinAt (hη₀ t).hasDerivWithinAt
  refine ⟨fun t => R.E * hfun (e t) + R.q / R.γ * hfun (v t) + R.X * Ψ (s t)
      + S t + 2 / c * C * ω t,
    fun t => R.E * ((1 - 1 / e t) * R.de (s t) (e t) (v t))
      + R.q / R.γ * ((1 - 1 / v t) * R.dv (e t) (v t)) + R.X * (ψ (s t) * R.ds (s t) (e t) (v t))
      + ((2 * a * η₁ t + b * η₀ t) * osc R.α R.κ R.γ R.δ (R.X * (s t - 1)) (η₁ t) (η₀ t)
        + (b * η₁ t + 2 * c' * η₀ t) * η₁ t) - C * ω t,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨hs, he, hv, -, -⟩ := h.ok t ht
    have hωd : HasDerivAt ω (-(c / 2) * ω t) t := by
      have h1 : HasDerivAt (fun t : ℝ => -(c / 2) * t) (-(c / 2)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(c / 2))
      refine (h1.exp.const_mul √W).congr_deriv ?_
      simp only [ω]; ring
    refine ((((((hasDerivAt_hfun he).comp_hasDerivWithinAt t (h.de t ht)).const_mul R.E).fun_add
      (((hasDerivAt_hfun hv).comp_hasDerivWithinAt t (h.dv t ht)).const_mul (R.q / R.γ))).fun_add
      (((hΨ (s t)).comp_hasDerivWithinAt t (h.ds t ht)).const_mul R.X)).fun_add
      (hSder t ht)).fun_add (hωd.hasDerivWithinAt.const_mul (2 / c * C))
      |>.congr_deriv ?_
    field_simp
    ring
  · obtain ⟨hs, he, hv, -, -⟩ := h.ok t ht
    have h1 := hSd (R.X * (s t - 1)) (η₁ t) (η₀ t)
    have h2 := hdist t ht
    have h3 := main_deriv hR hr (ψ (s t)) (s t) (e t) (v t)
    simp only
    rw [h3]
    unfold rate
    linarith
  · have h1 : 0 ≤ R.q / R.γ * hfun (v t) :=
      mul_nonneg (div_nonneg hq0 hγ0.le) (hfun_nonneg (h.ok t ht).v_pos)
    have h2 : 0 ≤ S t := hSp _ _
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

/-- **`Good` from a storage function.** -/
theorem good_of_form (hR : R.Valid) (hδ : 0 < R.δ) (hr : (R.α + R.κ) * R.E = 1)
    (hγ : R.γ * (R.α + R.κ) = R.α + R.γ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψs : ∀ s, 0 ≤ s → 0 ≤ (s - 1) * ψ s)
    {F : ℝ → ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hS : R.Stores F)
    (hloss : ∀ s e v, 0 ≤ s → 0 < e → 0 < v →
      R.δ * (R.X * s + (R.E * e + R.Y * v)) ≤ (R.ν + R.δ) * R.X₀ → R.X * s ≤ R.X₀ →
      R.rate ψ F s e v ≤ 0 ∧ (s ≠ 1 → R.rate ψ F s e v < 0)) :
    R.Good := by
  have hX := hR.X_pos
  have hE := hR.E_pos
  -- the primitive of `ψ`
  obtain ⟨Ψ, hΨ, hΨ1⟩ : ∃ Ψ : ℝ → ℝ, (∀ s, HasDerivAt Ψ (ψ s) s) ∧ Ψ 1 = 0 :=
    ⟨fun s => ∫ x in (1 : ℝ)..s, ψ x, fun s => hψ.integral_hasStrictDerivAt 1 s |>.hasDerivAt, by simp⟩
  have hΨ0 : ∀ s, 0 ≤ s → 0 ≤ Ψ s := fun s hs => by
    have hd : Differentiable ℝ Ψ := fun s => (hΨ s).differentiableAt
    rcases le_total s 1 with h1 | h1
    · have h2 : AntitoneOn Ψ (Icc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hd.continuous.continuousOn
          hd.differentiableOn fun x hx => ?_
        rw [interior_Icc] at hx
        rw [(hΨ x).deriv]
        have := hψs x hx.1.le
        by_contra! h3
        have := mul_pos (sub_pos.2 hx.2) h3
        linarith
      rw [← hΨ1]
      exact h2 ⟨hs, h1⟩ ⟨zero_le_one, le_rfl⟩ h1
    · have h2 : MonotoneOn Ψ (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hd.continuous.continuousOn
          hd.differentiableOn fun x hx => ?_
        rw [interior_Ici] at hx
        rw [(hΨ x).deriv]
        exact nonneg_of_mul_nonneg_right (hψs x (zero_le_one.trans hx.le)) (sub_pos.2 hx)
      rw [← hΨ1]
      exact h2 self_mem_Ici h1 h1
  obtain ⟨C, hC, w₁, w₂, w₃, hV⟩ := exists_lyapunov hR hδ hr hγ hΨ hF hS
  obtain ⟨B, hB0, hB⟩ := hR.exists_bound hδ
  have hPsi : ∀ s, 0 < s → 0 ≤ R.X * Ψ s := fun s hs => mul_nonneg hX.le (hΨ0 s hs.le)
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
      have hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ => R.rate ψ F p.1 p.2.1 p.2.2) K := by
        have he : ∀ p ∈ K, p.2.1 ≠ 0 := fun p hp => (ha0.trans_le hp.1.1.2.1).ne'
        have hv : ∀ p ∈ K, p.2.2 ≠ 0 := fun p hp => (ha0'.trans_le hp.1.1.2.2).ne'
        have hF' : Continuous fun p : ℝ × ℝ × ℝ =>
            F (R.X * (p.1 - 1)) (R.zh p.1 p.2.1 p.2.2) (R.yh p.2.2) :=
          hF.continuous.comp (f := fun p : ℝ × ℝ × ℝ =>
            (R.X * (p.1 - 1), R.zh p.1 p.2.1 p.2.2, R.yh p.2.2)) (by unfold zh yh; fun_prop)
        unfold rate
        refine ContinuousOn.sub ?_ hF'.continuousOn
        unfold inc zh
        fun_prop (disch := assumption)
      have hmem : ∀ t, 0 ≤ t → ε ≤ |s t - 1| → (s t, e t, v t) ∈ K := fun t ht hεt => by
        have h1 := h.ok t ht
        obtain ⟨h2, h3, h4, -⟩ := hB _ _ _ h1
        exact ⟨⟨⟨h1.s_pos.le, ha t ht, ha' t ht⟩, h2, h3, h4⟩, h1.total, h1.s_lt.le, hεt⟩
      rcases K.eq_empty_or_nonempty with hK0 | hK0
      · exact ⟨1, one_pos, fun t ht hεt => absurd (hmem t ht hεt) (hK0 ▸ notMem_empty _)⟩
      · obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hK0 hcont
        have h1 : R.rate ψ F p.1 p.2.1 p.2.2 < 0 :=
          (hloss _ _ _ hp.1.1.1 (ha0.trans_le hp.1.1.2.1) (ha0'.trans_le hp.1.1.2.2) hp.2.1
            hp.2.2.1).2 fun h2 => by
              have h3 : ε ≤ |p.1 - 1| := hp.2.2.2
              rw [h2, sub_self, abs_zero] at h3
              linarith
        refine ⟨_, neg_pos.2 h1, fun t ht hεt => ?_⟩
        rw [neg_neg]
        exact (hVl t ht).trans (hmax (hmem t ht hεt))
  · obtain ⟨η₁, hη₁, hnear⟩ := hR.s_near hε
    -- `h r < a` means that `r` is close to `1`
    obtain ⟨a, ha0, ha⟩ : ∃ a > 0, ∀ r, 0 < r → hfun r < a → |r - 1| < η₁ := by
      obtain ⟨b, hb⟩ : ∃ b, b = min 1 (η₁ / 3) := ⟨_, rfl⟩
      have hb0 : 0 < b := by rw [hb]; positivity
      have hb1 : b ≤ 1 := hb ▸ min_le_left _ _
      have hb2 : b ≤ η₁ / 3 := hb ▸ min_le_right _ _
      refine ⟨b ^ 2, by positivity, fun r hr h => abs_lt_of_hfun_lt hr hb0 ?_ h⟩
      have := mul_le_mul_of_nonneg_left (by linarith : b + 2 ≤ 3) hb0.le
      linarith
    let f : ℝ × ℝ × ℝ → ℝ := fun p => R.E * hfun p.2.1 + R.q / R.γ * hfun p.2.2 + R.X * Ψ p.1
      + C * √(w₁ * R.zh p.1 p.2.1 p.2.2 ^ 2 + w₂ * (R.zh p.1 p.2.1 p.2.2 * R.yh p.2.2)
        + w₃ * R.yh p.2.2 ^ 2)
    have hf1 : f (1, 1, 1) = 0 := by simp [f, hfun, hΨ1, zh, yh]
    have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun s => (hΨ s).continuousAt
    have hfc : ContinuousAt f (1, 1, 1) := by
      have h1 : ((1, 1, 1) : ℝ × ℝ × ℝ).2.1 ≠ 0 := one_ne_zero
      have h2 : ((1, 1, 1) : ℝ × ℝ × ℝ).2.2 ≠ 0 := one_ne_zero
      unfold f hfun zh yh
      fun_prop (disch := assumption)
    have h1 := hfc.tendsto
    rw [hf1] at h1
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const (mul_pos hE ha0))
    refine ⟨min η η₁, lt_min hη hη₁, fun s e v h hs he hv => hnear s e v h
      (hs.trans_le (min_le_right _ _)) (hv.trans_le (min_le_right _ _)) fun t ht => ?_⟩
    obtain ⟨V, V', hVd, hVl, hVge, hV0⟩ := hV s e v h
    have hl : ∀ t, 0 ≤ t → V' t ≤ 0 := fun t ht => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.ok t ht
      exact (hVl t ht).trans (hloss _ _ _ h1.le h2 h3 h4 h5.le).1
    have h3 : V 0 < R.E * a := by
      rw [hV0]
      refine h2 (y := (s 0, e 0, v 0)) ?_
      simp only [Prod.dist_eq, Real.dist_eq]
      exact max_lt (hs.trans_le (min_le_left _ _))
        (max_lt (he.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)))
    have h4 := le_of_deriv_nonpos hVd hl le_rfl ht
    have h5 := hPsi _ (h.ok t ht).s_pos
    exact ha _ (h.ok t ht).e_pos (lt_of_mul_lt_mul_left (by linarith [hVge t ht]) hE.le)

/-- **`Good` from passivity.** -/
theorem good_of_storage (hR : R.Valid) (hδ : 0 < R.δ) (hr : (R.α + R.κ) * R.E = 1)
    (hγ : R.γ * (R.α + R.κ) = R.α + R.γ) {c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
    (hS₀ : IsStorage R.α R.κ R.γ R.ν R.δ c₁ c₂ c₃) (hS₁ : IsStorage R.α R.κ R.γ R.ν R.δ d₁ d₂ d₃)
    (hloss : ∀ s e v, 0 ≤ s → 0 < e → 0 < v →
      R.δ * (R.X * s + (R.E * e + R.Y * v)) ≤ (R.ν + R.δ) * R.X₀ → R.X * s ≤ R.X₀ →
      R.loss c₁ c₂ c₃ d₁ d₂ d₃ s e v ≤ 0 ∧ (s ≠ 1 → R.loss c₁ c₂ c₃ d₁ d₂ d₃ s e v < 0)) :
    R.Good := by
  have hX := hR.X_pos
  have hq0 := hR.q_nonneg
  have hq1 : 0 ≤ 1 - R.q := sub_nonneg.2 hR.q_le_one
  have hψ : ∀ g : ℝ, psi R.δ g = (g - 1) * ((R.δ * (g + 1) + 2) / (1 + R.δ)) := fun g => by
    unfold psi; ring
  refine good_of_form hR hδ hr hγ (ψ := fun s => psi R.δ √s) (F := fun x z y => R.δ / R.X * (x *
    ((1 - R.q) * (c₁ * z + c₂ * y + c₃ * x) + R.q * (d₁ * z + d₂ * y + d₃ * x)))) ?_ (fun s hs => ?_)
    (by fun_prop) ?_ fun s e v hs he hv h1 h2 => ?_
  · unfold psi; fun_prop
  · obtain ⟨g, hg, rfl⟩ : ∃ g, 0 ≤ g ∧ s = g ^ 2 := ⟨√s, Real.sqrt_nonneg _, (Real.sq_sqrt hs).symm⟩
    simp only [Real.sqrt_sq hg]
    rw [hψ]
    have h1 : (g ^ 2 - 1) * ((g - 1) * ((R.δ * (g + 1) + 2) / (1 + R.δ)))
        = (g - 1) ^ 2 * (g + 1) * ((R.δ * (g + 1) + 2) / (1 + R.δ)) := by ring
    rw [h1]; positivity
  · obtain ⟨a, b, c, hp, hd⟩ := hS₀
    obtain ⟨a', b', c', hp', hd'⟩ := hS₁
    have hk : 0 ≤ R.δ / R.X := by positivity
    refine ⟨R.δ / R.X * ((1 - R.q) * a + R.q * a'), R.δ / R.X * ((1 - R.q) * b + R.q * b'),
      R.δ / R.X * ((1 - R.q) * c + R.q * c'), fun η₁ η₀ => ?_, fun xh η₁ η₀ => ?_⟩
    · have := mul_nonneg hk (add_nonneg (mul_nonneg hq1 (hp η₁ η₀)) (mul_nonneg hq0 (hp' η₁ η₀)))
      linarith
    · obtain ⟨z, hz⟩ : ∃ z, z = (R.ν - R.κ) * η₁ + (R.α + R.γ) * (R.ν - 1) * η₀ := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = -(R.α * (η₁ + (R.ν + R.δ) * η₀)) := ⟨_, rfl⟩
      have h1 := hd xh z y η₁ η₀
      have h2 := hd' xh z y η₁ η₀
      have r1 : rest₁ R.α R.κ R.γ R.ν z η₁ η₀ = 0 := by unfold rest₁; rw [hz, sub_self]
      have r2 : rest₂ R.α R.ν R.δ y η₁ η₀ = 0 := by unfold rest₂; rw [hy, neg_add_cancel]
      rw [r1, r2] at h1 h2
      have h3 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hq1)
        (mul_le_mul_of_nonneg_left h2 hq0)) hk
      rw [← hz, ← hy]
      linarith
  · have key : R.rate (fun s => psi R.δ √s) (fun x z y => R.δ / R.X * (x *
        ((1 - R.q) * (c₁ * z + c₂ * y + c₃ * x) + R.q * (d₁ * z + d₂ * y + d₃ * x)))) s e v
        = R.loss c₁ c₂ c₃ d₁ d₂ d₃ s e v := by
      rw [loss_eq hR hs he hv]
      unfold rate out
      field_simp
    rw [key]
    exact hloss s e v hs he hv h1 h2

end Rates

end SIRS.VaccinatedStages
