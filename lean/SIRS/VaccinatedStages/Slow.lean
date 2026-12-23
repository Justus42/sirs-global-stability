module

public import SIRS.VaccinatedStages.Passive
public import SIRS.TwoStage.OneCity

@[expose] public section

/-!
# Two infectious stages with vaccination: slow vaccination

If vaccination is slower than recovery, the model is a model without vaccination, with more births and
slower recovery. The number `X₀ - x - a - y`, which plays the role of the immune people there, is a
combination with positive weights of two quantities `ℓ = c y + d (X₀ - x - a - y)` with
`ℓ' = P (X₀ - x) - (P + ν) ℓ` and `δ < P`. The Lyapunov function is a sum of terms `h r = r - 1 - log r`
in the ratios of `x`, `a`, `y` and of both quantities `ℓ` to the equilibrium.

`good_of_slow`: `Rates.Good` holds if `ν < γ` and `δ (κ - ν) < (γ - ν) (α + κ - ν)`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages

/-- The coefficients of a quantity `ℓ`. Here `γ`, `κ` are the recovery rates minus `ν`. -/
structure IsObs (α κ γ δ c d P : ℝ) : Prop where
  lt : δ < P
  eq_a : c * α + d * κ = P
  eq_y : c * (P - γ) = P - d * γ
  eq_z : d * (P - δ) = P

/-- There are two such quantities, and `X₀ - x - a - y` is a combination with weights `≥ 0`. -/
theorem exists_obs {α κ γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) (hκ : γ ≤ κ)
    (h : δ * κ < γ * (α + κ)) :
    ∃ c₁ d₁ P₁ w₁ c₂ d₂ P₂ w₂ : ℝ, IsObs α κ γ δ c₁ d₁ P₁ ∧ IsObs α κ γ δ c₂ d₂ P₂ ∧
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₁ * c₁ + w₂ * c₂ = 0 ∧ w₁ * d₁ + w₂ * d₂ = 1 := by
  rcases hκ.eq_or_lt with rfl | hκ
  · have h1 : IsObs α γ γ δ 0 ((δ + γ) / γ) (δ + γ) :=
      ⟨by linarith, by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
    refine ⟨_, _, _, γ / (δ + γ) / 2, _, _, _, γ / (δ + γ) / 2, h1, h1, by positivity,
      by positivity, by ring, ?_⟩
    field_simp
    norm_num
  · -- the two zeros of a quadratic polynomial
    let f : ℝ → ℝ := fun P => P ^ 2 - (δ + γ + α + κ) * P + (δ * γ + α * δ + α * γ + κ * γ)
    have hf : Continuous f := by fun_prop
    have f1 : 0 < f δ := by simp only [f]; linarith
    have f2 : f (δ + γ) < 0 := by
      have := mul_pos hδ (sub_pos.2 hκ)
      simp only [f]; linarith
    obtain ⟨P, ⟨hP1, hP2⟩, hP⟩ : ∃ P ∈ Ioo δ (δ + γ), f P = 0 :=
      intermediate_value_Ioo' (by linarith) hf.continuousOn ⟨f2, f1⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = δ + γ + α + κ - P := ⟨_, rfl⟩
    have hQ0 : f Q = 0 := by rw [← hP, hQ]; simp only [f]; ring
    have hPQ : P * Q = δ * γ + α * δ + α * γ + κ * γ := by
      simp only [f] at hP; rw [hQ]; linarith
    have hQ1 : δ + γ < Q := by
      have h1 : (δ + γ - P) * (δ + γ - Q) = f (δ + γ) := by
        simp only [f]; rw [← hPQ, hQ]; ring
      by_contra! h2
      have := mul_nonneg (sub_nonneg.2 hP2.le) (sub_nonneg.2 h2)
      linarith
    have hPγ : γ < P := by
      have h1 : (P - γ) * (Q - γ) = α * δ := by linear_combination hPQ - γ * hQ
      exact sub_pos.1 (pos_of_mul_pos_left (h1 ▸ mul_pos hα hδ) (by linarith))
    have key : ∀ {P}, δ < P → γ < P → f P = 0 →
        IsObs α κ γ δ (P * (P - δ - γ) / ((P - δ) * (P - γ))) (P / (P - δ)) P := fun {P} h1 h2 h3 => by
      have h4 : P - δ ≠ 0 := by linarith
      have h5 : P - γ ≠ 0 := by linarith
      simp only [f] at h3
      refine ⟨h1, ?_, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ (mul_ne_zero h4 h5) h4,
          div_eq_iff (mul_ne_zero (mul_ne_zero h4 h5) h4)]
        linear_combination -(P * (P - δ)) * h3
      · field_simp
      · field_simp
    have k1 := key hP1 hPγ hP
    have k2 := key (by linarith) (by linarith) hQ0
    obtain ⟨c₁, hc₁⟩ : ∃ c, c = P * (P - δ - γ) / ((P - δ) * (P - γ)) := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c, c = Q * (Q - δ - γ) / ((Q - δ) * (Q - γ)) := ⟨_, rfl⟩
    have c1 : c₁ < 0 := by
      rw [hc₁]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_pos (by linarith) (by linarith))
    have c2 : 0 < c₂ := by
      rw [hc₂]
      exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    have d1 : 0 < P / (P - δ) := div_pos (by linarith) (by linarith)
    have d2 : 0 < Q / (Q - δ) := div_pos (by linarith) (by linarith)
    rw [← hc₁] at k1
    rw [← hc₂] at k2
    have hD : 0 < c₂ * (P / (P - δ)) - c₁ * (Q / (Q - δ)) := by
      have := mul_pos c2 d1
      have := mul_neg_of_neg_of_pos c1 d2
      linarith
    generalize P / (P - δ) = d₁ at *
    generalize Q / (Q - δ) = d₂ at *
    refine ⟨c₁, d₁, P, c₂ / (c₂ * d₁ - c₁ * d₂), c₂, d₂, Q, -c₁ / (c₂ * d₁ - c₁ * d₂), k1, k2,
      by positivity, div_nonneg (by linarith) hD.le, by ring, ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD.ne']
    ring

/-- What the infection contributes. -/
theorem infection_le {q s e v : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 < s) (he : 0 < e)
    (hv : 0 < v) :
    -(1 - 1 / s) * (s * ((1 - q) * e + q * v))
        + (1 - 1 / e) * (s * ((1 - q) * e + q * v) - e) + q * ((1 - 1 / v) * (e - v))
      ≤ -Real.log s := by
  have h1 : -(1 - 1 / s) * (s * ((1 - q) * e + q * v))
        + (1 - 1 / e) * (s * ((1 - q) * e + q * v) - e) + q * ((1 - 1 / v) * (e - v))
      = (1 - q) * (1 - s) + q * (2 - s * v / e - e / v) := by field_simp; ring
  have h2 := Real.log_le_sub_one_of_pos hs
  have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < s * v / e)
  have h4 := Real.log_le_sub_one_of_pos (by positivity : 0 < e / v)
  have h5 : Real.log s = Real.log (s * v / e) + Real.log (e / v) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h6 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hq1)
  have h7 := mul_le_mul_of_nonneg_left (by linarith : Real.log s ≤ s * v / e + e / v - 2) hq0
  rw [h1]
  linarith

/-- What the return from immunity contributes. `x` is the ratio of the susceptible people to their
number without infection, and `x'` its value at the equilibrium. -/
theorem return_eq {x' s n : ℝ} (hs : 0 < s) (hn : 0 < n) :
    (1 - 1 / s) * n - Real.log s + (1 - 1 / n) * (1 - x' * s - (1 - x') * n)
      = -TwoStage.immuneLoss (x' * s) s n := by
  unfold TwoStage.immuneLoss hfun
  rw [Real.log_div hn.ne' hs.ne', one_div, one_div, Real.log_inv, Real.log_inv]
  field_simp
  ring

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

variable {R : Rates} {s e v : ℝ → ℝ} {c d P : ℝ}

/-- A quantity `ℓ = c y + d (X₀ - x - a - y)`. -/
def obs (R : Rates) (c d s e v : ℝ) : ℝ :=
  c * (R.Y * v) + d * (R.X₀ - R.X * s - (R.E * e + R.Y * v))

theorem Traj.hasDeriv_obs (hR : R.Valid) (hO : IsObs R.α (R.κ - R.ν) (R.γ - R.ν) R.δ c d P)
    (h : R.Traj s e v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => R.obs c d (s t) (e t) (v t))
      (P * (R.X₀ - R.X * s t) - (P + R.ν) * R.obs c d (s t) (e t) (v t)) (Ici 0) t := by
  refine ((((h.dv t ht).const_mul R.Y).const_mul c).fun_add ((((h.ds t ht).const_mul
    R.X).const_sub R.X₀ |>.fun_sub (((h.de t ht).const_mul R.E).fun_add
      ((h.dv t ht).const_mul R.Y))).const_mul d)).congr_deriv ?_
  have h1 : R.X * R.ds (s t) (e t) (v t) = -((R.ν + R.δ) * (R.X * (s t - 1)))
      - R.δ * (R.E * (e t - 1) + R.Y * (v t - 1))
      - (R.α + R.κ) * R.E * (R.inc (s t) (e t) (v t) - 1) := by
    rw [Rates.ds, mul_div_cancel₀ _ hR.X_pos.ne']
  obtain ⟨-, h2, h3, h4⟩ := hO
  rw [h1]
  unfold Rates.de Rates.dv obs
  linear_combination (R.E * e t) * h2 + (R.Y * v t) * h3
    + (R.X₀ - R.X * s t - (R.E * e t + R.Y * v t)) * h4 + d * hR.balance - (c - d) * e t * hR.eq_Y

theorem obs_star (hR : R.Valid) (hO : IsObs R.α (R.κ - R.ν) (R.γ - R.ν) R.δ c d P) :
    (P + R.ν) * R.obs c d 1 1 1 = P * (R.X₀ - R.X) := by
  obtain ⟨-, h2, h3, h4⟩ := hO
  unfold obs
  linear_combination R.E * h2 + R.Y * h3
    + (R.X₀ - R.X - (R.E + R.Y)) * h4 + d * hR.balance - (c - d) * hR.eq_Y

theorem obs_star_pos (hR : R.Valid) (hO : IsObs R.α (R.κ - R.ν) (R.γ - R.ν) R.δ c d P) :
    0 < R.obs c d 1 1 1 := by
  have hP := hR.δ_pos.trans hO.lt
  have hPν : 0 < P + R.ν := add_pos_of_pos_of_nonneg hP hR.ν_nonneg
  have h1 : 0 < (P + R.ν) * R.obs c d 1 1 1 := by
    rw [obs_star hR hO]; exact mul_pos hP (sub_pos.2 hR.X_lt)
  exact pos_of_mul_pos_right h1 hPν.le

/-- A positive quantity `ℓ` stays positive. -/
theorem Traj.obs_pos (hR : R.Valid) (hO : IsObs R.α (R.κ - R.ν) (R.γ - R.ν) R.δ c d P)
    (h : R.Traj s e v) (h0 : 0 < R.obs c d (s 0) (e 0) (v 0)) {t : ℝ} (ht : 0 ≤ t) :
    0 < R.obs c d (s t) (e t) (v t) :=
  pos_of_deriv_ge (c := P + R.ν) (f := fun t => R.obs c d (s t) (e t) (v t))
    (fun _ ht => h.hasDeriv_obs hR hO ht) (fun t ht => by
      have := mul_pos (hR.δ_pos.trans hO.lt) (sub_pos.2 (h.ok t ht).s_lt)
      linarith) h0 ht

/-- Every quantity `ℓ` becomes positive. -/
theorem Traj.obs_eventually_pos (hR : R.Valid)
    (hO : IsObs R.α (R.κ - R.ν) (R.γ - R.ν) R.δ c d P) (h : R.Traj s e v) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → 0 < R.obs c d (s t) (e t) (v t) := by
  have hP := hR.δ_pos.trans hO.lt
  have hX := hR.X_pos
  obtain ⟨N₀, hN₀⟩ : ∃ N, N = R.X₀ - R.X * s 0 := ⟨_, rfl⟩
  have hN₀0 : 0 < N₀ := by rw [hN₀]; exact sub_pos.2 (h.ok 0 le_rfl).s_lt
  -- the number of people who are not susceptible decays at most at the rate `ν + δ`
  have hN : ∀ t, 0 ≤ t → N₀ * Real.exp (-(R.ν + R.δ) * t) ≤ R.X₀ - R.X * s t := fun t ht => by
    have h1 := le_exp_of_deriv_le (t₀ := 0) (c := R.ν + R.δ) (a := 0)
      (f := fun t => R.X * s t - R.X₀) (fun t ht => ((h.ds t ht).const_mul R.X).sub_const R.X₀)
      (fun t ht => by
        have h1 : R.X * R.ds (s t) (e t) (v t) = -((R.ν + R.δ) * (R.X * (s t - 1)))
            - R.δ * (R.E * (e t - 1) + R.Y * (v t - 1))
            - (R.α + R.κ) * R.E * (R.inc (s t) (e t) (v t) - 1) := by
          rw [Rates.ds, mul_div_cancel₀ _ hX.ne']
        obtain ⟨h2, h3, h4, -, -⟩ := h.ok t ht
        have t1 : 0 ≤ R.δ * (R.E * e t + R.Y * v t) := by
          have := hR.δ_pos; have := hR.E_pos; have := hR.Y_pos
          positivity
        have t2 : 0 ≤ (R.α + R.κ) * R.E * R.inc (s t) (e t) (v t) := by
          have := hR.r_pos; have := hR.E_pos; have := hR.q_nonneg
          have := sub_nonneg.2 hR.q_le_one
          unfold inc
          positivity
        rw [h1]
        linarith [hR.balance]) ht
    simp only [sub_zero] at h1
    rw [hN₀]
    linarith
  let φ : ℝ → ℝ := fun t => -(R.obs c d (s t) (e t) (v t) * Real.exp ((P + R.ν) * t))
  have hφ : ∀ t, 0 ≤ t → HasDerivWithinAt φ
      (-(P * (R.X₀ - R.X * s t) * Real.exp ((P + R.ν) * t))) (Ici 0) t := fun t ht => by
    have h1 : HasDerivAt (fun t => Real.exp ((P + R.ν) * t))
        (Real.exp ((P + R.ν) * t) * (P + R.ν)) t := by
      simpa using ((hasDerivAt_id t).const_mul (P + R.ν)).exp
    refine ((h.hasDeriv_obs hR hO ht).fun_mul h1.hasDerivWithinAt).fun_neg.congr_deriv ?_
    ring
  have hφ' : ∀ t, 0 ≤ t → -(P * (R.X₀ - R.X * s t) * Real.exp ((P + R.ν) * t)) ≤ -(P * N₀) :=
    fun t ht => by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hN t ht) hP.le)
        (Real.exp_pos ((P + R.ν) * t)).le
      have h2 : P * (N₀ * Real.exp (-(R.ν + R.δ) * t)) * Real.exp ((P + R.ν) * t)
          = P * N₀ * Real.exp ((P - R.δ) * t) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← mul_assoc]
        congr 2
        ring
      have h3 : 1 ≤ Real.exp ((P - R.δ) * t) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.2 hO.lt.le) ht)
      have h4 := le_mul_of_one_le_right (mul_pos hP hN₀0).le h3
      linarith
  have hPN : 0 < P * N₀ := mul_pos hP hN₀0
  refine ⟨(|φ 0| + 1) / (P * N₀), by positivity, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have h1 := le_add_of_deriv_le hφ le_rfl ht0 fun τ hτ => hφ' τ hτ.1
  rw [div_le_iff₀ hPN] at ht
  have h2 : φ t < 0 := by linarith [le_abs_self (φ 0)]
  exact pos_of_mul_pos_left (neg_neg_iff_pos.1 h2) (Real.exp_pos _).le

/-- **The Lyapunov function for slow vaccination.** -/
theorem exists_lyapunov_slow (hR : R.Valid) {c₁ d₁ P₁ w₁ c₂ d₂ P₂ w₂ : ℝ}
    (hO₁ : IsObs R.α (R.κ - R.ν) (R.γ - R.ν) R.δ c₁ d₁ P₁)
    (hO₂ : IsObs R.α (R.κ - R.ν) (R.γ - R.ν) R.δ c₂ d₂ P₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hc : w₁ * c₁ + w₂ * c₂ = 0) (hd : w₁ * d₁ + w₂ * d₂ = 1) :
    ∃ a > 0, ∃ f : ℝ × ℝ × ℝ → ℝ, f (1, 1, 1) = 0 ∧ ContinuousAt f (1, 1, 1) ∧
      ∀ s e v, R.Traj s e v → (∀ t, 0 ≤ t → 0 < R.obs c₁ d₁ (s t) (e t) (v t)) →
        (∀ t, 0 ≤ t → 0 < R.obs c₂ d₂ (s t) (e t) (v t)) → ∃ V' : ℝ → ℝ,
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun t => f (s t, e t, v t)) (V' t) (Ici 0) t) ∧
        (∀ t, 0 ≤ t → V' t ≤ -(a * (s t - 1) ^ 2)) ∧
        ∀ t, 0 ≤ t → R.X * hfun (s t) ≤ f (s t, e t, v t) := by
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hδ := hR.δ_pos
  have hν := hR.ν_nonneg
  have hγ0 := hR.γ_pos
  have hr := hR.r_pos
  have hq0 := hR.q_nonneg
  have hX₀ : 0 < R.X₀ := hX.trans hR.X_lt
  obtain ⟨N, hN⟩ : ∃ N, N = R.X₀ - R.X := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact sub_pos.2 hR.X_lt
  obtain ⟨L₁, hL₁⟩ : ∃ L, L = R.obs c₁ d₁ 1 1 1 := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = R.obs c₂ d₂ 1 1 1 := ⟨_, rfl⟩
  have hL₁0 : 0 < L₁ := hL₁ ▸ obs_star_pos hR hO₁
  have hL₂0 : 0 < L₂ := hL₂ ▸ obs_star_pos hR hO₂
  have e₁ : (P₁ + R.ν) * L₁ = P₁ * N := by rw [hL₁, hN]; exact obs_star hR hO₁
  have e₂ : (P₂ + R.ν) * L₂ = P₂ * N := by rw [hL₂, hN]; exact obs_star hR hO₂
  have p₁ : 0 < P₁ + R.ν := add_pos_of_pos_of_nonneg (hδ.trans hO₁.lt) hν
  have p₂ : 0 < P₂ + R.ν := add_pos_of_pos_of_nonneg (hδ.trans hO₂.lt) hν
  -- the combination of the two quantities
  have hcomb : ∀ s e v, w₁ * R.obs c₁ d₁ s e v + w₂ * R.obs c₂ d₂ s e v
      = R.X₀ - R.X * s - (R.E * e + R.Y * v) := fun s e v => by
    unfold obs
    linear_combination (R.Y * v) * hc + (R.X₀ - R.X * s - (R.E * e + R.Y * v)) * hd
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = w₁ * L₁ + w₂ * L₂ := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    rcases hw₁.eq_or_lt with h1 | h1
    · have h2 : 0 < w₂ := hw₂.lt_of_ne' fun h2 => by rw [← h1, h2] at hd; linarith
      rw [hZ, ← h1]; positivity
    · rw [hZ]; positivity
  have hJ : (R.α + R.κ) * R.E = R.ν * N + R.δ * Z := by
    rw [hZ, hL₁, hL₂, hcomb, hN]
    linear_combination -hR.balance
  let f : ℝ × ℝ × ℝ → ℝ := fun p => R.X * hfun p.1 + R.E * hfun p.2.1
    + R.q * ((R.α + R.κ) * R.E) / R.γ * hfun p.2.2
    + R.δ * N / R.X₀ * (w₁ * L₁ / (P₁ + R.ν) * hfun (R.obs c₁ d₁ p.1 p.2.1 p.2.2 / L₁)
      + w₂ * L₂ / (P₂ + R.ν) * hfun (R.obs c₂ d₂ p.1 p.2.1 p.2.2 / L₂))
  refine ⟨R.δ * Z * (R.X / R.X₀) ^ 2 / 4, by positivity, f, ?_, ?_, fun s e v h h1 h2 => ?_⟩
  · simp only [f]
    rw [← hL₁, ← hL₂, div_self hL₁0.ne', div_self hL₂0.ne', hfun_one]
    ring
  · have h1 : ((1, 1, 1) : ℝ × ℝ × ℝ).1 ≠ 0 := one_ne_zero
    have h2 : ((1, 1, 1) : ℝ × ℝ × ℝ).2.1 ≠ 0 := one_ne_zero
    have h3 : ((1, 1, 1) : ℝ × ℝ × ℝ).2.2 ≠ 0 := one_ne_zero
    have h4 : R.obs c₁ d₁ ((1, 1, 1) : ℝ × ℝ × ℝ).1 ((1, 1, 1) : ℝ × ℝ × ℝ).2.1
        ((1, 1, 1) : ℝ × ℝ × ℝ).2.2 / L₁ ≠ 0 := (div_pos (hL₁ ▸ hL₁0) hL₁0).ne'
    have h5 : R.obs c₂ d₂ ((1, 1, 1) : ℝ × ℝ × ℝ).1 ((1, 1, 1) : ℝ × ℝ × ℝ).2.1
        ((1, 1, 1) : ℝ × ℝ × ℝ).2.2 / L₂ ≠ 0 := (div_pos (hL₂ ▸ hL₂0) hL₂0).ne'
    unfold obs at h4 h5
    unfold f hfun obs
    fun_prop (disch := assumption)
  · refine ⟨fun t => R.X * ((1 - 1 / s t) * R.ds (s t) (e t) (v t))
      + R.E * ((1 - 1 / e t) * R.de (s t) (e t) (v t))
      + R.q * ((R.α + R.κ) * R.E) / R.γ * ((1 - 1 / v t) * R.dv (e t) (v t))
      + R.δ * N / R.X₀ * (w₁ * L₁ / (P₁ + R.ν) * ((1 - 1 / (R.obs c₁ d₁ (s t) (e t) (v t) / L₁))
          * ((P₁ * (R.X₀ - R.X * s t) - (P₁ + R.ν) * R.obs c₁ d₁ (s t) (e t) (v t)) / L₁))
        + w₂ * L₂ / (P₂ + R.ν) * ((1 - 1 / (R.obs c₂ d₂ (s t) (e t) (v t) / L₂))
          * ((P₂ * (R.X₀ - R.X * s t) - (P₂ + R.ν) * R.obs c₂ d₂ (s t) (e t) (v t)) / L₂))),
      fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨hs, he, hv, -, -⟩ := h.ok t ht
      exact ((((hasDerivAt_hfun hs).comp_hasDerivWithinAt t (h.ds t ht)).const_mul R.X).fun_add
        (((hasDerivAt_hfun he).comp_hasDerivWithinAt t (h.de t ht)).const_mul R.E)).fun_add
        (((hasDerivAt_hfun hv).comp_hasDerivWithinAt t (h.dv t ht)).const_mul _) |>.fun_add
        (((((hasDerivAt_hfun (div_pos (h1 t ht) hL₁0)).comp_hasDerivWithinAt t
          ((h.hasDeriv_obs hR hO₁ ht).div_const L₁)).const_mul _).fun_add
          (((hasDerivAt_hfun (div_pos (h2 t ht) hL₂0)).comp_hasDerivWithinAt t
          ((h.hasDeriv_obs hR hO₂ ht).div_const L₂)).const_mul _)).const_mul _)
    · obtain ⟨hs, he, hv, -, hsX⟩ := h.ok t ht
      have h1 := h1 t ht
      have h2 := h2 t ht
      have hz := hcomb (s t) (e t) (v t)
      simp only
      generalize s t = s at *
      generalize e t = e at *
      generalize v t = v at *
      obtain ⟨n₁, hn₁⟩ : ∃ n, n = R.obs c₁ d₁ s e v / L₁ := ⟨_, rfl⟩
      obtain ⟨n₂, hn₂⟩ : ∃ n, n = R.obs c₂ d₂ s e v / L₂ := ⟨_, rfl⟩
      have n1 : 0 < n₁ := by rw [hn₁]; positivity
      have n2 : 0 < n₂ := by rw [hn₂]; positivity
      have o₁ : R.obs c₁ d₁ s e v = L₁ * n₁ := by rw [hn₁]; field_simp
      have o₂ : R.obs c₂ d₂ s e v = L₂ * n₂ := by rw [hn₂]; field_simp
      rw [← hn₁, ← hn₂, o₁, o₂]
      rw [o₁, o₂] at hz
      -- the two terms of the quantities `ℓ`
      have key : ∀ {w L P n : ℝ}, 0 < L → 0 < P + R.ν → (P + R.ν) * L = P * N →
          R.δ * N / R.X₀ * (w * L / (P + R.ν) * ((1 - 1 / n)
            * ((P * (R.X₀ - R.X * s) - (P + R.ν) * (L * n)) / L)))
          = R.δ * (w * L) * ((1 - 1 / n) * (1 - R.X / R.X₀ * s - (1 - R.X / R.X₀) * n)) := by
        intro w L P n hL hP heq
        have t1 : N * (P * (R.X₀ - R.X * s) - (P + R.ν) * (L * n))
            = (P + R.ν) * L * (R.X₀ - R.X * s - N * n) := by
          linear_combination -(R.X₀ - R.X * s) * heq
        have t2 : 1 - R.X / R.X₀ * s - (1 - R.X / R.X₀) * n = (R.X₀ - R.X * s - N * n) / R.X₀ := by
          rw [hN]; field_simp
        rw [t2]
        calc _ = R.δ * w * (1 - 1 / n) / (R.X₀ * (P + R.ν))
              * (N * (P * (R.X₀ - R.X * s) - (P + R.ν) * (L * n))) := by field_simp
          _ = _ := by rw [t1]; field_simp
      rw [mul_add (R.δ * N / R.X₀), key hL₁0 p₁ e₁, key hL₂0 p₂ e₂]
      have i₁ := return_eq (x' := R.X / R.X₀) hs n1
      have i₂ := return_eq (x' := R.X / R.X₀) hs n2
      -- the infection
      have hJ0 : 0 < (R.α + R.κ) * R.E := by positivity
      have j1 := mul_le_mul_of_nonneg_left (infection_le hq0 hR.q_le_one hs he hv) hJ0.le
      have hds : R.X * R.ds s e v = R.ν * (R.X₀ - R.X * s)
          + R.δ * (w₁ * (L₁ * n₁) + w₂ * (L₂ * n₂)) - (R.α + R.κ) * R.E * R.inc s e v := by
        rw [Rates.ds, mul_div_cancel₀ _ hX.ne', hz]
        linear_combination -hR.balance
      have j2 : R.X * ((1 - 1 / s) * R.ds s e v) + R.E * ((1 - 1 / e) * R.de s e v)
          + R.q * ((R.α + R.κ) * R.E) / R.γ * ((1 - 1 / v) * R.dv e v)
          = (1 - 1 / s) * (R.ν * (R.X₀ - R.X * s) + R.δ * (w₁ * (L₁ * n₁) + w₂ * (L₂ * n₂)))
            + (R.α + R.κ) * R.E * (-(1 - 1 / s) * (s * ((1 - R.q) * e + R.q * v))
              + (1 - 1 / e) * (s * ((1 - R.q) * e + R.q * v) - e)
              + R.q * ((1 - 1 / v) * (e - v))) := by
        have t1 : R.X * ((1 - 1 / s) * R.ds s e v) = (1 - 1 / s) * (R.X * R.ds s e v) := by ring
        have t2 : R.q * ((R.α + R.κ) * R.E) / R.γ * ((1 - 1 / v) * R.dv e v)
            = (R.α + R.κ) * R.E * (R.q * ((1 - 1 / v) * (e - v))) := by
          unfold Rates.dv; field_simp
        rw [t1, t2, hds]
        unfold Rates.de inc
        ring
      rw [j2]
      -- births
      have b1 : (1 - 1 / s) * (R.X₀ - R.X * s) - N * Real.log s ≤ 0 := by
        have t1 := mul_nonneg hX₀.le (hfun_nonneg (one_div_pos.2 hs))
        have t2 := mul_nonneg hX.le (hfun_nonneg hs)
        have t3 : (1 - 1 / s) * (R.X₀ - R.X * s) - N * Real.log s
            = -(R.X₀ * hfun (1 / s)) - R.X * hfun s := by
          rw [hN]
          unfold hfun
          rw [one_div, Real.log_inv]
          field_simp
          ring
        linarith
      have b2 := mul_nonpos_of_nonneg_of_nonpos hν b1
      -- the return from immunity
      have hx1 : R.X / R.X₀ * s ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hX₀]; exact hsX.le
      have hXX : R.X / R.X₀ ≤ 1 := (div_le_one hX₀).2 hR.X_lt.le
      have hge : ∀ {n}, 0 < n → (R.X / R.X₀) ^ 2 / 4 * (s - 1) ^ 2
          ≤ TwoStage.immuneLoss (R.X / R.X₀ * s) s n := fun {n} hn => by
        have t1 := TwoStage.sq_le_hfun (div_pos hX hX₀) hXX hs hx1
        have t2 : 0 ≤ (1 - R.X / R.X₀ * s) * (hfun (n / s) + hfun (1 / n)) :=
          mul_nonneg (sub_nonneg.2 hx1) (add_nonneg (hfun_nonneg (div_pos hn hs))
            (hfun_nonneg (one_div_pos.2 hn)))
        unfold TwoStage.immuneLoss
        linarith
      have g1 := mul_le_mul_of_nonneg_left (hge n1) (by positivity : 0 ≤ R.δ * (w₁ * L₁))
      have g2 := mul_le_mul_of_nonneg_left (hge n2) (by positivity : 0 ≤ R.δ * (w₂ * L₂))
      have g3 : R.δ * Z * (R.X / R.X₀) ^ 2 / 4 * (s - 1) ^ 2
          = R.δ * (w₁ * L₁) * ((R.X / R.X₀) ^ 2 / 4 * (s - 1) ^ 2)
            + R.δ * (w₂ * L₂) * ((R.X / R.X₀) ^ 2 / 4 * (s - 1) ^ 2) := by rw [hZ]; ring
      rw [g3]
      rw [hJ] at j1 ⊢
      rw [hZ] at j1 ⊢
      linear_combination j1 + b2 + g1 + g2 + R.δ * (w₁ * L₁) * i₁ + R.δ * (w₂ * L₂) * i₂
    · obtain ⟨hs, he, hv, -, -⟩ := h.ok t ht
      have t1 := mul_nonneg hE.le (hfun_nonneg he)
      have t2 := mul_nonneg (by positivity : 0 ≤ R.q * ((R.α + R.κ) * R.E) / R.γ) (hfun_nonneg hv)
      have t3 := mul_nonneg (by positivity : 0 ≤ w₁ * L₁ / (P₁ + R.ν))
        (hfun_nonneg (div_pos (h1 t ht) hL₁0))
      have t4 := mul_nonneg (by positivity : 0 ≤ w₂ * L₂ / (P₂ + R.ν))
        (hfun_nonneg (div_pos (h2 t ht) hL₂0))
      have t5 := mul_nonneg (by positivity : 0 ≤ R.δ * N / R.X₀) (add_nonneg t3 t4)
      simp only [f]
      linarith

/-- **The case of slow vaccination.** -/
theorem good_of_slow (hR : R.Valid) (hν : R.ν < R.γ)
    (h : R.δ * (R.κ - R.ν) < (R.γ - R.ν) * (R.α + R.κ - R.ν)) : R.Good := by
  have hX := hR.X_pos
  obtain ⟨c₁, d₁, P₁, w₁, c₂, d₂, P₂, w₂, hO₁, hO₂, hw₁, hw₂, hc, hd⟩ :=
    exists_obs (κ := R.κ - R.ν) (γ := R.γ - R.ν) hR.α_pos (sub_pos.2 hν) hR.δ_pos
      (sub_le_sub_right hR.γ_le_κ _) (by linarith)
  obtain ⟨a, ha, f, hf1, hfc, hf⟩ := exists_lyapunov_slow hR hO₁ hO₂ hw₁ hw₂ hc hd
  refine ⟨fun s e v hT => ?_, fun ε hε => ?_⟩
  · obtain ⟨T₁, hT₁, h1⟩ := hT.obs_eventually_pos hR hO₁
    obtain ⟨T₂, hT₂, h2⟩ := hT.obs_eventually_pos hR hO₂
    have hT0 : 0 ≤ max T₁ T₂ := hT₁.trans (le_max_left _ _)
    have hT' := hT.shift hT0
    obtain ⟨V', hV, hV', hVge⟩ := hf _ _ _ hT'
      (fun t ht => h1 _ ((le_max_left _ _).trans (le_add_of_nonneg_right ht)))
      (fun t ht => h2 _ ((le_max_right _ _).trans (le_add_of_nonneg_right ht)))
    obtain ⟨B, hB0, hB⟩ := hR.exists_bound
    have h3 := tendsto_of_loss (B := 0) hV (fun t ht => (hV' t ht).trans (by
      have := mul_nonneg ha.le (sq_nonneg (s (max T₁ T₂ + t) - 1))
      linarith)) (fun t ht => (mul_nonneg hX.le (hfun_nonneg (hT'.ok t ht).s_pos)).trans (hVge t ht))
      hT'.ds (fun t ht => (hB _ _ _ (hT'.ok t ht)).2.2.2) fun ε hε =>
        ⟨a * ε ^ 2, by positivity, fun t ht hεt => (hV' t ht).trans (by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hεt 2) ha.le
          rw [sq_abs] at this
          linarith)⟩
    have h4 := h3.comp (tendsto_atTop_add_const_left atTop (-max T₁ T₂) tendsto_id)
    refine h4.congr fun t => ?_
    simp
  · obtain ⟨b, hb⟩ : ∃ b, b = min 1 (ε / 3) := ⟨_, rfl⟩
    have hb0 : 0 < b := by rw [hb]; positivity
    have hb1 : b ≤ 1 := hb ▸ min_le_left _ _
    have hb2 : b ≤ ε / 3 := hb ▸ min_le_right _ _
    have hbε : b * (b + 2) ≤ ε := by nlinarith
    have hpos : ∀ {c d P}, IsObs R.α (R.κ - R.ν) (R.γ - R.ν) R.δ c d P →
        ∀ᶠ p in 𝓝 ((1, 1, 1) : ℝ × ℝ × ℝ), 0 < R.obs c d p.1 p.2.1 p.2.2 := fun {c d P} hO => by
      have h1 : Continuous fun p : ℝ × ℝ × ℝ => R.obs c d p.1 p.2.1 p.2.2 := by
        unfold obs; fun_prop
      exact h1.continuousAt.eventually_const_lt (obs_star_pos hR hO)
    have h1 := hfc.tendsto
    rw [hf1] at h1
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1
      ((h1.eventually_lt_const (by positivity : 0 < R.X * b ^ 2)).and ((hpos hO₁).and (hpos hO₂)))
    refine ⟨η, hη, fun s e v hT hs he hv t ht => ?_⟩
    obtain ⟨h3, h4, h5⟩ := h2 (y := (s 0, e 0, v 0)) (by
      simp only [Prod.dist_eq, Real.dist_eq]
      exact max_lt hs (max_lt he hv))
    obtain ⟨V', hV, hV', hVge⟩ := hf _ _ _ hT (fun t ht => hT.obs_pos hR hO₁ h4 ht)
      (fun t ht => hT.obs_pos hR hO₂ h5 ht)
    have h6 := le_of_deriv_nonpos hV (fun t ht => (hV' t ht).trans (by
      have := mul_nonneg ha.le (sq_nonneg (s t - 1))
      linarith)) le_rfl ht
    exact abs_lt_of_hfun_lt (hT.ok t ht).s_pos hb0 hbε
      (lt_of_mul_lt_mul_left (((hVge t ht).trans h6).trans_lt h3) hX.le)

end Rates

end SIRS.VaccinatedStages
