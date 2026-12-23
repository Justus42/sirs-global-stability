module

public import SIRS.VaccinatedStages.Storage
public import SIRS.VaccinatedStages.Time

@[expose] public section

/-!
# Two infectious stages with vaccination: the equations for the ratios to the equilibrium

A `Rates` structure lists rates and an equilibrium with infection: `X`, `E`, `Y` are the numbers of
susceptible people and of people in the two stages. Births are already absorbed into the rates. `X₀` is
the number of susceptible people without infection, and `q` is the share of the second stage in all
infections at the equilibrium. `Rates.Traj R s e v` says that the ratios `s`, `e`, `v` of the three
numbers to `X`, `E`, `Y` solve the model for `t ≥ 0`, are positive, and that `s * X < X₀`.

* `Rates.Good`: `s` tends to `1` along every such solution, and stays close to `1` after a start
  close to the equilibrium. `Rates.Good.tendsto`, `Rates.Good.stable`: then the same holds for `e`, `v`.
* `Rates.Good.of_scale`: it suffices to prove this in convenient units of time and population.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages

/-- Rates and an equilibrium with infection. -/
structure Rates where
  α : ℝ
  κ : ℝ
  γ : ℝ
  ν : ℝ
  δ : ℝ
  X₀ : ℝ
  X : ℝ
  E : ℝ
  Y : ℝ
  q : ℝ

namespace Rates

/-- Signs, and the equations of the equilibrium. -/
structure Valid (R : Rates) : Prop where
  α_pos : 0 < R.α
  γ_pos : 0 < R.γ
  κ_nonneg : 0 ≤ R.κ
  ν_nonneg : 0 ≤ R.ν
  δ_nonneg : 0 ≤ R.δ
  A_pos : 0 < R.ν + R.δ
  X_pos : 0 < R.X
  E_pos : 0 < R.E
  Y_pos : 0 < R.Y
  q_nonneg : 0 ≤ R.q
  q_le_one : R.q ≤ 1
  eq_Y : R.α * R.E = R.γ * R.Y
  balance : (R.ν + R.δ) * (R.X₀ - R.X) = R.δ * (R.E + R.Y) + (R.α + R.κ) * R.E

/-- New infections, relative to their number at the equilibrium. -/
def inc (R : Rates) (s e v : ℝ) : ℝ := s * ((1 - R.q) * e + R.q * v)

/-- `s'`. -/
noncomputable def ds (R : Rates) (s e v : ℝ) : ℝ :=
  (-((R.ν + R.δ) * (R.X * (s - 1))) - R.δ * (R.E * (e - 1) + R.Y * (v - 1))
    - (R.α + R.κ) * R.E * (R.inc s e v - 1)) / R.X

/-- `e'`. -/
def de (R : Rates) (s e v : ℝ) : ℝ := (R.α + R.κ) * (R.inc s e v - e)

/-- `v'`. -/
def dv (R : Rates) (e v : ℝ) : ℝ := R.γ * (e - v)

/-- The states that occur: at least as many people as susceptible and infected ones, and fewer
susceptible people than without infection. -/
structure Ok (R : Rates) (s e v : ℝ) : Prop where
  s_pos : 0 < s
  e_pos : 0 < e
  v_pos : 0 < v
  total : R.δ * (R.X * s + (R.E * e + R.Y * v)) ≤ (R.ν + R.δ) * R.X₀
  s_lt : R.X * s < R.X₀

/-- Solutions for `t ≥ 0`. -/
structure Traj (R : Rates) (s e v : ℝ → ℝ) : Prop where
  ds : ∀ t, 0 ≤ t → HasDerivWithinAt s (R.ds (s t) (e t) (v t)) (Ici 0) t
  de : ∀ t, 0 ≤ t → HasDerivWithinAt e (R.de (s t) (e t) (v t)) (Ici 0) t
  dv : ∀ t, 0 ≤ t → HasDerivWithinAt v (R.dv (e t) (v t)) (Ici 0) t
  ok : ∀ t, 0 ≤ t → R.Ok (s t) (e t) (v t)

/-- What has to be shown about the susceptible people. -/
def Good (R : Rates) : Prop :=
  (∀ s e v, R.Traj s e v → Tendsto s atTop (𝓝 1)) ∧
    ∀ ε > 0, ∃ η > 0, ∀ s e v, R.Traj s e v → |s 0 - 1| < η → |e 0 - 1| < η → |v 0 - 1| < η →
      ∀ t, 0 ≤ t → |s t - 1| < ε

variable {R : Rates} {s e v : ℝ → ℝ}

theorem Valid.r_pos (hR : R.Valid) : 0 < R.α + R.κ := add_pos_of_pos_of_nonneg hR.α_pos hR.κ_nonneg

theorem Valid.X_lt (hR : R.Valid) : R.X < R.X₀ := by
  have h1 : 0 < (R.ν + R.δ) * (R.X₀ - R.X) := by
    rw [hR.balance]
    have := hR.δ_nonneg; have := hR.E_pos; have := hR.Y_pos; have := hR.r_pos
    positivity
  linarith [pos_of_mul_pos_right h1 hR.A_pos.le]

/-! ### Later starts, other units -/

/-- A solution, watched from a later time on. -/
theorem Traj.shift (h : R.Traj s e v) {t₀ : ℝ} (h0 : 0 ≤ t₀) :
    R.Traj (fun t => s (t₀ + t)) (fun t => e (t₀ + t)) fun t => v (t₀ + t) := by
  have key : ∀ {f : ℝ → ℝ} {f' t : ℝ}, 0 ≤ t → HasDerivWithinAt f f' (Ici 0) (t₀ + t) →
      HasDerivWithinAt (fun t => f (t₀ + t)) f' (Ici 0) t := fun {f f' t} ht hf => by
    have h1 : HasDerivWithinAt (fun t => t₀ + t) 1 (Ici 0) t :=
      ((hasDerivAt_id t).const_add t₀).hasDerivWithinAt
    simpa [Function.comp_def] using hf.comp t h1 fun x hx => add_nonneg h0 hx
  exact ⟨fun t ht => key ht (h.ds _ (add_nonneg h0 ht)), fun t ht => key ht (h.de _ (add_nonneg h0 ht)),
    fun t ht => key ht (h.dv _ (add_nonneg h0 ht)), fun t ht => h.ok _ (add_nonneg h0 ht)⟩

/-- Time in units of `1 / c`, people in units of `b`. -/
noncomputable def scale (R : Rates) (c b : ℝ) : Rates :=
  ⟨R.α / c, R.κ / c, R.γ / c, R.ν / c, R.δ / c, R.X₀ / b, R.X / b, R.E / b, R.Y / b, R.q⟩

theorem Valid.scale (hR : R.Valid) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) : (R.scale c b).Valid where
  α_pos := div_pos hR.α_pos hc
  γ_pos := div_pos hR.γ_pos hc
  κ_nonneg := div_nonneg hR.κ_nonneg hc.le
  ν_nonneg := div_nonneg hR.ν_nonneg hc.le
  δ_nonneg := div_nonneg hR.δ_nonneg hc.le
  A_pos := by simpa only [Rates.scale, ← add_div] using div_pos hR.A_pos hc
  X_pos := div_pos hR.X_pos hb
  E_pos := div_pos hR.E_pos hb
  Y_pos := div_pos hR.Y_pos hb
  q_nonneg := hR.q_nonneg
  q_le_one := hR.q_le_one
  eq_Y := by
    have := hR.eq_Y
    simp only [Rates.scale]
    field_simp
    linarith
  balance := by
    have := hR.balance
    simp only [Rates.scale]
    field_simp
    linarith

theorem Traj.scale (h : R.Traj s e v) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (hX : 0 < R.X) :
    (R.scale c b).Traj (fun t => s (t / c)) (fun t => e (t / c)) fun t => v (t / c) := by
  have key : ∀ {f : ℝ → ℝ} {f' t : ℝ}, 0 ≤ t → HasDerivWithinAt f f' (Ici 0) (t / c) →
      HasDerivWithinAt (fun t => f (t / c)) (f' / c) (Ici 0) t := fun {f f' t} ht hf => by
    have h1 : HasDerivWithinAt (fun t => t / c) (1 / c) (Ici 0) t :=
      ((hasDerivAt_id t).div_const c).hasDerivWithinAt
    simpa [Function.comp_def, div_eq_mul_inv] using hf.comp t h1 fun x hx => div_nonneg hx hc.le
  have h0 : ∀ {t}, 0 ≤ t → 0 ≤ t / c := fun ht => div_nonneg ht hc.le
  refine ⟨fun t ht => (key ht (h.ds _ (h0 ht))).congr_deriv ?_,
    fun t ht => (key ht (h.de _ (h0 ht))).congr_deriv ?_,
    fun t ht => (key ht (h.dv _ (h0 ht))).congr_deriv ?_, fun t ht => ?_⟩
  · simp only [Rates.scale, Rates.ds, inc]; field_simp
  · simp only [Rates.scale, Rates.de, inc]; field_simp
  · simp only [Rates.scale, Rates.dv]; field_simp
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.ok _ (h0 ht)
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · simp only [Rates.scale]
      field_simp
      linarith
    · simp only [Rates.scale]
      rw [div_mul_eq_mul_div]
      exact div_lt_div_of_pos_right h5 hb

theorem Good.of_scale (hX : 0 < R.X) {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (h : (R.scale c b).Good) : R.Good := by
  refine ⟨fun s e v hT => ?_, fun ε hε => ?_⟩
  · have h1 := h.1 _ _ _ (hT.scale hc hb hX)
    have h2 := h1.comp (tendsto_id.atTop_mul_const hc)
    refine h2.congr fun t => ?_
    simp [hc.ne']
  · obtain ⟨η, hη, h1⟩ := h.2 ε hε
    refine ⟨η, hη, fun s e v hT h2 h3 h4 t ht => ?_⟩
    have := h1 _ _ _ (hT.scale hc hb hX) (by simpa using h2) (by simpa using h3) (by simpa using h4)
      (t * c) (mul_nonneg ht hc.le)
    simpa [hc.ne'] using this

/-! ### The deviations of the immune people and of the second stage -/

/-- The deviation of the number of immune people from the equilibrium. -/
def zh (R : Rates) (s e v : ℝ) : ℝ := -(R.X * (s - 1) + (R.E * (e - 1) + R.Y * (v - 1)))

/-- The deviation of the number of people in the second stage from the equilibrium. -/
def yh (R : Rates) (v : ℝ) : ℝ := R.Y * (v - 1)

theorem Traj.hasDeriv_zh (hR : R.Valid) (h : R.Traj s e v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => R.zh (s t) (e t) (v t))
      ((R.γ - R.κ) * R.yh (v t) + (R.ν - R.κ) * (R.X * (s t - 1))
        - (R.κ + R.δ) * R.zh (s t) (e t) (v t)) (Ici 0) t := by
  refine (((((h.ds t ht).sub_const 1).const_mul R.X).add ((((h.de t ht).sub_const 1).const_mul
    R.E).add (((h.dv t ht).sub_const 1).const_mul R.Y))).neg).congr_deriv ?_
  have h1 : R.X * R.ds (s t) (e t) (v t) = -((R.ν + R.δ) * (R.X * (s t - 1)))
      - R.δ * (R.E * (e t - 1) + R.Y * (v t - 1))
      - (R.α + R.κ) * R.E * (R.inc (s t) (e t) (v t) - 1) := by
    rw [Rates.ds, mul_div_cancel₀ _ hR.X_pos.ne']
  rw [h1]
  unfold Rates.de Rates.dv zh yh
  linear_combination (e t - 1) * hR.eq_Y

theorem Traj.hasDeriv_yh (hR : R.Valid) (h : R.Traj s e v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => R.yh (v t))
      (-(R.α * (R.X * (s t - 1) + R.zh (s t) (e t) (v t))) - (R.α + R.γ) * R.yh (v t))
      (Ici 0) t := by
  refine (((h.dv t ht).sub_const 1).const_mul R.Y).congr_deriv ?_
  unfold Rates.dv zh yh
  linear_combination -(e t - 1) * hR.eq_Y

theorem e_sub_one (hR : R.Valid) (s e v : ℝ) :
    e - 1 = -(R.X * (s - 1) + R.zh s e v + R.yh v) / R.E := by
  have := hR.E_pos.ne'
  unfold zh yh
  field_simp
  ring

theorem v_sub_one (hR : R.Valid) (v : ℝ) : v - 1 = R.yh v / R.Y := by
  have := hR.Y_pos.ne'
  unfold yh
  field_simp

/-- The derivative of a quadratic form. -/
theorem hasDeriv_form (a b c : ℝ) {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivWithinAt f f' (Ici 0) t) (hg : HasDerivWithinAt g g' (Ici 0) t) :
    HasDerivWithinAt (fun t => a * f t ^ 2 + b * (f t * g t) + c * g t ^ 2)
      ((2 * a * f t + b * g t) * f' + (b * f t + 2 * c * g t) * g') (Ici 0) t := by
  refine ((((hf.fun_pow 2).const_mul a).fun_add ((hf.fun_mul hg).const_mul b)).fun_add
    ((hg.fun_pow 2).const_mul c)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- If the susceptible people tend to the equilibrium, so do the infected ones. -/
theorem Good.tendsto (hR : R.Valid) (hG : R.Good) (h : R.Traj s e v) :
    Tendsto s atTop (𝓝 1) ∧ Tendsto e atTop (𝓝 1) ∧ Tendsto v atTop (𝓝 1) := by
  have hs := hG.1 s e v h
  obtain ⟨a, b, c, k, hk, l, hl, K, hK, hlow, hdec⟩ :=
    exists_linear_decay R.ν hR.α_pos hR.γ_pos hR.δ_nonneg hR.κ_nonneg
  have hx : Tendsto (fun t => R.X * (s t - 1)) atTop (𝓝 0) := by
    simpa using (hs.sub_const 1).const_mul R.X
  have hW : Tendsto (fun t => a * R.zh (s t) (e t) (v t) ^ 2
      + b * (R.zh (s t) (e t) (v t) * R.yh (v t)) + c * R.yh (v t) ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv_le (g := fun t => K * (R.X * (s t - 1)) ^ 2) hl
      (fun t ht => hasDeriv_form a b c (h.hasDeriv_zh hR ht) (h.hasDeriv_yh hR ht))
      (fun t _ => le_trans (by positivity) (hlow _ _))
      (fun t _ => hdec (R.X * (s t - 1)) (R.zh (s t) (e t) (v t)) (R.yh (v t)))
      (by simpa using (hx.pow 2).const_mul K)
  have hsq : ∀ {f : ℝ → ℝ},
      (∀ t, k * f t ^ 2 ≤ a * R.zh (s t) (e t) (v t) ^ 2
      + b * (R.zh (s t) (e t) (v t) * R.yh (v t)) + c * R.yh (v t) ^ 2) →
      Tendsto f atTop (𝓝 0) := fun {f} hle => by
    have h1 : Tendsto (fun t => f t ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_) (by simpa using hW.div_const k)
      rw [le_div_iff₀ hk]
      linarith [hle t]
    have h2 := h1.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2
  have hz := hsq (f := fun t => R.zh (s t) (e t) (v t)) fun t => by
    have : 0 ≤ k * R.yh (v t) ^ 2 := by positivity
    linarith [hlow (R.zh (s t) (e t) (v t)) (R.yh (v t))]
  have hy := hsq (f := fun t => R.yh (v t)) fun t => by
    have : 0 ≤ k * R.zh (s t) (e t) (v t) ^ 2 := by positivity
    linarith [hlow (R.zh (s t) (e t) (v t)) (R.yh (v t))]
  refine ⟨hs, ?_, ?_⟩
  · have h1 := ((((hx.add hz).add hy).neg).div_const R.E).add_const 1
    simp only [add_zero, neg_zero, zero_div, zero_add] at h1
    exact h1.congr fun t => by rw [← e_sub_one hR]; ring
  · have h1 := (hy.div_const R.Y).add_const 1
    simp only [zero_div, zero_add] at h1
    exact h1.congr fun t => by rw [← v_sub_one hR]; ring

/-- If the susceptible people stay close to the equilibrium, so do the infected ones. -/
theorem Good.stable (hR : R.Valid) (hG : R.Good) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s e v, R.Traj s e v → |s 0 - 1| < η → |e 0 - 1| < η → |v 0 - 1| < η →
      ∀ t, 0 ≤ t → |s t - 1| < ε ∧ |e t - 1| < ε ∧ |v t - 1| < ε := by
  obtain ⟨a, b, c', k, hk, c, hc, K, hK, hlow, hdec⟩ :=
    exists_linear_decay R.ν hR.α_pos hR.γ_pos hR.δ_nonneg hR.κ_nonneg
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hY := hR.Y_pos
  -- `ζ` bounds the three deviations
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min (ε * R.E / 4) (ε * R.Y / 2) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  have hζE : ζ ≤ ε * R.E / 4 := hζ ▸ min_le_left _ _
  have hζY : ζ ≤ ε * R.Y / 2 := hζ ▸ min_le_right _ _
  obtain ⟨d, hd⟩ : ∃ d, d = k * ζ ^ 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  obtain ⟨ε₁, hε₁, h1⟩ : ∃ ε₁ > 0, ∀ x : ℝ, |x| < ε₁ → K * (R.X * x) ^ 2 ≤ c * d := by
    have h1 : Tendsto (fun x : ℝ => K * (R.X * x) ^ 2) (𝓝 0) (𝓝 (K * (R.X * 0) ^ 2)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [mul_zero, zero_pow two_ne_zero, mul_zero] at h1
    obtain ⟨ε₁, hε₁, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const (mul_pos hc hd0))
    exact ⟨ε₁, hε₁, fun x hx => (h2 (by simpa using hx)).le⟩
  obtain ⟨η₁, hη₁, h2⟩ := hG.2 (min (min ε ε₁) (ζ / R.X)) (by positivity)
  obtain ⟨η₂, hη₂, h3⟩ : ∃ η₂ > 0, ∀ x y z : ℝ, |x| < η₂ → |y| < η₂ → |z| < η₂ →
      a * (-(R.X * x + (R.E * y + R.Y * z))) ^ 2
        + b * (-(R.X * x + (R.E * y + R.Y * z)) * (R.Y * z)) + c' * (R.Y * z) ^ 2 ≤ d := by
    have h1 : Tendsto (fun p : ℝ × ℝ × ℝ => a * (-(R.X * p.1 + (R.E * p.2.1 + R.Y * p.2.2))) ^ 2
        + b * (-(R.X * p.1 + (R.E * p.2.1 + R.Y * p.2.2)) * (R.Y * p.2.2))
        + c' * (R.Y * p.2.2) ^ 2) (𝓝 0) (𝓝 0) := by
      have : Continuous fun p : ℝ × ℝ × ℝ => a * (-(R.X * p.1 + (R.E * p.2.1 + R.Y * p.2.2))) ^ 2
        + b * (-(R.X * p.1 + (R.E * p.2.1 + R.Y * p.2.2)) * (R.Y * p.2.2))
        + c' * (R.Y * p.2.2) ^ 2 := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨η₂, hη₂, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const hd0)
    refine ⟨η₂, hη₂, fun x y z hx hy hz => (h2 (y := (x, y, z)) ?_).le⟩
    simp only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_lt hx (max_lt hy hz)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s e v h hs he hv t ht => ?_⟩
  have h4 := h2 s e v h (hs.trans_le (min_le_left _ _)) (he.trans_le (min_le_left _ _))
    (hv.trans_le (min_le_left _ _))
  have h5 := le_of_deriv_le (c := c) (a := d)
    (fun t ht => hasDeriv_form a b c' (h.hasDeriv_zh hR ht) (h.hasDeriv_yh hR ht)) (fun t ht => by
      have h6 := hdec (R.X * (s t - 1)) (R.zh (s t) (e t) (v t)) (R.yh (v t))
      have h7 := h1 _ (((h4 t ht).trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
      linarith)
    (h3 _ _ _ (hs.trans_le (min_le_right _ _)) (he.trans_le (min_le_right _ _))
        (hv.trans_le (min_le_right _ _))) ht
  have h6 := (hlow (R.zh (s t) (e t) (v t)) (R.yh (v t))).trans h5
  have hsmall : ∀ {f : ℝ}, k * f ^ 2 ≤ d → |f| ≤ ζ := fun {f} hf => by
    rw [hd] at hf
    exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left hf hk) hζ0.le
  have hz := hsmall (f := R.zh (s t) (e t) (v t))
    (by have : 0 ≤ k * R.yh (v t) ^ 2 := by positivity
        linarith)
  have hy := hsmall (f := R.yh (v t))
    (by have : 0 ≤ k * R.zh (s t) (e t) (v t) ^ 2 := by positivity
        linarith)
  have hx : |R.X * (s t - 1)| ≤ ζ := by
    rw [abs_mul, abs_of_pos hX, ← le_div_iff₀' hX]
    exact ((h4 t ht).trans_le (min_le_right _ _)).le
  refine ⟨((h4 t ht).trans_le (min_le_left _ _)).trans_le (min_le_left _ _), ?_, ?_⟩
  · rw [e_sub_one hR (s t) (e t) (v t), abs_div, abs_of_pos hE, div_lt_iff₀ hE, abs_neg]
    have h6 := abs_add_le (R.X * (s t - 1) + R.zh (s t) (e t) (v t)) (R.yh (v t))
    have h7 := abs_add_le (R.X * (s t - 1)) (R.zh (s t) (e t) (v t))
    have : 0 < ε * R.E := by positivity
    linarith
  · rw [v_sub_one hR (v t), abs_div, abs_of_pos hY, div_lt_iff₀ hY]
    have : 0 < ε * R.Y := by positivity
    linarith

/-- If the people in the first stage stay close to the equilibrium, so do the susceptible ones. -/
theorem Valid.s_near (hR : R.Valid) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s e v, R.Traj s e v → |s 0 - 1| < η → |v 0 - 1| < η →
      (∀ t, 0 ≤ t → |e t - 1| < η) → ∀ t, 0 ≤ t → |s t - 1| < ε := by
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hY := hR.Y_pos
  have hA := hR.A_pos
  obtain ⟨k, hk⟩ : ∃ k, k = (|R.ν - R.κ| * R.E + |R.γ - R.ν| * R.Y) / (R.ν + R.δ)
      + (R.X + R.E + R.Y) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hkA : |R.ν - R.κ| * R.E + |R.γ - R.ν| * R.Y ≤ (R.ν + R.δ) * k := by
    rw [hk, mul_add, mul_div_cancel₀ _ hA.ne']
    have : 0 ≤ (R.ν + R.δ) * (R.X + R.E + R.Y) := by positivity
    linarith
  have hk1 : R.X + R.E + R.Y ≤ k := by
    rw [hk]
    have : 0 ≤ (|R.ν - R.κ| * R.E + |R.γ - R.ν| * R.Y) / (R.ν + R.δ) := by positivity
    linarith
  obtain ⟨η, hη⟩ : ∃ η, η = ε * R.X / (4 * k) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηk : 4 * (k * η) = ε * R.X := by rw [hη]; field_simp
  refine ⟨η, hη0, fun s e v h hs hv he t ht => ?_⟩
  have two : ∀ {f f' : ℝ → ℝ} {c a : ℝ}, (∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) →
      (∀ t, 0 ≤ t → |f' t + c * f t| ≤ c * a) → |f 0| ≤ a → ∀ t, 0 ≤ t → |f t| ≤ a :=
    fun {f f' c a} hf h1 h2 t ht => by
      refine abs_le.2 ⟨?_, ?_⟩
      · have := le_of_deriv_le (c := c) (a := a) (fun t ht => (hf t ht).fun_neg)
          (fun t ht => by linarith [(abs_le.1 (h1 t ht)).1]) (by linarith [(abs_le.1 h2).1]) ht
        linarith
      · exact le_of_deriv_le (c := c) (a := a) hf
          (fun t ht => by linarith [(abs_le.1 (h1 t ht)).2]) (abs_le.1 h2).2 ht
  have hv' : ∀ t, 0 ≤ t → |v t - 1| ≤ η :=
    two (c := R.γ) (fun t ht => (h.dv t ht).sub_const 1) (fun t ht => by
      have h1 : R.dv (e t) (v t) + R.γ * (v t - 1) = R.γ * (e t - 1) := by unfold Rates.dv; ring
      rw [h1, abs_mul, abs_of_pos hR.γ_pos]
      exact mul_le_mul_of_nonneg_left (he t ht).le hR.γ_pos.le) hv.le
  have three : ∀ {x y z : ℝ}, |x| ≤ η → |y| ≤ η → |z| ≤ η →
      |R.X * x + (R.E * y + R.Y * z)| ≤ k * η := fun {x y z} hx hy hz => by
    have h1 := abs_add_le (R.X * x) (R.E * y + R.Y * z)
    have h2 := abs_add_le (R.E * y) (R.Y * z)
    rw [abs_mul, abs_of_pos hX] at h1
    rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_pos hY] at h2
    have h3 := mul_le_mul_of_nonneg_left hx hX.le
    have h4 := mul_le_mul_of_nonneg_left hy hE.le
    have h5 := mul_le_mul_of_nonneg_left hz hY.le
    have h6 := mul_le_mul_of_nonneg_right hk1 hη0.le
    linarith
  have hz' : ∀ t, 0 ≤ t → |R.zh (s t) (e t) (v t)| ≤ k * η :=
    two (c := R.ν + R.δ) (fun t ht => h.hasDeriv_zh hR ht) (fun t ht => by
      have h1 : (R.γ - R.κ) * R.yh (v t) + (R.ν - R.κ) * (R.X * (s t - 1))
          - (R.κ + R.δ) * R.zh (s t) (e t) (v t) + (R.ν + R.δ) * R.zh (s t) (e t) (v t)
          = -((R.ν - R.κ) * (R.E * (e t - 1))) + (R.γ - R.ν) * (R.Y * (v t - 1)) := by
        unfold zh yh; ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hE, abs_of_pos hY]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he t ht).le hE.le)
        (abs_nonneg (R.ν - R.κ))
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv' t ht) hY.le)
        (abs_nonneg (R.γ - R.ν))
      have h4 := mul_le_mul_of_nonneg_right hkA hη0.le
      linarith) (by
        unfold zh
        rw [abs_neg]
        exact three hs.le (he 0 le_rfl).le hv.le)
  have h1 : R.X * (s t - 1) = -R.zh (s t) (e t) (v t)
      - (R.X * 0 + (R.E * (e t - 1) + R.Y * (v t - 1))) := by unfold zh; ring
  have h2 := abs_sub (-R.zh (s t) (e t) (v t)) (R.X * 0 + (R.E * (e t - 1) + R.Y * (v t - 1)))
  rw [← h1, abs_neg, abs_mul, abs_of_pos hX] at h2
  have h3 := three (x := 0) (by simpa using hη0.le) (he t ht).le (hv' t ht)
  have h4 := hz' t ht
  have h5 : R.X * |s t - 1| < R.X * ε := by
    have := mul_pos hk0 hη0
    linarith
  exact lt_of_mul_lt_mul_left h5 hX.le

/-- The solutions are bounded, uniformly. -/
theorem Valid.exists_bound (hR : R.Valid) (hδ : 0 < R.δ) : ∃ B > 0, ∀ s e v, R.Ok s e v →
    s ≤ B ∧ e ≤ B ∧ v ≤ B ∧ |R.ds s e v| ≤ B := by
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hY := hR.Y_pos
  have hX₀ := hX.trans hR.X_lt
  have hA := hR.A_pos
  obtain ⟨b, hb⟩ : ∃ b, b = (R.ν + R.δ) * R.X₀ / (R.δ * min R.X (min R.E R.Y)) := ⟨_, rfl⟩
  have hm : 0 < min R.X (min R.E R.Y) := by positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have h1 : ∀ s e v, R.Ok s e v → s ≤ b ∧ e ≤ b ∧ v ≤ b := fun s e v h => by
    obtain ⟨hs, he, hv, ht, -⟩ := h
    have key : ∀ {x w : ℝ}, 0 < x → min R.X (min R.E R.Y) ≤ w →
        w * x ≤ R.X * s + (R.E * e + R.Y * v) → x ≤ b := fun {x w} hx hw hle => by
      rw [hb, le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right hw hx.le
      have h3 := mul_le_mul_of_nonneg_left (h2.trans hle) hδ.le
      linarith
    have h2 := mul_pos hX hs
    have h3 := mul_pos hE he
    have h4 := mul_pos hY hv
    exact ⟨key hs (min_le_left _ _) (by linarith),
      key he ((min_le_right _ _).trans (min_le_left _ _)) (by linarith),
      key hv ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := ((0, 0, 0) : ℝ × ℝ × ℝ)) (b := (b, b, b))).exists_bound_of_continuousOn
    (f := fun p => R.ds p.1 p.2.1 p.2.2) (by
      refine Continuous.continuousOn ?_
      unfold Rates.ds inc
      fun_prop)
  refine ⟨max b B, hb0.trans_le (le_max_left _ _), fun s e v h => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h1 s e v h
  exact ⟨h2.trans (le_max_left _ _), h3.trans (le_max_left _ _), h4.trans (le_max_left _ _),
    (hB (s, e, v) ⟨⟨h.s_pos.le, h.e_pos.le, h.v_pos.le⟩, h2, h3, h4⟩).trans (le_max_right _ _)⟩

end Rates

end SIRS.VaccinatedStages
