module

public import SIRS.FatalNetwork.FastRecovery.LongCity

@[expose] public section

/-!
# Longer immunity: assembly

The gain of the city is a sum of two pairs, a part from vaccination, a square, and the errors of the additional variables
(`split`). The function of the city is the corresponding sum.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

/-- The decomposition of the gain, in numbers. `L = X / J`, `b` are the weights, `Y` the averages, `e` the errors. -/
theorem split {L b₁ b₂ b₃ l₁ l₂ l₃ H ν μ s Y₁ Y₂ Y₃ e₂ e₃ : ℝ} (h1 : b₁ + b₂ + b₃ = 1)
    (h2 : b₁ * (H - l₁) + b₂ * (H - l₂) + b₃ * (H - l₃) = 0) :
    (1 / s - 1) * (L * (b₁ * ((H + ν - l₁) * (Y₁ - 1)) + b₂ * ((H + ν - l₂) * (Y₂ - 1) + e₂)
        + b₃ * ((H + ν - l₃) * (Y₃ - 1) + e₃)) - (μ + ν) * L * (s - 1))
      = (1 / s - 1) * (L * (b₂ * (l₂ - H) * (Y₁ - Y₂)) + L * (b₃ * (l₃ - H) * (Y₁ - Y₃)))
        + ν * L * (b₁ * ((1 / s - 1) * (Y₁ - s)) + b₂ * ((1 / s - 1) * (Y₂ - s)) + b₃ * ((1 / s - 1) * (Y₃ - s)))
        - μ * L * ((1 / s - 1) * (s - 1)) + (1 / s - 1) * (L * (b₂ * e₂ + b₃ * e₃)) := by
  linear_combination (1 / s - 1) * L * (Y₁ - 1) * h2 - (1 / s - 1) * L * ν * (1 - s) * h1

variable {C : City}

/-- The first variable of a pair. -/
noncomputable def zeta (C : City) (l₁ l n Y Y' : ℝ) : ℝ := 1 + C.pairRate n * (Y - Y') / (l - l₁)

/-- The second variable of a pair. -/
noncomputable def mean (l₁ l Y Y' : ℝ) : ℝ := (l * Y' - l₁ * Y) / (l - l₁)

/-- The variables of a pair satisfy the equations of `exists_storage`. -/
theorem pair_deriv {l₁ l n μ s t : ℝ} (hk : C.pairRate n ≠ 0) (hl : l - l₁ ≠ 0) {Y Y' : ℝ → ℝ}
    (hY : HasDerivWithinAt Y (l₁ * (s - Y t) + μ * (1 - Y t)) (Iic t) t)
    (hY' : HasDerivWithinAt Y' (l * (s - Y' t) + μ * (1 - Y' t)) (Iic t) t) :
    HasDerivWithinAt (fun u => C.zeta l₁ l n (Y u) (Y' u)) (-C.pairRate n * (s - mean l₁ l (Y t) (Y' t))
        - μ * (C.zeta l₁ l n (Y t) (Y' t) - 1)) (Iic t) t ∧
      HasDerivWithinAt (fun u => mean l₁ l (Y u) (Y' u)) ((l + l₁) * (s - mean l₁ l (Y t) (Y' t))
        - l * l₁ / C.pairRate n * (C.zeta l₁ l n (Y t) (Y' t) - 1) - μ * (mean l₁ l (Y t) (Y' t) - 1)) (Iic t) t := by
  constructor
  · refine ((((hY.sub hY').const_mul (C.pairRate n)).div_const (l - l₁)).const_add 1).congr_deriv ?_
    unfold zeta mean; field_simp; ring
  · refine (((hY'.const_mul l).sub (hY.const_mul l₁)).div_const (l - l₁)).congr_deriv ?_
    unfold zeta mean; field_simp; ring

/-- Both conditions of the kernel inequality in the zone. -/
theorem pair_zone {l₁ l n β θ g s Y Y' : ℝ} (hl : 0 < l - l₁) (hk : 0 < C.pairRate n) (hβ : 0 < β)
    (hlβ : l ≤ β * C.pairRate n) (hθ : 0 < θ) (hθ1 : θ * Rates.ratio C < 1) (h1 : C.pairRate n * C.low n ≤ Rates.ratio C)
    (h2 : g + (β * C.pairRate n - l) * C.low n ≤ β * Rates.ratio C)
    (hg : -(θ * g) ≤ Y - s) (hY : -(θ * ((l - l₁) * C.low n)) ≤ Y - Y') :
    0 < C.zeta l₁ l n Y Y' ∧ s ≤ mean l₁ l Y Y' + β * C.zeta l₁ l n Y Y' := by
  have h3 : -(θ * C.low n) ≤ (Y - Y') / (l - l₁) := by
    rw [le_div_iff₀ hl]; linarith
  constructor
  · have h4 := mul_le_mul_of_nonneg_left h3 hk.le
    have h5 := mul_le_mul_of_nonneg_left h1 hθ.le
    have e : C.zeta l₁ l n Y Y' = 1 + C.pairRate n * ((Y - Y') / (l - l₁)) := by unfold zeta; ring
    rw [e]; linarith
  · have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hlβ)
    have h5 := mul_le_mul_of_nonneg_left h2 hθ.le
    have h6 := mul_lt_mul_of_pos_left hθ1 hβ
    have e : mean l₁ l Y Y' + β * C.zeta l₁ l n Y Y'
        = β + Y + (β * C.pairRate n - l) * ((Y - Y') / (l - l₁)) := by
      unfold zeta mean; field_simp; ring
    rw [e]; linarith

theorem Ok.good_long (h : C.Ok) (hD : C.γ ≠ 0) (hδ : 0 < C.δ) (hd : ¬C.NoDeaths) (hν : C.ν = 0 ∨ C.dZ = 0)
    (h1 : C.κ * (C.γ + C.dY) + C.α * C.γ < C.κ * (C.α + C.κ + C.dA))
    (h2 : C.κ * (C.δ + C.dZ - (C.γ + C.dY)) ≤ C.α * C.γ) : C.Good := by
  obtain ⟨l₁, l₂, l₃, hl⟩ := h.exists_rates hD hδ hd h1 h2
  have hX := h.X_pos
  have hJ := h.J_pos
  have hμ := h.μ_pos hd
  have hα := h.α_pos
  have hγ : 0 < C.γ := h.γ_nonneg.lt_of_ne' hD
  have hν0 := h.ν_nonneg
  have hP : 0 < C.γ + C.dY := by linarith [h.dY_nonneg]
  have hH : 0 < C.δ + C.dZ := by linarith [h.dZ_nonneg]
  have hR : 0 < C.α + C.κ + C.dA := by linarith [h.κ_nonneg, h.dA_nonneg]
  have hA₀ : 0 < C.lossRate := by
    have := h.κ_nonneg
    unfold lossRate; positivity
  have hl1 := hl.pos
  have hl2 : 0 < l₂ := by linarith [hl.P_lt]
  have hl3 : 0 < l₃ := by linarith [hl.R_lt]
  have h12 : 0 < l₂ - l₁ := by linarith [hl.lt_P, hl.P_lt]
  have h13 : 0 < l₃ - l₁ := by linarith [hl.lt_R, hl.R_lt]
  have hm2 : 0 < l₂ + C.μ := by linarith
  have hm3 : 0 < l₃ + C.μ := by linarith
  have hP₂ : C.γ + C.dY - l₂ ≠ 0 := by have := hl.P_lt; intro h; linarith
  have hP₃ : C.γ + C.dY - l₃ ≠ 0 := by have := hl.P_lt; have := hl.lt_R; have := hl.R_lt; intro h; linarith
  -- the zone
  have hΓ := hl.ratio_lt hP hR
  have hΓ0 : 0 < Rates.ratio C := by unfold Rates.ratio; positivity
  obtain ⟨θ, hθ, hθΓ⟩ := exists_between ((one_lt_div hΓ0).2 hΓ)
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ * Rates.ratio C < 1 := by rwa [lt_div_iff₀ hΓ0] at hθΓ
  -- the pairs
  have hk2 : 0 < C.pairRate l₃ := by unfold pairRate; positivity
  have hk3 : 0 < C.pairRate l₂ := by unfold pairRate; positivity
  obtain ⟨β₂, w₂, hβ₂, hw₂, hβl₂, hβw₂, hβe₂⟩ := FastRecovery.exists_numbers hk2 hl1 (sub_pos.1 h12)
  obtain ⟨β₃, w₃, hβ₃, hw₃, hβl₃, hβw₃, hβe₃⟩ := FastRecovery.exists_numbers hk3 hl1 (sub_pos.1 h13)
  obtain ⟨S₂, S₂c, S₂1, S₂0, S₂d⟩ :=
    FastRecovery.exists_storage hk2 hl1 (sub_pos.1 h12) hμ.le hβ₂ hw₂ hβw₂ hβe₂
  obtain ⟨S₃, S₃c, S₃1, S₃0, S₃d⟩ :=
    FastRecovery.exists_storage hk3 hl1 (sub_pos.1 h13) hμ.le hβ₃ hw₃ hβw₃ hβe₃
  -- the weights
  have hb1 := hl.weight₁_pos
  have hb2 := hl.weight₂_pos
  have hb3 := hl.weight₃_pos
  have hs1 := hl.weight_sum
  have hs2 := hl.weight_sum_H
  have hs3 := hl.weight_pair
  have him := hl.immune_eq
  set b₁ := C.weight l₁ l₂ l₃
  set b₂ := C.weight l₂ l₁ l₃
  set b₃ := C.weight l₃ l₁ l₂
  obtain ⟨V₂, hV₂⟩ : ∃ V, V = b₂ * (l₂ - (C.δ + C.dZ)) * (l₂ - l₁) * l₃ / C.lossRate := ⟨_, rfl⟩
  obtain ⟨V₃, hV₃⟩ : ∃ V, V = b₃ * (l₃ - (C.δ + C.dZ)) * (l₃ - l₁) * l₂ / C.lossRate := ⟨_, rfl⟩
  have hV₂0 : 0 ≤ V₂ := by
    have := sub_nonneg.2 hl.H_le
    rw [hV₂]; positivity
  have hV₃0 : 0 < V₃ := by
    have : 0 < l₃ - (C.δ + C.dZ) := by linarith [hl.H_le, hl.lt_R, hl.R_lt]
    rw [hV₃]; positivity
  have hVs : V₂ + V₃ = 1 := by
    rw [hV₂, hV₃, ← add_div, hs3]; exact div_self hA₀.ne'
  let L := C.X / C.J
  have hL : 0 < L := by positivity
  -- the region
  have hzone := h.zone_isZone hl hμ hν hθ
  refine good_of_nonneg h hγ hμ (p₁ := l₂ + C.μ) (p₂ := l₃ + C.μ) (ρ := 1 + 1 / C.X)
    ⟨hm2, by linarith [hl.lt_R, hl.R_lt], by have : 0 < 1 / C.X := by positivity
                                             linarith, Or.inl ?_⟩ (Or.inr ⟨hδ.ne', hd, hzone⟩) fun ξ hξ => ?_
  · have : (1 + 1 / C.X) * C.X = C.X + 1 := by field_simp
    linarith
  set R₀ := C.zoned (l₂ + C.μ) (l₃ + C.μ) (1 + 1 / C.X) ξ (C.zone l₁ l₂ l₃ θ)
  let Y₁ : Pt → ℝ := fun q => C.av₁ l₁ q
  let Y₂ : Pt → ℝ := fun q => C.av l₂ q.2.2.2.2.1
  let Y₃ : Pt → ℝ := fun q => C.av l₃ q.2.2.2.2.2
  let e₂ : Pt → ℝ := fun q => C.err l₂ q.2.2.2.2.1 q
  let e₃ : Pt → ℝ := fun q => C.err l₃ q.2.2.2.2.2 q
  have Y₁c : Continuous Y₁ := continuous_av₁ l₁
  have Y₂c : Continuous Y₂ := (continuous_av (C := C) l₂).comp (by fun_prop)
  have Y₃c : Continuous Y₃ := (continuous_av (C := C) l₃).comp (by fun_prop)
  have e₂c : Continuous e₂ := (continuous_phi (C := C) l₂).sub (continuous_const.mul (Y₂c.sub continuous_const))
  have e₃c : Continuous e₃ := (continuous_phi (C := C) l₃).sub (continuous_const.mul (Y₃c.sub continuous_const))
  let z₂ : Pt → ℝ × ℝ := fun q => (C.zeta l₁ l₂ l₃ (Y₁ q) (Y₂ q), mean l₁ l₂ (Y₁ q) (Y₂ q))
  let z₃ : Pt → ℝ × ℝ := fun q => (C.zeta l₁ l₃ l₂ (Y₁ q) (Y₃ q), mean l₁ l₃ (Y₁ q) (Y₃ q))
  have z₂c : Continuous z₂ := by unfold z₂ zeta mean; fun_prop
  have z₃c : Continuous z₃ := by unfold z₃ zeta mean; fun_prop
  have hR₀ : ∀ q ∈ R₀, 0 < q.1 / C.X ∧ ξ / C.X ≤ q.1 / C.X ∧ 0 < Y₁ q ∧ 0 < Y₂ q ∧ 0 < Y₃ q ∧
      (0 < (z₂ q).1 ∧ q.1 / C.X ≤ (z₂ q).2 + β₂ * (z₂ q).1) ∧
      (0 < (z₃ q).1 ∧ q.1 / C.X ≤ (z₃ q).2 + β₃ * (z₃ q).1) := fun q hq => by
    obtain ⟨⟨r1, -, -, -, -, r6, -, r8, -⟩, -, k1, k2, k3, k4⟩ := hq
    have hP3 : C.γ + C.dY ≤ l₃ := by linarith [hl.P_lt, hl.lt_R, hl.R_lt]
    have n1 := h.pair_low hP hH hA₀ hP3
    have n2 := h.pair_low hP hH hA₀ hl.P_lt.le
    have n3 := hl.prod_le hμ.le hP
    have n4 := h.pair_head hP hH hA₀ hl2 hl3 n3 hβl₂
    have n5 := h.pair_head hP hH hA₀ hl3 hl2 (by linarith) hβl₃
    have n6 : (l₃ + C.μ) * C.low l₂ = (l₂ + C.μ) * C.low l₃ := by unfold low; ring
    rw [n6] at n5
    refine ⟨div_pos (hξ.trans_le r1) hX, div_le_div_of_nonneg_right r1 hX.le, lt_of_lt_of_le (by positivity) k1,
      ?_, ?_, pair_zone h12 hk2 hβ₂ hβl₂ hθ0 hθ1 n1 n4 k2 k3, pair_zone h13 hk3 hβ₃ hβl₃ hθ0 hθ1 n2 n5 k2 k4⟩
    · change 0 < (l₂ * _ + C.μ) / (l₂ + C.μ); positivity
    · change 0 < (l₃ * _ + C.μ) / (l₃ + C.μ); positivity
  -- the weight of the errors
  obtain ⟨K, hK⟩ : ∃ K, K = (1 + C.X / ξ) * L * (b₂ / (l₂ + C.μ) + b₃ / (l₃ + C.μ)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hK2 : (1 + C.X / ξ) * L * b₂ ≤ K * (l₂ + C.μ) := by
    have e : K * (l₂ + C.μ) = (1 + C.X / ξ) * L * b₂ + (1 + C.X / ξ) * L * (b₃ / (l₃ + C.μ)) * (l₂ + C.μ) := by
      rw [hK]; field_simp
    have : 0 ≤ (1 + C.X / ξ) * L * (b₃ / (l₃ + C.μ)) * (l₂ + C.μ) := by positivity
    linarith
  have hK3 : (1 + C.X / ξ) * L * b₃ ≤ K * (l₃ + C.μ) := by
    have e : K * (l₃ + C.μ) = (1 + C.X / ξ) * L * b₃ + (1 + C.X / ξ) * L * (b₂ / (l₂ + C.μ)) * (l₃ + C.μ) := by
      rw [hK]; field_simp; ring
    have : 0 ≤ (1 + C.X / ξ) * L * (b₂ / (l₂ + C.μ)) * (l₃ + C.μ) := by positivity
    linarith
  have hhc : ∀ Y : Pt → ℝ, Continuous Y → (∀ q ∈ R₀, 0 < Y q) → ContinuousOn (fun q => hfun (Y q)) R₀ :=
    fun Y hY h0 => (hY.continuousOn.sub continuousOn_const).sub (hY.continuousOn.log fun q hq => (h0 q hq).ne')
  refine ⟨fun q => V₂ * S₂ (z₂ q) + V₃ * S₃ (z₃ q) + C.ν * L * (b₁ / l₁ * hfun (Y₁ q) + b₂ / l₂ * hfun (Y₂ q)
    + b₃ / l₃ * hfun (Y₃ q)) + K * (|e₂ q| + |e₃ q|), ?_, ?_, fun q hq => ?_, fun q j t hj hq hqR => ?_⟩
  · -- continuity
    have c1 : ContinuousOn (fun q => S₂ (z₂ q)) R₀ := S₂c.comp z₂c.continuousOn fun q hq => by
      obtain ⟨n1, -, -, -, -, ⟨n2, n3⟩, -⟩ := hR₀ q hq
      exact ⟨n2, n1.trans_le n3⟩
    have c2 : ContinuousOn (fun q => S₃ (z₃ q)) R₀ := S₃c.comp z₃c.continuousOn fun q hq => by
      obtain ⟨n1, -, -, -, -, -, ⟨n2, n3⟩⟩ := hR₀ q hq
      exact ⟨n2, n1.trans_le n3⟩
    have c3 := hhc Y₁ Y₁c fun q hq => (hR₀ q hq).2.2.1
    have c4 := hhc Y₂ Y₂c fun q hq => (hR₀ q hq).2.2.2.1
    have c5 := hhc Y₃ Y₃c fun q hq => (hR₀ q hq).2.2.2.2.1
    have c6 : ContinuousOn (fun q => |e₂ q| + |e₃ q|) R₀ := (e₂c.abs.add e₃c.abs).continuousOn
    exact (((continuousOn_const.mul c1).add (continuousOn_const.mul c2)).add (continuousOn_const.mul
      (((continuousOn_const.mul c3).add (continuousOn_const.mul c4)).add (continuousOn_const.mul c5)))).add
        (continuousOn_const.mul c6)
  · -- the equilibrium
    have y1 : Y₁ C.rest = 1 := av₁_rest l₁
    have y2 : Y₂ C.rest = 1 := av_one hm2.ne'
    have y3 : Y₃ C.rest = 1 := av_one hm3.ne'
    have x2 : e₂ C.rest = 0 := err_rest hm2.ne'
    have x3 : e₃ C.rest = 0 := err_rest hm3.ne'
    have v2 : z₂ C.rest = (1, 1) := by
      simp only [z₂, y1, y2, zeta, mean]
      rw [mul_one, mul_one, div_self h12.ne']; simp
    have v3 : z₃ C.rest = (1, 1) := by
      simp only [z₃, y1, y3, zeta, mean]
      rw [mul_one, mul_one, div_self h13.ne']; simp
    have hh : hfun 1 = 0 := by simp [hfun]
    simp only [v2, v3, y1, y2, y3, x2, x3, S₂1, S₃1, hh, abs_zero]; ring
  · -- nonnegative
    obtain ⟨n0, -, n1, n2, n3, ⟨n4, n5⟩, ⟨n6, n7⟩⟩ := hR₀ q hq
    have m1 := S₂0 _ n4 (n0.trans_le n5)
    have m2 := S₃0 _ n6 (n0.trans_le n7)
    have m3 := hfun_nonneg n1
    have m4 := hfun_nonneg n2
    have m5 := hfun_nonneg n3
    have := hV₃0.le
    positivity
  · -- the inequality
    obtain ⟨n0, nξ, n1, n2, n3, ⟨n4, n5⟩, ⟨n6, n7⟩⟩ := hR₀ _ hqR
    obtain ⟨s, hs⟩ : ∃ s, s = (q t).1 / C.X := ⟨_, rfl⟩
    have d1 := h.av₁_deriv hl hν hq
    have d2 := av_deriv hm2.ne' hq.t₁
    have d3 := av_deriv hm3.ne' hq.t₂
    have E2 := (LDini.abs (h.err_deriv hν hP₂ hm2.ne' hl.poly₂ hq hq.t₁))
    have E3 := (LDini.abs (h.err_deriv hν hP₃ hm3.ne' hl.poly₃ hq hq.t₂))
    obtain ⟨a1, a2⟩ := pair_deriv (n := l₃) hk2.ne' h12.ne' d1 d2
    obtain ⟨a3, a4⟩ := pair_deriv (n := l₂) hk3.ne' h13.ne' d1 d3
    rw [← hs] at n0 nξ n5 n7 d1 d2 d3 a1 a2 a3 a4
    obtain ⟨D₂, D₂d, D₂le, -⟩ := S₂d (fun u => (z₂ (q u)).1) (fun u => (z₂ (q u)).2) s t n0 n4 n5 a1 a2
    obtain ⟨D₃, D₃d, D₃le, D₃eq⟩ := S₃d (fun u => (z₃ (q u)).1) (fun u => (z₃ (q u)).2) s t n0 n6 n7 a3 a4
    have hh : ∀ (Y : ℝ → ℝ) (Y' : ℝ), HasDerivWithinAt Y Y' (Iic t) t → 0 < Y t →
        HasDerivWithinAt (fun u => hfun (Y u)) ((1 - 1 / Y t) * Y') (Iic t) t := fun Y Y' hY h0 => by
      refine ((hY.sub_const 1).sub (hY.log h0.ne')).congr_deriv ?_
      field_simp
    have g1 := hh _ _ d1 n1
    have g2 := hh _ _ d2 n2
    have g3 := hh _ _ d3 n3
    have G1 := average_vacc hl1 hμ.le n0 n1
    have G2 := average_vacc hl2 hμ.le n0 n2
    have G3 := average_vacc hl3 hμ.le n0 n3
    refine ⟨_, ((((LDini.of_deriv D₂d).const_mul hV₂0).add ((LDini.of_deriv D₃d).const_mul hV₃0.le)).add
      (LDini.of_deriv ((((g1.const_mul (b₁ / l₁)).add (g2.const_mul (b₂ / l₂))).add (g3.const_mul (b₃ / l₃))).const_mul
        (C.ν * L)))).add ((E2.add E3).const_mul hK0), ?_⟩
    -- the gain
    have hgain : C.gain (q t) j = V₂ * (Real.log s + (z₂ (q t)).1 / s - (z₂ (q t)).1)
        + V₃ * (Real.log s + (z₃ (q t)).1 / s - (z₃ (q t)).1)
        + C.ν * L * (b₁ * ((1 / s - 1) * (Y₁ (q t) - s)) + b₂ * ((1 / s - 1) * (Y₂ (q t) - s))
          + b₃ * ((1 / s - 1) * (Y₃ (q t) - s))) + C.μ * L * ((s - 1) ^ 2 / s)
        + (1 / s - 1) * (L * (b₂ * e₂ (q t) + b₃ * e₃ (q t))) + hfun (j / C.J / ((q t).2.1 / C.A)) := by
      have w1 := split (L := L) (ν := C.ν) (μ := C.μ) (s := s) (Y₁ := Y₁ (q t)) (Y₂ := Y₂ (q t)) (Y₃ := Y₃ (q t))
        (e₂ := e₂ (q t)) (e₃ := e₃ (q t)) hs1 hs2
      have w2 : (C.δ + C.dZ + C.ν - l₁) * (Y₁ (q t) - 1) = C.phi l₁ (q t) := by
        have := (h.E_pos hl).ne'
        change _ * (1 + _ / _ - 1) = _
        field_simp; ring
      have w3 : (C.δ + C.dZ + C.ν - l₂) * (Y₂ (q t) - 1) + e₂ (q t) = C.phi l₂ (q t) := by
        change _ * (C.av l₂ _ - 1) + (_ - _ * (C.av l₂ _ - 1)) = _
        ring
      have w4 : (C.δ + C.dZ + C.ν - l₃) * (Y₃ (q t) - 1) + e₃ (q t) = C.phi l₃ (q t) := by
        change _ * (C.av l₃ _ - 1) + (_ - _ * (C.av l₃ _ - 1)) = _
        ring
      rw [w2, w3, w4, ← him] at w1
      have w5 : L * (b₂ * (l₂ - (C.δ + C.dZ)) * (Y₁ (q t) - Y₂ (q t))) = V₂ * ((z₂ (q t)).1 - 1) := by
        change C.X / C.J * _ = V₂ * (1 + C.pairRate l₃ * _ / _ - 1)
        rw [hV₂, pairRate]; field_simp; ring
      have w6 : L * (b₃ * (l₃ - (C.δ + C.dZ)) * (Y₁ (q t) - Y₃ (q t))) = V₃ * ((z₃ (q t)).1 - 1) := by
        change C.X / C.J * _ = V₃ * (1 + C.pairRate l₂ * _ / _ - 1)
        rw [hV₃, pairRate]; field_simp; ring
      rw [w5, w6] at w1
      have w7 : (C.μ + C.ν) * ((q t).1 - C.X) / C.J = (C.μ + C.ν) * L * (s - 1) := by
        change _ = _ * (C.X / C.J) * _
        rw [hs]; field_simp
      have w8 : C.δ * ((q t).2.2.2.1 - C.Z) / C.J = L * (C.δ * ((q t).2.2.2.1 - C.Z) / C.X) := by
        change _ = C.X / C.J * _
        field_simp
      have w9 : (1 / s - 1) * (s - 1) = -((s - 1) ^ 2 / s) := by field_simp; ring
      rw [h.gain_eq, ← hs, sub_div, w7, w8]
      have w10 : hfun (1 / s) = 1 / s - 1 + Real.log s := by
        rw [hfun, one_div, Real.log_inv]; ring
      rw [w9] at w1
      rw [w10]
      linear_combination w1 - (Real.log s + 1 / s - 1) * hVs
    have hhj : 0 ≤ hfun (j / C.J / ((q t).2.1 / C.A)) :=
      hfun_nonneg (div_pos (div_pos hj hJ) (div_pos hqR.1.2.2.1 h.A_pos))
    have hsq : 0 ≤ C.μ * L * ((s - 1) ^ 2 / s) := by positivity
    -- the errors
    have hs' : |1 / s - 1| ≤ 1 + C.X / ξ := by
      have u1 : 1 / s ≤ C.X / ξ := by
        have := one_div_le_one_div_of_le (div_pos hξ hX) nξ
        rwa [one_div_div] at this
      have u2 : 0 < 1 / s := by positivity
      have u3 : 0 < C.X / ξ := by positivity
      rw [abs_le]; constructor <;> linarith
    have herr : -(K * (l₂ + C.μ) * |e₂ (q t)| + K * (l₃ + C.μ) * |e₃ (q t)|)
        ≤ (1 / s - 1) * (L * (b₂ * e₂ (q t) + b₃ * e₃ (q t))) := by
      have u1 : ∀ b e : ℝ, 0 < b → -((1 + C.X / ξ) * L * b * |e|) ≤ (1 / s - 1) * (L * (b * e)) := fun b e hb => by
        have u2 := neg_abs_le ((1 / s - 1) * (L * (b * e)))
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL, abs_of_pos hb] at u2
        have u3 := mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ L * (b * |e|))
        linarith
      have u4 := u1 b₂ (e₂ (q t)) hb2
      have u5 := u1 b₃ (e₃ (q t)) hb3
      have u6 := mul_le_mul_of_nonneg_right hK2 (abs_nonneg (e₂ (q t)))
      have u7 := mul_le_mul_of_nonneg_right hK3 (abs_nonneg (e₃ (q t)))
      linarith
    have T2 := mul_le_mul_of_nonneg_left D₂le hV₂0
    have T3 := mul_le_mul_of_nonneg_left D₃le hV₃0.le
    have hνL : 0 ≤ C.ν * L := by positivity
    have T4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left G1 hb1.le)
      (mul_le_mul_of_nonneg_left G2 hb2.le)) (mul_le_mul_of_nonneg_left G3 hb3.le)) hνL
    rw [hgain]
    have e0 : ∀ b l Q : ℝ, b / l * Q = b * (1 / l * Q) := fun b l Q => by ring
    rw [e0 b₁, e0 b₂, e0 b₃]
    have e1 : K * (-((l₂ + C.μ) * |C.err l₂ (q t).2.2.2.2.1 (q t)|) + -((l₃ + C.μ) * |C.err l₃ (q t).2.2.2.2.2 (q t)|))
        = -(K * (l₂ + C.μ) * |e₂ (q t)| + K * (l₃ + C.μ) * |e₃ (q t)|) := by
      change _ = -(K * (l₂ + C.μ) * |C.err l₂ (q t).2.2.2.2.1 (q t)| + K * (l₃ + C.μ) * |C.err l₃ (q t).2.2.2.2.2 (q t)|)
      ring
    rw [e1]
    refine ⟨by linarith, fun h7 => ?_⟩
    have h8 : V₃ * D₃ = V₃ * (Real.log s + (z₃ (q t)).1 / s - (z₃ (q t)).1) := le_antisymm T3 (by linarith)
    have h9 := D₃eq (mul_left_cancel₀ hV₃0.ne' h8)
    rw [hs] at h9
    exact (div_eq_one_iff_eq hX.ne').1 h9

end SIRS.FatalNetwork.City
