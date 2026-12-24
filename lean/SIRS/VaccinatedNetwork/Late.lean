module

public import SIRS.VaccinatedNetwork.Fast
public import SIRS.VaccinatedNetwork.Reserve
public import SIRS.VaccinatedNetwork.Excess

@[expose] public section

/-!
# The inequality for one city whose first stage recovers at most as fast as the second one

Sections 4 to 7 of `verallgemeinerung/impfung-netz-alle-raten/SATZ.md`: for `κ ≤ γ` no further condition is
needed. The units are those of `SIRS/VaccinatedNetwork/City.lean`.

`Units.Late.exists_slope` gives the slope of a storage function of the immune such that the loss is positive at
every state except the equilibrium. The hand proof assumes `s ≤ R`. Here a slightly larger bound is
reached by compactness (`excess_pos_slow'`), which is what the proof for the network needs.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

namespace Units

/-- What holds in these units if `κ ≤ γ` in the model. -/
structure Late (U : Units) : Prop where
  δ_pos : 0 < U.δ
  ν_nonneg : 0 ≤ U.ν
  κ_nonneg : 0 ≤ U.κ
  κ_le : U.κ ≤ 1
  a_pos : 0 < U.a
  y_pos : 0 < U.y
  P_pos : 0 < U.P
  sum : U.a + U.y = 1
  flow : U.κ * U.a + U.γ * U.y = 1

/-- Where the logarithmic term is cut off. -/
noncomputable def ε (U : Units) : ℝ := 1 / (2 + U.ℓ + U.zs)

/-- What is left in the derivative, for the slope `g` of the storage function. The number `γ a` is
`(γ + μ) / (α + κ + μ)` in the model. -/
noncomputable def lateLoss (U : Units) (g s e v z : ℝ) : ℝ :=
  hfun (1 / s) + (s - 1) / s * U.drift s z - g * U.dz s e v z + reserve U.ε (U.γ * U.a * (e / v - 1))

namespace Late

variable {U : Units} (h : U.Late)

include h

theorem A_pos : 0 < U.ν + U.δ := add_pos_of_nonneg_of_pos h.ν_nonneg h.δ_pos

theorem R_pos : 0 < U.R := by have := h.P_pos; unfold R; linarith

theorem one_lt_R : 1 < U.R := by have := h.P_pos; unfold R; linarith

theorem ℓ_pos : 0 < U.ℓ := by
  have := h.A_pos; have := h.P_pos; have := h.δ_pos
  unfold ℓ; positivity

theorem n_nonneg : 0 ≤ U.n := mul_nonneg h.ν_nonneg h.ℓ_pos.le

theorem zs_pos : 0 < U.zs := div_pos (by linarith [h.n_nonneg]) h.δ_pos

theorem one_le_γ : 1 ≤ U.γ := by
  have h1 := mul_le_mul_of_nonneg_right h.κ_le h.a_pos.le
  have h2 : 1 * U.y ≤ U.γ * U.y := by linarith [h.flow, h.sum]
  exact le_of_mul_le_mul_right h2 h.y_pos

theorem ε_pos : 0 < U.ε := by
  have := h.ℓ_pos; have := h.zs_pos
  unfold ε; positivity

theorem ε_lt_one : U.ε < 1 := by
  have := h.ℓ_pos; have := h.zs_pos
  unfold ε
  rw [div_lt_one (by positivity)]
  linarith

/-- For slow vaccination these are the units of `SIRS/VaccinatedNetwork/City.lean`. -/
theorem valid (hν : U.ν ≤ 1) : ({U with θ := 1} : Units).Valid :=
  ⟨h.δ_pos, h.ν_nonneg, hν, h.κ_nonneg, h.κ_le, h.a_pos, h.y_pos, h.P_pos, h.sum, h.flow,
    by linarith [h.sum, h.y_pos], le_rfl⟩

/-! ### Fewer immune people than at the equilibrium -/

theorem log_le {e v β : ℝ} (he : 0 < e) (hv : 0 < v) (hβ : 0 ≤ β) :
    Real.log (1 + β * (U.a * e + U.y * v))
      ≤ β * (U.κ * U.a * e + U.γ * U.y * v) + reserve U.ε (U.γ * U.a * (e / v - 1)) := by
  have ha := h.a_pos
  have hy := h.y_pos
  rcases le_total e v with hev | hev
  · have hX : 0 < 1 + β * (U.a * e + U.y * v) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hX
    have h2 : 0 ≤ β * ((1 - U.κ) * U.a * (v - e)) :=
      mul_nonneg hβ (mul_nonneg (mul_nonneg (by linarith [h.κ_le]) ha.le) (by linarith))
    have hf : U.κ * U.a * e + U.γ * U.y * v = (U.a * e + U.y * v) - (1 - U.κ) * U.a * (e - v) := by
      linear_combination v * h.flow - v * h.sum
    have h3 := reserve_nonneg (t := U.γ * U.a * (e / v - 1)) h.ε_pos h.ε_lt_one
    rw [hf]
    linarith
  · have h1 : 0 ≤ e / v - 1 := by rw [sub_nonneg, one_le_div hv]; exact hev
    have h2 := log_le_recovery h.κ_nonneg h.κ_le ha hy h.sum h.flow le_rfl (by linarith [h.sum]) he hv hβ
    have h3 : U.a * (e / v - 1) ≤ U.γ * U.a * (e / v - 1) := by
      have := mul_le_mul_of_nonneg_right h.one_le_γ (mul_nonneg ha.le h1)
      linarith
    have h4 : 0 ≤ U.a * (e / v - 1) := mul_nonneg ha.le h1
    rw [reserve_eq h.ε_pos (by linarith [h.ε_lt_one])]
    exact h2.trans (add_le_add le_rfl (hfun_mono (by linarith) (by linarith)))

theorem loss_pos_left {R c₀ g s e v z : ℝ} (hd : DeficitData U.δ U.n U.ℓ R c₀) (hs : 0 < s) (he : 0 < e)
    (hv : 0 < v) (hz : 0 < z) (hzs : z < U.zs)
    (hN : U.a * e + U.y * v = 1 - U.ℓ * (s - 1) - (z - U.zs))
    (hg : ∀ q, 0 < q → q < 1 → z = U.zs * (1 - q) → g = -(coeff U.n c₀ q * q / (1 - q))) :
    0 < U.lateLoss g s e v z := by
  have hz0 := h.zs_pos
  have hδ := h.δ_pos
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - z / U.zs := ⟨_, rfl⟩
  have hzq : z = U.zs * (1 - q) := by rw [hq]; field_simp; ring
  have hq0 : 0 < q := by rw [hq, sub_pos, div_lt_one hz0]; exact hzs
  have hq1 : q < 1 := by rw [hq]; linarith [div_pos hz hz0]
  have hζ : 0 < 1 - q := by linarith
  have hδz : U.δ * U.zs = 1 + U.n := by unfold zs; field_simp
  have hN' : U.a * e + U.y * v = 1 - U.ℓ * (s - 1) + (1 + U.n) * q / U.δ := by
    rw [hN, hzq, ← hδz]; field_simp; ring
  have hNpos : 0 < U.a * e + U.y * v := by
    have := h.a_pos; have := h.y_pos; positivity
  have hD : U.drift s z = U.n * (s - 1) + (1 + U.n) * q := by
    unfold drift
    rw [hzq, ← hδz]; ring
  have h1 := hd.deficit_pos hq0 hq1 hs (hN' ▸ hNpos)
  have hc : 0 ≤ coeff U.n c₀ q := by
    have k0 := hd.c₀_pos
    have k1 := hd.c₀_le
    unfold coeff
    split_ifs with hb
    · exact k0.le
    · have hn : 0 < U.n := by nlinarith [h.n_nonneg]
      have k2 : (1 - q) / (U.n * q) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have k3 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 1 - c₀)
      rw [mul_div_assoc]
      linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = coeff U.n c₀ q * q / (1 - q) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have h2 := h.log_le he hv hβ0
  rw [← hN'] at h1
  unfold deficit at h1
  rw [← hβ] at h1
  unfold lateLoss dz
  rw [hg q hq0 hq1 hzq, ← hβ, hD]
  have h3 : hfun (1 / s) = -((s - 1) / s) + Real.log s := by
    unfold hfun; rw [one_div, Real.log_inv]; field_simp; ring
  rw [h3]
  linarith

theorem deficitData_fast (hν : 1 < U.ν) : DeficitData U.δ U.n U.ℓ ((1 + U.n) / U.ℓ) 1 where
  δ_pos := h.δ_pos
  n_nonneg := h.n_nonneg
  ℓ_pos := h.ℓ_pos
  R_pos := div_pos (by linarith [h.n_nonneg]) h.ℓ_pos
  c₀_pos := one_pos
  c₀_le := le_rfl
  c₀_eq := by have := h.ℓ_pos.ne'; field_simp
  gap_le := by
    have := h.δ_pos; have := h.n_nonneg; have := h.ℓ_pos
    rw [sub_self]; positivity
  c₀_le' := by
    have h1 := h.n_nonneg
    have h2 := h.ℓ_pos.ne'
    have h3 : (1 + U.n) / ((1 + U.n) / U.ℓ) = U.ℓ := by
      have : 1 + U.n ≠ 0 := by linarith
      field_simp
    have h4 := mul_le_mul_of_nonneg_right hν.le h.ℓ_pos.le
    rw [h3]
    have : U.n = U.ν * U.ℓ := rfl
    linarith

/-! ### As many immune people as at the equilibrium -/

theorem loss_pos_mid {s e v : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hN : U.a * e + U.y * v = 1 - U.ℓ * (s - 1)) (hne : ¬(s = 1 ∧ e = 1 ∧ v = 1)) :
    0 < U.lateLoss 0 s e v U.zs := by
  have hn := h.n_nonneg
  have h1 : (s - 1) / s * U.drift s U.zs = U.n * ((s - 1) ^ 2 / s) := by unfold drift; ring
  have h2 : 0 ≤ U.n * ((s - 1) ^ 2 / s) := by positivity
  have h3 := reserve_nonneg (t := U.γ * U.a * (e / v - 1)) h.ε_pos h.ε_lt_one
  unfold lateLoss
  rw [h1, zero_mul, sub_zero]
  by_cases hs1 : s = 1
  · subst hs1
    have h4 : e / v ≠ 1 := fun h4 => by
      have h5 : e = v := (div_eq_one_iff_eq hv.ne').1 h4
      subst h5
      have : e = 1 := by linear_combination hN - e * h.sum
      exact hne ⟨rfl, this, this⟩
    have h5 : U.γ * U.a * (e / v - 1) ≠ 0 :=
      mul_ne_zero (mul_pos (by linarith [h.one_le_γ]) h.a_pos).ne' (sub_ne_zero.2 h4)
    have h6 := reserve_pos h.ε_pos h.ε_lt_one h5
    have h7 : hfun (1 / 1) = 0 := by simp [hfun]
    linarith
  · have h4 := hfun_pos (one_div_pos.2 hs) fun h5 => hs1 (by
      rw [div_eq_iff hs.ne'] at h5; linarith)
    linarith

/-! ### More immune people than at the equilibrium -/

/-- **Step 1**: the two stages can be replaced by the number of infected people. -/
theorem excess_le {g s e v z N : ℝ} (hs : 0 < s) (he : 0 < e) (hv : 0 < v) (hz : U.zs < z) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hNe : N = U.a * e + U.y * v) (hN : N = 1 - U.ℓ * (s - 1) - (z - U.zs)) :
    excess U.n U.δ g s (z - U.zs) N ≤ U.lateLoss g s e v z := by
  have ha := h.a_pos
  have hy := h.y_pos
  have hℓ := h.ℓ_pos
  have hN0 : 0 < N := by rw [hNe]; positivity
  have hc : 0 ≤ g * N := mul_nonneg hg0 hN0.le
  have hf : U.κ * U.a * e + U.γ * U.y * v = N - (1 - U.κ) * U.a * (e - v) := by
    rw [hNe]; linear_combination v * h.flow - v * h.sum
  have hs' : (s - 1) / s = 1 - 1 / s := by field_simp
  have key : g * ((1 - U.κ) * U.a * (v - e)) - (g * N - Real.log (1 + g * N))
      ≤ reserve U.ε (U.γ * U.a * (e / v - 1)) := by
    rcases le_total v e with hev | hev
    · have h1 := reserve_nonneg (t := U.γ * U.a * (e / v - 1)) h.ε_pos h.ε_lt_one
      have h2 : 0 ≤ g * ((1 - U.κ) * U.a * (e - v)) :=
        mul_nonneg hg0 (mul_nonneg (mul_nonneg (by linarith [h.κ_le]) ha.le) (by linarith))
      have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + g * N)
      linarith
    · obtain ⟨τ, hτ⟩ : ∃ τ, τ = 1 - e / v := ⟨_, rfl⟩
      have hτ0 : 0 ≤ τ := by rw [hτ, sub_nonneg, div_le_one hv]; exact hev
      have hτ1 : τ ≤ 1 := by rw [hτ]; linarith [div_pos he hv]
      have he' : e = v * (1 - τ) := by rw [hτ]; field_simp; ring
      have h1 : U.γ * U.a * (e / v - 1) = -(U.γ * U.a * τ) := by rw [hτ]; ring
      have hγ := h.one_le_γ
      -- `(1 - κ) a (v - e) ≤ N γ a τ`
      have h2 : (1 - U.κ) * U.a * (v - e) ≤ N * (U.γ * U.a * τ) := by
        have k1 : N = v * (1 - U.a * τ) := by rw [hNe, he']; linear_combination v * h.sum
        have k2 : 1 - U.κ ≤ U.γ * (1 - U.a * τ) := by
          have e1 : U.γ * U.a * τ ≤ U.γ * U.a := mul_le_of_le_one_right (by positivity) hτ1
          have e2 : U.κ * U.a ≤ U.κ := mul_le_of_le_one_right h.κ_nonneg (by linarith [h.sum])
          have e3 : U.γ * U.a + U.γ * U.y = U.γ := by linear_combination U.γ * h.sum
          linarith [h.flow]
        have k3 := mul_le_mul_of_nonneg_right k2 (by positivity : 0 ≤ v * (U.a * τ))
        rw [k1, he']
        linarith
      have h3 : U.ε * (1 + g * N) ≤ 1 := by
        have k1 : g * N ≤ N := mul_le_of_le_one_left hN0.le hg1
        have k2 : N ≤ 1 + U.ℓ := by
          have := mul_pos hℓ hs
          rw [hN]; linarith
        have k3 := h.zs_pos
        unfold ε
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith
      have h4 := reserve_ge (Θ := U.γ * U.a * τ) h.ε_pos hc h3
      have h5 := mul_le_mul_of_nonneg_left h2 hg0
      rw [h1]
      linarith
  unfold lateLoss excess dz
  have hD : U.drift s z = U.n * (s - 1) - U.δ * (z - U.zs) := rfl
  rw [← hD, hf, hs']
  linarith

end Late

/-! ### A slightly larger bound for `s` -/

/-- `excess_pos_slow` still holds for `s` slightly above `1 + P`. -/
theorem _root_.SIRS.VaccinatedNetwork.excess_pos_slow' {ν δ P H ℓ n p : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ 1)
    (hδ : 0 < δ) (hP : 0 < P) (hH : H = (ν + δ) / (1 + δ)) (hℓ : ℓ = 1 / (H * P)) (hn : n = ν * ℓ)
    (hp : p = P / (1 + P)) : ∃ ρ > 1 + P, ∀ s Q : ℝ, 0 < s → s ≤ ρ → 0 < Q → 0 ≤ 1 - ℓ * (s - 1) - Q →
      0 < excess n δ (H * p * (δ * Q / (1 + δ * Q))) s Q (1 - ℓ * (s - 1) - Q) := by
  have hR : 0 < 1 + P := by linarith
  have hH0 : 0 < H := by rw [hH]; positivity
  have hp0 : 0 < p := by rw [hp]; positivity
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have h1 : ∀ᶠ s in 𝓝 (1 + P), ∀ Q ∈ Icc (0 : ℝ) 1, 0 ≤ 1 - ℓ * (s - 1) - Q →
      0 < excess n δ (H * p * (δ * Q / (1 + δ * Q))) s Q (1 - ℓ * (s - 1) - Q) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun Q hQ => ?_
    have c0 : Continuous fun z : ℝ × ℝ => 1 - ℓ * (z.1 - 1) - z.2 := by fun_prop
    rcases lt_or_ge (1 - ℓ * (1 + P - 1) - Q) 0 with hN | hN
    · filter_upwards [c0.continuousAt.eventually (gt_mem_nhds hN)] with z hz hz'
      exact absurd hz' (not_le.2 hz)
    · have hδQ : 0 < 1 + δ * Q := by have := mul_nonneg hδ.le hQ.1; linarith
      have hg : 0 ≤ H * p * (δ * Q / (1 + δ * Q)) := by have := hQ.1; positivity
      have hpos : 0 < excess n δ (H * p * (δ * Q / (1 + δ * Q))) (1 + P) Q (1 - ℓ * (1 + P - 1) - Q) := by
        rcases hQ.1.eq_or_lt with h0 | h0
        · rw [← h0]
          have k1 : 0 < hfun (1 / (1 + P)) := hfun_pos (by positivity)
            ((div_lt_one hR).2 (by linarith)).ne
          have k2 : 0 ≤ (1 - 1 / (1 + P)) * (n * P) := by
            have : 1 - 1 / (1 + P) = P / (1 + P) := by field_simp; ring
            rw [this]; positivity
          simp only [excess, mul_zero, zero_div, zero_mul, add_zero, sub_zero, Real.log_one]
          rw [add_sub_cancel_left]
          linarith
        · exact excess_pos_slow hν0 hν hδ hP hH hℓ hn hp hR le_rfl h0 rfl hN
      have c1 : ContinuousAt (fun z : ℝ × ℝ => H * p * (δ * z.2 / (1 + δ * z.2))) (1 + P, Q) :=
        continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) hδQ.ne')
      have c2 : ContinuousAt (fun z : ℝ × ℝ => 1 / z.1) (1 + P, Q) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) hR.ne'
      have c3 : ContinuousAt (fun z : ℝ × ℝ => H * p * (δ * z.2 / (1 + δ * z.2))
          * (1 - ℓ * (z.1 - 1) - z.2)) (1 + P, Q) := c1.mul c0.continuousAt
      have c4 : ContinuousAt (fun z : ℝ × ℝ => excess n δ (H * p * (δ * z.2 / (1 + δ * z.2))) z.1 z.2
          (1 - ℓ * (z.1 - 1) - z.2)) (1 + P, Q) := by
        have d1 : ContinuousAt (fun z : ℝ × ℝ => hfun (1 / z.1)) (1 + P, Q) :=
          (c2.sub continuousAt_const).sub (c2.log (by positivity))
        have d2 : ContinuousAt (fun z : ℝ × ℝ => n * (z.1 - 1) - δ * z.2) (1 + P, Q) := by fun_prop
        have d3 : ContinuousAt (fun z : ℝ × ℝ => 1 + H * p * (δ * z.2 / (1 + δ * z.2))
            * (1 - ℓ * (z.1 - 1) - z.2)) (1 + P, Q) := continuousAt_const.add c3
        have d4 : 0 < 1 + H * p * (δ * Q / (1 + δ * Q)) * (1 - ℓ * (1 + P - 1) - Q) := by
          linarith [mul_nonneg hg hN]
        exact ((d1.add ((continuousAt_const.sub c2).mul d2)).add
          (c1.mul ((continuousAt_const.sub d2).sub c0.continuousAt))).sub
          (c3.sub (d3.log d4.ne'))
      filter_upwards [c4.eventually (lt_mem_nhds hpos)] with z hz _
      exact hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨1 + P + r / 2, by linarith, fun s Q hs hsρ hQ hN => ?_⟩
  rcases le_or_gt s (1 + P) with h2 | h2
  · exact excess_pos_slow hν0 hν hδ hP hH hℓ hn hp hs h2 hQ rfl hN
  · refine hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h2)]; linarith) Q ⟨hQ.le, ?_⟩ hN
    have := mul_pos hℓ0 (by linarith : 0 < s - 1)
    linarith

/-! ### The slope of the storage function -/

/-- **The inequality for one city with `κ ≤ γ`.** -/
theorem Late.exists_slope {U : Units} (h : U.Late) : ∃ ρ > U.R, ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧
    g U.zs = 0 ∧ (∀ z, 0 < z → z < U.zs → g z < 0) ∧ (∀ z, U.zs < z → 0 < g z) ∧
    ∀ s e v z : ℝ, 0 < s → s ≤ ρ → 0 < e → 0 < v → 0 < z →
      U.a * e + U.y * v = 1 - U.ℓ * (s - 1) - (z - U.zs) →
      ¬(s = 1 ∧ e = 1 ∧ v = 1 ∧ z = U.zs) → 0 < U.lateLoss (g z) s e v z := by
  have hz0 := h.zs_pos
  have hδ := h.δ_pos
  have hNpos : ∀ {e v : ℝ}, 0 < e → 0 < v → 0 < U.a * e + U.y * v := fun he hv => by
    have := h.a_pos; have := h.y_pos; positivity
  rcases le_or_gt U.ν 1 with hν | hν
  · -- vaccination not faster than recovery
    have hV := h.valid hν
    have hc₁ : U.c₀ ≤ 1 := hV.deficitData.c₀_le
    have hw : 0 ≤ U.w₁ := div_nonneg (mul_nonneg (by linarith)
      (by linarith [h.n_nonneg])) h.n_nonneg
    have hc₀ : 0 < U.c₀ := hV.c₀_pos
    have hm₁ : 0 < U.m₁ := hV.m₁_pos
    have hm₁' : U.m₁ ≤ U.zs := hV.m₁_le
    have hA := h.A_pos
    have hP := h.P_pos
    have h1δ : 0 < 1 + U.δ := by linarith
    obtain ⟨H, hH⟩ : ∃ H, H = (U.ν + U.δ) / (1 + U.δ) := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = U.P / (1 + U.P) := ⟨_, rfl⟩
    have hH0 : 0 < H := by rw [hH]; positivity
    have hH1 : H ≤ 1 := by rw [hH, div_le_one h1δ]; linarith
    have hp0 : 0 < p := by rw [hp]; positivity
    have hp1 : p ≤ 1 := by rw [hp, div_le_one (by linarith)]; linarith
    have hℓ : U.ℓ = 1 / (H * U.P) := by rw [hH]; unfold ℓ; field_simp
    obtain ⟨ρ, hρ, key⟩ := excess_pos_slow' h.ν_nonneg hν hδ hP hH hℓ rfl hp
    obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun Q => H * p * (U.δ * Q / (1 + U.δ * Q)) := ⟨_, rfl⟩
    have hright : ∀ z, U.zs ≤ z → slope U.c₀ U.w₁ 0 U.zs U.m₁ z = 0 := fun z hz => by
      unfold slope
      rw [min_eq_right hz, min_eq_right (hm₁'.trans hz), div_self hz0.ne', div_self hm₁.ne']
      ring
    have hleft : ∀ z ≤ U.zs, k (max (z - U.zs) 0) = 0 := fun z hz => by
      rw [hk, max_eq_right (by linarith)]; simp
    refine ⟨ρ, hρ, fun z => slope U.c₀ U.w₁ 0 U.zs U.m₁ z + k (max (z - U.zs) 0), ?_, ?_, ?_, ?_, ?_⟩
    · refine (continuousOn_slope hz0 hm₁).add (Continuous.continuousOn ?_)
      rw [hk]
      have c : Continuous fun z => max (z - U.zs) 0 := by fun_prop
      exact continuous_const.mul ((continuous_const.mul c).div (continuous_const.add
        (continuous_const.mul c)) fun z => by
          have := mul_nonneg hδ.le (le_max_right (z - U.zs) 0)
          exact (by linarith : 0 < 1 + U.δ * max (z - U.zs) 0).ne')
    · change slope U.c₀ U.w₁ 0 U.zs U.m₁ U.zs + k (max (U.zs - U.zs) 0) = 0
      rw [hright _ le_rfl, hleft _ le_rfl, add_zero]
    · intro z hz hzs
      change slope U.c₀ U.w₁ 0 U.zs U.m₁ z + k (max (z - U.zs) 0) < 0
      rw [hleft _ hzs.le, add_zero]
      unfold slope
      have h1 : 1 - U.zs / min z U.zs < 0 := by
        rw [min_eq_left hzs.le, sub_neg, one_lt_div hz]; exact hzs
      have h2 : 1 - U.m₁ / min z U.m₁ ≤ 0 := by
        rw [sub_nonpos, one_le_div (lt_min hz hm₁)]; exact min_le_right _ _
      have h3 := mul_neg_of_pos_of_neg hc₀ h1
      have h4 := mul_nonpos_of_nonneg_of_nonpos hw h2
      linarith
    · intro z hzs
      have hQ : 0 < z - U.zs := sub_pos.2 hzs
      change 0 < slope U.c₀ U.w₁ 0 U.zs U.m₁ z + k (max (z - U.zs) 0)
      rw [hright _ hzs.le, zero_add, max_eq_left hQ.le, hk]
      positivity
    · intro s e v z hs hsρ he hv hz hN hne
      change 0 < U.lateLoss (slope U.c₀ U.w₁ 0 U.zs U.m₁ z + k (max (z - U.zs) 0)) s e v z
      rcases lt_trichotomy z U.zs with hzs | hzs | hzs
      · rw [hleft _ hzs.le, add_zero]
        refine h.loss_pos_left hV.deficitData hs he hv hz hzs hN fun q hq0 hq1 hzq => ?_
        have h1 := hV.g_left hq0 hq1
        have h2 : z - U.zs ≤ 0 := by linarith
        have h3 : slope U.c₀ U.w₁ 0 U.zs U.m₁ z = slope U.c₀ U.w₁ U.ρ U.zs U.m₁ z := by
          unfold slope; rw [max_eq_right h2, min_eq_left zero_le_one]; ring
        rw [h3, hzq]
        exact h1
      · subst hzs
        rw [hright _ le_rfl, hleft _ le_rfl, add_zero]
        exact h.loss_pos_mid hs hv (by linarith) fun h1 => hne ⟨h1.1, h1.2.1, h1.2.2, rfl⟩
      · have hQ : 0 < z - U.zs := sub_pos.2 hzs
        have hδQ : 0 < U.δ * (z - U.zs) := mul_pos hδ hQ
        rw [hright _ hzs.le, zero_add, max_eq_left hQ.le, hk]
        have h1 := hNpos he hv
        rw [hN] at h1
        refine (key s (z - U.zs) hs hsρ hQ h1.le).trans_le ?_
        refine h.excess_le hs he hv hzs (by positivity) ?_ hN.symm rfl
        have h2 : U.δ * (z - U.zs) / (1 + U.δ * (z - U.zs)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have h3 : 0 ≤ U.δ * (z - U.zs) / (1 + U.δ * (z - U.zs)) := by positivity
        exact (mul_le_of_le_one_right (by positivity) h2).trans
          ((mul_le_of_le_one_left hp0.le hH1).trans hp1)
  · -- vaccination faster than recovery
    refine ⟨U.R + 1, by linarith, fun z => 1 - U.zs / z, ?_, ?_, ?_, ?_, ?_⟩
    · exact continuousOn_const.sub (continuousOn_const.div continuousOn_id fun z hz => (mem_Ioi.1 hz).ne')
    · change 1 - U.zs / U.zs = 0
      rw [div_self hz0.ne', sub_self]
    · intro z hz hzs
      change 1 - U.zs / z < 0
      rw [sub_neg, one_lt_div hz]; exact hzs
    · intro z hzs
      change 0 < 1 - U.zs / z
      rw [sub_pos, div_lt_one (hz0.trans hzs)]; exact hzs
    · intro s e v z hs _ he hv hz hN hne
      change 0 < U.lateLoss (1 - U.zs / z) s e v z
      rcases lt_trichotomy z U.zs with hzs | hzs | hzs
      · refine h.loss_pos_left (h.deficitData_fast hν) hs he hv hz hzs hN fun q hq0 hq1 hzq => ?_
        have hc : coeff U.n 1 q = 1 := by unfold coeff; split_ifs <;> simp
        have hζ : 0 < 1 - q := by linarith
        rw [hc, hzq]; field_simp; ring
      · subst hzs
        rw [div_self hz0.ne', sub_self]
        exact h.loss_pos_mid hs hv (by linarith) fun h1 => hne ⟨h1.1, h1.2.1, h1.2.2, rfl⟩
      · have hQ : 0 < z - U.zs := sub_pos.2 hzs
        have hn : U.ℓ ≤ U.n := by
          have := mul_le_mul_of_nonneg_right hν.le h.ℓ_pos.le
          unfold n; linarith
        have h1 := hNpos he hv
        have h2 : 1 - U.zs / z = (z - U.zs) / ((1 + U.n) / U.δ + (z - U.zs)) := by
          have : (1 + U.n) / U.δ = U.zs := rfl
          rw [this, add_sub_cancel]; field_simp
        have h3 := excess_pos_fast hδ h.ℓ_pos hn hs hQ hN h1.le
        rw [← h2] at h3
        refine h3.trans_le (h.excess_le hs he hv hzs ?_ ?_ rfl hN)
        · rw [sub_nonneg, div_le_one hz]; exact hzs.le
        · linarith [div_pos hz0 hz]

end Units

end SIRS.VaccinatedNetwork
