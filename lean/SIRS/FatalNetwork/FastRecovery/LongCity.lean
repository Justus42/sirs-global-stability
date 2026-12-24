module

public import SIRS.FatalNetwork.FastRecovery.LongZone
public import SIRS.FatalNetwork.FastRecovery.Pair

@[expose] public section

/-!
# Longer immunity: the function of the city

`Ok.good_long`: if the disease kills, `CondB` fails, `κ (δ + dZ - γ - dY) ≤ α γ`, and there is no vaccination or the immune
do not die from the disease, the city has a function as in `City.Good`.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

variable {C : City}

/-- A nonnegative function on the region with a zone fits. -/
theorem good_of_nonneg (h : C.Ok) (hγ : 0 < C.γ) (hμ : 0 < C.μ) {p₁ p₂ ρ : ℝ} {D : Set Pt} (hcl : C.Clock p₁ p₂ ρ)
    (hD : D = univ ∨ (C.δ ≠ 0 ∧ ¬C.NoDeaths ∧ C.Zone p₁ p₂ D))
    (hU : ∀ ξ > 0, ∃ U : Pt → ℝ, ContinuousOn U (C.zoned p₁ p₂ ρ ξ D) ∧ U C.rest = 0 ∧
      (∀ q ∈ C.zoned p₁ p₂ ρ ξ D, 0 ≤ U q) ∧
      ∀ (q : ℝ → Pt) (j t : ℝ), 0 < j → C.Moves p₁ p₂ q j t → q t ∈ C.zoned p₁ p₂ ρ ξ D →
        ∃ d, LDini (fun s => U (q s)) t d ∧ d ≤ C.gain (q t) j ∧ (d = C.gain (q t) j → (q t).1 = C.X)) : C.Good := by
  have hX := h.X_pos
  have hA := h.A_pos
  have hJ := h.J_pos
  refine ⟨p₁, p₂, ρ, hcl, fun _ _ => hγ, D, hD, _, Or.inl rfl, fun ξ hξ => ?_⟩
  obtain ⟨U, hc, hr, h0, hd⟩ := hU ξ hξ
  refine ⟨U, hc, hr, ⟨C.A / C.J, div_pos hA hJ, fun q hq => ?_⟩, fun q hq h1 => ?_, fun q j t hj hq hqt _ => ?_⟩
  · have h1 := h0 q hq
    have h2 := mul_nonneg hX.le (hfun_nonneg (div_pos (hξ.trans_le hq.1.1) hX))
    have h3 : C.A / C.J * hfun (q.2.1 / C.A) ≤ C.share q := by
      rw [share, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hJ.le
    linarith
  · have hx := hξ.trans_le hq.1.1
    have ha := hq.1.2.2.1
    have h2 := h.share_nonneg hx ha
    have h3 : C.share q = 0 := by linarith [h0 q hq]
    have h4 := hfun_nonneg (div_pos hx hX)
    have h5 := hfun_nonneg (div_pos ha hA)
    rw [share, div_eq_zero_iff, or_iff_left hJ.ne'] at h3
    have h6 := mul_nonneg hX.le h4
    have h7 := mul_nonneg hA.le h5
    have h8 := (mul_eq_zero.1 (show C.X * hfun (q.1 / C.X) = 0 by linarith)).resolve_left hX.ne'
    have h9 := (mul_eq_zero.1 (show C.A * hfun (q.2.1 / C.A) = 0 by linarith)).resolve_left hA.ne'
    exact ⟨(div_eq_one_iff_eq hX.ne').1 (eq_one_of_hfun (div_pos hx hX) h8),
      (div_eq_one_iff_eq hA.ne').1 (eq_one_of_hfun (div_pos ha hA) h9)⟩
  · obtain ⟨d, h1, h2, h3⟩ := hd q j t hj hq hqt
    exact ⟨d, h1, h2, fun hd => ⟨h3 hd, fun h4 => absurd h4 hμ.ne'⟩⟩

/-- An average helps against vaccination. -/
theorem average_vacc {l μ s Y : ℝ} (hl : 0 < l) (hμ : 0 ≤ μ) (hs : 0 < s) (hY : 0 < Y) :
    1 / l * ((1 - 1 / Y) * (l * (s - Y) + μ * (1 - Y))) ≤ (1 / s - 1) * (Y - s) := by
  have e : (1 / s - 1) * (Y - s) - 1 / l * ((1 - 1 / Y) * (l * (s - Y) + μ * (1 - Y)))
      = (Y - s) ^ 2 / (s * Y) + μ / l * ((1 - Y) ^ 2 / Y) := by field_simp; ring
  have h1 : 0 ≤ (Y - s) ^ 2 / (s * Y) + μ / l * ((1 - Y) ^ 2 / Y) := by positivity
  linarith

/-- The coefficient of the return from immunity, and its size compared with the equilibrium without loss. -/
noncomputable def lossRate (C : City) : ℝ := C.δ * (C.κ * (C.γ + C.dY) + C.α * C.γ)

/-- The rate `k` of a pair, where `n` is the third rate. -/
noncomputable def pairRate (C : City) (n : ℝ) : ℝ := C.X / C.J * (C.lossRate / n)

namespace Rates

variable (h : C.Ok) {l₁ l₂ l₃ : ℝ} (hl : C.Rates l₁ l₂ l₃)

/-- The number `Γ < 1` with which both conditions of the kernel hold. -/
noncomputable def ratio (C : City) : ℝ :=
  C.lossRate / ((C.α + C.κ + C.dA) * (C.γ + C.dY) * (C.δ + C.dZ))

include h

/-- The bound for one average. -/
theorem _root_.SIRS.FatalNetwork.City.Ok.pair_low (hP : 0 < C.γ + C.dY) (hH : 0 < C.δ + C.dZ) (hA₀ : 0 < C.lossRate)
    {n : ℝ} (hn : C.γ + C.dY ≤ n) : C.pairRate n * C.low n ≤ ratio C := by
  have hX := h.X_pos; have hJ := h.J_pos; have hα := h.α_pos; have := h.κ_nonneg; have := h.dA_nonneg
  have hν := h.ν_nonneg; have hμ := h.μ_nonneg
  have hn0 : 0 < n := by linarith
  unfold pairRate low ratio
  obtain ⟨P, hP'⟩ : ∃ P, P = C.γ + C.dY := ⟨_, rfl⟩
  obtain ⟨H, hH'⟩ : ∃ H, H = C.δ + C.dZ := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = C.α + C.κ + C.dA := ⟨_, rfl⟩
  have hR : 0 < R := by linarith
  simp only [← hP', ← hH', ← hR'] at hP hH hn ⊢
  have e : C.X / C.J * (C.lossRate / n) * (C.J / C.X * (n + C.μ) / ((R + C.μ) * (P + C.μ) * (C.μ + (H + C.ν))))
      = C.lossRate * (n + C.μ) / (n * ((R + C.μ) * (P + C.μ) * (C.μ + (H + C.ν)))) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (n + C.μ) * P ≤ n * (P + C.μ) := by nlinarith
  have h2 : R * H ≤ (R + C.μ) * (C.μ + (H + C.ν)) := mul_le_mul (by linarith) (by linarith) hH.le (by linarith)
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 hA₀.le
  linarith

/-- The bound for the second condition. -/
theorem _root_.SIRS.FatalNetwork.City.Ok.pair_head (hP : 0 < C.γ + C.dY) (hH : 0 < C.δ + C.dZ) (hA₀ : 0 < C.lossRate)
    {l n b : ℝ} (hl0 : 0 < l) (hn : 0 < n) (hln : (l + C.μ) * (n + C.μ) * ((C.α + C.κ + C.dA) * (C.γ + C.dY))
      ≤ l * n * ((C.α + C.κ + C.dA + C.μ) * (C.γ + C.dY + C.μ))) (hb : l ≤ b * C.pairRate n) :
    (l + C.μ) * C.low n + (b * C.pairRate n - l) * C.low n ≤ b * ratio C := by
  have hX := h.X_pos; have hJ := h.J_pos; have hα := h.α_pos; have := h.κ_nonneg; have := h.dA_nonneg
  have hν := h.ν_nonneg; have hμ := h.μ_nonneg
  obtain ⟨g, hg⟩ : ∃ g, g = b * C.pairRate n := ⟨_, rfl⟩
  have hb' : b = g * (C.J / C.X * n / C.lossRate) := by rw [hg, pairRate]; field_simp
  rw [← hg] at hb ⊢
  have hg0 : 0 < g := by linarith
  rw [hb']
  unfold low ratio
  obtain ⟨P, hP'⟩ : ∃ P, P = C.γ + C.dY := ⟨_, rfl⟩
  obtain ⟨H, hH'⟩ : ∃ H, H = C.δ + C.dZ := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = C.α + C.κ + C.dA := ⟨_, rfl⟩
  have hR : 0 < R := by linarith
  simp only [← hP', ← hH', ← hR'] at hP hH hln ⊢
  have e1 : (l + C.μ) * (C.J / C.X * (n + C.μ) / ((R + C.μ) * (P + C.μ) * (C.μ + (H + C.ν))))
      + (g - l) * (C.J / C.X * (n + C.μ) / ((R + C.μ) * (P + C.μ) * (C.μ + (H + C.ν))))
      = C.J / C.X * ((g + C.μ) * (n + C.μ) / ((R + C.μ) * (P + C.μ) * (C.μ + (H + C.ν)))) := by ring
  have e2 : g * (C.J / C.X * n / C.lossRate) * (C.lossRate / (R * P * H)) = C.J / C.X * (g * n / (R * P * H)) := by
    field_simp
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (g + C.μ) * l ≤ g * (l + C.μ) := by nlinarith
  have h2 : H ≤ C.μ + (H + C.ν) := by linarith
  -- multiply by `l * (l + μ)`
  have h3 := mul_le_mul h1 hln (by positivity) (by positivity)
  have h4 : ((g + C.μ) * (n + C.μ) * (R * P)) * (l * (l + C.μ)) ≤ (g * n * ((R + C.μ) * (P + C.μ))) * (l * (l + C.μ)) := by
    linarith
  have h5 := le_of_mul_le_mul_right h4 (by positivity)
  have h6 := mul_le_mul h5 h2 hH.le (by positivity)
  linarith

omit h
include hl

theorem prod_le (hμ : 0 ≤ C.μ) (hP : 0 < C.γ + C.dY) : (l₂ + C.μ) * (l₃ + C.μ) * ((C.α + C.κ + C.dA) * (C.γ + C.dY))
      ≤ l₂ * l₃ * ((C.α + C.κ + C.dA + C.μ) * (C.γ + C.dY + C.μ)) := by
  have h1 := hl.P_lt; have h2 := hl.lt_R; have h3 := hl.R_lt
  obtain ⟨P, hP'⟩ : ∃ P, P = C.γ + C.dY := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = C.α + C.κ + C.dA := ⟨_, rfl⟩
  simp only [← hP', ← hR'] at hP h1 h2 h3 ⊢
  have h4 : (l₂ + C.μ) * P ≤ l₂ * (P + C.μ) := by nlinarith
  have h5 : (l₃ + C.μ) * R ≤ l₃ * (R + C.μ) := by nlinarith
  have hR : 0 < R := by linarith
  have hl2 : 0 < l₂ := by linarith
  have hl3 : 0 < l₃ := by linarith
  have := mul_le_mul h4 h5 (by positivity) (by positivity)
  linarith

theorem ratio_lt (hP : 0 < C.γ + C.dY) (hR : 0 < C.α + C.κ + C.dA) : ratio C < 1 := by
  have h1 := hl.pos; have h2 := hl.lt_H
  have hH : 0 < C.δ + C.dZ := by linarith
  rw [ratio, div_lt_one (by positivity)]
  have := hl.A₀_lt
  unfold lossRate; linarith

end Rates

end SIRS.FatalNetwork.City
