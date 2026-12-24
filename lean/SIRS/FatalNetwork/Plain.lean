module

public import SIRS.FatalNetwork.City
public import SIRS.VaccinatedNetwork.GeneralMain

@[expose] public section

/-!
# Cities in which nobody dies from the disease

The inequalities for such cities are proved in `SIRS/VaccinatedNetwork`, for cities whose size is always `1`. Here the
size of a city with births only tends to `1`: the excess `m = x + a + y + z - 1` follows `m' = -μ * m`. We use the
earlier functions with `z - m = 1 - x - a - y` in place of `z`. The error is at most a constant times `|m|`, and the
additional term `K * |m|` in the function of the city pays for it (`PreCert.hasCert`).

`toNetwork` is the network that consists of this city alone. It gives access to the units of the earlier proof.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

variable {C : City}

/-- The immune without the excess. -/
def zz (q : Pt) : ℝ := 1 - q.1 - q.2.1 - q.2.2.1

theorem zz_eq (q : Pt) : zz q = q.2.2.2.1 - excess q := by unfold zz excess; ring

/-- The gain with `zz` in place of `z`. -/
noncomputable def gain₀ (C : City) (q : Pt) (j : ℝ) : ℝ :=
  hfun (1 / (q.1 / C.X)) + (1 - 1 / (q.1 / C.X))
    * (((C.μ + C.ν) * (q.1 - C.X) - C.δ * (zz q - C.Z)) / C.J) + hfun (j / C.J / (q.2.1 / C.A))

/-- A function that would be a `Cert` for a city of size `1`, and a bound for its derivative with respect to the
immune. -/
structure PreCert (C : City) (p₁ p₂ : ℝ) (R : Set Pt) (E : Pt → ℝ) (K : ℝ) : Prop where
  cont : ContinuousOn E R
  nonneg : ∀ q ∈ R, 0 ≤ E q
  rest : E C.rest = 0
  decr : ∀ (q : ℝ → Pt) (j t : ℝ), 0 < j → C.Moves p₁ p₂ q j t → q t ∈ R →
    ∃ D₀ D₁, HasDerivWithinAt (fun s => E (q s)) (D₀ - D₁ * (C.δ * excess (q t))) (Iic t) t ∧
      (C.μ ≠ 0 → |D₁| ≤ K) ∧ D₀ ≤ C.gain₀ (q t) j ∧
      (D₀ = C.gain₀ (q t) j → (q t).1 = C.X ∧ zz (q t) = C.Z)

namespace Ok

variable (h : C.Ok) (hd : C.NoDeaths)

include h hd

theorem size_one : C.X + C.A + C.Y + C.Z = 1 := by
  rcases h.μ_nonneg.eq_or_lt with h0 | h0
  · exact h.size h0.symm
  · obtain ⟨h1, h2, h3⟩ := hd
    refine mul_left_cancel₀ h0.ne' ?_
    linear_combination -h.eqX - h.eqA - h.eqY - h.eqZ - C.A * h1 - C.Y * h2 - C.Z * h3

theorem excess_rest : excess C.rest = 0 := by
  have := h.size_one hd
  change C.X + C.A + C.Y + C.Z - 1 = 0
  linarith

omit h in
/-- The excess decays. -/
theorem excess_deriv {p₁ p₂ : ℝ} {q : ℝ → Pt} {j t : ℝ} (hq : C.Moves p₁ p₂ q j t) :
    HasDerivWithinAt (fun s => excess (q s)) (-(C.μ * excess (q t))) (Iic t) t := by
  obtain ⟨h1, h2, h3⟩ := hd
  refine ((((hq.x.add hq.a).add hq.y).add hq.z).sub_const 1).congr_deriv ?_
  unfold excess
  rw [h1, h2, h3]; ring

omit h in
/-- The derivative of `zz`. -/
theorem zz_deriv {p₁ p₂ : ℝ} {q : ℝ → Pt} {j t : ℝ} (hq : C.Moves p₁ p₂ q j t) :
    HasDerivWithinAt (fun s => zz (q s)) (C.κ * (q t).2.1 + C.γ * (q t).2.2.1 + C.ν * (q t).1
      - (C.δ + C.μ) * zz (q t) - C.δ * excess (q t)) (Iic t) t := by
  obtain ⟨h1, h2, -⟩ := hd
  refine (((hq.x.const_sub 1).sub hq.a).sub hq.y).congr_deriv ?_
  unfold excess zz
  rw [h1, h2]; ring

end Ok

/-- In the region of a city without deaths, `zz + μ / δ` stays away from zero if there are births. -/
theorem zz_lower (hd : C.NoDeaths) (hδ : 0 < C.δ) {p₁ p₂ ρ ξ : ℝ} {q : Pt}
    (hq : q ∈ C.region p₁ p₂ ρ ξ) : 0 < zz q + C.μ / C.δ ∧
      (C.μ ≠ 0 → C.μ / (2 * C.δ) ≤ zz q + C.μ / C.δ) := by
  obtain ⟨-, -, -, -, h1, -⟩ := hq
  have e : C.μ / (2 * C.δ) = C.μ / C.δ - C.μ / (4 * C.δ) - C.μ / (4 * C.δ) := by field_simp; ring
  rw [zz_eq]
  rcases h1 hδ.ne' with ⟨-, h2, h3, h4⟩ | ⟨h2, h3, h4⟩
  · have h5 := (abs_le.1 h4).2
    have h6 : 0 < C.μ / (2 * C.δ) := by positivity
    exact ⟨by linarith, fun _ => by linarith⟩
  · have h5 : C.μ = 0 := h2.resolve_left fun h => h hd
    rw [h4 h5, h5, zero_div]
    exact ⟨by linarith, fun h => absurd rfl h⟩

/-- **From size `1` to all sizes.** -/
theorem PreCert.cert (h : C.Ok) (hd : C.NoDeaths) (hδ : 0 < C.δ) {p₁ p₂ ρ ξ K : ℝ} {E : Pt → ℝ} (hξ : 0 < ξ)
    (hK : 0 ≤ K) (hE : C.PreCert p₁ p₂ (C.region p₁ p₂ ρ ξ) E K) :
    ∃ U, C.Cert p₁ p₂ (C.region p₁ p₂ ρ ξ) U := by
  have hX := h.X_pos
  have hJ := h.J_pos
  -- the weight of the excess
  obtain ⟨K', hK', hKμ⟩ : ∃ K', 0 ≤ K' ∧ (C.μ ≠ 0 → K * C.δ + (1 + C.X / ξ) * C.δ / C.J + 1 ≤ K' * C.μ) := by
    by_cases hμ : C.μ = 0
    · exact ⟨0, le_rfl, fun h => absurd hμ h⟩
    · have : 0 < C.μ := h.μ_nonneg.lt_of_ne' hμ
      exact ⟨(K * C.δ + (1 + C.X / ξ) * C.δ / C.J + 1) / C.μ, by positivity, fun _ => by
        rw [div_mul_cancel₀ _ hμ]⟩
  have hexc : Continuous excess := by unfold excess; fun_prop
  refine ⟨fun q => E q + K' * |excess q|, ?_, fun q hq => ?_, ?_, fun q j t hj hq hqR _ => ?_⟩
  · exact hE.cont.add (Continuous.continuousOn (by fun_prop))
  · have := hE.nonneg q hq
    positivity
  · simp only [hE.rest, h.excess_rest hd]; simp
  obtain ⟨D₀, D₁, d1, hD₁, hle, heq⟩ := hE.decr q j t hj hq hqR
  refine ⟨_, (LDini.of_deriv d1).add ((LDini.abs (Ok.excess_deriv hd hq)).const_mul hK'), ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = excess (q t) := ⟨_, rfl⟩
  have hz : (q t).2.2.2.1 = zz (q t) + m := by rw [zz_eq, hm]; ring
  have hgain : C.gain (q t) j = C.gain₀ (q t) j - (1 - 1 / ((q t).1 / C.X)) * (C.δ * m / C.J) := by
    rw [h.gain_eq, gain₀, hz]; ring
  rw [hgain, ← hm]
  by_cases hμ : C.μ = 0
  · have hm0 : m = 0 := by
      rw [hm]
      rcases hqR.2.2.2.2.1 hδ.ne' with h1 | h1
      · exact absurd hμ h1.2.1.ne'
      · exact h1.2.2 hμ
    rw [hm0] at hz ⊢
    simp only [mul_zero, sub_zero, abs_zero, neg_zero, add_zero, zero_div]
    refine ⟨hle, fun h1 => ?_⟩
    obtain ⟨h2, h3⟩ := heq h1
    exact ⟨h2, Or.inr (by rw [hz, h3, add_zero])⟩
  · have hx0 : 0 < (q t).1 := hξ.trans_le hqR.1
    have h1 : |1 - 1 / ((q t).1 / C.X)| ≤ 1 + C.X / ξ := by
      have h2 : 1 / ((q t).1 / C.X) ≤ C.X / ξ := by
        rw [one_div_div]; exact div_le_div_of_nonneg_left hX.le hξ hqR.1
      have h3 : 0 < 1 / ((q t).1 / C.X) := by positivity
      rw [abs_le]; constructor <;> linarith
    have h2 : (1 - 1 / ((q t).1 / C.X)) * (C.δ * m / C.J) ≤ (1 + C.X / ξ) * C.δ / C.J * |m| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hδ, abs_of_pos hJ]
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C.δ * |m| / C.J)
      refine this.trans (le_of_eq (by ring))
    have h3 : -(D₁ * (C.δ * m)) ≤ K * C.δ * |m| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hδ]
      have := mul_le_mul_of_nonneg_right (hD₁ hμ) (by positivity : 0 ≤ C.δ * |m|)
      linarith
    have h4 := mul_le_mul_of_nonneg_right (hKμ hμ) (abs_nonneg m)
    have h5 := abs_nonneg m
    refine ⟨by linarith, fun h6 => ?_⟩
    have h7 : |m| = 0 := by linarith
    have h8 : m = 0 := abs_eq_zero.1 h7
    rw [h8] at h6 hz
    simp only [mul_zero, sub_zero, abs_zero, neg_zero, add_zero, zero_div] at h6
    obtain ⟨h9, h10⟩ := heq h6
    exact ⟨h9, Or.inr (by rw [hz, h10, add_zero])⟩

/-! ### The network that consists of this city -/

/-- The city as a network. -/
noncomputable def toNetwork (C : City) : VaccinatedNetwork.Params Unit where
  WA := fun _ _ => C.J / (C.X * C.A)
  WI := fun _ _ => 0
  α := fun _ => C.α
  κ := fun _ => C.κ
  γ := fun _ => C.γ
  δ := fun _ => C.δ
  ν := fun _ => C.ν
  μ := fun _ => C.μ

/-- A state of this network. -/
def toState (q : Pt) : Latency.State Unit := (fun _ => q.2.1, fun _ => q.2.2.1, fun _ => zz q)

theorem toState_x (q : Pt) : (toState q).x () = q.1 := by
  change 1 - q.2.1 - q.2.2.1 - zz q = q.1
  unfold zz; ring

omit C in
theorem isIrreducible_unit {A : Matrix Unit Unit ℝ} (hA : 0 < A () ()) : A.IsIrreducible :=
  Matrix.IsPrimitive.isIrreducible ⟨fun _ _ => hA.le, 1, one_pos, fun i j => by rw [pow_one]; exact hA⟩

namespace Ok

variable (h : C.Ok)

include h

theorem basic : C.toNetwork.Basic where
  WA_nonneg _ _ := by have := h.J_pos; have := h.X_pos; have := h.A_pos; change 0 ≤ C.J / (C.X * C.A); positivity
  WI_nonneg _ _ := le_rfl
  irreducible := isIrreducible_unit <| by
    have := h.J_pos; have := h.X_pos; have := h.A_pos
    change 0 < C.J / (C.X * C.A) + 0
    rw [add_zero]; positivity
  α_pos _ := h.α_pos
  κ_nonneg _ := h.κ_nonneg
  γ_nonneg _ := h.γ_nonneg
  δ_nonneg _ := h.δ_nonneg
  ν_nonneg _ := h.ν_nonneg
  μ_nonneg _ := h.μ_nonneg
  γμ_pos _ := h.γμ_pos
  δμ_pos _ := h.δμ_pos

theorem force_rest : C.toNetwork.toParams.force (toState C.rest) () = C.J / C.X := by
  have hA := h.A_pos.ne'
  have hX := h.X_pos.ne'
  change ∑ _j : Unit, (C.J / (C.X * C.A) * C.A + 0 * C.Y) = _
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
  field_simp
  ring

theorem isEndemic (hd : C.NoDeaths) : C.toNetwork.IsEndemic (toState C.rest) := by
  have hz : zz C.rest = C.Z := by rw [zz_eq, h.excess_rest hd, sub_zero]; rfl
  have hX := h.X_pos
  obtain ⟨d1, d2, d3⟩ := hd
  refine ⟨fun i => ⟨?_, h.A_pos.le, h.Y_pos.le, ?_⟩, ?_, ?_⟩
  · rw [show i = () from rfl, toState_x]; exact hX.le
  · change 0 ≤ zz C.rest
    rw [hz]; exact h.Z_nonneg
  · exact ⟨(), Or.inl h.A_pos.ne'⟩
  · refine VaccinatedNetwork.Params.Basic.field_eq_zero_iff.2 fun i => ?_
    rw [show i = () from rfl, h.force_rest, toState_x]
    refine ⟨?_, ?_, ?_⟩
    · change C.X * (C.J / C.X) = (C.α + C.κ + C.μ) * C.A
      rw [mul_div_cancel₀ _ hX.ne', h.eqA, d1]; ring
    · change C.α * C.A = (C.γ + C.μ) * C.Y
      rw [h.eqY, d2]; ring
    · change C.κ * C.A + C.γ * C.Y + C.ν * C.X = (C.δ + C.μ) * zz C.rest
      rw [hz, h.eqZ, d3]; ring

end Ok

end SIRS.FatalNetwork.City
