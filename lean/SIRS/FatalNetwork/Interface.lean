module

public import SIRS.FatalNetwork.City

@[expose] public section

/-!
# What the network needs from one city

`City.Good` is all that the network part uses about a city. `City.HasCert.good` derives it from `City.HasCert`. A further
condition on the rates of a city can be added to the network theorem by proving `City.Good` for it.

The function `U` of the city may be negative. Together with the share of the city in the function of the network,
`(X * h (x / X) + A * h (a / A)) / J`, it has to be nonnegative and to bound `a` from below.

`Zone`: a closed set of points `(x, a, y, z, t₁, t₂)` of the city that every path enters. A city may use one if its function
makes sense only there.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

variable (C : City)

/-- A path of a city with deaths, for all times `t ≥ 0`, with new infections `j`. -/
structure Path (x a y z j : ℝ → ℝ) : Prop where
  dx : ∀ t, 0 ≤ t → HasDerivWithinAt x (C.μ * (1 - x t) + C.δ * z t - C.ν * x t - j t) (Ici 0) t
  da : ∀ t, 0 ≤ t → HasDerivWithinAt a (j t - (C.α + C.κ + C.μ + C.dA) * a t) (Ici 0) t
  dy : ∀ t, 0 ≤ t → HasDerivWithinAt y (C.α * a t - (C.γ + C.μ + C.dY) * y t) (Ici 0) t
  dz : ∀ t, 0 ≤ t →
    HasDerivWithinAt z (C.κ * a t + C.γ * y t + C.ν * x t - (C.δ + C.μ + C.dZ) * z t) (Ici 0) t
  x_pos : ∀ t, 0 ≤ t → 0 < x t
  a_pos : ∀ t, 0 ≤ t → 0 < a t
  y_pos : ∀ t, 0 ≤ t → 0 < y t
  z_pos : ∀ t, 0 ≤ t → 0 < z t
  j_pos : ∀ t, 0 ≤ t → 0 < j t
  size : ∀ t, 0 ≤ t → x t + a t + y t + z t ≤ 1

/-- A closed neighbourhood of the equilibrium that every path enters for good. -/
structure Zone (p₁ p₂ : ℝ) (D : Set Pt) : Prop where
  closed : IsClosed D
  nhds : D ∈ 𝓝 C.rest
  enter : ∀ x a y z j t₁ t₂ : ℝ → ℝ, C.Path x a y z j →
    (∀ t, 0 ≤ t → HasDerivWithinAt t₁ (p₁ * (x t / C.X - t₁ t)) (Ici 0) t) →
    (∀ t, 0 ≤ t → HasDerivWithinAt t₂ (p₂ * (x t / C.X - t₂ t)) (Ici 0) t) →
    ∀ᶠ t in atTop, (x t, a t, y t, z t, t₁ t, t₂ t) ∈ D

/-- The region of a city, intersected with its zone. If the disease kills and immunity is lost, the size is at most `1`. -/
def zoned (p₁ p₂ ρ ξ : ℝ) (D : Set Pt) : Set Pt :=
  {q | q ∈ C.region p₁ p₂ ρ ξ ∧ (C.δ ≠ 0 → ¬C.NoDeaths → excess q ≤ 0) ∧ q ∈ D}

/-- The share of the city in the function of the network, divided by `J`. -/
noncomputable def share (q : Pt) : ℝ := (C.X * hfun (q.1 / C.X) + C.A * hfun (q.2.1 / C.A)) / C.J

/-- The function `U` of a city on the region `R`. If equality holds in the inequality, the state lies in `E`. -/
structure Fits (p₁ p₂ : ℝ) (R E : Set Pt) (U : Pt → ℝ) : Prop where
  cont : ContinuousOn U R
  rest : U C.rest = 0
  lower : ∃ c > 0, ∀ q ∈ R, c * hfun (q.2.1 / C.A) ≤ C.share q + U q
  pos : ∀ q ∈ R, C.share q + U q = 0 → q.1 = C.X ∧ q.2.1 = C.A
  decr : ∀ (q : ℝ → Pt) (j t : ℝ), 0 < j → C.Moves p₁ p₂ q j t → q t ∈ R → (∀ᶠ s in 𝓝[<] t, q s ∈ R) →
    ∃ d, LDini (fun s => U (q s)) t d ∧ d ≤ C.gain (q t) j ∧ (d = C.gain (q t) j → q t ∈ E)

/-- The two admitted cases of equality: `x = X` (and `z = Z` in a closed city), or `a = A`. -/
def IsTight (E : Set Pt) : Prop :=
  E = {q | q.1 = C.X ∧ (C.μ = 0 → q.2.2.2.1 = C.Z)} ∨ E = {q | q.2.1 = C.A}

/-- **What the network needs from a city.** The rates of the additional variables, the bound `ρ` and the zone are chosen
before the lower bound `ξ` of `x`, and `U` after it. A city without additional variables may take any `p₁ < p₂`. A
zone other than the whole space is admitted if the disease kills, immunity is lost, and `0 < γ`. -/
def Good : Prop :=
  ∃ p₁ p₂ ρ, C.Clock p₁ p₂ ρ ∧ (C.δ ≠ 0 → ¬C.NoDeaths → 0 < C.γ) ∧
    ∃ D, (D = univ ∨ (C.δ ≠ 0 ∧ ¬C.NoDeaths ∧ C.Zone p₁ p₂ D)) ∧ ∃ E, C.IsTight E ∧
      ∀ ξ > 0, ∃ U, C.Fits p₁ p₂ (C.zoned p₁ p₂ ρ ξ D) E U

variable {C}

theorem eq_one_of_hfun {q : ℝ} (hq : 0 < q) (h : hfun q = 0) : q = 1 := by
  by_contra h1
  exact (hfun_pos hq h1).ne' h

theorem Ok.share_nonneg (h : C.Ok) {q : Pt} (hx : 0 < q.1) (ha : 0 < q.2.1) : 0 ≤ C.share q := by
  have h1 := hfun_nonneg (div_pos hx h.X_pos)
  have h2 := hfun_nonneg (div_pos ha h.A_pos)
  have := h.X_pos; have := h.A_pos; have := h.J_pos
  unfold share; positivity

/-- A nonnegative function as in `Cert` fits. -/
theorem HasCert.good (hC : C.HasCert) (h : C.Ok) (hγ : C.δ ≠ 0 → ¬C.NoDeaths → 0 < C.γ) : C.Good := by
  obtain ⟨p₁, p₂, ρ, hcl, hU⟩ := hC
  have hX := h.X_pos
  have hA := h.A_pos
  have hJ := h.J_pos
  refine ⟨p₁, p₂, ρ, hcl, hγ, univ, Or.inl rfl, _, Or.inl rfl, fun ξ hξ => ?_⟩
  obtain ⟨U, hU⟩ := hU ξ hξ
  have hsub : ∀ q ∈ C.zoned p₁ p₂ ρ ξ univ, q ∈ C.region p₁ p₂ ρ ξ := fun q hq => hq.1
  refine ⟨U, hU.cont.mono hsub, hU.rest, ⟨C.A / C.J, div_pos hA hJ, fun q hq => ?_⟩, fun q hq h0 => ?_,
    fun q j t hj hq hqt hql => ?_⟩
  · have h1 := hU.nonneg q (hsub q hq)
    have h2 := mul_nonneg hX.le (hfun_nonneg (div_pos (hξ.trans_le (hsub q hq).1) hX))
    have h3 : C.A / C.J * hfun (q.2.1 / C.A) ≤ C.share q := by
      rw [share, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hJ.le
    linarith
  · have h1 := hU.nonneg q (hsub q hq)
    have hx := hξ.trans_le (hsub q hq).1
    have ha := (hsub q hq).2.2.1
    have h2 := h.share_nonneg hx ha
    have h3 : C.share q = 0 := by linarith
    have h4 := hfun_nonneg (div_pos hx hX)
    have h5 := hfun_nonneg (div_pos ha hA)
    rw [share, div_eq_zero_iff, or_iff_left hJ.ne'] at h3
    have h6 := mul_nonneg hX.le h4
    have h7 := mul_nonneg hA.le h5
    have h8 := (mul_eq_zero.1 (show C.X * hfun (q.1 / C.X) = 0 by linarith)).resolve_left hX.ne'
    have h9 := (mul_eq_zero.1 (show C.A * hfun (q.2.1 / C.A) = 0 by linarith)).resolve_left hA.ne'
    exact ⟨(div_eq_one_iff_eq hX.ne').1 (eq_one_of_hfun (div_pos hx hX) h8),
      (div_eq_one_iff_eq hA.ne').1 (eq_one_of_hfun (div_pos ha hA) h9)⟩
  · obtain ⟨d, h1, h2, h3⟩ := hU.decr q j t hj hq (hsub _ hqt) (hql.mono fun s hs => hsub _ hs)
    exact ⟨d, h1, h2, fun hd => ⟨(h3 hd).1, fun hμ => (h3 hd).2.resolve_left fun hδ => by
      linarith [h.δμ_pos]⟩⟩

end SIRS.FatalNetwork.City
