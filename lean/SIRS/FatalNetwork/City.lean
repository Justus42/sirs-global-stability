module

public import SIRS.FatalNetwork.Dini
public import SIRS.VaccinatedNetwork.EarlyCity

@[expose] public section

/-!
# One city: rates, equilibrium, and what its function has to satisfy

`City` collects the rates of one city and the numbers `X`, `A`, `Y`, `Z` of its inhabitants and `J` of new
infections per time at the equilibrium with infection. The infections `j` in the city come from the whole network,
so for one city they are an arbitrary positive number.

A point `(x, a, y, z, t₁, t₂)` of the city contains two additional variables, which follow `x / X` with the rates
`p₁ < p₂`. Only cities without deaths whose first stage recovers faster need them.

`Cert`: what the function `U` of a city has to satisfy on a region. Different cities may use different functions.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

/-- The rates of a city and its equilibrium with infection. -/
structure City where
  (α κ γ δ ν μ dA dY dZ : ℝ)
  (X A Y Z J : ℝ)

namespace City

/-- The hypotheses on the numbers. -/
structure Ok (C : City) : Prop where
  α_pos : 0 < C.α
  κ_nonneg : 0 ≤ C.κ
  γ_nonneg : 0 ≤ C.γ
  δ_nonneg : 0 ≤ C.δ
  ν_nonneg : 0 ≤ C.ν
  μ_nonneg : 0 ≤ C.μ
  dA_nonneg : 0 ≤ C.dA
  dY_nonneg : 0 ≤ C.dY
  dZ_nonneg : 0 ≤ C.dZ
  γμ_pos : 0 < C.γ + C.μ
  δμ_pos : 0 < C.δ + C.μ
  closed : C.μ = 0 → C.dA = 0 ∧ C.dY = 0 ∧ C.dZ = 0
  X_pos : 0 < C.X
  A_pos : 0 < C.A
  Y_pos : 0 < C.Y
  J_pos : 0 < C.J
  Z_nonneg : 0 ≤ C.Z
  eqX : C.μ * (1 - C.X) + C.δ * C.Z - C.ν * C.X = C.J
  eqA : C.J = (C.α + C.κ + C.μ + C.dA) * C.A
  eqY : C.α * C.A = (C.γ + C.μ + C.dY) * C.Y
  eqZ : C.κ * C.A + C.γ * C.Y + C.ν * C.X = (C.δ + C.μ + C.dZ) * C.Z
  size : C.μ = 0 → C.X + C.A + C.Y + C.Z = 1

/-- Nobody dies from the disease. -/
def NoDeaths (C : City) : Prop := C.dA = 0 ∧ C.dY = 0 ∧ C.dZ = 0

/-- Condition (B). -/
def CondB (C : City) : Prop :=
  0 < C.γ ∧ C.κ * (C.α + C.κ + C.dA) ≤ C.κ * (C.γ + C.dY) + C.α * C.γ ∧ (C.ν = 0 ∨ C.dZ = 0)

/-- A state of a city: `(x, a, y, z, t₁, t₂)`. -/
abbrev Pt := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- The equilibrium. -/
def rest (C : City) : Pt := (C.X, C.A, C.Y, C.Z, 1, 1)

/-- A path of the city whose left derivative at the time `t` is given by the model with new infections `j`. -/
structure Moves (C : City) (p₁ p₂ : ℝ) (q : ℝ → Pt) (j t : ℝ) : Prop where
  x : HasDerivWithinAt (fun s => (q s).1)
    (C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1 - C.ν * (q t).1 - j) (Iic t) t
  a : HasDerivWithinAt (fun s => (q s).2.1) (j - (C.α + C.κ + C.μ + C.dA) * (q t).2.1) (Iic t) t
  y : HasDerivWithinAt (fun s => (q s).2.2.1)
    (C.α * (q t).2.1 - (C.γ + C.μ + C.dY) * (q t).2.2.1) (Iic t) t
  z : HasDerivWithinAt (fun s => (q s).2.2.2.1) (C.κ * (q t).2.1 + C.γ * (q t).2.2.1 + C.ν * (q t).1
    - (C.δ + C.μ + C.dZ) * (q t).2.2.2.1) (Iic t) t
  t₁ : HasDerivWithinAt (fun s => (q s).2.2.2.2.1) (p₁ * ((q t).1 / C.X - (q t).2.2.2.2.1)) (Iic t) t
  t₂ : HasDerivWithinAt (fun s => (q s).2.2.2.2.2) (p₂ * ((q t).1 / C.X - (q t).2.2.2.2.2)) (Iic t) t

/-- What the infections of the city leave over for its function, divided by `J`. -/
noncomputable def gain (C : City) (q : Pt) (j : ℝ) : ℝ :=
  hfun (1 / (q.1 / C.X)) + (1 - 1 / (q.1 / C.X))
    * (1 - (C.μ * (1 - q.1) + C.δ * q.2.2.2.1 - C.ν * q.1) / C.J) + hfun (j / C.J / (q.2.1 / C.A))

/-- The function `U` of a city on the region `R`. -/
structure Cert (C : City) (p₁ p₂ : ℝ) (R : Set Pt) (U : Pt → ℝ) : Prop where
  cont : ContinuousOn U R
  nonneg : ∀ q ∈ R, 0 ≤ U q
  rest : U C.rest = 0
  decr : ∀ (q : ℝ → Pt) (j t : ℝ), 0 < j → C.Moves p₁ p₂ q j t → q t ∈ R → (∀ᶠ s in 𝓝[<] t, q s ∈ R) →
    ∃ d, LDini (fun s => U (q s)) t d ∧ d ≤ C.gain (q t) j ∧
      (d = C.gain (q t) j → (q t).1 = C.X ∧ (C.δ = 0 ∨ (q t).2.2.2.1 = C.Z))

/-- The excess of the size of a city over `1`. -/
def excess (q : Pt) : ℝ := q.1 + q.2.1 + q.2.2.1 + q.2.2.2.1 - 1

/-- The condition on the immune in the region: in a city without deaths and with births the size is almost `1`.
Otherwise there are immune people. -/
def ImmuneOk (C : City) (q : Pt) : Prop :=
  (C.NoDeaths ∧ 0 < C.μ ∧ -(C.μ / (4 * C.δ)) ≤ q.2.2.2.1 ∧ |excess q| ≤ C.μ / (4 * C.δ)) ∨
    ((¬C.NoDeaths ∨ C.μ = 0) ∧ 0 < q.2.2.2.1 ∧ (C.μ = 0 → excess q = 0))

/-- The region of a city: `ξ` is a lower bound for `x`, and `ρ` an upper bound for `x / X`. -/
def region (C : City) (p₁ p₂ ρ ξ : ℝ) : Set Pt :=
  {q | ξ ≤ q.1 ∧ q.1 ≤ ρ * C.X ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ (C.δ ≠ 0 → C.ImmuneOk q) ∧
    0 < q.2.2.2.2.1 ∧ q.2.2.2.2.1 < ρ ∧ 0 < q.2.2.2.2.2 ∧ q.2.2.2.2.2 < ρ ∧
    0 < (p₂ * q.2.2.2.2.1 - p₁ * q.2.2.2.2.2) / (p₂ - p₁)}

/-- The number of susceptible people without infection, for a city without deaths. -/
noncomputable def free (C : City) : ℝ := (C.μ + C.δ) / (C.μ + C.δ + C.ν)

/-- The rates of the additional variables and the bound `ρ`, chosen before everything else. The bound holds from some
time on. -/
structure Clock (C : City) (p₁ p₂ ρ : ℝ) : Prop where
  p₁_pos : 0 < p₁
  p_lt : p₁ < p₂
  ρ_gt : 1 < ρ
  bound : 1 < ρ * C.X ∨ (C.NoDeaths ∧ C.free < ρ * C.X) ∨ (C.μ = 0 ∧ 1 ≤ ρ * C.X)

/-- **The function of a city exists**, for every lower bound of `x`. -/
def HasCert (C : City) : Prop :=
  ∃ p₁ p₂ ρ, C.Clock p₁ p₂ ρ ∧ ∀ ξ > 0, ∃ U, C.Cert p₁ p₂ (C.region p₁ p₂ ρ ξ) U

namespace Ok

variable {C : City} (h : C.Ok)

include h

/-- The gain without `J` in the drift. -/
theorem gain_eq (q : Pt) (j : ℝ) : C.gain q j = hfun (1 / (q.1 / C.X)) + (1 - 1 / (q.1 / C.X))
    * (((C.μ + C.ν) * (q.1 - C.X) - C.δ * (q.2.2.2.1 - C.Z)) / C.J) + hfun (j / C.J / (q.2.1 / C.A)) := by
  have hJ := h.J_pos.ne'
  have : 1 - (C.μ * (1 - q.1) + C.δ * q.2.2.2.1 - C.ν * q.1) / C.J
      = ((C.μ + C.ν) * (q.1 - C.X) - C.δ * (q.2.2.2.1 - C.Z)) / C.J := by
    rw [eq_div_iff hJ, sub_mul, div_mul_cancel₀ _ hJ]; linear_combination -h.eqX
  rw [gain, this]

/-- A city with lifelong immunity needs no function. -/
theorem hasCert_lifelong (hδ : C.δ = 0) : C.HasCert := by
  have hX := h.X_pos
  refine ⟨1, 2, 1 + 1 / C.X, ⟨one_pos, one_lt_two, by have : 0 < 1 / C.X := by positivity
                                                      linarith, Or.inl ?_⟩, fun ξ hξ => ⟨fun _ => 0, ?_⟩⟩
  · have : (1 + 1 / C.X) * C.X = C.X + 1 := by field_simp
    linarith
  refine ⟨continuousOn_const, fun _ _ => le_rfl, rfl, fun q j t hj hq hqR _ => ⟨0, LDini.const 0, ?_⟩⟩
  obtain ⟨h1, -, h3, -⟩ := hqR
  have hx : 0 < (q t).1 := hξ.trans_le h1
  have hs : 0 < (q t).1 / C.X := div_pos hx hX
  have h4 : 0 < j / C.J / ((q t).2.1 / C.A) := div_pos (div_pos hj h.J_pos) (div_pos h3 h.A_pos)
  have h5 := hfun_nonneg h4
  have h6 := hfun_nonneg (one_div_pos.2 hs)
  have h7 : 0 ≤ (1 - 1 / ((q t).1 / C.X))
      * (((C.μ + C.ν) * ((q t).1 - C.X) - C.δ * ((q t).2.2.2.1 - C.Z)) / C.J) := by
    have : (1 - 1 / ((q t).1 / C.X)) * (((C.μ + C.ν) * ((q t).1 - C.X) - C.δ * ((q t).2.2.2.1 - C.Z)) / C.J)
        = (C.μ + C.ν) * ((q t).1 - C.X) ^ 2 / ((q t).1 * C.J) := by
      have := h.J_pos.ne'
      rw [hδ]; field_simp; ring
    rw [this]
    have := h.μ_nonneg; have := h.ν_nonneg; have := h.J_pos
    positivity
  rw [h.gain_eq]
  refine ⟨by linarith, fun h8 => ⟨?_, Or.inl hδ⟩⟩
  by_contra hne
  have : 1 / ((q t).1 / C.X) ≠ 1 := fun h9 => hne (by
    rw [one_div_div, div_eq_one_iff_eq hx.ne'] at h9; exact h9.symm)
  linarith [hfun_pos (one_div_pos.2 hs) this]

end Ok

end City

end SIRS.FatalNetwork
