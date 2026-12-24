module

public import SIRS.FatalNetwork.TwoStages
public import SIRS.FatalNetwork.CityNumbers
public import SIRS.VaccinatedNetwork.Base

@[expose] public section

/-!
# The inequality for one city with deaths, in units

Section 5 of the hand proof, Lemma 3. `CityUnits` collects the numbers of a city in the units of section 3:
all deaths from the disease are contained in the number `ψ`, the probability to die from the disease after an
infection. A state is given by `s = x / x*`, `e = a / a*`, `v = y / y*`, `ζ = z / z*`, and `j` are the new
infections divided by their value at the equilibrium. `A` is a point where the supremum that defines the
function of the city is attained.
-/

open Real

namespace SIRS.FatalNetwork

open VaccinatedNetwork (reserve cut_lt_one tangent_le)

/-- The numbers of a city. -/
structure CityUnits (as κ γ ℓ n zs δ μ ψ : ℝ) : Prop where
  stages : Stages as κ γ
  ℓ_pos : 0 < ℓ
  n_nonneg : 0 ≤ n
  zs_pos : 0 < zs
  δ_pos : 0 < δ
  μ_nonneg : 0 ≤ μ
  μ_lt : μ < 1
  μ_le : μ ≤ κ
  ψ_pos : 0 < ψ
  ψ_lt : ψ < 1
  rest : δ * zs = 1 + n - μ * (1 + zs)

namespace CityUnits

variable {as κ γ ℓ n zs δ μ ψ : ℝ} (h : CityUnits as κ γ ℓ n zs δ μ ψ)

/-- The reserve that belongs to new infections `j`. -/
theorem reserve_le {ε t j e : ℝ} (hε : 0 < ε) (hj : 0 < j) (he : 0 < e) :
    VaccinatedNetwork.cut ε t * (j / e - 1 - t) + reserve ε t ≤ hfun (j / e) := by
  have := tangent_le (sub_pos.1 (cut_lt_one (t := t) hε)) (div_pos hj he)
  unfold reserve hfun
  linarith

include h

omit h in
/-- Lemma 3, the calculation. -/
theorem total_eq {s ζ A N g : ℝ} (hs : 0 < s) (hA : 0 < A) (hψ : 0 < ψ)
    (hrest : δ * zs = 1 + n - μ * (1 + zs))
    (hS : A * (N + ℓ * s + zs * ζ) = 1 + ℓ + zs + ψ * (zs * (A * ζ)) * g) :
    hfun (1 / s) + (1 - 1 / s) * (μ * ℓ * (s - 1) - (δ * zs * ζ - n * s - 1 + μ * (1 + zs)))
        - (1 - A) / ψ * (-(μ * (N + ℓ * s + zs * ζ - (1 + ℓ + zs)))
          - ψ * (δ * zs * ζ - n * s - 1 + μ * (1 + zs)))
        - A * g * (n * s - δ * zs * ζ - μ * (N + zs * ζ)) - g * (A * N)
      = hfun A + core n (A * s) (A * ζ) g - g * (A * N) + μ * rate ℓ zs (A * s) (A * ζ) g (A * N) A
        + μ * ((1 + ℓ + zs) * (1 - A) ^ 2 / A) * (1 / ψ - 1) := by
  have e1 : hfun (1 / (A * s)) = 1 / (A * s) - 1 + (log A + log s) := by
    rw [hfun_inv_eq, log_mul hA.ne' hs.ne']
  have hN : N = (1 + ℓ + zs + ψ * (zs * (A * ζ)) * g) / A - ℓ * s - zs * ζ := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_div_iff hA.ne']; linear_combination hS
  have hδ : δ * zs * ζ = (1 + n - μ * (1 + zs)) * ζ := by rw [hrest]
  unfold core rate
  rw [e1, hfun_inv_eq, hδ, hN]
  unfold hfun
  field_simp
  ring

/-- **Lemma 3**: the inequality for one city with deaths. -/
theorem exists_eps : ∃ ε, 0 < ε ∧ ε < 1 ∧ ∀ s e v ζ j A Y : ℝ, 0 < s → 0 < e → 0 < v → 0 < ζ → 0 < j → 0 < A →
    A * (as * e + (1 - as) * v + ℓ * s + zs * ζ) = 1 + ℓ + zs + ψ * (zs * (A * ζ)) * slope ℓ n (A * ζ) →
    Y = δ * zs * ζ - n * s - 1 + μ * (1 + zs) →
    (1 - A) / ψ * (-(μ * (as * e + (1 - as) * v + ℓ * s + zs * ζ - (1 + ℓ + zs))) - ψ * Y)
        + A * slope ℓ n (A * ζ) * (κ * as * e + γ * (1 - as) * v + n * s - δ * zs * ζ
          - μ * (as * e + (1 - as) * v + zs * ζ))
        + VaccinatedNetwork.cut ε (γ * as * (e / v - 1)) * (j / e - 1 - γ * as * (e / v - 1))
      ≤ hfun (1 / s) + (1 - 1 / s) * (μ * ℓ * (s - 1) / (1 - ψ) - Y) + hfun (j / e) ∧
    ((1 - A) / ψ * (-(μ * (as * e + (1 - as) * v + ℓ * s + zs * ζ - (1 + ℓ + zs))) - ψ * Y)
        + A * slope ℓ n (A * ζ) * (κ * as * e + γ * (1 - as) * v + n * s - δ * zs * ζ
          - μ * (as * e + (1 - as) * v + zs * ζ))
        + VaccinatedNetwork.cut ε (γ * as * (e / v - 1)) * (j / e - 1 - γ * as * (e / v - 1))
      = hfun (1 / s) + (1 - 1 / s) * (μ * ℓ * (s - 1) / (1 - ψ) - Y) + hfun (j / e) → s = 1 ∧ ζ = 1) := by
  have hℓ := h.ℓ_pos
  obtain ⟨ε, hε, hε1, hloss⟩ := h.stages.exists_eps (by linarith : 0 ≤ 1 + ℓ)
  refine ⟨ε, hε, hε1, fun s e v ζ j A Y hs he hv hζ hj hA hS hY => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = as * e + (1 - as) * v := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = slope ℓ n (A * ζ) := ⟨_, rfl⟩
  have ha1 := sub_pos.2 h.stages.as_lt
  have ha0 := h.stages.as_pos
  have hN0 : 0 < N := by rw [hN]; positivity
  have hψ := h.ψ_pos
  have hψ1 := h.ψ_lt
  have hμ := h.μ_nonneg
  have hz := h.zs_pos
  have hn := h.n_nonneg
  rw [← hN, ← hg] at hS
  have hnum : Numbers ℓ n zs ψ (A * s) (A * ζ) (A * N) A :=
    ⟨hℓ, hn, hz.le, hψ.le, hψ1.le, by positivity, by positivity, hA, by positivity, by
      rw [← hg]; linear_combination hS⟩
  have hid := total_eq hs hA hψ h.rest hS
  rw [← hY] at hid
  -- the recoveries
  have hrec : -(g * (A * N)) - recoveryLoss κ g (A * N)
      ≤ -(A * g * (κ * as * e + γ * (1 - as) * v)) + reserve ε (γ * as * (e / v - 1)) := by
    unfold recoveryLoss
    split_ifs with h0
    · have h1 : A * g * (as * e + (1 - as) * v) ≤ 1 + ℓ := by
        rw [← hN]
        have h2 : g * (A * N) ≤ A * N ∧ (g = 0 ∨ A * N ≤ 1 + ℓ) := by
          rcases h0.eq_or_lt with h3 | h3
          · rw [← h3]; exact ⟨by simp; positivity, Or.inl rfl⟩
          · have h4 : 1 < A * ζ := by
              by_contra! h5
              rcases h5.eq_or_lt with h6 | h6
              · rw [hg, h6, slope_one] at h3; exact lt_irrefl _ h3
              · obtain ⟨a, h7, h8, -⟩ := slope_below hℓ hn (by positivity : 0 < A * ζ) h6
                rw [hg, h7] at h3
                have : 0 < a / (A * ζ) := by positivity
                linarith
            have h5 := slope_above hℓ hn h4
            rw [← hg] at h5
            have h6 : 0 < 1 / (A * ζ) := by positivity
            have h7 := hnum.N_le h4
            have h8 := hnum.slope_mul_le h4
            have h9 := mul_nonneg hz.le (by linarith : 0 ≤ A * ζ - 1 - A * ζ * slope ℓ n (A * ζ))
            have h10 : 0 < ℓ * (A * s) := by positivity
            refine ⟨mul_le_of_le_one_left (by positivity) (by linarith), Or.inr (by linarith)⟩
        rcases h2.2 with h3 | h3
        · rw [h3]; simp; positivity
        · linarith [h2.1]
      have h2 := hloss (A * g) e v (by positivity) he hv h1
      rw [← hN] at h2
      have e1 : A * g * N = g * (A * N) := by ring
      rw [e1] at h2
      linarith
    · have h1 := h.stages.loss_below (G := -(A * g)) hε hε1 (by nlinarith) he hv
      rw [← hN] at h1
      have e1 : -(A * g) * N = -g * (A * N) := by ring
      rw [e1] at h1
      linarith
  have hres := reserve_le (t := γ * as * (e / v - 1)) hε hj he
  have hextra : 0 ≤ μ * ((1 + ℓ + zs) * (1 - A) ^ 2 / A) * (1 / ψ - 1) := by
    have : 0 ≤ 1 / ψ - 1 := by rw [sub_nonneg, one_le_div hψ]; exact hψ1.le
    positivity
  have hφ : (1 - 1 / s) * (μ * ℓ * (s - 1)) ≤ (1 - 1 / s) * (μ * ℓ * (s - 1) / (1 - ψ)) := by
    have e1 : (1 - 1 / s) * (μ * ℓ * (s - 1) / (1 - ψ)) = (1 - 1 / s) * (μ * ℓ * (s - 1))
        + μ * ℓ * (s - 1) ^ 2 / s * (1 / (1 - ψ) - 1) := by
      have : 1 - ψ ≠ 0 := by linarith
      field_simp; ring
    have : 0 ≤ 1 / (1 - ψ) - 1 := by
      rw [sub_nonneg, one_le_div (by linarith)]; linarith
    rw [e1]
    have : 0 ≤ μ * ℓ * (s - 1) ^ 2 / s * (1 / (1 - ψ) - 1) := by positivity
    linarith
  have hμz : μ * (1 + zs) < 1 + n := by linarith [h.rest, mul_pos h.δ_pos hz]
  have htot := hnum.total_nonneg hμ h.μ_lt hμz h.μ_le h.stages.κ_le
  rw [← hN, ← hg]
  have hdef : total ℓ n zs κ μ (A * s) (A * ζ) (A * N) A = hfun A + core n (A * s) (A * ζ) g - g * (A * N)
      - recoveryLoss κ g (A * N) + μ * rate ℓ zs (A * s) (A * ζ) g (A * N) A := by rw [hg]; rfl
  rw [hdef] at htot
  refine ⟨by linarith, fun heq => ?_⟩
  by_contra hne
  have h1 : A * s ≠ 1 ∨ A * ζ ≠ 1 ∨ A ≠ 1 := by
    by_contra! h2
    obtain ⟨h3, h4, h5⟩ := h2
    rw [h5, one_mul] at h3 h4
    exact hne ⟨h3, h4⟩
  have h2 := hnum.total_pos hμ h.μ_lt hμz h.μ_le h.stages.κ_le h1
  rw [hdef] at h2
  linarith

end CityUnits

end SIRS.FatalNetwork
