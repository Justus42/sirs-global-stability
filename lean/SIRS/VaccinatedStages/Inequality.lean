module

public import SIRS.VaccinatedStages.EndInequality

@[expose] public section

/-!
# Two infectious stages with vaccination: the inequality for all states

Only real numbers, no model. Units: the mean duration of an infection is `1`, and at the equilibrium
the number of infected people is `1`. `X`, `E`, `Y` with `E + Y = 1` are the numbers of susceptible
people and of people in the two stages at the equilibrium; `g ^ 2`, `e`, `v` are the ratios of the
present numbers to these. `T` is what a storage function gives back.

`loss₀` and `loss₁` are the derivatives of the parts of the Lyapunov function that belong to the two
stages. For a fixed ratio `v / e` both are affine in the number `E * e + Y * v` of infected people, so
the two extreme cases suffice: nobody is infected, or nobody is immune.
-/

namespace SIRS.VaccinatedStages

/-- The derivative of the part of the Lyapunov function that depends on the susceptible. -/
noncomputable def psi (δ g : ℝ) : ℝ := (δ * (g ^ 2 - 1) + 2 * (g - 1)) / (1 + δ)

/-- The part for the first stage. `zh` is the deviation of the number of immune people. -/
noncomputable def loss₀ (δ ν X g e zh T : ℝ) : ℝ :=
  (g ^ 2 - 1) * (e - 1) + psi δ g * (δ * zh - ν * (X * (g ^ 2 - 1)) - (g ^ 2 * e - 1))
    - δ * (g ^ 2 - 1) * T

/-- The part for the second stage. -/
noncomputable def loss₁ (δ ν X g e v zh T : ℝ) : ℝ :=
  (g ^ 2 - 1) * v + 2 - g ^ 2 * (v / e) - e / v
    + psi δ g * (δ * zh - ν * (X * (g ^ 2 - 1)) - (g ^ 2 * v - 1)) - δ * (g ^ 2 - 1) * T

/-- What both parts have in common. -/
noncomputable def common (δ ν X g zh T : ℝ) : ℝ :=
  2 - 2 * g + psi δ g * (1 + δ * zh - ν * (X * (g ^ 2 - 1))) - δ * (g ^ 2 - 1) * T

/-- The factor of the infected people. -/
noncomputable def slope (δ g : ℝ) : ℝ := (g + 1) ^ 2 - g ^ 2 / (1 + δ)

section

variable {δ ν X g e v zh T E Y : ℝ}

theorem loss₀_eq (hδ : 0 < δ) :
    loss₀ δ ν X g e zh T = common δ ν X g zh T - (g - 1) ^ 2 * (slope δ g * e + 1) := by
  have : 1 + δ ≠ 0 := by positivity
  unfold loss₀ common slope psi
  field_simp
  ring

theorem loss₁_eq (hδ : 0 < δ) (he : 0 < e) (hv : 0 < v) :
    loss₁ δ ν X g e v zh T = common δ ν X g zh T - (g - 1) ^ 2 * (slope δ g * v)
      - (g * (v / e) - 1) ^ 2 / (v / e) := by
  have : 1 + δ ≠ 0 := by positivity
  unfold loss₁ common slope psi
  field_simp
  ring

/-- The common part is affine in the number `M` of infected people; its values at `M = 0` and at
`δ * M = D` (nobody is immune). First kind of storage function. -/
theorem common_eq_z {M : ℝ} (hδ : 0 < δ) :
    (1 + δ + ν * X - δ * (X * (g ^ 2 - 1)))
        * common δ ν X g (-(X * (g ^ 2 - 1) + M - 1)) (-(X * (g ^ 2 - 1) + M - 1))
      = (1 + δ + ν * X - δ * (X * (g ^ 2 - 1)) - δ * M)
          * -((g - 1) ^ 2 * (g + 1) * (2 * (ν * X / (1 + δ) + δ * X / (1 + δ))
            - δ * X / (1 + δ) * (1 - ν) * (g + 1)))
        + δ * M * -((g - 1) ^ 2 * (beta (ν * X / (1 + δ)) (δ * X / (1 + δ))
            (δ * X / (1 + δ) * (1 - ν)) g - 1)) := by
  have : 1 + δ ≠ 0 := by positivity
  unfold common psi beta
  field_simp
  ring

/-- The same for the other storage function of the first kind. -/
theorem common_eq_p {M : ℝ} (hδ : 0 < δ) :
    (1 + δ + ν * X - δ * (X * (g ^ 2 - 1)))
        * common δ ν X g (-(X * (g ^ 2 - 1) + M - 1))
          (-(X * (g ^ 2 - 1) + M - 1) - (ν - 1) / (1 + δ) * (X * (g ^ 2 - 1)))
      = (1 + δ + ν * X - δ * (X * (g ^ 2 - 1)) - δ * M)
          * -((g - 1) ^ 2 * (g + 1) * (2 * (ν * X / (1 + δ) + δ * X / (1 + δ))
            - 0 * (g + 1)))
        + δ * M * -((g - 1) ^ 2 * (beta (ν * X / (1 + δ)) (δ * X / (1 + δ)) 0 g - 1)) := by
  have : 1 + δ ≠ 0 := by positivity
  unfold common psi beta
  field_simp
  ring

/-- **The inequality for the first stage.** `m` is `0` or `δ X (1 - ν) / (1 + δ)`, and `M` is the
number of infected people. -/
theorem loss₀_neg {m M : ℝ} (hδ : 0 < δ) (hν : 0 ≤ ν) (hX : 0 < X) (hM0 : 0 < M) (hg : 0 ≤ g)
    (he : 0 < e) (hm : m ≤ δ * X / (1 + δ))
    (hb : (g ^ 2 - 1) * (ν * X / (1 + δ) + δ * X / (1 + δ)) ≤ 1)
    (htot : δ * (X * g ^ 2 + M) ≤ 1 + δ + (ν + δ) * X)
    (hcom : (1 + δ + ν * X - δ * (X * (g ^ 2 - 1))) * common δ ν X g zh T
      = (1 + δ + ν * X - δ * (X * (g ^ 2 - 1)) - δ * M)
          * -((g - 1) ^ 2 * (g + 1) * (2 * (ν * X / (1 + δ) + δ * X / (1 + δ)) - m * (g + 1)))
        + δ * M * -((g - 1) ^ 2 * (beta (ν * X / (1 + δ)) (δ * X / (1 + δ)) m g - 1))) :
    loss₀ δ ν X g e zh T ≤ 0 ∧ (g ≠ 1 → loss₀ δ ν X g e zh T < 0) := by
  have hι : 0 < 1 + δ := by positivity
  obtain ⟨b₁, hb₁⟩ : ∃ b, b = ν * X / (1 + δ) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, b = δ * X / (1 + δ) := ⟨_, rfl⟩
  have h1 : 0 ≤ b₁ := by rw [hb₁]; positivity
  have h2 : 0 ≤ b₂ := by rw [hb₂]; positivity
  rw [← hb₁, ← hb₂] at hcom hb
  rw [← hb₂] at hm
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + δ + ν * X - δ * (X * (g ^ 2 - 1)) := ⟨_, rfl⟩
  rw [← hD] at hcom
  have hDM : δ * M ≤ D := by rw [hD]; linarith
  have hδM : 0 < δ * M := mul_pos hδ hM0
  have hD0 : 0 < D := hδM.trans_le hDM
  have hslope : slope δ g * (1 + δ) = δ * (g + 1) ^ 2 + (2 * g + 1) := by
    unfold slope; field_simp; ring
  have hslope0 : 0 < slope δ g :=
    pos_of_mul_pos_left (hslope ▸ (by positivity : 0 < δ * (g + 1) ^ 2 + (2 * g + 1))) hι.le
  have hw := sq_nonneg (g - 1)
  have hF0 : 0 ≤ (g - 1) ^ 2 * (g + 1) * (2 * (b₁ + b₂) - m * (g + 1)) + (g - 1) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right (by linarith : m ≤ b₁ + b₂) (sq_nonneg (g + 1))
    have h4 : 0 ≤ (g + 1) * (2 * (b₁ + b₂) - m * (g + 1)) + 1 := by linarith
    linarith [mul_nonneg hw h4]
  have hS : common δ ν X g zh T ≤ (g - 1) ^ 2 := by
    have h3 : D * (common δ ν X g zh T - (g - 1) ^ 2) ≤ 0 := by
      have h4 := mul_nonneg (sub_nonneg.2 hDM) hF0
      have h5 := mul_nonneg hδM.le (mul_nonneg hw (beta_nonneg h1 hm hg))
      linarith
    by_contra! h
    exact absurd h3 (not_le.2 (mul_pos hD0 (sub_pos.2 h)))
  have hL₀ : loss₀ δ ν X g e zh T ≤ -((g - 1) ^ 2 * (slope δ g * e)) := by
    rw [loss₀_eq hδ]; linarith
  have h3 : 0 ≤ (g - 1) ^ 2 * (slope δ g * e) := by positivity
  refine ⟨by linarith, fun hg1 => ?_⟩
  have : 0 < (g - 1) ^ 2 * (slope δ g * e) := by
    have := sub_ne_zero.2 hg1
    positivity
  linarith

/-- **The inequality for the second stage with a storage function of the first kind.** `m` is `0` or
`δ X (1 - ν) / (1 + δ)`. -/
theorem loss₁_neg {m : ℝ} (hδ : 0 < δ) (hν : 0 ≤ ν) (hX : 0 < X) (hE : 0 < E) (hY : 0 < Y)
    (hEY : E + Y = 1) (hg : 0 ≤ g) (he : 0 < e) (hv : 0 < v) (hm : m ≤ δ * X / (1 + δ))
    (hC : m * (g + 1) ≤ 2 * (ν * X / (1 + δ) + δ * X / (1 + δ)))
    (hb : (g ^ 2 - 1) * (ν * X / (1 + δ) + δ * X / (1 + δ)) ≤ 1)
    (htot : δ * (X * g ^ 2 + (E * e + Y * v)) ≤ 1 + δ + (ν + δ) * X)
    (hcom : (1 + δ + ν * X - δ * (X * (g ^ 2 - 1))) * common δ ν X g zh T
      = (1 + δ + ν * X - δ * (X * (g ^ 2 - 1)) - δ * (E * e + Y * v))
          * -((g - 1) ^ 2 * (g + 1) * (2 * (ν * X / (1 + δ) + δ * X / (1 + δ)) - m * (g + 1)))
        + δ * (E * e + Y * v) * -((g - 1) ^ 2
          * (beta (ν * X / (1 + δ)) (δ * X / (1 + δ)) m g - 1))) :
    loss₁ δ ν X g e v zh T ≤ 0 ∧ (g ≠ 1 → loss₁ δ ν X g e v zh T < 0) := by
  have hι : 0 < 1 + δ := by positivity
  obtain ⟨b₁, hb₁⟩ : ∃ b, b = ν * X / (1 + δ) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, b = δ * X / (1 + δ) := ⟨_, rfl⟩
  have h1 : 0 ≤ b₁ := by rw [hb₁]; positivity
  have h2 : 0 ≤ b₂ := by rw [hb₂]; positivity
  rw [← hb₁, ← hb₂] at hcom hC hb
  rw [← hb₂] at hm
  obtain ⟨M, hM⟩ : ∃ M, M = E * e + Y * v := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + δ + ν * X - δ * (X * (g ^ 2 - 1)) := ⟨_, rfl⟩
  rw [← hM, ← hD] at hcom
  rw [← hM] at htot
  have hDM : δ * M ≤ D := by rw [hD]; linarith
  have hδM : 0 < δ * M := mul_pos hδ hM0
  have hD0 : 0 < D := hδM.trans_le hDM
  have hslope : slope δ g * (1 + δ) = δ * (g + 1) ^ 2 + (2 * g + 1) := by
    unfold slope; field_simp; ring
  have hslope0 : 0 < slope δ g :=
    pos_of_mul_pos_left (hslope ▸ (by positivity : 0 < δ * (g + 1) ^ 2 + (2 * g + 1))) hι.le
  have hK : D / (1 + δ) = 1 - b₂ * (g ^ 2 - 1) + b₁ := by
    rw [hD, hb₁, hb₂]; field_simp; ring
  -- nobody is infected
  have hF0 : 0 ≤ (g - 1) ^ 2 * (g + 1) * (2 * (b₁ + b₂) - m * (g + 1)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hC)
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = v / e := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρe]; positivity
  have hve : v = ρ * e := by rw [hρe]; field_simp
  have hL : 0 ≤ (g * ρ - 1) ^ 2 / ρ := by positivity
  have hkey : D * loss₁ δ ν X g e v zh T
      = -((D - δ * M) * ((g - 1) ^ 2 * (g + 1) * (2 * (b₁ + b₂) - m * (g + 1))
          + (g * ρ - 1) ^ 2 / ρ))
        - δ * M * ((g - 1) ^ 2 * (slope δ g * (v * D / (δ * M)) + beta b₁ b₂ m g - 1)
          + (g * ρ - 1) ^ 2 / ρ) := by
    rw [loss₁_eq hδ he hv, ← hρe]
    have h3 : δ * M * ((g - 1) ^ 2 * (slope δ g * (v * D / (δ * M)))) 
        = D * ((g - 1) ^ 2 * (slope δ g * v)) := by field_simp
    linear_combination hcom + h3
  have hneg : g ≠ 1 → loss₁ δ ν X g e v zh T < 0 := by
    intro hg1
    have hV : ∀ r, 0 ≤ r → r * M ≤ v → r * (D / (1 + δ) * (g + 1) ^ 2)
        ≤ slope δ g * (v * D / (δ * M)) := by
      intro r hr hrv
      have h3 : r * (D / (1 + δ) * (g + 1) ^ 2) ≤ slope δ g * (r * D / δ) := by
        have h4 : slope δ g * (r * D / δ) - r * (D / (1 + δ) * (g + 1) ^ 2)
            = r * D * (2 * g + 1) / (δ * (1 + δ)) := by
          unfold slope; field_simp; ring
        have h5 : 0 ≤ r * D * (2 * g + 1) / (δ * (1 + δ)) := by positivity
        linarith
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hslope0.le)
      rw [div_le_div_iff₀ hδ hδM]
      have := mul_le_mul_of_nonneg_right hrv (mul_pos hD0 hδ).le
      linarith
    have h3 := end_pos (V := slope δ g * (v * D / (δ * M))) h1 h2 hm hg hC hb hK (by positivity)
      hρ hg1 (fun h => ?_) (fun h => ?_)
    · have h4 : D * loss₁ δ ν X g e v zh T < 0 := by
        rw [hkey]
        have h5 := mul_nonneg (sub_nonneg.2 hDM) (add_nonneg hF0 hL)
        have h6 := mul_pos hδM h3
        linarith
      by_contra! h
      exact absurd h4 (not_lt.2 (mul_nonneg hD0.le h))
    · have := hV 1 zero_le_one (by
        rw [one_mul, hM, hve]
        have : 0 ≤ E * e * (ρ - 1) := mul_nonneg (by positivity) (by linarith)
        have h5 : Y = 1 - E := by linarith
        rw [h5]; linarith)
      rwa [one_mul] at this
    · refine hV ρ hρ.le ?_
      rw [hM, hve]
      have h5 : 0 ≤ Y * e * (1 - ρ) := mul_nonneg (by positivity) (by linarith)
      have h6 : E = 1 - Y := by linarith
      have h7 : E * e + Y * (ρ * e) ≤ e := by rw [h6]; linarith
      exact mul_le_mul_of_nonneg_left h7 hρ.le
  refine ⟨?_, hneg⟩
  by_cases hg1 : g = 1
  · have h3 : D * loss₁ δ ν X g e v zh T = -(D * ((g * ρ - 1) ^ 2 / ρ)) := by
      rw [hkey, hg1]; ring
    have h4 := mul_nonneg hD0.le hL
    by_contra! h
    linarith [mul_pos hD0 h]
  · exact (hneg hg1).le

/-- **The inequality with the storage function of the second kind.** -/
theorem loss₁_neg' (hδ : 0 < δ) (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hX : 0 < X) (hE : 0 < E) (hY : 0 < Y)
    (hEY : E + Y = 1) (hg : 0 ≤ g) (he : 0 < e) (hv : 0 < v) (h4 : ν * X / (1 + δ) ≤ 1 / 4)
    (hb : (g ^ 2 - 1) * (ν * X / (1 + δ) + δ * X / (1 + δ)) ≤ 1)
    (htot : δ * (X * g ^ 2 + (E * e + Y * v)) ≤ 1 + δ + (ν + δ) * X)
    (hzh : zh = -(X * (g ^ 2 - 1) + (E * e + Y * v) - 1))
    (hT : T = (ν + δ) / (1 + δ) * zh + (ν - 1) / (1 + δ) * (v - 1)) :
    loss₁ δ ν X g e v zh T ≤ 0 ∧ (g ≠ 1 → loss₁ δ ν X g e v zh T < 0) := by
  have hι : 0 < 1 + δ := by positivity
  obtain ⟨b₁, hb₁⟩ : ∃ b, b = ν * X / (1 + δ) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, b = δ * X / (1 + δ) := ⟨_, rfl⟩
  have h1 : 0 ≤ b₁ := by rw [hb₁]; positivity
  have h2 : 0 ≤ b₂ := by rw [hb₂]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = E * e + Y * v := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hcom := common_eq_p (ν := ν) (X := X) (g := g) (M := M) hδ
  rw [← hb₁, ← hb₂] at hcom hb
  rw [← hb₁] at h4
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + δ + ν * X - δ * (X * (g ^ 2 - 1)) := ⟨_, rfl⟩
  rw [← hD] at hcom
  rw [← hM] at htot hzh
  rw [← hzh] at hcom
  have hDM : δ * M ≤ D := by rw [hD]; linarith
  have hδM : 0 < δ * M := mul_pos hδ hM0
  have hD0 : 0 < D := hδM.trans_le hDM
  have hK : D / (1 + δ) = 1 - b₂ * (g ^ 2 - 1) + b₁ := by
    rw [hD, hb₁, hb₂]; field_simp; ring
  have hF0 : 0 ≤ (g - 1) ^ 2 * (g + 1) * (2 * (b₁ + b₂) - 0 * (g + 1)) := by
    rw [zero_mul, sub_zero]; positivity
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = v / e := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρe]; positivity
  have hve : v = ρ * e := by rw [hρe]; field_simp
  have hL : 0 ≤ (g * ρ - 1) ^ 2 / ρ := by positivity
  have hkey : D * loss₁ δ ν X g e v zh T
      = -((D - δ * M) * ((g - 1) ^ 2 * (g + 1) * (2 * (b₁ + b₂) - 0 * (g + 1))
          + (g * ρ - 1) ^ 2 / ρ))
        - δ * M * ((g - 1) ^ 2 * (slope δ g * (v * D / (δ * M)) + beta b₁ b₂ 0 g - 1)
          + (g * ρ - 1) ^ 2 / ρ
          - (1 - ν) * D / (1 + δ) * (g ^ 2 - 1) * (v / M - 1)) := by
    have h3 : loss₁ δ ν X g e v zh T
        = loss₁ δ ν X g e v zh (zh - (ν - 1) / (1 + δ) * (X * (g ^ 2 - 1)))
          + δ * ((1 - ν) / (1 + δ)) * (g ^ 2 - 1) * (v - M) := by
      have : zh + X * (g ^ 2 - 1) + v - 1 = v - M := by rw [hzh]; ring
      rw [← this, hT]
      unfold loss₁
      field_simp
      ring
    rw [h3, loss₁_eq hδ he hv, ← hρe]
    have h3 : δ * M * ((g - 1) ^ 2 * (slope δ g * (v * D / (δ * M))))
        = D * ((g - 1) ^ 2 * (slope δ g * v)) := by field_simp
    have h5 : δ * M * ((1 - ν) * D / (1 + δ) * (g ^ 2 - 1) * (v / M - 1))
        = D * (δ * ((1 - ν) / (1 + δ)) * (g ^ 2 - 1) * (v - M)) := by field_simp
    linear_combination hcom + h3 - h5
  have hneg : g ≠ 1 → loss₁ δ ν X g e v zh T < 0 := by
    intro hg1
    have hK0 : 0 < D / (1 + δ) := by positivity
    have h3 := end_pos' (V := slope δ g * (v * D / (δ * M))) (c := (1 - ν) * D / (1 + δ))
      (d := v / M - 1) h1 h2 hg h4 hb hK hK0 hρ hg1
      (div_nonneg (mul_nonneg (by linarith) hD0.le) hι.le) ?_ (fun h => ?_) (fun h => ?_) ?_
    · have h4 : D * loss₁ δ ν X g e v zh T < 0 := by
        rw [hkey]
        have h5 := mul_nonneg (sub_nonneg.2 hDM) (add_nonneg hF0 hL)
        have h6 := mul_pos hδM h3
        linarith
      by_contra! h
      exact absurd h4 (not_lt.2 (mul_nonneg hD0.le h))
    · rw [mul_div_assoc]
      have := mul_nonneg hν hK0.le
      linarith
    · have h5 : Y = 1 - E := by linarith
      have h6 : 0 ≤ E * e * (ρ - 1) := mul_nonneg (by positivity) (by linarith)
      have h7 : 0 ≤ Y * e * (ρ - 1) := mul_nonneg (by positivity) (by linarith)
      constructor
      · rw [sub_nonneg, one_le_div hM0, hM, hve, h5]; linarith
      · rw [sub_le_sub_iff_right, div_le_iff₀ hM0, hM]
        have : e ≤ E * e + Y * v := by
          have h8 : E = 1 - Y := by linarith
          rw [hve, h8]; linarith
        calc v = ρ * e := hve
          _ ≤ _ := mul_le_mul_of_nonneg_left this hρ.le
    · have h5 : Y = 1 - E := by linarith
      have h6 : 0 ≤ E * e * (1 - ρ) := mul_nonneg (by positivity) (by linarith)
      have h7 : 0 ≤ Y * e * (1 - ρ) := mul_nonneg (by positivity) (by linarith)
      constructor
      · rw [sub_nonpos, div_le_one hM0, hM, hve, h5]; linarith
      · rw [sub_le_sub_iff_right, le_div_iff₀ hM0, hM]
        have : E * e + Y * v ≤ e := by
          have h8 : E = 1 - Y := by linarith
          rw [hve, h8]; linarith
        calc _ ≤ ρ * e := mul_le_mul_of_nonneg_left this hρ.le
          _ = v := hve.symm
    · have h5 : slope δ g * (v * D / (δ * M))
          - D / (1 + δ) * (g + 1) ^ 2 * (1 + (v / M - 1))
          = v * D * (2 * g + 1) / (δ * (1 + δ) * M) := by
        unfold slope; field_simp; ring
      have h6 : 0 ≤ v * D * (2 * g + 1) / (δ * (1 + δ) * M) := by positivity
      linarith
  refine ⟨?_, hneg⟩
  by_cases hg1 : g = 1
  · have h3 : D * loss₁ δ ν X g e v zh T = -(D * ((g * ρ - 1) ^ 2 / ρ)) := by
      rw [hkey, hg1]; ring
    have h4 := mul_nonneg hD0.le hL
    by_contra! h
    linarith [mul_pos hD0 h]
  · exact (hneg hg1).le

end

end SIRS.VaccinatedStages
