module

public import SIRS.ImmuneBirths.Dynamics
public import SIRS.ImmuneStages.LyapunovV

@[expose] public section

/-!
# Two stages of immunity with births: the function `V`

With `G r = r - r* - r* * log (r / r*)`, `M i = z₁* i + z₂* i`, `N i = y* i + M i` and `g i = γ i + μ i`,

  `V = ∑ i, c i * [ g i * M i / (γ i * N i) * G (x i) + G (y i)`
      `+ g i * δ₂ i * z₁* i * z₂* i / (γ i ^ 2 * M i) * G (z₁ i)`
      `+ g i * δ₂ i * z₂* i / (γ i * δ₁ i) * G (z₂ i) ]`,

where `c i > 0` is chosen such that the matrix `c i * x* i * W i j * y* j` has equal row and column
sums. For `μ = 0` this is the function of `SIRS/ImmuneStages/LyapunovV.lean`. In a city with `δ₂ i = 0`
the weights of `z₁ i` and `z₂ i` are zero.

Let `k i = μ i * M i / (γ i * y* i)` (`share`), the fraction of the recovered who die while they are
immune. Up to a positive factor the loss of a city is at least `1 - k` times the loss without births,
which is `cityLoss` of `SIRS/ImmuneStages/OneCity.lean`, plus `k` times the loss with lifelong immunity,
which only depends on `x i`. So `V' ≤ 0`, and `V' = 0` implies `x i = x* i` in every city and
`y i = y* i` in every city with `δ₂ i > 0` (`Vdot_nonpos`, `eq_of_Vdot_eq_zero`).
-/

open Set Filter Topology

namespace SIRS.ImmuneBirths

open ImmuneStages (admissible infected fractions adm_eq mem_inner logArg lossAt cityLoss)

variable {ι : Type*} [Fintype ι]

/-- The fraction of the recovered who die while they are immune, at the equilibrium `e`. -/
noncomputable def share (P : Params ι) (e : State ι) (i : ι) : ℝ :=
  P.μ i * (e.z₁ i + e.z₂ i) / (P.γ i * e.y i)

/-- The weights of the fractions `x i`, `y i`, `z₁ i`, `z₂ i` in `V`. -/
noncomputable def weight (P : Params ι) (c : ι → ℝ) (e : State ι) (k : ι × Fin 4) : ℝ :=
  ![c k.1 * ((P.γ k.1 + P.μ k.1) * (e.z₁ k.1 + e.z₂ k.1)
      / (P.γ k.1 * (e.y k.1 + e.z₁ k.1 + e.z₂ k.1))), c k.1,
    c k.1 * ((P.γ k.1 + P.μ k.1) * P.δ₂ k.1 * e.z₁ k.1 * e.z₂ k.1
      / (P.γ k.1 ^ 2 * (e.z₁ k.1 + e.z₂ k.1))),
    c k.1 * ((P.γ k.1 + P.μ k.1) * P.δ₂ k.1 * e.z₂ k.1 / (P.γ k.1 * P.δ₁ k.1))] k.2

variable {P : Params ι} {c : ι → ℝ} {e s : State ι}

theorem weight_nonneg (hP : P.Valid) (hc : ∀ i, 0 < c i) (he : e ∈ (fractions ι).inner)
    (k : ι × Fin 4) : 0 ≤ weight P c e k := by
  obtain ⟨i, l⟩ := k
  obtain ⟨-, y0, z₁0, z₂0⟩ := mem_inner.1 he i
  have := hc i
  have := hP.γ_pos i
  have := hP.γμ_pos i
  have := hP.δ₁_pos i
  have := hP.δ₂_nonneg i
  fin_cases l
  · change 0 ≤ c i * ((P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i)))
    positivity
  · exact (hc i).le
  · change 0 ≤ c i * ((P.γ i + P.μ i) * P.δ₂ i * e.z₁ i * e.z₂ i / (P.γ i ^ 2 * (e.z₁ i + e.z₂ i)))
    positivity
  · change 0 ≤ c i * ((P.γ i + P.μ i) * P.δ₂ i * e.z₂ i / (P.γ i * P.δ₁ i))
    positivity

/-- The function `V` written out. -/
theorem V_eq (P : Params ι) (c : ι → ℝ) (e s : State ι) :
    (fractions ι).V (weight P c e) e s
      = ∑ i, c i * ((P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i))
            * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
          + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
          + (P.γ i + P.μ i) * P.δ₂ i * e.z₁ i * e.z₂ i / (P.γ i ^ 2 * (e.z₁ i + e.z₂ i))
            * (s.z₁ i - e.z₁ i - e.z₁ i * Real.log (s.z₁ i / e.z₁ i))
          + (P.γ i + P.μ i) * P.δ₂ i * e.z₂ i / (P.γ i * P.δ₁ i)
            * (s.z₂ i - e.z₂ i - e.z₂ i * Real.log (s.z₂ i / e.z₂ i))) := by
  rw [Fractions.V, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  change c i * ((P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i)))
        * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
      + c i * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
      + c i * ((P.γ i + P.μ i) * P.δ₂ i * e.z₁ i * e.z₂ i / (P.γ i ^ 2 * (e.z₁ i + e.z₂ i)))
        * (s.z₁ i - e.z₁ i - e.z₁ i * Real.log (s.z₁ i / e.z₁ i))
      + c i * ((P.γ i + P.μ i) * P.δ₂ i * e.z₂ i / (P.γ i * P.δ₁ i))
        * (s.z₂ i - e.z₂ i - e.z₂ i * Real.log (s.z₂ i / e.z₂ i)) = _
  ring

/-! ### The loss of one city -/

/-- The mixture of the two numbers `logArg` (without births) and `x / x*` (lifelong immunity). -/
noncomputable def mixArg (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  (1 - share P e i) * logArg e s i + share P e i * (s.x i / e.x i)

/-- The part of the loss that involves only one city. -/
noncomputable def mixLoss (P : Params ι) (e s : State ι) (i : ι) : ℝ :=
  Real.log (mixArg P e s i) + (1 - share P e i) * (lossAt e s i - Real.log (logArg e s i))
    - share P e i * ((1 - 1 / (s.x i / e.x i)) * (1 - e.x i * (s.x i / e.x i))
      / (e.y i + e.z₁ i + e.z₂ i))

theorem one_sub_share (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner) (i : ι) :
    1 - share P e i = P.δ₂ i * e.z₂ i / (P.γ i * e.y i) := by
  obtain ⟨-, k2, k3⟩ := Params.field_eq_zero_iff.1 hF i
  have h1 := (mul_pos (hP.γ_pos i) (mem_inner.1 he i).2.1).ne'
  rw [share, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
  linear_combination k2 + k3

theorem share_nonneg (hP : P.Valid) (he : e ∈ (fractions ι).inner) (i : ι) : 0 ≤ share P e i := by
  obtain ⟨-, y0, z₁0, z₂0⟩ := mem_inner.1 he i
  exact div_nonneg (mul_nonneg (hP.μ_nonneg i) (add_pos z₁0 z₂0).le)
    (mul_pos (hP.γ_pos i) y0).le

theorem share_le_one (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner) (i : ι) :
    share P e i ≤ 1 := by
  obtain ⟨-, y0, -, z₂0⟩ := mem_inner.1 he i
  have h1 := one_sub_share hP hF he i
  have h2 : 0 ≤ P.δ₂ i * e.z₂ i / (P.γ i * e.y i) :=
    div_nonneg (mul_nonneg (hP.δ₂_nonneg i) z₂0.le) (mul_pos (hP.γ_pos i) y0).le
  linarith

theorem share_lt_one (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner) {i : ι}
    (hδ : 0 < P.δ₂ i) : share P e i < 1 := by
  obtain ⟨-, y0, -, z₂0⟩ := mem_inner.1 he i
  have h1 := one_sub_share hP hF he i
  have h2 : 0 < P.δ₂ i * e.z₂ i / (P.γ i * e.y i) :=
    div_pos (mul_pos hδ z₂0) (mul_pos (hP.γ_pos i) y0)
  linarith

/-- The loss with lifelong immunity. -/
theorem lifelong_loss {X N σ : ℝ} (hN : 0 < N) (hXN : X + N = 1) (hσ : 0 < σ) :
    Real.log σ - (1 - 1 / σ) * (1 - X * σ) / N = (X * hfun σ + hfun (1 / σ)) / N := by
  have h1 : X = 1 - N := by linarith
  unfold hfun
  rw [one_div, Real.log_inv, h1]
  field_simp
  ring

theorem mixArg_pos (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner)
    (hs : s ∈ (fractions ι).inner) (i : ι) : 0 < mixArg P e s i := by
  have h1 := (ImmuneStages.lossAt_pos he hs i).1
  have h2 := div_pos (mem_inner.1 hs i).1 (mem_inner.1 he i).1
  have h3 := share_nonneg hP he i
  have h4 := share_le_one hP hF he i
  rcases h3.eq_or_lt with h | h
  · rw [mixArg, ← h]; simpa using h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h4) h1.le) (mul_pos h h2)

/-- **The loss of a city is at least the mixture of the losses of the two extreme cases.** -/
theorem mixLoss_ge (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner)
    (hs : s ∈ (fractions ι).inner) (i : ι) :
    (1 - share P e i) * lossAt e s i + share P e i * ((e.x i * hfun (s.x i / e.x i)
      + hfun (1 / (s.x i / e.x i))) / (e.y i + e.z₁ i + e.z₂ i)) ≤ mixLoss P e s i := by
  obtain ⟨-, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  have h1 := (ImmuneStages.lossAt_pos he hs i).1
  have h2 := div_pos (mem_inner.1 hs i).1 (mem_inner.1 he i).1
  have h3 := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 h1) (mem_Ioi.2 h2)
    (sub_nonneg.2 (share_le_one hP hF he i)) (share_nonneg hP he i) (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h3
  rw [← lifelong_loss (X := e.x i) (by positivity) (by linarith [e.sum_eq_one i]) h2, mixLoss, mixArg]
  linarith

theorem lifelong_nonneg (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (i : ι) :
    0 ≤ (e.x i * hfun (s.x i / e.x i) + hfun (1 / (s.x i / e.x i)))
      / (e.y i + e.z₁ i + e.z₂ i) := by
  obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  have h2 := div_pos (mem_inner.1 hs i).1 X0
  have h3 := hfun_nonneg h2
  have h4 := hfun_nonneg (one_div_pos.2 h2)
  positivity

theorem mixLoss_nonneg (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner)
    (hs : s ∈ (fractions ι).inner) (i : ι) : 0 ≤ mixLoss P e s i :=
  (add_nonneg (mul_nonneg (sub_nonneg.2 (share_le_one hP hF he i))
    (ImmuneStages.lossAt_nonneg he hs i)) (mul_nonneg (share_nonneg hP he i)
      (lifelong_nonneg he hs i))).trans (mixLoss_ge hP hF he hs i)

/-- If the loss of a city vanishes, then `x = x*`, and `y = y*` if immunity can be lost. -/
theorem eq_of_mixLoss (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner)
    (hs : s ∈ (fractions ι).inner) {i : ι} (h : mixLoss P e s i = 0) :
    s.x i = e.x i ∧ (0 < P.δ₂ i → s.y i = e.y i) := by
  obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  have hσ := div_pos (mem_inner.1 hs i).1 X0
  have h1 := mixLoss_ge hP hF he hs i
  have a1 := mul_nonneg (sub_nonneg.2 (share_le_one hP hF he i)) (ImmuneStages.lossAt_nonneg he hs i)
  have a2 := mul_nonneg (share_nonneg hP he i) (lifelong_nonneg he hs i)
  -- a positive share of the first case
  have key : share P e i < 1 → s.x i = e.x i ∧ s.y i = e.y i := fun hk => by
    by_contra hne
    have h2 : 0 < lossAt e s i := (ImmuneStages.lossAt_pos he hs i).2 fun h3 =>
      hne ⟨(div_eq_one_iff_eq X0.ne').1 h3.1, (div_eq_one_iff_eq Y0.ne').1 h3.2.1⟩
    have h3 := mul_pos (sub_pos.2 hk) h2
    linarith
  refine ⟨?_, fun hδ => (key (share_lt_one hP hF he hδ)).2⟩
  rcases (share_le_one hP hF he i).lt_or_eq with hk | hk
  · exact (key hk).1
  · by_contra hne
    have h3 : s.x i / e.x i ≠ 1 := fun h => hne ((div_eq_one_iff_eq X0.ne').1 h)
    have h4 : 0 < (e.x i * hfun (s.x i / e.x i) + hfun (1 / (s.x i / e.x i)))
        / (e.y i + e.z₁ i + e.z₂ i) := by
      have h5 := hfun_pos hσ h3
      have h6 := hfun_nonneg (one_div_pos.2 hσ)
      positivity
    rw [hk] at h1 a2
    linarith

/-! ### The derivative of `V` -/

/-- The contribution of one city to `V'`. -/
theorem Vdot_city (hP : P.Valid) (hF : P.field e = 0)
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (i : ι) :
    (P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i))
          * ((1 - e.x i / s.x i) * -(P.dy s i + P.dz₁ s i + P.dz₂ s i))
        + (1 - e.y i / s.y i) * P.dy s i
        + (P.γ i + P.μ i) * P.δ₂ i * e.z₁ i * e.z₂ i / (P.γ i ^ 2 * (e.z₁ i + e.z₂ i))
          * ((1 - e.z₁ i / s.z₁ i) * P.dz₁ s i)
        + (P.γ i + P.μ i) * P.δ₂ i * e.z₂ i / (P.γ i * P.δ₁ i)
          * ((1 - e.z₂ i / s.z₂ i) * P.dz₂ s i)
      = ∑ j, e.x i * P.W i j * e.y j
            * (((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
              - hfun (s.y j / e.y j / (s.y i / e.y i) * mixArg P e s i))
        - (P.γ i + P.μ i) * e.y i * mixLoss P e s i := by
  obtain ⟨X0, Y0, Z₁0, Z₂0⟩ := mem_inner.1 he i
  obtain ⟨x0, y0, z₁0, z₂0⟩ := mem_inner.1 hs i
  obtain ⟨k1, k2, k3⟩ := Params.field_eq_zero_iff.1 hF i
  have hc0 := mixArg_pos hP hF he hs i
  have hγ := hP.γ_pos i
  have hδ₁ := hP.δ₁_pos i
  -- the infection term
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j, e.x i * P.W i j * e.y j * (s.y j / e.y j) := ⟨_, rfl⟩
  have hB : ∑ j, e.x i * P.W i j * e.y j = (P.γ i + P.μ i) * e.y i := by
    rw [← k1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hf : s.x i * ∑ j, P.W i j * s.y j = s.x i / e.x i * T := by
    rw [hT, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (mem_inner.1 he j).2.1.ne'
    have := X0.ne'
    field_simp
  have hsum : ∑ j, e.x i * P.W i j * e.y j
            * (((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
              - hfun (s.y j / e.y j / (s.y i / e.y i) * mixArg P e s i))
      = T * (1 - mixArg P e s i / (s.y i / e.y i))
        + (P.γ i + P.μ i) * e.y i * (1 - s.y i / e.y i + Real.log (mixArg P e s i)) := by
    rw [hT, ← hB, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := div_pos (mem_inner.1 hs j).2.1 (mem_inner.1 he j).2.1
    have hi := div_pos y0 Y0
    unfold hfun
    rw [Real.log_mul (div_pos hj hi).ne' hc0.ne', Real.log_div hj.ne' hi.ne']
    ring
  -- the four weights in terms of the share `k`
  have hk := one_sub_share hP hF he i
  have hN : 0 < e.y i + e.z₁ i + e.z₂ i := by positivity
  have hM : 0 < e.z₁ i + e.z₂ i := by positivity
  have w1 : (P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i)) * P.μ i
      = (P.γ i + P.μ i) * e.y i * share P e i / (e.y i + e.z₁ i + e.z₂ i) := by
    rw [share]; field_simp
  have w2 : (P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i))
        * (P.δ₂ i * e.z₂ i)
      = (P.γ i + P.μ i) * e.y i * (1 - share P e i)
        * ((e.z₁ i + e.z₂ i) / (e.y i + e.z₁ i + e.z₂ i)) := by
    rw [hk]; field_simp
  have w3 : 1 - (P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i))
      = (1 - share P e i) * (e.y i / (e.y i + e.z₁ i + e.z₂ i)) := by
    rw [share]; field_simp; ring
  have w4 : (P.γ i + P.μ i) * P.δ₂ i * e.z₁ i * e.z₂ i / (P.γ i ^ 2 * (e.z₁ i + e.z₂ i))
        * (P.γ i * e.y i)
      = (P.γ i + P.μ i) * e.y i * (1 - share P e i) * (e.y i * e.z₁ i / (e.z₁ i + e.z₂ i)) := by
    rw [hk]; field_simp
  have w5 : (P.γ i + P.μ i) * P.δ₂ i * e.z₂ i / (P.γ i * P.δ₁ i) * (P.δ₁ i * e.z₁ i)
      = (P.γ i + P.μ i) * e.y i * (1 - share P e i) * e.z₁ i := by
    rw [hk]; field_simp
  rw [hsum, Params.dx_eq]
  simp only [Params.dy, Params.dz₁, Params.dz₂]
  rw [hf, mixLoss, lossAt, cityLoss, ← ImmuneStages.logArg_eq Y0.ne']
  -- everything in terms of the ratios
  have hs' := div_pos x0 X0
  have hv := div_pos y0 Y0
  have hu₁ := div_pos z₁0 Z₁0
  have hu := div_pos z₂0 Z₂0
  have e1 : e.x i / s.x i = 1 / (s.x i / e.x i) := (one_div_div _ _).symm
  have e2 : e.y i / s.y i = 1 / (s.y i / e.y i) := (one_div_div _ _).symm
  have e3 : e.z₁ i / s.z₁ i = 1 / (s.z₁ i / e.z₁ i) := (one_div_div _ _).symm
  have e4 : e.z₂ i / s.z₂ i = 1 / (s.z₂ i / e.z₂ i) := (one_div_div _ _).symm
  have g1 : s.x i = e.x i * (s.x i / e.x i) := by field_simp
  have g2 : s.y i = e.y i * (s.y i / e.y i) := by field_simp
  have g3 : (P.δ₁ i + P.μ i) * s.z₁ i = P.γ i * e.y i * (s.z₁ i / e.z₁ i) := by
    rw [k2]; field_simp
  have g4 : (P.δ₂ i + P.μ i) * s.z₂ i = P.δ₁ i * e.z₁ i * (s.z₂ i / e.z₂ i) := by
    rw [k3]; field_simp
  have g5 : P.δ₁ i * s.z₁ i = P.δ₁ i * e.z₁ i * (s.z₁ i / e.z₁ i) := by field_simp
  have g6 : P.δ₂ i * s.z₂ i = P.δ₂ i * e.z₂ i * (s.z₂ i / e.z₂ i) := by field_simp
  have g7 : P.γ i * s.y i = P.γ i * e.y i * (s.y i / e.y i) := by field_simp
  have g8 : (P.γ i + P.μ i) * s.y i = (P.γ i + P.μ i) * e.y i * (s.y i / e.y i) := by field_simp
  have hL : mixArg P e s i = s.x i / e.x i + (1 - share P e i)
      * (e.y i / (e.y i + e.z₁ i + e.z₂ i) * (s.y i / e.y i) * (1 - s.x i / e.x i)) := by
    rw [mixArg, ImmuneStages.logArg_eq Y0.ne']; ring
  have g9 : P.μ i * (1 - s.x i) = P.μ i * (1 - e.x i * (s.x i / e.x i)) := by rw [← g1]
  rw [e1, e2, e3, e4, g9, g3, g4, g5, g6, g7, g8]
  generalize Real.log (mixArg P e s i) = L
  generalize Real.log (logArg e s i) = L'
  rw [div_eq_mul_one_div (mixArg P e s i), hL]
  generalize s.x i / e.x i = σ at hs' ⊢
  generalize s.y i / e.y i = v at hv ⊢
  generalize s.z₁ i / e.z₁ i = u₁ at hu₁ ⊢
  generalize s.z₂ i / e.z₂ i = u at hu ⊢
  have hσ' : σ * (1 / σ) = 1 := mul_one_div_cancel hs'.ne'
  have hv' : v * (1 / v) = 1 := mul_one_div_cancel hv.ne'
  generalize 1 / σ = σ' at hσ' ⊢
  generalize 1 / v = v' at hv' ⊢
  generalize share P e i = k at w1 w2 w3 w4 w5 ⊢
  generalize (P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i)) = a
    at w1 w2 w3 ⊢
  generalize (P.γ i + P.μ i) * P.δ₂ i * e.z₁ i * e.z₂ i / (P.γ i ^ 2 * (e.z₁ i + e.z₂ i)) = a₁
    at w4 ⊢
  generalize (P.γ i + P.μ i) * P.δ₂ i * e.z₂ i / (P.γ i * P.δ₁ i) = a₂ at w5 ⊢
  linear_combination (1 - σ') * (1 - e.x i * σ) * w1 + (1 - σ') * u * w2 + T * (σ - 1) * w3
    + (1 - 1 / u₁) * (v - u₁) * w4 + (1 - 1 / u) * (u₁ - u) * w5
    + a * T * hσ' + ((P.γ i + P.μ i) * e.y i
      + T * (1 - k) * (e.y i / (e.y i + e.z₁ i + e.z₂ i)) * (1 - σ)) * hv'

/-- **The derivative of `V`.** -/
theorem Vdot_eq (hP : P.Valid) (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) :
    (fractions ι).Vdot P.field (weight P c e) e s
      = -∑ i, c i * (∑ j, e.x i * P.W i j * e.y j
            * hfun (s.y j / e.y j / (s.y i / e.y i) * mixArg P e s i)
          + (P.γ i + P.μ i) * e.y i * mixLoss P e s i) := by
  have h0 := sum_balanced hc fun j => s.y j / e.y j - Real.log (s.y j / e.y j)
  rw [← add_zero (-_), ← h0, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Fractions.Vdot,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrArg (c i * ·) (Vdot_city hP hF he hs i)
  have h2 : ∑ j, e.x i * P.W i j * e.y j
            * (((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
              - hfun (s.y j / e.y j / (s.y i / e.y i) * mixArg P e s i))
      = ∑ j, e.x i * P.W i j * e.y j * ((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
        - ∑ j, e.x i * P.W i j * e.y j
            * hfun (s.y j / e.y j / (s.y i / e.y i) * mixArg P e s i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ j, c i * (e.x i * P.W i j * e.y j) * ((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
      = c i * ∑ j, e.x i * P.W i j * e.y j * ((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h2] at h1
  rw [Fin.sum_univ_four, h3]
  change c i * ((P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i)))
        * ((1 - e.x i / s.x i) * -(P.dy s i + P.dz₁ s i + P.dz₂ s i))
      + c i * ((1 - e.y i / s.y i) * P.dy s i)
      + c i * ((P.γ i + P.μ i) * P.δ₂ i * e.z₁ i * e.z₂ i / (P.γ i ^ 2 * (e.z₁ i + e.z₂ i)))
        * ((1 - e.z₁ i / s.z₁ i) * P.dz₁ s i)
      + c i * ((P.γ i + P.μ i) * P.δ₂ i * e.z₂ i / (P.γ i * P.δ₁ i))
        * ((1 - e.z₂ i / s.z₂ i) * P.dz₂ s i) = _
  linear_combination h1

theorem infection_nonneg (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ (fractions ι).inner)
    (hs : s ∈ (fractions ι).inner) (i : ι) : 0 ≤ ∑ j, e.x i * P.W i j * e.y j
      * hfun (s.y j / e.y j / (s.y i / e.y i) * mixArg P e s i) :=
  have he' := mem_inner.1 he
  have hs' := mem_inner.1 hs
  Finset.sum_nonneg fun j _ => mul_nonneg
    (mul_nonneg (mul_nonneg (he' i).1.le (hP.W_nonneg i j)) (he' j).2.1.le)
    (hfun_nonneg (mul_pos (div_pos (div_pos (hs' j).2.1 (he' j).2.1)
      (div_pos (hs' i).2.1 (he' i).2.1)) (mixArg_pos hP hF he hs i)))

/-- **`V` does not increase** at states with positive fractions. -/
theorem Vdot_nonpos (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) :
    (fractions ι).Vdot P.field (weight P c e) e s ≤ 0 := by
  rw [Vdot_eq hP hF hc he hs]
  exact neg_nonpos.2 (Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i).le
    (add_nonneg (infection_nonneg hP hF he hs i) (mul_nonneg
      (mul_pos (hP.γμ_pos i) (mem_inner.1 he i).2.1).le (mixLoss_nonneg hP hF he hs i))))

/-- **Where `V' = 0`**, the susceptible fractions are those of the equilibrium, and in the cities in
which immunity can be lost, so are the infected ones. -/
theorem eq_of_Vdot_eq_zero (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner)
    (h0 : (fractions ι).Vdot P.field (weight P c e) e s = 0) (i : ι) :
    s.x i = e.x i ∧ (0 < P.δ₂ i → s.y i = e.y i) := by
  have hr : ∀ i, 0 < (P.γ i + P.μ i) * e.y i := fun i =>
    mul_pos (hP.γμ_pos i) (mem_inner.1 he i).2.1
  have a1 := infection_nonneg hP hF he hs
  have a2 := mixLoss_nonneg hP hF he hs
  rw [Vdot_eq hP hF hc he hs, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hc0 i).le (add_nonneg (a1 i) (mul_nonneg (hr i).le (a2 i)))] at h0
  have h1 := (mul_eq_zero.1 (h0 i (Finset.mem_univ i))).resolve_left (hc0 i).ne'
  have h2 : (P.γ i + P.μ i) * e.y i * mixLoss P e s i = 0 :=
    le_antisymm (by linarith [a1 i]) (mul_nonneg (hr i).le (a2 i))
  exact eq_of_mixLoss hP hF he hs ((mul_eq_zero.1 h2).resolve_left (hr i).ne')

end SIRS.ImmuneBirths
