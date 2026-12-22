module

public import SIRS.Demography.LyapunovV
public import SIRS.Latency.Dynamics

@[expose] public section

/-!
# Latent period: the function `V`

  `V = ∑ i, c i * [ G (x i) + G (a i) + (α i + μ i + δ i * z* i) / α i * G (y i)
                    + δ i * (a* i + y* i) / (δ i + μ i) * G (z i) ]`,   `G r = r - r* - r* log (r /
  r*)`

where `c i > 0` is chosen such that the matrix `c i * x* i * W i j * y* j` has equal row and column
sums. `Vdot_eq` is a formula for the derivative of `V`. It contains, for every city, the number
`loss`, which has one summand without a sign. `loss_pos`: this number is positive anyway, except at
the equilibrium. Hence `Vdot_neg`: `V` strictly decreases, without any condition on the rates.
-/

open Set Filter Topology

namespace SIRS.Latency

/-! ### The inequality for one city -/

/-- `r ^ 2 / 2 < h (1 - r)` for `0 < r < 1`. -/
theorem sq_lt_hfun {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : r ^ 2 / 2 < hfun (1 - r) := by
  have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have h3 := sum_le_hasSum (Finset.range 3) (fun n _ => by positivity) h2
  norm_num [Finset.sum_range_succ] at h3
  have h4 := pow_pos h0 3
  unfold hfun
  linarith

/-- `2 log r < r - 1 / r` for `r > 1`. -/
theorem two_log_lt {r : ℝ} (h : 1 < r) : 2 * Real.log r < r - r⁻¹ := by
  have h1 := Real.self_lt_sinh_iff.2 (Real.log_pos h)
  rw [Real.sinh_log (by linarith)] at h1
  linarith

/-- The key estimate. `ρ = ε / v` and `τ = v / u` compare the ratios of the latent, infectious and
immune fractions; `A`, `Y` are `a*`, `y*`. -/
theorem coupling_lt {A Y ρ τ : ℝ} (hA : 0 < A) (hY : 0 < Y) (hρ : 0 < ρ) (hτ0 : 0 < τ)
    (hm : 0 < 1 + (A * (ρ * τ - 1) + Y * (τ - 1))) (hpos : 0 < (ρ - 1) * (τ - 1)) :
    A * ((ρ - 1) * (τ - 1)) < hfun ρ + hfun (1 + (A * (ρ * τ - 1) + Y * (τ - 1))) := by
  set m := 1 + (A * (ρ * τ - 1) + Y * (τ - 1)) with hmdef
  rcases mul_pos_iff.1 hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- both larger than `1`: use `log m ≤ log ρ + m / ρ - 1`
    have h3 := two_log_lt (r := ρ) (by linarith)
    have h4 := Real.log_le_sub_one_of_pos (div_pos hm hρ)
    rw [Real.log_div hm.ne' hρ.ne'] at h4
    have h5 : m / ρ ≤ ρ⁻¹ * (1 + A * (ρ - 1)) + (A + Y) * (τ - 1) := by
      have h6 : ρ⁻¹ * (1 + A * (ρ - 1)) + (A + Y) * (τ - 1) - m / ρ
          = ρ⁻¹ * (Y * ((ρ - 1) * (τ - 1))) := by
        rw [hmdef]; field_simp; ring
      have h7 := mul_pos (inv_pos.2 hρ) (mul_pos hY hpos)
      linarith
    have h8 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h9 := mul_nonneg (mul_nonneg hA.le h1.le) (sub_nonneg.2 h8)
    unfold hfun
    linarith
  · -- both smaller than `1`
    have hτ : 0 < 1 - τ := by linarith
    have hρ' : 0 < 1 - ρ := by linarith
    have h3 := sq_lt_hfun hρ' (by linarith)
    rw [sub_sub_cancel] at h3
    -- `m = 1 - r` with `r ≥ A * (1 - τ)`
    obtain ⟨r, hr⟩ : ∃ r, r = 1 - m := ⟨_, rfl⟩
    have h4 : A * (1 - τ) ≤ r := by
      have h5 : r - A * (1 - τ) = A * (τ * (1 - ρ)) + Y * (1 - τ) := by rw [hr, hmdef]; ring
      have h6 := mul_pos hA (mul_pos hτ0 hρ')
      have h7 := mul_pos hY hτ
      linarith
    have h5 := sq_lt_hfun ((mul_pos hA hτ).trans_le h4) (by linarith)
    have h6 : 1 - r = m := by rw [hr]; ring
    rw [h6] at h5
    have h7 := pow_le_pow_left₀ (mul_pos hA hτ).le h4 2
    have h8 := two_mul_le_add_sq (1 - ρ) (A * (1 - τ))
    have h9 : A * ((ρ - 1) * (τ - 1)) = (1 - ρ) * (A * (1 - τ)) := by ring
    rw [h9]
    linarith

/-- Convexity: the two terms with weights `1 - x` and `x` are at least `h` of the mean value. -/
theorem hfun_mean_le {x p q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hm : 0 < (1 - x) * p + x * q) :
    hfun ((1 - x) * p + x * q) ≤ (1 - x) * hfun p + x * hfun q := by
  set m := (1 - x) * p + x * q with hmdef
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp hm)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hq hm)
  rw [Real.log_div hp.ne' hm.ne'] at h1
  rw [Real.log_div hq.ne' hm.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hx1)
  have h4 := mul_le_mul_of_nonneg_left h2 hx0
  have h5 : (1 - x) * (p / m) + x * (q / m) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← hmdef, div_self hm.ne']
  unfold hfun
  linarith

/-- The number `R` of the plain-text proof: what one city loses, per unit of `c * δ * z*`. Here
`A = a*`, and `s, ε, v, u` are the ratios of `x, a, y, z` to their values at the equilibrium. -/
noncomputable def loss (A x s ε v u : ℝ) : ℝ :=
  hfun (ε / v) + ((1 - x) * (hfun (u / s) + hfun (1 / u)) + x * hfun (1 / s))
    - A * ((ε / v - 1) * (v / u - 1))

/-- **The inequality for one city.** `X, A, Y, Z` are the fractions at the equilibrium. -/
theorem loss_pos {X A Y Z s ε v u : ℝ} (hX : 0 < X) (hA : 0 < A) (hY : 0 < Y) (hZ : 0 < Z)
    (hs : 0 < s) (hε : 0 < ε) (hv : 0 < v) (hu : 0 < u) (h1 : X + A + Y + Z = 1)
    (h2 : X * s + A * ε + Y * v + Z * u = 1) (hne : ¬(s = 1 ∧ ε = 1 ∧ v = 1 ∧ u = 1)) :
    0 < loss A (X * s) s ε v u := by
  have x0 : 0 < X * s := mul_pos hX hs
  have x1 : 0 < 1 - X * s := by
    have := mul_pos hA hε
    have := mul_pos hY hv
    have := mul_pos hZ hu
    linarith
  have t0 := hfun_nonneg (div_pos hε hv)
  have t1 := hfun_nonneg (div_pos hu hs)
  have t2 := hfun_nonneg (one_div_pos.2 hu)
  have t3 := hfun_nonneg (one_div_pos.2 hs)
  have p1 := mul_nonneg x1.le t1
  have p2 := mul_nonneg x1.le t2
  have p3 := mul_nonneg x0.le t3
  unfold loss
  rcases le_or_gt ((ε / v - 1) * (v / u - 1)) 0 with h | h
  · -- the last summand helps; one of the others is positive
    have h3 := mul_nonneg hA.le (neg_nonneg.2 h)
    by_cases hρ : ε / v = 1
    · by_cases hs1 : s = 1
      · have hu1 : 1 / u ≠ 1 := fun h' => hne <| by
          have hu1 : u = 1 := by simpa using h'
          have hev : ε = v := (div_eq_one_iff_eq hv.ne').1 hρ
          have hε1 : ε = 1 := by
            rw [hs1, hu1, ← hev] at h2
            have h4 : (A + Y) * (ε - 1) = 0 := by linarith
            linarith [(mul_eq_zero.1 h4).resolve_left (by linarith)]
          exact ⟨hs1, hε1, hev ▸ hε1, hu1⟩
        have := mul_pos x1 (hfun_pos (one_div_pos.2 hu) hu1)
        linarith
      · have := mul_pos x0 (hfun_pos (one_div_pos.2 hs) fun h' => hs1 (by simpa using h'))
        linarith
    · have := hfun_pos (div_pos hε hv) hρ
      linarith
  · -- the mean value of `1 / u` and `1 / s`
    have hmean : (1 - X * s) * (1 / u) + X * s * (1 / s)
        = 1 + (A * (ε / v * (v / u) - 1) + Y * (v / u - 1)) := by
      have h3 : 1 - X * s = A * ε + Y * v + Z * u := by linarith
      rw [h3]
      field_simp
      linear_combination u * h1
    have hm : 0 < (1 - X * s) * (1 / u) + X * s * (1 / s) :=
      add_pos (mul_pos x1 (one_div_pos.2 hu)) (mul_pos x0 (one_div_pos.2 hs))
    have h3 := hfun_mean_le x0.le (by linarith) (one_div_pos.2 hu) (one_div_pos.2 hs) hm
    rw [hmean] at h3 hm
    have h4 := coupling_lt hA hY (div_pos hε hv) (div_pos hv hu) hm h
    linarith

/-! ### The derivative of `V` -/

/-- Loss of immunity in one city; compare `Demography.waning_identity`. -/
theorem waning_identity {X A Y s ε v u : ℝ} (hAY : A + Y ≠ 0) (hs : 0 < s) (hv : 0 < v)
    (hu : 0 < u) (hsum : A * ε + Y * v = 1 - X * s - (1 - X - A - Y) * u) :
    -Real.log s + u * (1 - 1 / s) + A * ((1 - 1 / v) * (ε - v))
        + (A + Y) * ((1 - 1 / u) * (v - u)) - hfun (ε / v)
      = -loss A (X * s) s ε v u := by
  have h1 := Demography.waning_identity (X := X) (Y := A + Y) (s := s)
    (v := (A * ε + Y * v) / (A + Y)) (u := u) hs hu
  have h2 := h1 (by field_simp; linear_combination hsum)
  have h3 : (A + Y) * ((1 - 1 / u) * ((A * ε + Y * v) / (A + Y) - u))
      = (1 - 1 / u) * (A * ε + Y * v - (A + Y) * u) := by field_simp
  rw [h3] at h2
  unfold loss
  have h4 : A * ((1 - 1 / v) * (ε - v)) + (A + Y) * ((1 - 1 / u) * (v - u))
      = (1 - 1 / u) * (A * ε + Y * v - (A + Y) * u) + A * ((ε / v - 1) * (v / u - 1)) := by
    field_simp
    ring
  linear_combination h2 + h4

variable {ι : Type*} [Fintype ι]

/-- The weights of the fractions `x i`, `a i`, `y i`, `z i` in `V`. -/
noncomputable def weight (P : Params ι) (c : ι → ℝ) (e : State ι) (k : ι × Fin 4) : ℝ :=
  c k.1 * ![1, 1, (P.α k.1 + P.μ k.1 + P.δ k.1 * e.z k.1) / P.α k.1,
    P.δ k.1 * (e.a k.1 + e.y k.1) / (P.δ k.1 + P.μ k.1)] k.2

theorem weight_pos {P : Params ι} (hP : P.Valid) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {e : State ι}
    (he : e ∈ (fractions ι).inner) (k : ι × Fin 4) : 0 < weight P c e k := by
  obtain ⟨i, l⟩ := k
  obtain ⟨-, ha, hy, hz⟩ := mem_inner.1 he i
  refine mul_pos (hc i) ?_
  fin_cases l
  · exact one_pos
  · exact one_pos
  · exact div_pos (add_pos (hP.αμ_pos i) (mul_pos (hP.δ_pos i) hz)) (hP.α_pos i)
  · exact div_pos (mul_pos (hP.δ_pos i) (add_pos ha hy)) (hP.δμ_pos i)

/-- `V` written out. -/
theorem V_eq (P : Params ι) (c : ι → ℝ) (e s : State ι) :
    (fractions ι).V (weight P c e) e s
      = ∑ i, c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
          + (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i))
          + (P.α i + P.μ i + P.δ i * e.z i) / P.α i
            * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
          + P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i)
            * (s.z i - e.z i - e.z i * Real.log (s.z i / e.z i))) := by
  rw [Fractions.V, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  simp only [fractions, weight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The contribution of one city to `V'`. -/
theorem Vdot_city {P : Params ι} (hP : P.Valid) {e s : State ι} (hF : P.field e = 0)
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (i : ι) :
    (1 - e.x i / s.x i) * -(P.da s i + P.dy s i + P.dz s i) + (1 - e.a i / s.a i) * P.da s i
        + (P.α i + P.μ i + P.δ i * e.z i) / P.α i * ((1 - e.y i / s.y i) * P.dy s i)
        + P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i) * ((1 - e.z i / s.z i) * P.dz s i)
      = ∑ j, e.x i * P.W i j * e.y j
            * (((s.y j / e.y j - Real.log (s.y j / e.y j))
              - (s.y i / e.y i - Real.log (s.y i / e.y i)))
              - hfun (s.x i / e.x i * (s.y j / e.y j) / (s.a i / e.a i)))
        - P.μ i * (hfun (e.x i / s.x i) + e.x i * hfun (s.x i / e.x i)
            + (1 - e.x i) * hfun (s.a i / e.a i / (s.y i / e.y i)))
        - P.δ i * e.z i * loss (e.a i) (s.x i) (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i)
            (s.z i / e.z i) := by
  obtain ⟨X0, A0, Y0, Z0⟩ := mem_inner.1 he i
  obtain ⟨x0, a0, y0, z0⟩ := mem_inner.1 hs i
  obtain ⟨hda, hdy, hdz⟩ := Params.field_eq_zero_iff.1 hF i
  have hdx : P.μ i * (1 - e.x i) + P.δ i * e.z i = e.x i * ∑ j, P.W i j * e.y j := by
    have h1 := P.dx_eq e i
    simp only [Params.da, Params.dy, Params.dz] at h1
    linarith
  have hα := hP.α_pos i
  have hδμ := hP.δμ_pos i
  -- the ratios
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s.x i / e.x i := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = s.a i / e.a i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s.y i / e.y i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = s.z i / e.z i := ⟨_, rfl⟩
  have σ0 : 0 < σ := hσ ▸ div_pos x0 X0
  have ε0 : 0 < ε := hε ▸ div_pos a0 A0
  have v0 : 0 < v := hv ▸ div_pos y0 Y0
  have w0 : 0 < w := hw ▸ div_pos z0 Z0
  have hx : s.x i = e.x i * σ := by rw [hσ, mul_div_cancel₀ _ X0.ne']
  have ha : s.a i = e.a i * ε := by rw [hε, mul_div_cancel₀ _ A0.ne']
  have hy : s.y i = e.y i * v := by rw [hv, mul_div_cancel₀ _ Y0.ne']
  have hz : s.z i = e.z i * w := by rw [hw, mul_div_cancel₀ _ Z0.ne']
  have hxi : e.x i / s.x i = 1 / σ := by rw [hx]; field_simp
  have hai : e.a i / s.a i = 1 / ε := by rw [ha]; field_simp
  have hyi : e.y i / s.y i = 1 / v := by rw [hy]; field_simp
  have hzi : e.z i / s.z i = 1 / w := by rw [hz]; field_simp
  rw [← hσ, ← hε, ← hv, ← hw, hxi, hai, hyi, hzi]
  obtain ⟨B, hB⟩ : ∃ B, B = e.x i * ∑ j, P.W i j * e.y j := ⟨_, rfl⟩
  rw [← hB] at hda hdx
  -- infection
  have hsum : ∑ j, e.x i * P.W i j * e.y j * (((s.y j / e.y j - Real.log (s.y j / e.y j))
        - (v - Real.log v)) - hfun (σ * (s.y j / e.y j) / ε))
      = e.x i * (∑ j, P.W i j * s.y j) * (1 - σ / ε)
        - B * (v - 2 + ε / v - Real.log σ - hfun (ε / v)) := by
    rw [hB, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have Yj := (mem_inner.1 he j).2.2.1
    have h1 := transmission_term σ0 (div_pos (mem_inner.1 hs j).2.2.1 Yj) ε0 v0
    have h2 : e.x i * (P.W i j * s.y j) = e.x i * P.W i j * e.y j * (s.y j / e.y j) := by
      field_simp
    rw [h2]
    linear_combination (-(e.x i * P.W i j * e.y j)) * h1
  have h1 := Demography.demography_identity (e.x i) σ0
  have h2 := waning_identity (X := e.x i) (A := e.a i) (Y := e.y i) (ε := ε)
      (add_pos A0 Y0).ne' σ0 v0 w0 (by
    have := s.sum_eq_one i
    have := e.sum_eq_one i
    rw [← hx, ← ha, ← hy]
    have h3 : 1 - e.x i - e.a i - e.y i = e.z i := by linarith
    rw [h3, ← hz]
    linarith)
  rw [← hx] at h1 h2
  -- the equations for `y` and `z`
  have h3 : (P.α i + P.μ i + P.δ i * e.z i) / P.α i * ((1 - 1 / v) * P.dy s i)
      = (B + P.δ i * e.z i * e.a i) * ((1 - 1 / v) * (ε - v)) := by
    have h : P.dy s i = P.α i * e.a i * (ε - v) := by
      simp only [Params.dy]
      rw [ha, hy]
      linear_combination v * hdy
    rw [h, hda]
    field_simp
  have h4 : P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i) * ((1 - 1 / w) * P.dz s i)
      = P.δ i * e.z i * ((e.a i + e.y i) * ((1 - 1 / w) * (v - w))) := by
    have h : P.dz s i = (P.δ i + P.μ i) * e.z i * (v - w) := by
      simp only [Params.dz]
      rw [hy, hz]
      linear_combination v * hdz
    rw [h]
    field_simp
  have h5 : (1 - 1 / ε) * P.da s i
      = s.x i * (∑ j, P.W i j * s.y j) * (1 - 1 / ε) - B * (ε - 1) := by
    simp only [Params.da]
    rw [hda, ha]
    field_simp
  have h6 : e.x i * (∑ j, P.W i j * s.y j) * (1 - σ / ε)
      = (1 - 1 / σ) * -(s.x i * ∑ j, P.W i j * s.y j)
        + s.x i * (∑ j, P.W i j * s.y j) * (1 - 1 / ε) := by
    rw [hx]; field_simp; ring
  have h7 : P.δ i * s.z i = P.δ i * e.z i * w := by rw [hz]; ring
  have h8 : (1 - 1 / v) * (ε - v) = ε - v - ε / v + 1 := by field_simp; ring
  rw [hsum, h3, h4, h5, h6, P.dx_eq, h7, ← hdx]
  rw [h8] at h2 ⊢
  linear_combination P.μ i * h1 + P.δ i * e.z i * h2

/-- **The derivative of `V`.** No condition on the rates. -/
theorem Vdot_eq {P : Params ι} (hP : P.Valid) {c : ι → ℝ} {e s : State ι} (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) :
    (fractions ι).Vdot P.field (weight P c e) e s
      = -(∑ i, ∑ j, c i * (e.x i * P.W i j * e.y j)
            * hfun (s.x i / e.x i * (s.y j / e.y j) / (s.a i / e.a i)))
        - ∑ i, c i * P.μ i * (hfun (e.x i / s.x i) + e.x i * hfun (s.x i / e.x i)
            + (1 - e.x i) * hfun (s.a i / e.a i / (s.y i / e.y i)))
        - ∑ i, c i * (P.δ i * e.z i) * loss (e.a i) (s.x i) (s.x i / e.x i) (s.a i / e.a i)
            (s.y i / e.y i) (s.z i / e.z i) := by
  have h0 := sum_balanced hc fun j => s.y j / e.y j - Real.log (s.y j / e.y j)
  rw [← add_zero (_ - _ - _), ← h0, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fractions.Vdot, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrArg (c i * ·) (Vdot_city hP hF he hs i)
  simp only [mul_sub, Finset.sum_sub_distrib] at h1
  rw [Fin.sum_univ_four]
  change c i * 1 * ((1 - e.x i / s.x i) * -(P.da s i + P.dy s i + P.dz s i))
    + c i * 1 * ((1 - e.a i / s.a i) * P.da s i)
    + c i * ((P.α i + P.μ i + P.δ i * e.z i) / P.α i) * ((1 - e.y i / s.y i) * P.dy s i)
    + c i * (P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i)) * ((1 - e.z i / s.z i) * P.dz s i) = _
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc] at h1 ⊢
  linear_combination h1

/-- **`V` strictly decreases** at every state with positive fractions except the equilibrium. -/
theorem Vdot_neg {P : Params ι} (hP : P.Valid) {c : ι → ℝ} (hc0 : ∀ i, 0 < c i) {e s : State ι}
    (hF : P.field e = 0)
    (hc : ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i))
    (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner) (hne : s ≠ e) :
    (fractions ι).Vdot P.field (weight P c e) e s < 0 := by
  have he' := mem_inner.1 he
  have hs' := mem_inner.1 hs
  have rx : ∀ i, 0 < s.x i / e.x i := fun i => div_pos (hs' i).1 (he' i).1
  have ra : ∀ i, 0 < s.a i / e.a i := fun i => div_pos (hs' i).2.1 (he' i).2.1
  have ry : ∀ i, 0 < s.y i / e.y i := fun i => div_pos (hs' i).2.2.1 (he' i).2.2.1
  have rz : ∀ i, 0 < s.z i / e.z i := fun i => div_pos (hs' i).2.2.2 (he' i).2.2.2
  have hD : ∀ i, 0 < c i * (P.δ i * e.z i) := fun i =>
    mul_pos (hc0 i) (mul_pos (hP.δ_pos i) (he' i).2.2.2)
  have hinf : 0 ≤ ∑ i, ∑ j, c i * (e.x i * P.W i j * e.y j)
      * hfun (s.x i / e.x i * (s.y j / e.y j) / (s.a i / e.a i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hc0 i).le (mul_nonneg (mul_nonneg (he' i).1.le
        (hP.W_nonneg i j)) (he' j).2.2.1.le))
        (hfun_nonneg (div_pos (mul_pos (rx i) (ry j)) (ra i)))
  have hdem : 0 ≤ ∑ i, c i * P.μ i * (hfun (e.x i / s.x i) + e.x i * hfun (s.x i / e.x i)
      + (1 - e.x i) * hfun (s.a i / e.a i / (s.y i / e.y i))) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hc0 i).le (hP.μ_nonneg i))
      (add_nonneg (add_nonneg (hfun_nonneg (div_pos (he' i).1 (hs' i).1))
        (mul_nonneg (he' i).1.le (hfun_nonneg (rx i))))
        (mul_nonneg (by linarith [e.sum_eq_one i, (he' i).2.1, (he' i).2.2.1, (he' i).2.2.2])
          (hfun_nonneg (div_pos (ra i) (ry i)))))
  -- the inequality for one city
  have hloss : ∀ i, ¬(s.x i / e.x i = 1 ∧ s.a i / e.a i = 1 ∧ s.y i / e.y i = 1 ∧
      s.z i / e.z i = 1) → 0 < loss (e.a i) (s.x i) (s.x i / e.x i) (s.a i / e.a i)
        (s.y i / e.y i) (s.z i / e.z i) := fun i hi => by
    obtain ⟨X0, A0, Y0, Z0⟩ := he' i
    have h1 := loss_pos X0 A0 Y0 Z0 (rx i) (ra i) (ry i) (rz i) (e.sum_eq_one i) (by
      rw [mul_div_cancel₀ _ X0.ne', mul_div_cancel₀ _ A0.ne', mul_div_cancel₀ _ Y0.ne',
        mul_div_cancel₀ _ Z0.ne']
      exact s.sum_eq_one i) hi
    rwa [mul_div_cancel₀ _ X0.ne'] at h1
  have hloss0 : ∀ i, 0 ≤ loss (e.a i) (s.x i) (s.x i / e.x i) (s.a i / e.a i)
      (s.y i / e.y i) (s.z i / e.z i) := fun i => by
    by_cases hi : s.x i / e.x i = 1 ∧ s.a i / e.a i = 1 ∧ s.y i / e.y i = 1 ∧ s.z i / e.z i = 1
    · obtain ⟨h1, h2, h3, h4⟩ := hi
      simp [h1, h2, h3, h4, loss, hfun_one]
    · exact (hloss i hi).le
  obtain ⟨i, hi⟩ : ∃ i, ¬(s.x i / e.x i = 1 ∧ s.a i / e.a i = 1 ∧ s.y i / e.y i = 1 ∧
      s.z i / e.z i = 1) := by
    by_contra! hall
    exact hne (Prod.ext
      (funext fun i => (div_eq_one_iff_eq (he' i).2.1.ne').1 (hall i).2.1) (Prod.ext
      (funext fun i => (div_eq_one_iff_eq (he' i).2.2.1.ne').1 (hall i).2.2.1)
      (funext fun i => (div_eq_one_iff_eq (he' i).2.2.2.ne').1 (hall i).2.2.2)))
  have hwan := Finset.sum_pos' (fun i (_ : i ∈ Finset.univ) => mul_nonneg (hD i).le (hloss0 i))
    ⟨i, Finset.mem_univ i, mul_pos (hD i) (hloss i hi)⟩
  rw [Vdot_eq hP hF hc he hs]
  linarith

end SIRS.Latency
