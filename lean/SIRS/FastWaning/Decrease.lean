module

public import SIRS.Dynamics.Positivity
public import SIRS.Dynamics.Equilibrium
public import SIRS.FastWaning.Barrier

@[expose] public section

/-!
# The largest relative deviation from the equilibrium decreases

Let `e` be an endemic equilibrium and `p i = y i / y* i - 1`, `q i = z i / z* i - 1` the relative
deviations in city `i`. For numbers `b i > 1` and `m i > 0` let `V` be the largest of

  `|p i|`,  `|q i| / b i`,  `|p i - q i| / m i`   over all cities `i`.

This file proves, one state at a time, that every one of these terms that attains the maximum is
decreasing, provided `b`, `m` satisfy the conditions in `Shape`. Differences to a sum of squares:
the cities are not added up, so no weights that depend on the network are needed.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι]

/-- Conditions on the shape of the function in one city with rates `γ`, `δ` and total infection
rate `w = ∑ j, W i j`. -/
structure Shape (γ δ w b m : ℝ) : Prop where
  one_lt_b : 1 < b
  m_pos : 0 < m
  /-- used where `|p|` is the largest term -/
  cond_p : γ * (m - 1) < δ
  /-- used where `|p - q| / m` is the largest term -/
  cond_pq : γ * (b + 1 - m) + w * max ((1 + γ / δ) * b - m) 0 < δ * m

/-- **The condition on the rates.** It holds if `γ ≤ δ`, and also for `δ` slightly below `γ`. -/
theorem exists_shape {γ δ w : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (h : (γ ^ 2 - δ ^ 2) * (w + δ) < 2 * γ * δ ^ 2) : ∃ b m, Shape γ δ w b m := by
  -- `b = 1`, `m = 1 + δ / γ` satisfies `cond_pq`, and the two other conditions with equality
  have h0 : γ * (1 + 1 - (1 + δ / γ)) + w * max ((1 + γ / δ) * 1 - (1 + δ / γ)) 0
      < δ * (1 + δ / γ) := by
    rcases le_total ((1 + γ / δ) * 1 - (1 + δ / γ)) 0 with hc | hc
    · rw [max_eq_right hc]
      have h1 : γ / δ ≤ δ / γ := by linarith
      rw [div_le_div_iff₀ hδ hγ] at h1
      have h2 : γ ≤ δ := by nlinarith
      have h3 : γ * (δ / γ) = δ := by field_simp
      have h4 : 0 < δ * (δ / γ) := by positivity
      nlinarith
    · rw [max_eq_left hc]
      have h1 : δ * (1 + δ / γ) - (γ * (1 + 1 - (1 + δ / γ))
          + w * ((1 + γ / δ) * 1 - (1 + δ / γ))) =
          (2 * γ * δ ^ 2 - (γ ^ 2 - δ ^ 2) * (w + δ)) / (γ * δ) := by
        field_simp
        ring
      have h2 : 0 < (2 * γ * δ ^ 2 - (γ ^ 2 - δ ^ 2) * (w + δ)) / (γ * δ) :=
        div_pos (by linarith) (by positivity)
      linarith
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), γ * ((1 + ε) + 1 - (1 + δ / γ - ε))
      + w * max ((1 + γ / δ) * (1 + ε) - (1 + δ / γ - ε)) 0 < δ * (1 + δ / γ - ε) := by
    have hl : Tendsto (fun ε : ℝ => γ * ((1 + ε) + 1 - (1 + δ / γ - ε))
        + w * max ((1 + γ / δ) * (1 + ε) - (1 + δ / γ - ε)) 0 - δ * (1 + δ / γ - ε)) (𝓝 0)
        (𝓝 (γ * ((1 + 0) + 1 - (1 + δ / γ - 0))
        + w * max ((1 + γ / δ) * (1 + 0) - (1 + δ / γ - 0)) 0 - δ * (1 + δ / γ - 0))) :=
      Continuous.tendsto (by fun_prop) 0
    refine (hl.eventually_lt_const (u := 0) ?_).mono fun ε hε => by linarith
    simp only [add_zero, sub_zero]
    linarith
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨h1, h2⟩, h3 : 0 < ε⟩ :=
    (((h1.filter_mono nhdsWithin_le_nhds).and h2).and self_mem_nhdsWithin).exists
  have h4 : 0 < δ / γ := div_pos hδ hγ
  refine ⟨1 + ε, 1 + δ / γ - ε, by linarith, by linarith, ?_, h1⟩
  have h5 : γ * (δ / γ) = δ := by field_simp
  nlinarith [mul_pos hγ h3]

/-! ### One city, one moment

`Y, X` are the infected and susceptible fractions at the equilibrium, `F` the force of infection
there. `x = X - Y * (p + γ / δ * q)` is the susceptible fraction, `f` the force of infection. The
derivatives are `p' = (x * f - γ * Y * (1 + p)) / Y` and `q' = δ * (p - q)`. -/

section Scalar

variable {γ δ w b m Y X F x f p q a : ℝ}

theorem face_p_upper (h : Shape γ δ w b m) (hγ : 0 < γ) (hδ : 0 < δ) (hY : 0 < Y) (hF : 0 < F)
    (hXF : X * F = γ * Y) (hx : x = X - Y * (p + γ / δ * q)) (hx0 : 0 ≤ x) (ha : 0 < a)
    (hf : f ≤ (1 + a) * F) (hp : p = a) (hpq : p - q ≤ m * a) :
    x * f - γ * Y * (1 + p) < 0 := by
  have h1 : 0 < p + γ / δ * q := by
    have h2 : γ * (p - q) ≤ γ * (m * a) := mul_le_mul_of_nonneg_left hpq hγ.le
    have h3 := mul_lt_mul_of_pos_right h.cond_p ha
    have h4 : 0 < δ * p + γ * q := by rw [hp] at h2 ⊢; nlinarith
    have h5 : p + γ / δ * q = (δ * p + γ * q) / δ := by field_simp
    rw [h5]; exact div_pos h4 hδ
  have h2 : x * f ≤ x * ((1 + a) * F) := mul_le_mul_of_nonneg_left hf hx0
  have h3 : 0 < Y * (p + γ / δ * q) * ((1 + a) * F) := by positivity
  have h4 : x * ((1 + a) * F) = γ * Y * (1 + a) - Y * (p + γ / δ * q) * ((1 + a) * F) := by
    rw [hx, ← hXF]; ring
  rw [hp] at *
  linarith

theorem face_p_lower (h : Shape γ δ w b m) (hγ : 0 < γ) (hδ : 0 < δ) (hY : 0 < Y) (hF : 0 < F)
    (hXF : X * F = γ * Y) (hx : x = X - Y * (p + γ / δ * q)) (hx0 : 0 ≤ x) (ha : 0 < a)
    (ha1 : a < 1) (hf : (1 - a) * F ≤ f) (hp : p = -a) (hpq : q - p ≤ m * a) :
    0 < x * f - γ * Y * (1 + p) := by
  have h1 : 0 < -(p + γ / δ * q) := by
    have h2 : γ * (q - p) ≤ γ * (m * a) := mul_le_mul_of_nonneg_left hpq hγ.le
    have h3 := mul_lt_mul_of_pos_right h.cond_p ha
    have h4 : 0 < -(δ * p + γ * q) := by rw [hp] at h2 ⊢; nlinarith
    have h5 : -(p + γ / δ * q) = -(δ * p + γ * q) / δ := by field_simp
    rw [h5]; exact div_pos h4 hδ
  have h2 : x * ((1 - a) * F) ≤ x * f := mul_le_mul_of_nonneg_left hf hx0
  have h3 : 0 < Y * -(p + γ / δ * q) * ((1 - a) * F) := by
    have : 0 < 1 - a := by linarith
    positivity
  have h4 : x * ((1 - a) * F) = γ * Y * (1 - a) + Y * -(p + γ / δ * q) * ((1 - a) * F) := by
    rw [hx, ← hXF]; ring
  rw [hp] at *
  linarith

theorem face_pq_upper (h : Shape γ δ w b m) (hγ : 0 < γ) (hδ : 0 < δ) (hY : 0 < Y)
    (hXF : X * F = γ * Y) (hX : 0 ≤ X) (hx : x = X - Y * (p + γ / δ * q)) (ha : 0 < a)
    (hf0 : 0 ≤ f) (hfw : f ≤ w) (hf : f ≤ (1 + a) * F) (hq : -(b * a) ≤ q)
    (hpq : p - q = m * a) :
    (x * f - γ * Y * (1 + p)) - Y * (δ * (p - q)) < 0 := by
  set M := max ((1 + γ / δ) * b - m) 0 with hM
  have hD : 0 < γ / δ := div_pos hγ hδ
  have h1 : -(p + γ / δ * q) ≤ M * a := by
    have h2 : ((1 + γ / δ) * b - m) * a ≤ M * a :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le
    have h3 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1 + γ / δ)
    nlinarith
  have hM0 : 0 ≤ M * a := mul_nonneg (le_max_right _ _) ha.le
  have h2 : -(p + γ / δ * q) * f ≤ w * M * a := by
    calc -(p + γ / δ * q) * f ≤ M * a * f := mul_le_mul_of_nonneg_right h1 hf0
      _ ≤ M * a * w := mul_le_mul_of_nonneg_left hfw hM0
      _ = _ := by ring
  have h3 : X * f ≤ γ * Y * (1 + a) := by
    calc X * f ≤ X * ((1 + a) * F) := mul_le_mul_of_nonneg_left hf hX
      _ = X * F * (1 + a) := by ring
      _ = _ := by rw [hXF]
  have h4 := mul_lt_mul_of_pos_right h.cond_pq ha
  have h5 : γ * (a - p) ≤ γ * ((b + 1 - m) * a) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ.le
  have h6 : γ * (a - p) + w * M * a - δ * (m * a) < 0 := by nlinarith
  have h7 := mul_neg_of_pos_of_neg hY h6
  have h8 := mul_le_mul_of_nonneg_left h2 hY.le
  rw [hpq, hx]
  nlinarith

theorem face_pq_lower (h : Shape γ δ w b m) (hγ : 0 < γ) (hδ : 0 < δ) (hY : 0 < Y)
    (hXF : X * F = γ * Y) (hX : 0 ≤ X) (hx : x = X - Y * (p + γ / δ * q)) (ha : 0 < a)
    (hf0 : 0 ≤ f) (hfw : f ≤ w) (hf : (1 - a) * F ≤ f) (hq : q ≤ b * a)
    (hpq : q - p = m * a) :
    0 < (x * f - γ * Y * (1 + p)) - Y * (δ * (p - q)) := by
  set M := max ((1 + γ / δ) * b - m) 0 with hM
  have hD : 0 < γ / δ := div_pos hγ hδ
  have h1 : p + γ / δ * q ≤ M * a := by
    have h2 : ((1 + γ / δ) * b - m) * a ≤ M * a :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le
    have h3 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 1 + γ / δ)
    nlinarith
  have hM0 : 0 ≤ M * a := mul_nonneg (le_max_right _ _) ha.le
  have h2 : (p + γ / δ * q) * f ≤ w * M * a := by
    calc (p + γ / δ * q) * f ≤ M * a * f := mul_le_mul_of_nonneg_right h1 hf0
      _ ≤ M * a * w := mul_le_mul_of_nonneg_left hfw hM0
      _ = _ := by ring
  have h3 : γ * Y * (1 - a) ≤ X * f := by
    calc γ * Y * (1 - a) = X * F * (1 - a) := by rw [hXF]
      _ = X * ((1 - a) * F) := by ring
      _ ≤ X * f := mul_le_mul_of_nonneg_left hf hX
  have h4 := mul_lt_mul_of_pos_right h.cond_pq ha
  have h5 : γ * (a + p) ≤ γ * ((b + 1 - m) * a) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ.le
  have h6 : γ * (a + p) + w * M * a - δ * (m * a) < 0 := by nlinarith
  have h7 := mul_neg_of_pos_of_neg hY h6
  have h8 := mul_le_mul_of_nonneg_left h2 hY.le
  have h9 : p - q = -(m * a) := by linarith
  rw [h9, hx]
  nlinarith

end Scalar

/-! ### The terms of the function -/

/-- Relative deviation of the infected in city `i`. -/
noncomputable def devY (e s : State ι) (i : ι) : ℝ := s.y i / e.y i - 1

/-- Relative deviation of the immune in city `i`. -/
noncomputable def devZ (e s : State ι) (i : ι) : ℝ := s.z i / e.z i - 1

/-- The six terms for every city. The factor `θ` is `1`; with `θ = 0` the term `-p`, which measures
how much infection is *missing*, is switched off. -/
noncomputable def term (θ : ℝ) (b m : ι → ℝ) (e : State ι) (k : ι × Fin 6) (s : State ι) : ℝ :=
  ![devY e s k.1, -(θ * devY e s k.1), devZ e s k.1 / b k.1, -(devZ e s k.1 / b k.1),
    (devY e s k.1 - devZ e s k.1) / m k.1, -((devY e s k.1 - devZ e s k.1) / m k.1)] k.2

/-- Their derivatives along solutions. -/
noncomputable def termDot (P : Params ι) (θ : ℝ) (b m : ι → ℝ) (e : State ι) (k : ι × Fin 6)
    (s : State ι) : ℝ :=
  ![P.dy s k.1 / e.y k.1, -(θ * (P.dy s k.1 / e.y k.1)), P.dz s k.1 / e.z k.1 / b k.1,
    -(P.dz s k.1 / e.z k.1 / b k.1),
    (P.dy s k.1 / e.y k.1 - P.dz s k.1 / e.z k.1) / m k.1,
    -((P.dy s k.1 / e.y k.1 - P.dz s k.1 / e.z k.1) / m k.1)] k.2

variable {P : Params ι} {e s : State ι} {θ : ℝ} {b m : ι → ℝ}

omit [Fintype ι] in
/-- The factor `θ` only matters for the term `-p`. -/
theorem term_eq_of_ne (θ θ' : ℝ) {k : ι × Fin 6} (hk : k.2 ≠ 1) :
    term θ b m e k s = term θ' b m e k s := by
  obtain ⟨i, k⟩ := k
  fin_cases k <;> simp_all [term]

theorem termDot_eq_of_ne (θ θ' : ℝ) {k : ι × Fin 6} (hk : k.2 ≠ 1) :
    termDot P θ b m e k s = termDot P θ' b m e k s := by
  obtain ⟨i, k⟩ := k
  fin_cases k <;> simp_all [termDot]

omit [Fintype ι] in
theorem continuous_term (k : ι × Fin 6) : Continuous (term θ b m e k) := by
  have hy : Continuous fun s : State ι => devY e s k.1 :=
    (((continuous_apply k.1).comp continuous_fst).div_const _).sub continuous_const
  have hz : Continuous fun s : State ι => devZ e s k.1 :=
    (((continuous_apply k.1).comp continuous_snd).div_const _).sub continuous_const
  obtain ⟨i, k⟩ := k
  fin_cases k
  · exact hy
  · exact (hy.const_mul θ).neg
  · exact hz.div_const _
  · exact (hz.div_const _).neg
  · exact (hy.sub hz).div_const _
  · exact ((hy.sub hz).div_const _).neg

theorem continuous_termDot (k : ι × Fin 6) : Continuous (termDot P θ b m e k) := by
  have hy : Continuous fun s : State ι => P.dy s k.1 / e.y k.1 :=
    ((continuous_apply k.1).comp (continuous_fst.comp P.contDiff_field.continuous)).div_const _
  have hz : Continuous fun s : State ι => P.dz s k.1 / e.z k.1 :=
    ((continuous_apply k.1).comp (continuous_snd.comp P.contDiff_field.continuous)).div_const _
  obtain ⟨i, k⟩ := k
  fin_cases k
  · exact hy
  · exact (hy.const_mul θ).neg
  · exact hz.div_const _
  · exact (hz.div_const _).neg
  · exact (hy.sub hz).div_const _
  · exact ((hy.sub hz).div_const _).neg

theorem hasDerivWithinAt_term {u : ℝ → State ι} (hu : P.IsSolution u) (k : ι × Fin 6) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => term θ b m e k (u τ)) (termDot P θ b m e k (u t)) (Ici 0) t := by
  have hy : HasDerivWithinAt (fun τ => devY e (u τ) k.1) (P.dy (u t) k.1 / e.y k.1) (Ici 0) t :=
    ((State.hasDerivWithinAt_y (hu t ht) k.1).div_const _).sub_const 1
  have hz : HasDerivWithinAt (fun τ => devZ e (u τ) k.1) (P.dz (u t) k.1 / e.z k.1) (Ici 0) t :=
    ((State.hasDerivWithinAt_z (hu t ht) k.1).div_const _).sub_const 1
  obtain ⟨i, k⟩ := k
  fin_cases k
  · exact hy
  · exact (hy.const_mul θ).neg
  · exact hz.div_const _
  · exact (hz.div_const _).neg
  · exact (hy.sub hz).div_const _
  · exact ((hy.sub hz).div_const _).neg

/-- **Every largest term decreases.** Let `a > 0` be the largest of the terms. The term `-p i`
may only be the largest one with `a < 1`, that is, if city `i` is not free of infection. -/
theorem termDot_neg (hP : P.Valid) (he : P.IsEndemic e)
    (hS : ∀ i, Shape (P.γ i) (P.δ i) (∑ j, P.W i j) (b i) (m i)) (hs : s.Admissible) {a : ℝ}
    (ha : 0 < a) (hle : ∀ k, term 1 b m e k s ≤ a) {k : ι × Fin 6} (hk : term 1 b m e k s = a)
    (h1 : k.2 = 1 → a < 1) : termDot P 1 b m e k s < 0 := by
  obtain ⟨i, k⟩ := k
  have hY := he.y_pos hP
  have hZ := he.z_pos hP i
  have hγ := hP.γ_pos i
  have hδ := hP.δ_pos i
  have hb : 0 < b i := one_pos.trans (hS i).one_lt_b
  have hm := (hS i).m_pos
  set p := devY e s i with hp
  set q := devZ e s i with hq
  have hyp : ∀ j, s.y j = e.y j * (1 + devY e s j) := fun j => by
    have := (hY j).ne'
    simp only [devY]; field_simp; ring
  have hzq : s.z i = e.z i * (1 + q) := by
    simp only [hq, devZ]; field_simp; ring
  have hez : e.z i = P.γ i / P.δ i * e.y i := by
    have := he.dz_eq_zero i
    simp only [Params.dz] at this
    field_simp
    linarith
  -- the force of infection
  set F := ∑ j, P.W i j * e.y j with hFdef
  set f := ∑ j, P.W i j * s.y j with hfdef
  have hXF : e.x i * F = P.γ i * e.y i := by
    have := he.dy_eq_zero i
    simp only [Params.dy] at this
    linarith
  have hX := he.x_pos hP i
  have hF : 0 < F := pos_of_mul_pos_right (hXF ▸ mul_pos hγ (hY i)) hX.le
  have hW := hP.irreducible.nonneg i
  have hf0 : 0 ≤ f := Finset.sum_nonneg fun j _ => mul_nonneg (hW j) (hs.y_nonneg j)
  have hfw : f ≤ ∑ j, P.W i j := Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (hW j) (hs.y_le_one j)
  have hfu : f ≤ (1 + a) * F := by
    rw [hFdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : devY e s j ≤ a := by simpa [term] using hle (j, 0)
    calc P.W i j * s.y j ≤ P.W i j * (e.y j * (1 + a)) := by
          rw [hyp j]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (hY j).le) (hW j)
      _ = _ := by ring
  have hfl : (1 - a) * F ≤ f := by
    rw [hFdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : -devY e s j ≤ a := by simpa [term] using hle (j, 1)
    calc (1 - a) * (P.W i j * e.y j) = P.W i j * (e.y j * (1 - a)) := by ring
      _ ≤ P.W i j * s.y j := by
          rw [hyp j]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (hY j).le) (hW j)
  have hx : s.x i = e.x i - e.y i * (p + P.γ i / P.δ i * q) := by
    simp only [State.x, hyp i, hzq, hez]; ring
  have hx0 := hs.x_nonneg i
  have hdy : P.dy s i = s.x i * f - P.γ i * e.y i * (1 + p) := by
    simp only [Params.dy, ← hfdef]; rw [hyp i]; ring
  have hdz : P.dz s i / e.z i = P.δ i * (p - q) := by
    have h2 : P.dz s i = P.δ i * e.z i * (p - q) := by
      simp only [Params.dz]; rw [hyp i, hzq, hez]; field_simp; ring
    rw [h2]; field_simp
  have hdpq : P.dy s i / e.y i - P.dz s i / e.z i =
      (s.x i * f - P.γ i * e.y i * (1 + p) - e.y i * (P.δ i * (p - q))) / e.y i := by
    have := (hY i).ne'
    rw [hdz, hdy]; field_simp
  -- the six bounds in this city
  have b0 : p ≤ a := by simpa [term] using hle (i, 0)
  have b1 : -p ≤ a := by simpa [term] using hle (i, 1)
  have b2 : q ≤ b i * a := by
    have : q / b i ≤ a := by simpa [term] using hle (i, 2)
    rwa [div_le_iff₀' hb] at this
  have b3 : -(b i * a) ≤ q := by
    have : -(q / b i) ≤ a := by simpa [term] using hle (i, 3)
    rw [← neg_div, div_le_iff₀' hb] at this
    linarith
  have b4 : p - q ≤ m i * a := by
    have : (p - q) / m i ≤ a := by simpa [term] using hle (i, 4)
    rwa [div_le_iff₀' hm] at this
  have b5 : q - p ≤ m i * a := by
    have : -((p - q) / m i) ≤ a := by simpa [term] using hle (i, 5)
    rw [← neg_div, div_le_iff₀' hm] at this
    linarith
  have hba := mul_lt_mul_of_pos_right (hS i).one_lt_b ha
  fin_cases k
  · change p = a at hk
    change P.dy s i / e.y i < 0
    rw [hdy]
    exact div_neg_of_neg_of_pos
      (face_p_upper (hS i) hγ hδ (hY i) hF hXF hx hx0 ha hfu hk b4) (hY i)
  · change -(1 * p) = a at hk
    change -(1 * (P.dy s i / e.y i)) < 0
    rw [hdy, one_mul, neg_lt_zero]
    exact div_pos (face_p_lower (hS i) hγ hδ (hY i) hF hXF hx hx0 ha (h1 rfl) hfl
      (by linarith) b5) (hY i)
  · change q / b i = a at hk
    change P.dz s i / e.z i / b i < 0
    rw [div_eq_iff hb.ne'] at hk
    rw [hdz]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ (by linarith)) hb
  · change -(q / b i) = a at hk
    change -(P.dz s i / e.z i / b i) < 0
    rw [← neg_div, div_eq_iff hb.ne'] at hk
    rw [hdz, neg_lt_zero]
    exact div_pos (mul_pos hδ (by linarith)) hb
  · change (p - q) / m i = a at hk
    change (P.dy s i / e.y i - P.dz s i / e.z i) / m i < 0
    rw [div_eq_iff hm.ne', mul_comm] at hk
    rw [hdpq]
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (face_pq_upper (hS i) hγ hδ (hY i) hXF hX.le hx ha hf0 hfw hfu b3 hk) (hY i)) hm
  · change -((p - q) / m i) = a at hk
    change -((P.dy s i / e.y i - P.dz s i / e.z i) / m i) < 0
    rw [← neg_div, div_eq_iff hm.ne', mul_comm] at hk
    rw [hdpq, neg_lt_zero]
    exact div_pos (div_pos
      (face_pq_lower (hS i) hγ hδ (hY i) hXF hX.le hx ha hf0 hfw hfl b2 (by linarith)) (hY i)) hm

end SIRS
