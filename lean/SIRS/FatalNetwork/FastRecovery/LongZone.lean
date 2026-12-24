module

public import SIRS.FatalNetwork.FastRecovery.LongFilters
public import SIRS.FatalNetwork.Linear

@[expose] public section

/-!
# Longer immunity: the zone

On a path new infections, `a` and `y` are positive. This bounds the averages over the past from one side, and from some
time on the state lies in `zone θ` for every `1 < θ`. If `θ` is close to `1`, the two conditions of the kernel inequality hold
in the zone (`zeta_pos`, `le_M`).
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

/-- The bound for the difference of two averages, where `n` is the third rate. -/
noncomputable def low (C : City) (n : ℝ) : ℝ :=
  C.J / C.X * (n + C.μ) / ((C.α + C.κ + C.dA + C.μ) * (C.γ + C.dY + C.μ) * (C.μ + (C.δ + C.dZ + C.ν)))

/-- The zone. The additional variables are averages with the rates `l₂ + μ` and `l₃ + μ`. -/
noncomputable def zone (C : City) (l₁ l₂ l₃ θ : ℝ) : Set Pt :=
  {q | C.μ / (2 * (l₁ + C.μ)) ≤ C.av₁ l₁ q ∧ -(θ * ((l₂ + C.μ) * C.low l₃)) ≤ C.av₁ l₁ q - q.1 / C.X ∧
    -(θ * ((l₂ - l₁) * C.low l₃)) ≤ C.av₁ l₁ q - C.av l₂ q.2.2.2.2.1 ∧
    -(θ * ((l₃ - l₁) * C.low l₂)) ≤ C.av₁ l₁ q - C.av l₃ q.2.2.2.2.2}

variable {C : City}

namespace Ok

variable (h : C.Ok) {l₁ l₂ l₃ : ℝ}

include h

theorem low_pos {n : ℝ} (hn : 0 < n) : 0 < C.low n := by
  have := h.X_pos; have := h.J_pos; have := h.α_pos; have := h.κ_nonneg; have := h.dA_nonneg
  have := h.γμ_pos; have := h.dY_nonneg; have := h.δμ_pos; have := h.dZ_nonneg; have := h.ν_nonneg
  have := h.μ_nonneg
  have h1 : 0 < C.α + C.κ + C.dA + C.μ := by linarith
  have h2 : 0 < C.γ + C.dY + C.μ := by linarith
  have h3 : 0 < C.μ + (C.δ + C.dZ + C.ν) := by linarith
  have h4 : 0 < n + C.μ := by linarith
  unfold low; positivity

/-- The lower bound for `ill`. -/
theorem ill_ge {n : ℝ} (hn : C.γ + C.dY ≤ n) {q : Pt} (ha : 0 ≤ q.2.1) (hy : 0 ≤ q.2.2.1) :
    -((C.μ + (C.δ + C.dZ + C.ν)) * C.low n) ≤ C.ill n q := by
  have hX := h.X_pos; have hJ := h.J_pos; have hα := h.α_pos; have := h.κ_nonneg; have := h.dA_nonneg
  have := h.γμ_pos; have := h.dY_nonneg; have := h.δμ_pos; have := h.dZ_nonneg; have := h.ν_nonneg
  have h1 : 0 < C.α + C.κ + C.dA + C.μ := by linarith [h.μ_nonneg]
  have h2 : 0 < C.γ + C.dY + C.μ := by linarith
  have h3 : 0 < C.μ + (C.δ + C.dZ + C.ν) := by linarith
  have e : (C.μ + (C.δ + C.dZ + C.ν)) * C.low n = C.A / C.X + (n - (C.γ + C.dY)) * C.Y / (C.α * C.X) := by
    have e1 : C.J = (C.α + C.κ + C.dA + C.μ) * C.A := by rw [h.eqA]; ring
    have e2 : C.A = (C.γ + C.dY + C.μ) * C.Y / C.α := by
      rw [eq_div_iff hα.ne']; linarith [h.eqY]
    unfold low
    rw [e1, e2]; field_simp; ring
  have h4 : 0 ≤ q.2.1 / C.X := by positivity
  have h5 : 0 ≤ (n - (C.γ + C.dY)) * q.2.2.1 / (C.α * C.X) :=
    div_nonneg (mul_nonneg (by linarith) hy) (by positivity)
  have e3 : C.ill n q = q.2.1 / C.X + (n - (C.γ + C.dY)) * q.2.2.1 / (C.α * C.X)
      - (C.A / C.X + (n - (C.γ + C.dY)) * C.Y / (C.α * C.X)) := by unfold ill; ring
  rw [e, e3]; linarith

variable (hl : C.Rates l₁ l₂ l₃)

include hl

/-- The lower bound for the input of `av₁ - x / X`. -/
theorem head_ge {q : Pt} (ha : 0 ≤ q.2.1) (hy : 0 ≤ q.2.2.1) {j : ℝ} (hj : 0 ≤ j) :
    -((C.μ + (C.δ + C.dZ + C.ν)) * ((l₂ + C.μ) * C.low l₃)) ≤ (C.δ + C.dZ - l₁) * (q.2.1 - C.A) / C.X
        + C.γ * C.δ * (q.2.2.1 - C.Y) / ((C.γ + C.dY - l₁) * C.X) + (j - C.J) / C.X := by
  have hX := h.X_pos; have hJ := h.J_pos; have hα := h.α_pos; have := h.κ_nonneg; have := h.dA_nonneg
  have := h.γμ_pos; have := h.dY_nonneg; have := h.δμ_pos; have := h.dZ_nonneg; have := h.ν_nonneg
  have hγ := h.γ_nonneg; have hδ := h.δ_nonneg
  have h1 : 0 < C.α + C.κ + C.dA + C.μ := by linarith [h.μ_nonneg]
  have h2 : 0 < C.γ + C.dY + C.μ := by linarith
  have h3 : 0 < C.μ + (C.δ + C.dZ + C.ν) := by linarith
  have hP := sub_pos.2 hl.lt_P
  have hH := sub_pos.2 hl.lt_H
  have e : (C.μ + (C.δ + C.dZ + C.ν)) * ((l₂ + C.μ) * C.low l₃) = (C.δ + C.dZ - l₁) * C.A / C.X
      + C.γ * C.δ * C.Y / ((C.γ + C.dY - l₁) * C.X) + C.J / C.X := by
    have e1 : C.J = (C.α + C.κ + C.dA + C.μ) * C.A := by rw [h.eqA]; ring
    have e2 : C.A = (C.γ + C.dY + C.μ) * C.Y / C.α := by
      rw [eq_div_iff hα.ne']; linarith [h.eqY]
    have e3 : C.γ * C.δ * C.Y / ((C.γ + C.dY - l₁) * C.X)
        = (l₂ - (C.γ + C.dY)) * (l₃ - (C.γ + C.dY)) * C.Y / (C.α * C.X) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination -(C.Y * C.X) * hl.prod_P
    have e4 : C.δ + C.dZ - l₁ = l₂ + l₃ - (C.α + C.κ + C.dA) - (C.γ + C.dY) := by linarith [hl.sum]
    unfold low
    rw [e3, e4, e1, e2]; field_simp; ring
  have h4 : 0 ≤ (C.δ + C.dZ - l₁) * q.2.1 / C.X := by positivity
  have h5 : 0 ≤ C.γ * C.δ * q.2.2.1 / ((C.γ + C.dY - l₁) * C.X) := by positivity
  have h6 : 0 ≤ j / C.X := by positivity
  have e5 : (C.δ + C.dZ - l₁) * (q.2.1 - C.A) / C.X
        + C.γ * C.δ * (q.2.2.1 - C.Y) / ((C.γ + C.dY - l₁) * C.X) + (j - C.J) / C.X
      = (C.δ + C.dZ - l₁) * q.2.1 / C.X + C.γ * C.δ * q.2.2.1 / ((C.γ + C.dY - l₁) * C.X) + j / C.X
        - ((C.δ + C.dZ - l₁) * C.A / C.X + C.γ * C.δ * C.Y / ((C.γ + C.dY - l₁) * C.X) + C.J / C.X) := by ring
  rw [e, e5]; linarith

theorem zone_isZone (hμ : 0 < C.μ) (hν : C.ν = 0 ∨ C.dZ = 0) {θ : ℝ} (hθ : 1 < θ) :
    C.Zone (l₂ + C.μ) (l₃ + C.μ) (C.zone l₁ l₂ l₃ θ) := by
  have hX := h.X_pos
  have h1 := hl.pos
  have h2 : 0 < l₂ := by linarith [hl.lt_P, hl.P_lt]
  have h3 : 0 < l₃ := by linarith [hl.lt_R, hl.R_lt]
  have h12 : 0 < l₂ - l₁ := by linarith [hl.lt_P, hl.P_lt]
  have h13 : 0 < l₃ - l₁ := by linarith [hl.lt_R, hl.R_lt]
  have b2 := h.low_pos h2
  have b3 := h.low_pos h3
  have hP₂ : C.γ + C.dY - l₂ ≠ 0 := by have := hl.P_lt; intro h; linarith
  have hP₃ : C.γ + C.dY - l₃ ≠ 0 := by have := hl.P_lt; have := hl.lt_R; have := hl.R_lt; intro h; linarith
  have hm2 : 0 < l₂ + C.μ := by linarith
  have hm3 : 0 < l₃ + C.μ := by linarith
  have hE : 0 < C.μ + (C.δ + C.dZ + C.ν) := by linarith [h.E_pos hl]
  have k0 : 0 < (l₂ + C.μ) * C.low l₃ := by positivity
  have k2 : 0 < (l₂ - l₁) * C.low l₃ := by positivity
  have k3 : 0 < (l₃ - l₁) * C.low l₂ := by positivity
  have c1 := continuous_av₁ (C := C) l₁
  have c2 := continuous_av (C := C) l₂
  have c3 := continuous_av (C := C) l₃
  refine ⟨?_, ?_, ?_⟩
  · exact (isClosed_le continuous_const c1).inter ((isClosed_le continuous_const
      (show Continuous fun q : Pt => C.av₁ l₁ q - q.1 / C.X by fun_prop)).inter
      ((isClosed_le continuous_const (show Continuous fun q : Pt => C.av₁ l₁ q - C.av l₂ q.2.2.2.2.1 by fun_prop)).inter
        (isClosed_le continuous_const (show Continuous fun q : Pt => C.av₁ l₁ q - C.av l₃ q.2.2.2.2.2 by fun_prop))))
  · have e1 : C.av₁ l₁ C.rest = 1 := av₁_rest l₁
    have e2 : C.av l₂ C.rest.2.2.2.2.1 = 1 := av_one hm2.ne'
    have e3 : C.av l₃ C.rest.2.2.2.2.2 = 1 := av_one hm3.ne'
    have e4 : C.rest.1 / C.X = 1 := div_self hX.ne'
    have i1 : ∀ᶠ q in 𝓝 C.rest, C.μ / (2 * (l₁ + C.μ)) < C.av₁ l₁ q := by
      refine c1.continuousAt.eventually_const_lt ?_
      rw [e1, div_lt_one (by positivity)]; linarith
    have i2 : ∀ᶠ q : Pt in 𝓝 C.rest, -(θ * ((l₂ + C.μ) * C.low l₃)) < C.av₁ l₁ q - q.1 / C.X := by
      refine (show Continuous fun q : Pt => C.av₁ l₁ q - q.1 / C.X by fun_prop).continuousAt.eventually_const_lt ?_
      change _ < C.av₁ l₁ C.rest - C.rest.1 / C.X
      rw [e1, e4]; have := mul_pos (by linarith : 0 < θ) k0; linarith
    have i3 : ∀ᶠ q : Pt in 𝓝 C.rest, -(θ * ((l₂ - l₁) * C.low l₃)) < C.av₁ l₁ q - C.av l₂ q.2.2.2.2.1 := by
      refine (show Continuous fun q : Pt => C.av₁ l₁ q - C.av l₂ q.2.2.2.2.1 by
        fun_prop).continuousAt.eventually_const_lt ?_
      change _ < C.av₁ l₁ C.rest - C.av l₂ C.rest.2.2.2.2.1
      rw [e1, e2]; have := mul_pos (by linarith : 0 < θ) k2; linarith
    have i4 : ∀ᶠ q : Pt in 𝓝 C.rest, -(θ * ((l₃ - l₁) * C.low l₂)) < C.av₁ l₁ q - C.av l₃ q.2.2.2.2.2 := by
      refine (show Continuous fun q : Pt => C.av₁ l₁ q - C.av l₃ q.2.2.2.2.2 by
        fun_prop).continuousAt.eventually_const_lt ?_
      change _ < C.av₁ l₁ C.rest - C.av l₃ C.rest.2.2.2.2.2
      rw [e1, e3]; have := mul_pos (by linarith : 0 < θ) k3; linarith
    filter_upwards [i1, i2, i3, i4] with q j1 j2 j3 j4
    exact ⟨j1.le, j2.le, j3.le, j4.le⟩
  · intro x a y z j t₁ t₂ hp ht₁ ht₂
    let q : ℝ → Pt := fun t => (x t, a t, y t, z t, t₁ t, t₂ t)
    have hq : ∀ t, 0 < t → C.Moves (l₂ + C.μ) (l₃ + C.μ) q (j t) t := fun t ht =>
      ⟨left_deriv (hp.dx t ht.le) ht, left_deriv (hp.da t ht.le) ht, left_deriv (hp.dy t ht.le) ht,
        left_deriv (hp.dz t ht.le) ht, left_deriv (ht₁ t ht.le) ht, left_deriv (ht₂ t ht.le) ht⟩
    have qc : ContinuousOn q (Ici 0) := fun t ht =>
      (hp.dx t ht).continuousWithinAt.prodMk ((hp.da t ht).continuousWithinAt.prodMk
        ((hp.dy t ht).continuousWithinAt.prodMk ((hp.dz t ht).continuousWithinAt.prodMk
          ((ht₁ t ht).continuousWithinAt.prodMk (ht₂ t ht).continuousWithinAt))))
    -- the errors tend to zero
    have err0 : ∀ (l : ℝ) (τ : ℝ → ℝ), 0 < l + C.μ → C.γ + C.dY - l ≠ 0 →
        (C.δ + C.dZ - l) * (C.α + C.κ + C.dA - l) * (C.γ + C.dY - l)
          - C.δ * (C.κ * (C.γ + C.dY - l) + C.α * C.γ) = 0 →
        (∀ t, 0 ≤ t → HasDerivWithinAt τ ((l + C.μ) * (x t / C.X - τ t)) (Ici 0) t) →
        Tendsto (fun t => |C.err l (τ t) (q t)|) atTop (𝓝 0) := fun l τ hm hP hpol hτ => by
      have hc : ContinuousOn (fun t => C.err l (τ t) (q t)) (Ici 0) := by
        have e1 : ContinuousOn τ (Ici 0) := fun t ht => (hτ t ht).continuousWithinAt
        have e2 := continuous_phi (C := C) l
        have e3 := continuous_av (C := C) l
        exact (e2.comp_continuousOn qc).sub (continuousOn_const.mul ((e3.comp_continuousOn e1).sub continuousOn_const))
      refine tendsto_of_filter (g := fun _ => 0) hm hc.abs (fun _ _ => abs_nonneg _) tendsto_const_nhds fun t ht => ?_
      rw [add_zero]
      exact LDini.abs (h.err_deriv hν hP hm.ne' hpol (hq t ht) (left_deriv (hτ t ht.le) ht))
    -- a function with a lower bound for its input
    have lower : ∀ (F : Pt → ℝ) (g e : ℝ → ℝ) (c b : ℝ), Continuous F → 0 < c → 0 < b →
        (∀ t, 0 < t → HasDerivWithinAt (fun u => F (q u)) (-(c * F (q t)) + (g t + e t)) (Iic t) t) →
        (∀ t, 0 < t → -(c * b) ≤ g t) → Tendsto (fun t => |e t|) atTop (𝓝 0) →
        ∀ᶠ t in atTop, -(θ * b) ≤ F (q t) := fun F g e c b hF hc hb hd hg he => by
      have h5 : 0 < c * ((θ - 1) / 2 * b) := by
        have : 0 < θ - 1 := by linarith
        positivity
      have h6 := eventually_le_of_filter (f := fun t => -F (q t)) (g := fun t => -(g t + e t)) (c := c)
        (b := (1 + θ) / 2 * b) (b' := θ * b) hc (hF.comp_continuousOn qc).neg ?_
        (mul_lt_mul_of_pos_right (by linarith) hb) fun t ht => (LDini.of_deriv (hd t ht).neg).mono (le_of_eq (by ring))
      · filter_upwards [h6] with t ht
        linarith
      · filter_upwards [he.eventually_lt_const h5, eventually_gt_atTop 0] with t h7 h8
        have := hg t h8
        have := neg_abs_le (e t)
        linarith
    have z0 : Tendsto (fun _ : ℝ => |(0 : ℝ)|) atTop (𝓝 0) := by simp
    have r2 := lower (fun q => C.av₁ l₁ q - q.1 / C.X) (fun t => (C.δ + C.dZ - l₁) * ((q t).2.1 - C.A) / C.X
        + C.γ * C.δ * ((q t).2.2.1 - C.Y) / ((C.γ + C.dY - l₁) * C.X) + (j t - C.J) / C.X) (fun _ => 0)
      _ _ (by fun_prop) hE k0 (fun t ht => by rw [add_zero]; exact h.head_deriv hl hν (hq t ht))
      (fun t ht => h.head_ge hl (hp.a_pos t ht.le).le (hp.y_pos t ht.le).le (hp.j_pos t ht.le).le) z0
    have r3 := lower (fun q => C.av₁ l₁ q - C.av l₂ q.2.2.2.2.1) (fun t => (l₂ - l₁) * C.ill l₃ (q t))
      (fun t => C.err l₂ (t₁ t) (q t)) _ _ (by fun_prop) hE k2
      (fun t ht => h.gap_deriv hl hν hP₂ hm2.ne' hl.prod_P (hq t ht) (left_deriv (ht₁ t ht.le) ht))
      (fun t ht => by
        have := mul_le_mul_of_nonneg_left (h.ill_ge (n := l₃) (q := q t) (by linarith [hl.P_lt, hl.lt_R, hl.R_lt])
          (hp.a_pos t ht.le).le (hp.y_pos t ht.le).le) h12.le
        linarith) (err0 l₂ t₁ hm2 hP₂ hl.poly₂ ht₁)
    have r4 := lower (fun q => C.av₁ l₁ q - C.av l₃ q.2.2.2.2.2) (fun t => (l₃ - l₁) * C.ill l₂ (q t))
      (fun t => C.err l₃ (t₂ t) (q t)) _ _ (by fun_prop) hE k3
      (fun t ht => h.gap_deriv hl hν hP₃ hm3.ne' (by rw [← hl.prod_P]; ring) (hq t ht) (left_deriv (ht₂ t ht.le) ht))
      (fun t ht => by
        have := mul_le_mul_of_nonneg_left (h.ill_ge (n := l₂) (q := q t) hl.P_lt.le
          (hp.a_pos t ht.le).le (hp.y_pos t ht.le).le) h13.le
        linarith) (err0 l₃ t₂ hm3 hP₃ hl.poly₃ ht₂)
    have r1 : ∀ᶠ t in atTop, C.μ / (2 * (l₁ + C.μ)) ≤ C.av₁ l₁ (q t) := by
      have hm1 : 0 < l₁ + C.μ := by linarith
      have h6 := eventually_le_of_filter (f := fun t => -C.av₁ l₁ (q t)) (g := fun t => -(l₁ * (x t / C.X) + C.μ))
        (c := l₁ + C.μ) (b := -(C.μ / (l₁ + C.μ))) (b' := -(C.μ / (2 * (l₁ + C.μ)))) hm1
        (c1.comp_continuousOn qc).neg ?_ ?_ fun t ht =>
          (LDini.of_deriv (h.av₁_deriv hl hν (hq t ht)).neg).mono (le_of_eq ?_)
      · filter_upwards [h6] with t ht
        linarith
      · filter_upwards [eventually_ge_atTop 0] with t ht
        have := mul_nonneg h1.le (div_pos (hp.x_pos t ht) hX).le
        have e : (l₁ + C.μ) * -(C.μ / (l₁ + C.μ)) = -C.μ := by field_simp
        rw [e]; linarith
      · refine neg_lt_neg (div_lt_div_of_pos_left hμ hm1 (by linarith))
      · change -(l₁ * (x t / C.X - _) + _) = _
        ring
    filter_upwards [r1, r2, r3, r4] with t s1 s2 s3 s4
    exact ⟨s1, s2, s3, s4⟩

end Ok

end SIRS.FatalNetwork.City
