module

public import SIRS.FatalNetwork.DeathUnits
public import SIRS.FatalNetwork.Envelope

@[expose] public section

/-!
# The function of a city with deaths

`Ok.hasCert_deaths`: a city that satisfies (B) and in which somebody dies from the disease has a function `U`.
It is `φ / Γ` times the sum of the envelope of `SIRS/FatalNetwork/Envelope.lean` and of the usual logarithmic term
of the two infectious stages.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

variable {C : City}

/-- The logarithmic term of the two stages. -/
theorem exists_ratio_store {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hθ : 0 < θ) : ∃ G : ℝ → ℝ,
    (∀ r, 0 < r → HasDerivAt G (VaccinatedNetwork.cut ε (θ * (r - 1)) / r) r) ∧ G 1 = 0 ∧ ∀ r, 0 < r → 0 ≤ G r := by
  have hwc : Continuous fun r => VaccinatedNetwork.cut ε (θ * (r - 1)) :=
    (VaccinatedNetwork.continuous_cut hε).comp (by fun_prop)
  obtain ⟨G, hG, hG1, hGp⟩ := VaccinatedNetwork.exists_primitive
    (g := fun r => VaccinatedNetwork.cut ε (θ * (r - 1)) / r) one_pos
    (hwc.continuousOn.div continuousOn_id fun r hr => (mem_Ioi.1 hr).ne')
    (fun r hr0 hr1 => div_neg_of_neg_of_pos
      (VaccinatedNetwork.cut_neg hε hε1 (mul_neg_of_pos_of_neg hθ (by linarith))) hr0)
    (fun r hr1 => div_pos (VaccinatedNetwork.cut_pos (mul_pos hθ (by linarith))) (by linarith))
  refine ⟨G, hG, hG1, fun r hr => ?_⟩
  by_cases h : r = 1
  · rw [h, hG1]
  · exact (hGp r hr h).le

/-- The derivative of the ratio of the two stages. -/
theorem Ok.ratio_deriv (h : C.Ok) {p₁ p₂ : ℝ} {q : ℝ → Pt} {j t : ℝ} (hq : C.Moves p₁ p₂ q j t)
    (ha : 0 < (q t).2.1) (hy : 0 < (q t).2.2.1) {G : ℝ → ℝ} {w : ℝ}
    (hG : HasDerivAt G (w / ((q t).2.1 / C.A / ((q t).2.2.1 / C.Y))) ((q t).2.1 / C.A / ((q t).2.2.1 / C.Y))) :
    HasDerivWithinAt (fun s => G ((q s).2.1 / C.A / ((q s).2.2.1 / C.Y)))
      (w * (C.J / C.A * (j / C.J / ((q t).2.1 / C.A) - 1)
        - (C.γ + C.μ + C.dY) * ((q t).2.1 / C.A / ((q t).2.2.1 / C.Y) - 1))) (Iic t) t := by
  have hA := h.A_pos.ne'
  have hY := h.Y_pos.ne'
  have hJ := h.J_pos.ne'
  have e1 : C.α = (C.γ + C.μ + C.dY) * C.Y / C.A := by rw [eq_div_iff hA]; exact h.eqY
  have e2 : C.α + C.κ + C.μ + C.dA = C.J / C.A := by rw [eq_div_iff hA]; exact h.eqA.symm
  have h1 := (hq.a.div_const C.A).div (hq.y.div_const C.Y) (div_pos hy h.Y_pos).ne'
  refine (hG.comp_hasDerivWithinAt_of_eq t h1 rfl).congr_deriv ?_
  have ha' := ha.ne'
  have hy' := hy.ne'
  rw [e2]
  nth_rw 1 [e1]
  field_simp

theorem Ok.hasCert_deaths (h : C.Ok) (hB : C.CondB) (hδ : 0 < C.δ) (hd : ¬C.NoDeaths) : C.HasCert := by
  have hX := h.X_pos
  have hA := h.A_pos
  have hY := h.Y_pos
  have hJ := h.J_pos
  refine ⟨1, 2, 1 + 1 / C.X, ⟨one_pos, one_lt_two, by have : 0 < 1 / C.X := by positivity
                                                      linarith, Or.inl ?_⟩, fun ξ hξ => ?_⟩
  · have : (1 + 1 / C.X) * C.X = C.X + 1 := by field_simp
    linarith
  obtain ⟨ρ, φy, φ, M, Γ, w⟩ := h.exists_weights hB hδ hd
  have hU := w.units h hB hδ
  have hρ := w.ρ_pos
  have hφy := w.φy_pos
  have hφ := w.φ_pos
  have hM := w.M_pos
  have hΓ := w.Γ_pos
  have hZ : 0 < C.Z := by
    have h1 := hU.zs_pos
    rw [div_pos_iff_of_pos_right hM] at h1
    exact pos_of_mul_pos_right h1 hρ.le
  -- short names for the numbers of the units
  obtain ⟨as, has⟩ : ∃ as, as = φ * C.A / M := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = φ * C.X / M := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = C.ν * C.X / (φ * C.J) := ⟨_, rfl⟩
  obtain ⟨zs, hzs⟩ : ∃ zs, zs = ρ * C.Z / M := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (ρ * C.κ / φ + C.μ) / Γ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (C.γ + C.dY + C.μ) / Γ := ⟨_, rfl⟩
  obtain ⟨δ, hδ'⟩ : ∃ δ, δ = (C.δ + C.dZ) / Γ := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = C.μ / Γ := ⟨_, rfl⟩
  have hsize := fun x a y z => w.size_eq h (x := x) (a := a) (y := y) (z := z) hZ.ne'
  have hsd := fun x a y z j => w.size_deriv h (x := x) (a := a) (y := y) (z := z) (j := j) hZ.ne'
  have him := fun x a y z => w.immune_deriv h (x := x) (a := a) (y := y) (z := z) hZ.ne'
  have hdr := fun x z => w.drift_eq h (x := x) (z := z) hZ.ne'
  rw [← has, ← hκ, ← hγ, ← hℓ, ← hn, ← hzs, ← hδ', ← hμ] at hU
  simp only [← has, ← hκ, ← hγ, ← hℓ, ← hn, ← hzs, ← hδ', ← hμ] at hsize hsd him hdr
  have hℓ0 := hU.ℓ_pos
  have hn0 := hU.n_nonneg
  have hzs0 := hU.zs_pos
  have has0 := hU.stages.as_pos
  have has1 := sub_pos.2 hU.stages.as_lt
  obtain ⟨ε, hε, hε1, hineq⟩ := hU.exists_eps
  have hγ1 := hU.stages.one_le_γ
  obtain ⟨Gr, hGr, hGr1, hGr0⟩ := exists_ratio_store hε hε1 (by positivity : 0 < γ * as)
  obtain ⟨G, hG, hG1, hG0, hGh⟩ := exists_storage hℓ0 hn0
  obtain ⟨Φ, hΦc, hΦ0, hΦ1, hΦ⟩ := exists_envelope hℓ0 hn0 hzs0 (by linarith : zs < 1 + ℓ + zs) hU.ψ_pos hU.ψ_lt hG
    hG1 hG0 hGh
  let S : Pt → ℝ := fun q => (φ * q.1 + φ * q.2.1 + φy * q.2.2.1 + ρ * q.2.2.2.1) / M
  let T : Pt → ℝ := fun q => q.2.1 / C.A / (q.2.2.1 / C.Y)
  let R := C.region 1 2 (1 + 1 / C.X) ξ
  have hR : ∀ q ∈ R, 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2.1 := fun q hq => by
    obtain ⟨h1, -, h2, h3, h4, -⟩ := hq
    refine ⟨hξ.trans_le h1, h2, h3, ?_⟩
    rcases h4 hδ.ne' with h5 | h5
    · exact absurd h5.1 hd
    · exact h5.2.1
  have hT : ∀ q ∈ R, 0 < T q := fun q hq => by
    obtain ⟨-, h2, h3, -⟩ := hR q hq
    exact div_pos (div_pos h2 hA) (div_pos h3 hY)
  have henv : ∀ q ∈ R, (S q, q.2.2.2.1 / C.Z) ∈ envSet zs := fun q hq => by
    obtain ⟨h1, h2, h3, h4⟩ := hR q hq
    refine ⟨div_pos h4 hZ, ?_⟩
    change zs * (q.2.2.2.1 / C.Z) < S q
    have : S q = _ := hsize q.1 q.2.1 q.2.2.1 q.2.2.2.1
    rw [this]
    have : 0 < as * (q.2.1 / C.A) + (1 - as) * (q.2.2.1 / C.Y) + ℓ * (q.1 / C.X) := by positivity
    linarith
  refine ⟨fun q => φ / Γ * (Φ (S q, q.2.2.2.1 / C.Z) + as * Gr (T q)), ?_, fun q hq => ?_, ?_,
    fun q j t hj hq hqR hqn => ?_⟩
  · -- continuity
    have c1 : ContinuousOn (fun q : Pt => (S q, q.2.2.2.1 / C.Z)) R :=
      Continuous.continuousOn (by fun_prop)
    have c2 : ContinuousOn T R := by
      refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
      exact fun q hq => (div_pos (hR q hq).2.2.1 hY).ne'
    have c3 : ContinuousOn Gr (Ioi 0) := fun r hr => (hGr r hr).continuousAt.continuousWithinAt
    exact continuousOn_const.mul ((hΦc.comp c1 henv).add (continuousOn_const.mul (c3.comp c2 hT)))
  · have h1 := hΦ0 _ (henv q hq)
    have h2 := hGr0 _ (hT q hq)
    positivity
  · have h1 : S C.rest = 1 + ℓ + zs := by
      have : S C.rest = _ := hsize C.X C.A C.Y C.Z
      rw [this, div_self hX.ne', div_self hA.ne', div_self hY.ne', div_self hZ.ne']; ring
    have h2 : T C.rest = 1 := by
      change C.A / C.A / (C.Y / C.Y) = 1
      rw [div_self hA.ne', div_self hY.ne', div_one]
    have h3 : C.rest.2.2.2.1 / C.Z = 1 := div_self hZ.ne'
    simp only [h1, h2, h3, hΦ1, hGr1]
    ring
  · obtain ⟨hx0, ha0, hy0, hz0⟩ := hR _ hqR
    obtain ⟨A, hA0, hfo, hder⟩ := hΦ _ (henv _ hqR)
    have dS : HasDerivWithinAt (fun s => S (q s)) _ (Iic t) t :=
      ((((hq.x.const_mul φ).add (hq.a.const_mul φ)).add (hq.y.const_mul φy)).add (hq.z.const_mul ρ)).div_const M
    have dζ := hq.z.div_const C.Z
    have d1 := hder (fun s => S (q s)) (fun s => (q s).2.2.2.1 / C.Z) t _ _ dS dζ rfl
    have d2 := h.ratio_deriv hq ha0 hy0 (hGr _ (hT _ hqR))
    have d3 := (d1.add (LDini.of_deriv (d2.const_mul as))).const_mul (by positivity : 0 ≤ φ / Γ)
    refine ⟨_, d3, ?_⟩
    rw [h.gain_eq]
    have hS := hsize (q t).1 (q t).2.1 (q t).2.2.1 (q t).2.2.2.1
    rw [hsd (q t).1 (q t).2.1 (q t).2.2.1 (q t).2.2.2.1 j, him (q t).1 (q t).2.1 (q t).2.2.1 (q t).2.2.2.1,
      hdr (q t).1 (q t).2.2.2.1]
    have hfo' : A * ((φ * (q t).1 + φ * (q t).2.1 + φy * (q t).2.2.1 + ρ * (q t).2.2.2.1) / M)
      = 1 + ℓ + zs + (1 - φ) * (zs * (A * ((q t).2.2.2.1 / C.Z))) * slope ℓ n (A * ((q t).2.2.2.1 / C.Z)) := hfo
    rw [hS] at hfo' ⊢
    have r1 : as * (C.J / C.A) = Γ := by
      rw [has]; field_simp; linear_combination -w.hΓ
    have r2 : as * (C.γ + C.μ + C.dY) = Γ * (γ * as) := by rw [hγ]; field_simp; ring
    have hs0 : 0 < (q t).1 / C.X := div_pos hx0 hX
    have he0 : 0 < (q t).2.1 / C.A := div_pos ha0 hA
    have hv0 : 0 < (q t).2.2.1 / C.Y := div_pos hy0 hY
    have hζ0 : 0 < (q t).2.2.2.1 / C.Z := div_pos hz0 hZ
    have hj0 : 0 < j / C.J := div_pos hj hJ
    have hxs : (q t).1 / C.X = 1 → (q t).1 = C.X := (div_eq_one_iff_eq hX.ne').1
    have hzs' : (q t).2.2.2.1 / C.Z = 1 → (q t).2.2.2.1 = C.Z := (div_eq_one_iff_eq hZ.ne').1
    generalize (q t).1 / C.X = s at *
    generalize (q t).2.1 / C.A = e at *
    generalize (q t).2.2.1 / C.Y = v at *
    generalize (q t).2.2.2.1 / C.Z = ζ at *
    generalize j / C.J = j' at *
    obtain ⟨k1, k2⟩ := hineq s e v ζ j' A _ hs0 he0 hv0 hζ0 hj0 hA0 hfo' rfl
    obtain ⟨Y, hYd⟩ : ∃ Y, Y = δ * zs * ζ - n * s - 1 + μ * (1 + zs) := ⟨_, rfl⟩
    rw [← hYd] at k1 k2 ⊢
    obtain ⟨W, hW⟩ : ∃ W, W = VaccinatedNetwork.cut ε (γ * as * (e / v - 1)) := ⟨_, rfl⟩
    rw [← hW] at k1 k2 ⊢
    -- the derivative in the units
    have key : φ / Γ * ((1 - A) / (1 - φ) * (Γ * (-(μ * (as * e + (1 - as) * v + ℓ * s + zs * ζ - (1 + ℓ + zs)))
          - (1 - φ) * Y)) + A * slope ℓ n (A * ζ) * (Γ * (κ * as * e + γ * (1 - as) * v + n * s - δ * zs * ζ
          - μ * (as * e + (1 - as) * v + zs * ζ))) + as * (W * (C.J / C.A * (j' / e - 1)
          - (C.γ + C.μ + C.dY) * (e / v - 1))))
        = φ * ((1 - A) / (1 - φ) * (-(μ * (as * e + (1 - as) * v + ℓ * s + zs * ζ - (1 + ℓ + zs)))
          - (1 - φ) * Y) + A * slope ℓ n (A * ζ) * (κ * as * e + γ * (1 - as) * v + n * s - δ * zs * ζ
          - μ * (as * e + (1 - as) * v + zs * ζ)) + W * (j' / e - 1 - γ * as * (e / v - 1))) := by
      have e3 : as * (W * (C.J / C.A * (j' / e - 1) - (C.γ + C.μ + C.dY) * (e / v - 1)))
          = Γ * (W * (j' / e - 1 - γ * as * (e / v - 1))) := by
        linear_combination (W * (j' / e - 1)) * r1 - (W * (e / v - 1)) * r2
      rw [e3]
      field_simp
    rw [key]
    have h1 := hfun_nonneg (one_div_pos.2 hs0)
    have h2 := hfun_nonneg (div_pos hj0 he0)
    have h3 := mul_le_mul_of_nonneg_left k1 hφ.le
    have h4 := mul_nonneg (sub_nonneg.2 w.φ_lt.le) (add_nonneg h1 h2)
    refine ⟨by linarith, fun heq => ?_⟩
    obtain ⟨k3, k4⟩ := k2 (le_antisymm k1 (le_of_mul_le_mul_left (by linarith) hφ))
    exact ⟨hxs k3, Or.inr (hzs' k4)⟩

end SIRS.FatalNetwork.City
