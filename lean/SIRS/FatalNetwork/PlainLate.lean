module

public import SIRS.FatalNetwork.Plain
public import SIRS.FatalNetwork.CityUnits
public import SIRS.FatalNetwork.DeathCert

@[expose] public section

/-!
# Cities without deaths whose first stage does not recover faster

`Ok.hasCert_late` uses the inequality of `SIRS/VaccinatedNetwork/Late.lean`. Before it, the units of
`SIRS/VaccinatedNetwork/LyapunovV.lean` are written down for one city.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

open VaccinatedNetwork (Units)

variable {C : City}

/-- The city in the units of `SIRS/VaccinatedNetwork/City.lean`. -/
noncomputable def plain (C : City) : Units := C.toNetwork.unitsAt (toState C.rest) ()

/-- The number of infected people at the equilibrium. -/
def sick (C : City) : ℝ := C.A + C.Y

/-- The immune in these units. -/
noncomputable def zu (C : City) (q : Pt) : ℝ := (zz q + C.μ / C.δ) / C.sick

/-- The derivative of `zz` for a city of size `1`. -/
def dzz (C : City) (q : Pt) : ℝ := C.κ * q.2.1 + C.γ * q.2.2.1 + C.ν * q.1 - (C.δ + C.μ) * zz q

namespace Ok

variable (h : C.Ok) (hd : C.NoDeaths)

include h

theorem sick_pos : 0 < C.sick := add_pos h.A_pos h.Y_pos

include hd

theorem zz_rest : zz C.rest = C.Z := by rw [zz_eq, h.excess_rest hd, sub_zero]; rfl

theorem plain_flow : C.toNetwork.Γ () * C.sick = C.J := by
  have h1 := VaccinatedNetwork.Params.flow_units h.basic (h.isEndemic hd) ()
  refine h1.trans ?_
  change (C.α + C.κ + C.μ) * C.A = C.J
  rw [h.eqA, hd.1]; ring

theorem plain_drift (hδ : 0 < C.δ) (q : Pt) : C.J * C.plain.drift (q.1 / C.X) (C.zu q)
    = (C.μ + C.ν) * (q.1 - C.X) - C.δ * (zz q - C.Z) := by
  have h1 := VaccinatedNetwork.Params.drift_units h.basic (h.isEndemic hd) (i := ()) hδ (toState q)
  rw [toState_x, toState_x] at h1
  change C.toNetwork.Γ () * C.sick * C.plain.drift (q.1 / C.X) (C.zu q)
    = (C.ν + C.μ) * (q.1 - C.X) - C.δ * (zz q - zz C.rest) at h1
  rw [h.plain_flow hd, h.zz_rest hd] at h1
  rw [h1]; ring

theorem plain_dz (hδ : 0 < C.δ) (q : Pt) :
    C.J * C.plain.dz (q.1 / C.X) (q.2.1 / C.A) (q.2.2.1 / C.Y) (C.zu q) = C.dzz q := by
  have h1 := VaccinatedNetwork.Params.dz_units h.basic (h.isEndemic hd) (i := ()) hδ (toState q)
  rw [toState_x, toState_x] at h1
  change C.toNetwork.Γ () * C.sick * C.plain.dz (q.1 / C.X) (q.2.1 / C.A) (q.2.2.1 / C.Y) (C.zu q)
    = C.κ * q.2.1 + C.γ * q.2.2.1 + C.ν * (toState q).x () - (C.δ + C.μ) * zz q at h1
  rw [h.plain_flow hd, toState_x] at h1
  exact h1

theorem plain_sum (hδ : 0 < C.δ) (q : Pt) :
    C.plain.a * (q.2.1 / C.A) + C.plain.y * (q.2.2.1 / C.Y)
      = 1 - C.plain.ℓ * (q.1 / C.X - 1) - (C.zu q - C.plain.zs) := by
  have h1 := VaccinatedNetwork.Params.sum_units h.basic (h.isEndemic hd) (i := ()) hδ (toState q)
  rw [toState_x, toState_x] at h1
  exact h1

theorem plain_zs (hδ : 0 < C.δ) : C.plain.zs = C.zu C.rest :=
  VaccinatedNetwork.Params.zs_units h.basic (h.isEndemic hd) (i := ()) hδ

omit hd in
theorem plain_ratio : C.plain.γ * C.plain.a * (C.α + C.κ + C.μ) = C.γ + C.μ :=
  h.basic.units_ratio (e := toState C.rest) ()

theorem plain_xi : 0 < C.X / C.free ∧ C.X / C.free < 1 := by
  have h1 := h.basic.x_lt_x₀ (h.isEndemic hd) ()
  have h2 := h.basic.x₀_pos ()
  have e : C.toNetwork.x₀ () = C.free := by
    change (C.δ + C.μ) / (C.δ + C.μ + C.ν) = _
    rw [free, add_comm C.μ C.δ]
  rw [toState_x, e] at h1
  rw [e] at h2
  exact ⟨div_pos h.X_pos h2, (div_lt_one h2).2 h1⟩

omit h hd in
theorem plain_eq : C.plain = C.toNetwork.units () (C.X / C.free) := by
  have e : C.toNetwork.x₀ () = C.free := by
    change (C.δ + C.μ) / (C.δ + C.μ + C.ν) = _
    rw [free, add_comm C.μ C.δ]
  rw [plain, VaccinatedNetwork.Params.unitsAt, toState_x, e]
  rfl

theorem plain_R : C.plain.R = C.free / C.X := by
  rw [plain_eq, VaccinatedNetwork.Params.Valid.units_R () (h.plain_xi hd).1, one_div_div]

omit h in
/-- The derivative of the immune in the units. -/
theorem zu_deriv {p₁ p₂ : ℝ} {q : ℝ → Pt} {j t : ℝ} (hq : C.Moves p₁ p₂ q j t) :
    HasDerivWithinAt (fun s => C.zu (q s)) ((C.dzz (q t) - C.δ * excess (q t)) / C.sick) (Iic t) t :=
  ((Ok.zz_deriv hd hq).add_const (C.μ / C.δ)).div_const C.sick

theorem zu_eq_iff (hδ : 0 < C.δ) {q : Pt} : C.zu q = C.plain.zs ↔ zz q = C.Z := by
  have := (h.sick_pos).ne'
  rw [h.plain_zs hd hδ, zu, zu, h.zz_rest hd, div_left_inj₀ this, add_left_inj]

/-- Bounds for the immune in the region. -/
theorem zu_bounds (hδ : 0 < C.δ) {p₁ p₂ ρ ξ : ℝ} (hξ : 0 < ξ) {q : Pt} (hq : q ∈ C.region p₁ p₂ ρ ξ) :
    0 < C.zu q ∧ (C.μ ≠ 0 → C.zu q ∈ Icc (C.μ / (2 * C.δ) / C.sick) ((1 + C.μ / C.δ) / C.sick)) := by
  have hS := h.sick_pos
  obtain ⟨h1, h2⟩ := zz_lower hd hδ hq
  refine ⟨div_pos h1 hS, fun hμ => ⟨div_le_div_of_nonneg_right (h2 hμ) hS.le,
    div_le_div_of_nonneg_right ?_ hS.le⟩⟩
  obtain ⟨h3, -, h4, h5, -⟩ := hq
  unfold zz
  linarith

theorem gain₀_eq (hδ : 0 < C.δ) (q : Pt) (j : ℝ) : C.gain₀ q j = hfun (1 / (q.1 / C.X))
    + (1 - 1 / (q.1 / C.X)) * C.plain.drift (q.1 / C.X) (C.zu q) + hfun (j / C.J / (q.2.1 / C.A)) := by
  have hJ := h.J_pos.ne'
  rw [gain₀, ← h.plain_drift hd hδ q, mul_div_cancel_left₀ _ hJ]

/-- **The function of a city without deaths, with `κ ≤ γ`.** -/
theorem hasCert_late (hδ : 0 < C.δ) (hκ : C.κ ≤ C.γ) : C.HasCert := by
  have hX := h.X_pos
  have hA := h.A_pos
  have hY := h.Y_pos
  have hJ := h.J_pos
  have hS := h.sick_pos
  obtain ⟨hx1, hx2⟩ := h.plain_xi hd
  have hU : C.plain.Late := by
    rw [plain_eq]
    exact h.basic.units_late (i := ()) hδ hκ hx1 hx2
  obtain ⟨ρ, hρ, g, hg, hg0, hgn, hgp, hloss⟩ := hU.exists_slope
  have hρR := hρ
  rw [h.plain_R hd] at hρR
  refine ⟨1, 2, ρ, ⟨one_pos, one_lt_two, hU.one_lt_R.trans hρ, Or.inr (Or.inl ⟨hd, (div_lt_iff₀ hX).1 hρR⟩)⟩,
    fun ξ hξ => ?_⟩
  have hε0 := hU.ε_pos
  have hε1 := hU.ε_lt_one
  have hz0 := hU.zs_pos
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = C.plain.γ * C.plain.a := ⟨_, rfl⟩
  have hθr : θ * (C.α + C.κ + C.μ) = C.γ + C.μ := by rw [hθ]; exact h.plain_ratio
  have hr : 0 < C.α + C.κ + C.μ := by linarith [h.α_pos, h.κ_nonneg, h.μ_nonneg]
  have hθ0 : 0 < θ := by
    have : 0 < θ * (C.α + C.κ + C.μ) := by rw [hθr]; exact h.γμ_pos
    exact pos_of_mul_pos_left this hr.le
  obtain ⟨G, hG, hG1, hG0⟩ := exists_ratio_store hε0 hε1 hθ0
  obtain ⟨S, hSd, hS1, hSp⟩ := VaccinatedNetwork.exists_primitive hz0 hg hgn hgp
  have hS0 : ∀ z, 0 < z → 0 ≤ S z := fun z hz => by
    by_cases h : z = C.plain.zs
    · rw [h, hS1]
    · exact (hSp z hz h).le
  let R := C.region 1 2 ρ ξ
  let T : Pt → ℝ := fun q => q.2.1 / C.A / (q.2.2.1 / C.Y)
  have hR : ∀ q ∈ R, 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < C.zu q := fun q hq =>
    ⟨hξ.trans_le hq.1, hq.2.2.1, hq.2.2.2.1, (h.zu_bounds hd hδ hξ hq).1⟩
  have hT : ∀ q ∈ R, 0 < T q := fun q hq => by
    obtain ⟨-, h2, h3, -⟩ := hR q hq
    exact div_pos (div_pos h2 hA) (div_pos h3 hY)
  have hzu : Continuous C.zu := by unfold zu zz; fun_prop
  -- a bound for the slope
  obtain ⟨K, hK⟩ : ∃ K, C.μ ≠ 0 → ∀ q ∈ R, |g (C.zu q)| ≤ K := by
    by_cases hμ : C.μ = 0
    · exact ⟨0, fun h => absurd hμ h⟩
    have hμ0 : 0 < C.μ := h.μ_nonneg.lt_of_ne' hμ
    have hsub : Icc (C.μ / (2 * C.δ) / C.sick) ((1 + C.μ / C.δ) / C.sick) ⊆ Ioi 0 := fun z hz =>
      (by positivity : 0 < C.μ / (2 * C.δ) / C.sick).trans_le hz.1
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono hsub)
    exact ⟨K, fun _ q hq => hK _ ((h.zu_bounds hd hδ hξ hq).2 hμ)⟩
  refine PreCert.cert h hd hδ (K := |K| / C.J) (E := fun q => (C.A * G (T q) + C.sick * S (C.zu q)) / C.J) hξ
    (by positivity) ⟨?_, fun q hq => ?_, ?_, fun q j t hj hq hqR => ?_⟩
  · have c1 : ContinuousOn T R := by
      refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
      exact fun q hq => (div_pos (hR q hq).2.2.1 hY).ne'
    have c2 : ContinuousOn G (Ioi 0) := fun r hr => (hG r hr).continuousAt.continuousWithinAt
    have c3 : ContinuousOn S (Ioi 0) := fun r hr => (hSd r hr).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul (c2.comp c1 hT)).add (continuousOn_const.mul
      (c3.comp hzu.continuousOn fun q hq => (hR q hq).2.2.2))).div_const _
  · have h1 := hG0 _ (hT q hq)
    have h2 := hS0 _ (hR q hq).2.2.2
    positivity
  · have h1 : T C.rest = 1 := by
      change C.A / C.A / (C.Y / C.Y) = 1
      rw [div_self hA.ne', div_self hY.ne', div_one]
    simp only [h1, ← h.plain_zs hd hδ, hG1, hS1]
    simp
  · obtain ⟨hx0, ha0, hy0, hz0'⟩ := hR _ hqR
    obtain ⟨w, hw⟩ : ∃ w, w = VaccinatedNetwork.cut C.plain.ε (θ * (T (q t) - 1)) := ⟨_, rfl⟩
    have d1 := h.ratio_deriv hq ha0 hy0 (hG _ (hT _ hqR))
    have d2 := (hSd _ hz0').comp_hasDerivWithinAt_of_eq t (Ok.zu_deriv hd hq) rfl
    refine ⟨w * (j / C.J / ((q t).2.1 / C.A) - 1 - θ * (T (q t) - 1))
        + g (C.zu (q t)) * C.plain.dz ((q t).1 / C.X) ((q t).2.1 / C.A) ((q t).2.2.1 / C.Y) (C.zu (q t)),
      g (C.zu (q t)) / C.J, ?_, fun hμ => ?_, ?_⟩
    · refine (((d1.const_mul C.A).add (d2.const_mul C.sick)).div_const C.J).congr_deriv ?_
      change (C.A * (VaccinatedNetwork.cut C.plain.ε (θ * (T (q t) - 1)) * (C.J / C.A
          * (j / C.J / ((q t).2.1 / C.A) - 1) - (C.γ + C.μ + C.dY) * (T (q t) - 1)))
        + C.sick * (g (C.zu (q t)) * ((C.dzz (q t) - C.δ * excess (q t)) / C.sick))) / C.J = _
      rw [← hw, ← h.plain_dz hd hδ, hd.2.1, add_zero, ← hθr]
      have e1 : (C.α + C.κ + C.μ) = C.J / C.A := by
        rw [eq_div_iff hA.ne', h.eqA, hd.1]; ring
      rw [e1]
      generalize j / C.J / ((q t).2.1 / C.A) = X₁
      generalize T (q t) = X₂
      field_simp
      ring
    · rw [abs_div, abs_of_pos hJ]
      exact div_le_div_of_nonneg_right ((hK hμ _ hqR).trans (le_abs_self K)) hJ.le
    · rw [h.gain₀_eq hd hδ]
      have h1 := CityUnits.reserve_le (t := θ * (T (q t) - 1)) hε0 (div_pos hj hJ) (div_pos ha0 hA)
      rw [← hw] at h1
      have hs0 : 0 < (q t).1 / C.X := div_pos hx0 hX
      have h2 : ((q t).1 / C.X - 1) / ((q t).1 / C.X) = 1 - 1 / ((q t).1 / C.X) := by
        rw [sub_div, div_self hs0.ne']
      by_cases hrest : (q t).1 / C.X = 1 ∧ (q t).2.1 / C.A = 1 ∧ (q t).2.2.1 / C.Y = 1
          ∧ C.zu (q t) = C.plain.zs
      · refine ⟨?_, fun _ => ⟨(div_eq_one_iff_eq hX.ne').1 hrest.1, (h.zu_eq_iff hd hδ).1 hrest.2.2.2⟩⟩
        obtain ⟨r1, r2, r3, r4⟩ := hrest
        have h3 := VaccinatedNetwork.reserve_nonneg (t := θ * (T (q t) - 1)) hε0 hε1
        rw [r4, hg0, r1]
        have : hfun (1 / 1) = 0 := by simp [hfun]
        rw [this]
        linarith
      · have h3 := hloss _ _ _ _ hs0 ((div_le_iff₀ hX).2 hqR.2.1) (div_pos ha0 hA) (div_pos hy0 hY) hz0'
          (h.plain_sum hd hδ (q t)) hrest
        unfold Units.lateLoss at h3
        rw [← hθ, h2] at h3
        change 0 < _ + VaccinatedNetwork.reserve C.plain.ε (θ * (T (q t) - 1)) at h3
        exact ⟨by linarith, fun h4 => by linarith⟩

end Ok

end SIRS.FatalNetwork.City
