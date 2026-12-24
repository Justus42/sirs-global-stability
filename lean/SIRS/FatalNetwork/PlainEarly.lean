module

public import SIRS.FatalNetwork.PlainLate

@[expose] public section

/-!
# Cities without deaths whose first stage recovers faster

`Ok.hasCert_early` uses the inequality of `SIRS/VaccinatedNetwork/EarlyCity.lean`. The function depends on the two
additional variables of the city.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

open VaccinatedNetwork (Early Lag)

variable {C : City}

/-- The derivative of the function if the equation for the immune has an additional term `p`. -/
theorem hasDeriv_store {S : Early.Store} {B : Early} (hS : S.Valid B) {f fY fZ f₁ f₂ : ℝ → ℝ} {t p : ℝ}
    (hY : HasDerivWithinAt fY (-B.α * (f t - 1 + fZ t) - (B.α + B.g) * fY t) (Iic t) t)
    (hZ : HasDerivWithinAt fZ ((B.ν - B.κ) * (f t - 1) + (B.g - B.κ) * fY t - (B.κ + B.δ) * fZ t + p) (Iic t) t)
    (h₁ : HasDerivWithinAt f₁ (S.L.p₁ * (f t - f₁ t)) (Iic t) t)
    (h₂ : HasDerivWithinAt f₂ (S.L.p₂ * (f t - f₂ t)) (Iic t) t) (h : S.L.Ok (f₁ t) (f₂ t)) :
    HasDerivWithinAt (fun τ => S.val B (fY τ) (fZ τ) (f₁ τ) (f₂ τ))
      (S.dot B (f t) (fY t) (fZ t) (f₁ t) (f₂ t) + S.K * B.α * (2 * S.errZ (fZ t) (f₁ t) (f₂ t)) * p)
      (Iic t) t := by
  -- compare with a path without the additional term
  have hl : HasDerivWithinAt (fun τ => p * (τ - t)) p (Iic t) t := by
    simpa using (((hasDerivAt_id t).sub_const t).const_mul p).hasDerivWithinAt (s := Iic t)
  have hZ' : HasDerivWithinAt (fun τ => fZ τ - p * (τ - t))
      ((B.ν - B.κ) * (f t - 1) + (B.g - B.κ) * fY t - (B.κ + B.δ) * (fZ t - p * (t - t))) (Iic t) t :=
    (hZ.sub hl).congr_deriv (by ring)
  have hY' : HasDerivWithinAt fY (-B.α * (f t - 1 + (fZ t - p * (t - t))) - (B.α + B.g) * fY t) (Iic t) t :=
    hY.congr_deriv (by ring)
  have d1 := Early.Store.hasDerivWithinAt_val (C := B) hS (f := f) hY' hZ' h₁ h₂ h
  have dE : HasDerivWithinAt (fun τ => S.errZ (fZ τ) (f₁ τ) (f₂ τ)) _ (Iic t) t :=
    (hZ.sub ((h₁.sub_const 1).const_mul S.k₁)).sub ((h₂.sub_const 1).const_mul S.k₂)
  have d2 := (((dE.const_mul 2).sub hl).mul hl).const_mul (S.K * B.α)
  refine ((d1.add d2).congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_) ?_).congr_deriv ?_
  · simp only [Early.Store.val, Early.Store.errZ, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  · simp only [Early.Store.val, Early.Store.errZ, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  · simp only [sub_self, mul_zero, sub_zero, zero_add, Pi.sub_apply]; ring

/-- **The function of a city without deaths, with `Params.CondA` of the earlier model.** -/
theorem Ok.hasCert_early (h : C.Ok) (hd : C.NoDeaths) (hδ : 0 < C.δ) (hA' : C.toNetwork.CondA ()) :
    C.HasCert := by
  have hX := h.X_pos
  have hA := h.A_pos
  have hY := h.Y_pos
  have hJ := h.J_pos
  have hP := h.basic
  have he := h.isEndemic hd
  have hκ : C.γ < C.κ := hA'.1
  obtain ⟨B, hB⟩ : ∃ B, B = C.toNetwork.early () := ⟨_, rfl⟩
  have hC : B.Valid := hB ▸ hP.early_valid (i := ()) hδ hκ
  obtain ⟨hx1, hx2⟩ := h.plain_xi hd
  have hR : 1 < C.free / C.X := by rw [← one_div_div]; exact one_lt_one_div hx1 hx2
  have hfree : C.toNetwork.x₀ () = C.free := by
    change (C.δ + C.μ) / (C.δ + C.μ + C.ν) = _
    rw [free, add_comm C.μ C.δ]
  have hΓ : B.Γ = C.toNetwork.Γ () := by
    rw [hB]; simp only [Early.Γ, VaccinatedNetwork.Params.early, VaccinatedNetwork.Params.Γ]; ring
  have eα : B.α = C.α := by rw [hB]; rfl
  have eδ : B.δ = C.δ := by rw [hB]; rfl
  have eκ : B.κ = C.κ + C.μ := by rw [hB]; rfl
  have eg : B.g = C.γ + C.μ := by rw [hB]; rfl
  have eν : B.ν = C.ν + C.μ := by rw [hB]; rfl
  obtain ⟨L, hL, hρ, hρ', hSt⟩ := Early.exists_store hC hR (by
    rw [hΓ, eα, eδ, eκ, eg, eν]
    refine hA'.2.imp (fun h => ?_) fun h => ⟨by have h1 : C.ν ≤ C.γ := h.1; linarith, ?_⟩
    · change C.δ * (C.κ - C.ν) ≤ C.toNetwork.Γ () * (C.ν + C.μ + C.δ) at h
      linarith
    · have h2 : C.δ * (C.κ - C.ν) ≤ (C.γ - C.ν) * (C.α + C.κ - C.ν) := h.2
      linarith)
  refine ⟨L.p₁, L.p₂, L.ρ, ⟨hL.p₁_pos, hL.p_lt, hL.ρ_gt, Or.inr ?_⟩, fun ξ hξ => ?_⟩
  · rcases hρ' with h1 | h1
    · exact Or.inl ⟨hd, (div_lt_iff₀ hX).1 h1⟩
    · rw [eν] at h1
      have hν0 : C.ν = 0 := by linarith [h.ν_nonneg, h.μ_nonneg]
      have hμ0 : C.μ = 0 := by linarith [h.ν_nonneg, h.μ_nonneg]
      have hf1 : C.free = 1 := by rw [free, hν0, hμ0, zero_add, add_zero, div_self hδ.ne']
      exact Or.inr ⟨hμ0, by rw [← hf1]; exact (div_le_iff₀ hX).1 hρ⟩
  obtain ⟨S, hSL, hSv, hineq⟩ := hSt (ξ / C.X) (by positivity)
  subst hSL
  let R := C.region S.L.p₁ S.L.p₂ S.L.ρ ξ
  have hok : ∀ q ∈ R, S.L.Ok q.2.2.2.2.1 q.2.2.2.2.2 := fun q hq => hq.2.2.2.2.2
  have hH : B.H * (C.free / C.X - 1) = C.J / C.X := by
    have h1 := VaccinatedNetwork.early_flow hP he (i := ()) hδ
    rw [← hB, hfree, toState_x, h.force_rest] at h1
    change B.H * (C.free / C.X - 1) * C.X = C.X * (C.J / C.X) at h1
    refine mul_right_cancel₀ hX.ne' (h1.trans (by ring))
  -- a bound for the error
  obtain ⟨b, hb⟩ : ∃ b, b = 1 + C.μ / C.δ + C.Z := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = S.K * B.α * (2 * (b / C.X + |S.k₁| * (S.L.ρ + 1) + |S.k₂| * (S.L.ρ + 1))) / C.X :=
    ⟨_, rfl⟩
  have hμ := h.μ_nonneg
  have hZ0 := h.Z_nonneg
  have hSK := hSv.K_pos
  have hBα := hC.α_pos
  have hρ1 := hL.ρ_gt
  have hb0 : 0 < b := by rw [hb]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine PreCert.cert h hd hδ (K := K) (E := fun q => S.val B ((q.2.2.1 - C.Y) / C.X) ((zz q - C.Z) / C.X)
    q.2.2.2.2.1 q.2.2.2.2.2) hξ hK0 ⟨?_, fun q hq => ?_, ?_, fun q j t hj hq hqR => ?_⟩
  · -- continuity
    have c₁ : Continuous fun q : Pt => q.2.2.2.2.1 := by fun_prop
    have c₂ : Continuous fun q : Pt => q.2.2.2.2.2 := by fun_prop
    have c₃ : Continuous fun q : Pt => S.L.t₁₂ q.2.2.2.2.1 q.2.2.2.2.2 := by unfold Lag.t₁₂; fun_prop
    have hh : ∀ {f : Pt → ℝ}, Continuous f → (∀ q ∈ R, 0 < f q) → ContinuousOn (fun q => hfun (f q)) R :=
      fun hf h0 => (hf.continuousOn.sub continuousOn_const).sub (hf.continuousOn.log fun q hq => (h0 q hq).ne')
    have hρ1' : 0 < S.L.ρ - 1 := sub_pos.2 hρ1
    have n₁ : Continuous fun q : Pt => (S.L.ρ - q.2.2.2.2.1) / (S.L.ρ - 1) := by fun_prop
    have n₂ : Continuous fun q : Pt => (S.L.ρ - q.2.2.2.2.2) / (S.L.ρ - 1) := by fun_prop
    refine ((((((continuousOn_const.mul (hh n₁ fun q hq => div_pos (sub_pos.2 (hok q hq).2.1) hρ1')).add
      (continuousOn_const.mul (hh n₂ fun q hq => div_pos (sub_pos.2 (hok q hq).2.2.2.1) hρ1'))).add
      (continuousOn_const.mul (hh c₁ fun q hq => (hok q hq).1))).add (continuousOn_const.mul
      (hh c₂ fun q hq => (hok q hq).2.2.1))).add (continuousOn_const.mul
      (hh c₃ fun q hq => (hok q hq).2.2.2.2))).add ?_).add ?_
    · exact Continuous.continuousOn (by fun_prop)
    · refine Continuous.continuousOn ?_
      unfold Early.Store.errY Early.Store.errZ zz
      fun_prop
  · exact Early.Store.val_nonneg hC hSv (hok q hq)
  · simp only [h.zz_rest hd]
    change S.val B ((C.Y - C.Y) / C.X) ((C.Z - C.Z) / C.X) 1 1 = 0
    rw [sub_self, sub_self, zero_div, Early.Store.val_self hSv]
  · obtain ⟨hx, hxρ, ha0, hy0, -⟩ := id hqR
    have hx0 : 0 < (q t).1 := hξ.trans_le hx
    have hz : zz (q t) = 1 - (q t).1 - (q t).2.1 - (q t).2.2.1 := rfl
    have hs1 := h.size_one hd
    have r1 := h.eqY
    have r2 := h.eqZ
    rw [hd.2.1, add_zero] at r1
    rw [hd.2.2, add_zero] at r2
    have dY := (hq.y.sub_const C.Y).div_const C.X
    have dZ := ((Ok.zz_deriv hd hq).sub_const C.Z).div_const C.X
    have d1 := hasDeriv_store (B := B) hSv (f := fun s => (q s).1 / C.X) (p := -(C.δ * excess (q t)) / C.X)
      (fY := fun s => ((q s).2.2.1 - C.Y) / C.X) (fZ := fun s => (zz (q s) - C.Z) / C.X)
      (dY.congr_deriv (by
        rw [hd.2.1, add_zero, eα, eg]
        have : (q t).2.1 = 1 - (q t).1 - (q t).2.2.1 - zz (q t) := by rw [hz]; ring
        rw [this]
        field_simp
        linear_combination -C.α * hs1 + r1))
      (dZ.congr_deriv (by
        rw [eν, eκ, eg, eδ]
        have : (q t).2.1 = 1 - (q t).1 - (q t).2.2.1 - zz (q t) := by rw [hz]; ring
        rw [this]
        field_simp
        linear_combination -C.κ * hs1 + r2)) hq.t₁ hq.t₂ (hok _ hqR)
    refine ⟨S.dot B ((q t).1 / C.X) (((q t).2.2.1 - C.Y) / C.X) ((zz (q t) - C.Z) / C.X) (q t).2.2.2.2.1
        (q t).2.2.2.2.2,
      S.K * B.α * (2 * S.errZ ((zz (q t) - C.Z) / C.X) (q t).2.2.2.2.1 (q t).2.2.2.2.2) / C.X,
      d1.congr_deriv (by ring), fun _ => ?_, ?_⟩
    · rw [hK, abs_div, abs_of_pos hX, abs_mul, abs_of_pos (mul_pos hSK hBα), abs_mul, abs_two]
      have h1 : |(zz (q t) - C.Z) / C.X| ≤ b / C.X := by
        rw [abs_div, abs_of_pos hX]
        refine div_le_div_of_nonneg_right ?_ hX.le
        have h2 := (zz_lower hd hδ hqR).1
        have h3 : 0 ≤ C.μ / C.δ := by positivity
        rw [hb, abs_le]
        constructor <;> linarith
      obtain ⟨k1, k2, k3, k4, -⟩ := hok _ hqR
      have h4 : |(q t).2.2.2.2.1 - 1| ≤ S.L.ρ + 1 := by rw [abs_le]; constructor <;> linarith
      have h5 : |(q t).2.2.2.2.2 - 1| ≤ S.L.ρ + 1 := by rw [abs_le]; constructor <;> linarith
      have h6 : |S.errZ ((zz (q t) - C.Z) / C.X) (q t).2.2.2.2.1 (q t).2.2.2.2.2|
          ≤ b / C.X + |S.k₁| * (S.L.ρ + 1) + |S.k₂| * (S.L.ρ + 1) := by
        unfold Early.Store.errZ
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 ?_)) ?_)
        · rw [abs_mul]; gcongr
        · rw [abs_mul]; gcongr
      gcongr
    · obtain ⟨h1, h2⟩ := hineq ((q t).1 / C.X) (((q t).2.2.1 - C.Y) / C.X) ((zz (q t) - C.Z) / C.X) _ _
        (div_le_div_of_nonneg_right hx hX.le) ((div_le_iff₀ hX).2 hxρ) (hok _ hqR)
      have e1 : (B.ν * ((q t).1 / C.X - 1) - B.δ * ((zz (q t) - C.Z) / C.X)) / (B.H * (C.free / C.X - 1))
          = ((C.μ + C.ν) * ((q t).1 - C.X) - C.δ * (zz (q t) - C.Z)) / C.J := by
        rw [hH, eν, eδ]; field_simp; ring
      rw [e1] at h1 h2
      have h5 := hfun_nonneg (div_pos (div_pos hj hJ) (div_pos ha0 hA))
      rw [gain₀]
      refine ⟨by linarith, fun h6 => ?_⟩
      obtain ⟨g1, -, g2, -⟩ := h2 (by linarith)
      refine ⟨(div_eq_one_iff_eq hX.ne').1 g1, ?_⟩
      have := (div_eq_zero_iff.1 g2).resolve_right hX.ne'
      linarith

end SIRS.FatalNetwork.City
