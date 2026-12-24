module

public import SIRS.FatalNetwork.PlainLate

@[expose] public section

/-!
# Cities without deaths: the case of `SIRS/VaccinatedNetwork/RestCity.lean`
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

open VaccinatedNetwork (Units)

variable {C : City}

/-- **The function of a city without deaths in the remaining case.** -/
theorem Ok.hasCert_rest (h : C.Ok) (hd : C.NoDeaths) (hδ : 0 < C.δ) (hκ : C.γ < C.κ)
    (hA' : ¬C.toNetwork.CondA ()) : C.HasCert := by
  have hX := h.X_pos
  have hA := h.A_pos
  have hY := h.Y_pos
  have hJ := h.J_pos
  have hS := h.sick_pos
  obtain ⟨hx1, hx2⟩ := h.plain_xi hd
  have hU : C.plain.Rest := by
    rw [plain_eq]
    exact h.basic.units_rest (i := ()) hδ hκ hA' hx1 hx2
  have hR1 : 1 < C.free / C.X := by rw [← one_div_div]; exact one_lt_one_div hx1 hx2
  refine ⟨1, 2, C.free / C.X + 1, ⟨one_pos, one_lt_two, by linarith, Or.inr (Or.inl ⟨hd, ?_⟩)⟩, fun ξ hξ => ?_⟩
  · have : (C.free / C.X + 1) * C.X = C.free + C.X := by field_simp
    linarith
  obtain ⟨d, c₀, c₁, A₁, A₂, σ, hd0, hc₀, hA₁, hA₂, hσc, hσn, hσp, hstore⟩ := hU.exists_store
  have hz0 := hU.zs_pos
  have hℓ0 := hU.ℓ_pos
  have hy0u : 0 < C.plain.y := hU.y_pos
  obtain ⟨S₁, hS₁, hS₁1, hS₁p⟩ := VaccinatedNetwork.exists_primitive one_pos hσc hσn hσp
  have hτc : ContinuousOn (fun M : ℝ => 1 - d / M) (Ioi 0) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id fun r hr => (mem_Ioi.1 hr).ne')
  obtain ⟨S₂, hS₂, hS₂1, hS₂p⟩ := VaccinatedNetwork.exists_primitive hd0 hτc
    (fun M h0 h1 => sub_neg.2 ((one_lt_div h0).2 h1))
    (fun M h1 => sub_pos.2 ((div_lt_one (hd0.trans h1)).2 h1))
  have hS₁0 : ∀ r, 0 < r → 0 ≤ S₁ r := fun r hr => by
    by_cases h : r = 1
    · rw [h, hS₁1]
    · exact (hS₁p r hr h).le
  have hS₂0 : ∀ r, 0 < r → 0 ≤ S₂ r := fun r hr => by
    by_cases h : r = d
    · rw [h, hS₂1]
    · exact (hS₂p r hr h).le
  let R := C.region 1 2 (C.free / C.X + 1) ξ
  let Q : Pt → ℝ := fun q => C.zu q / C.plain.zs
  let M : Pt → ℝ := fun q => d - c₀ * (q.2.2.1 / C.Y - 1) + c₁ * (Q q - 1)
  have hzQ : ∀ q, C.zu q = C.plain.zs * Q q := fun q => (mul_div_cancel₀ _ hz0.ne').symm
  have hR : ∀ q ∈ R, 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < Q q := fun q hq =>
    ⟨hξ.trans_le hq.1, hq.2.2.1, hq.2.2.2.1, div_pos (h.zu_bounds hd hδ hξ hq).1 hz0⟩
  -- `M` is positive, with a uniform bound
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = C.plain.ℓ * (ξ / C.X) / (2 * C.plain.y) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hM : ∀ q ∈ R, c₀ * τ < M q := fun q hq => by
    obtain ⟨h1, h2, h3, h4⟩ := hR q hq
    have h5 := h.plain_sum hd hδ q
    rw [hzQ] at h5
    have h6 : C.plain.y * τ / C.plain.ℓ = ξ / C.X / 2 := by rw [hτ]; field_simp
    have h7 : ξ / C.X ≤ q.1 / C.X := div_le_div_of_nonneg_right hq.1 hX.le
    have h8 : 0 < ξ / C.X := by positivity
    have h9 := (hstore (q.1 / C.X - C.plain.y * τ / C.plain.ℓ) (q.2.1 / C.A) (q.2.2.1 / C.Y + τ) (Q q)
      (by rw [h6]; linarith) (div_pos h2 hA) (add_pos (div_pos h3 hY) hτ0) h4
      (by
        have : C.plain.ℓ * (C.plain.y * τ / C.plain.ℓ) = C.plain.y * τ := by field_simp
        linear_combination h5 - this) _ _ rfl rfl).1
    change c₀ * τ < d - c₀ * (q.2.2.1 / C.Y - 1) + c₁ * (Q q - 1)
    linarith
  have hM0 : ∀ q ∈ R, 0 < M q := fun q hq => (mul_pos hc₀ hτ0).trans (hM q hq)
  have hQc : Continuous Q := by
    have : Continuous C.zu := by unfold zu zz; fun_prop
    exact this.div_const _
  have hMc : Continuous M := by fun_prop
  -- a bound for the slope
  obtain ⟨K, hK⟩ : ∃ K, C.μ ≠ 0 → ∀ q ∈ R, |σ (Q q)| ≤ K := by
    by_cases hμ : C.μ = 0
    · exact ⟨0, fun h => absurd hμ h⟩
    have hμ0 : 0 < C.μ := h.μ_nonneg.lt_of_ne' hμ
    have hsub : Icc (C.μ / (2 * C.δ) / C.sick / C.plain.zs) ((1 + C.μ / C.δ) / C.sick / C.plain.zs) ⊆ Ioi 0 :=
      fun z hz => (by positivity : 0 < C.μ / (2 * C.δ) / C.sick / C.plain.zs).trans_le hz.1
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hσc.mono hsub)
    refine ⟨K, fun _ q hq => hK _ ?_⟩
    obtain ⟨h1, h2⟩ := (h.zu_bounds hd hδ hξ hq).2 hμ
    exact ⟨div_le_div_of_nonneg_right h1 hz0.le, div_le_div_of_nonneg_right h2 hz0.le⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = (A₁ * |K| + A₂ * ((1 + d / (c₀ * τ)) * |c₁|)) / C.plain.zs / C.J := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  refine PreCert.cert h hd hδ (K := K₁) (E := fun q => C.sick * (A₁ * S₁ (Q q) + A₂ * S₂ (M q)) / C.J) hξ
    hK₁0 ⟨?_, fun q hq => ?_, ?_, fun q j t hj hq hqR => ?_⟩
  · have c2 : ContinuousOn S₁ (Ioi 0) := fun r hr => (hS₁ r hr).continuousAt.continuousWithinAt
    have c3 : ContinuousOn S₂ (Ioi 0) := fun r hr => (hS₂ r hr).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul ((continuousOn_const.mul (c2.comp hQc.continuousOn fun q hq =>
      (hR q hq).2.2.2)).add (continuousOn_const.mul (c3.comp hMc.continuousOn hM0)))).div_const _
  · have h1 := hS₁0 _ (hR q hq).2.2.2
    have h2 := hS₂0 _ (hM0 q hq)
    positivity
  · have h1 : Q C.rest = 1 := by
      change C.zu C.rest / C.plain.zs = 1
      rw [← h.plain_zs hd hδ, div_self hz0.ne']
    have h2 : M C.rest = d := by
      change d - c₀ * (C.Y / C.Y - 1) + c₁ * (Q C.rest - 1) = d
      rw [h1, div_self hY.ne']; ring
    simp only [h1, h2, hS₁1, hS₂1]
    simp
  · obtain ⟨hx0, ha0, hy0, hq0⟩ := hR _ hqR
    have hm0 := hM0 _ hqR
    have dQ := (Ok.zu_deriv hd hq).div_const C.plain.zs
    have dY := hq.y.div_const C.Y
    have dM : HasDerivWithinAt (fun s => M (q s)) _ (Iic t) t :=
      (((dY.sub_const 1).const_mul c₀).const_sub d).add ((dQ.sub_const 1).const_mul c₁)
    have e1 := ((hS₁ _ hq0).comp_hasDerivWithinAt_of_eq t dQ rfl).const_mul A₁
    have e2 := ((hS₂ _ hm0).comp_hasDerivWithinAt_of_eq t dM rfl).const_mul A₂
    obtain ⟨e, he⟩ : ∃ e, e = (q t).2.1 / C.A := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = (q t).2.2.1 / C.Y := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = (q t).1 / C.X := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = C.plain.dz s e v (C.zu (q t)) := ⟨_, rfl⟩
    have hJS : C.J * C.plain.γ = (C.γ + C.μ) * C.sick := by
      have h1 : C.toNetwork.Γ () * C.plain.γ = C.γ + C.μ := by
        have := (h.basic.Γ_pos ()).ne'
        rw [plain_eq]
        simp only [VaccinatedNetwork.Params.units]
        exact mul_div_cancel₀ _ this
      rw [← h.plain_flow hd, ← h1]; ring
    refine ⟨A₁ * (σ (Q (q t)) * (Z / C.plain.zs)) + A₂ * ((1 - d / M (q t))
        * (-(c₀ * (C.plain.γ * (e - v))) + c₁ * (Z / C.plain.zs))),
      (A₁ * σ (Q (q t)) + A₂ * ((1 - d / M (q t)) * c₁)) / C.plain.zs / C.J, ?_, fun hμ => ?_, ?_⟩
    · refine (((e1.add e2).const_mul C.sick).div_const C.J).congr_deriv ?_
      rw [← h.plain_dz hd hδ, ← hs, ← he, ← hv, ← hZ, hd.2.1, add_zero]
      have h1 : (C.α * (q t).2.1 - (C.γ + C.μ) * (q t).2.2.1) / C.Y = (C.γ + C.μ) * (e - v) := by
        have := h.eqY
        rw [hd.2.1, add_zero] at this
        rw [he, hv]
        field_simp
        linear_combination (q t).2.1 * this
      rw [h1]
      have h2 : (C.γ + C.μ) = C.J * C.plain.γ / C.sick := by rw [hJS]; field_simp
      rw [h2]
      change C.sick * (A₁ * (σ (Q (q t)) * _) + A₂ * ((1 - d / M (q t)) * _)) / C.J = _
      generalize 1 - d / M (q t) = W
      generalize σ (Q (q t)) = W'
      field_simp
      ring
    · rw [abs_div, abs_div, abs_of_pos hJ, abs_of_pos hz0, hK₁]
      refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hz0.le) hJ.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hA₁, abs_of_pos hA₂]
      have h1 := (hK hμ _ hqR).trans (le_abs_self K)
      have h2 : |1 - d / M (q t)| ≤ 1 + d / (c₀ * τ) := by
        have h3 : 0 < d / M (q t) := by positivity
        have h4 : d / M (q t) ≤ d / (c₀ * τ) :=
          div_le_div_of_nonneg_left hd0.le (by positivity) (hM _ hqR).le
        rw [abs_le]; constructor <;> linarith
      gcongr
    · rw [h.gain₀_eq hd hδ]
      have hs0 : 0 < s := hs ▸ div_pos hx0 hX
      have h2 : (s - 1) / s = 1 - 1 / s := by rw [sub_div, div_self hs0.ne']
      have h1 := h.plain_sum hd hδ (q t)
      rw [hzQ, ← hs, ← he, ← hv] at h1
      obtain ⟨-, h3, h4⟩ := hstore s e v (Q (q t)) hs0 (he ▸ div_pos ha0 hA) (hv ▸ div_pos hy0 hY) hq0 h1
        (M (q t)) _ (by rw [hv]) rfl
      rw [← hzQ, h2, ← hZ] at h3 h4
      have h5 := hfun_nonneg (div_pos (div_pos hj hJ) (div_pos ha0 hA))
      rw [← hs]
      refine ⟨by linarith, fun h6 => ?_⟩
      obtain ⟨r1, r2, -⟩ := h4 (by linarith)
      refine ⟨(div_eq_one_iff_eq hX.ne').1 (hs ▸ r1), (h.zu_eq_iff hd hδ).1 ?_⟩
      rw [hzQ, r2, mul_one]

end SIRS.FatalNetwork.City
