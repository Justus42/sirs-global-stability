module

public import SIRS.FatalNetwork.FastRecovery.Short

@[expose] public section

/-!
# Very short immunity, no vaccination: the function of the city

`Ok.good_short`: if there is no vaccination and `α γ < κ (δ + dZ - γ - dY)`, the city has a function as in `City.Good`.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.City

open FastRecovery

variable {C : City}

/-- The decreasing function `H`, constant for `σ ≤ ε + w`. -/
noncomputable def drop (ε w σ : ℝ) : ℝ := 1 / (max σ (ε + w) - ε) - 1

theorem drop_den {ε w σ : ℝ} (hw : 0 < w) : 0 < max σ (ε + w) - ε := by linarith [le_max_right σ (ε + w)]

theorem continuous_drop {ε w : ℝ} (hw : 0 < w) : Continuous (drop ε w) := by
  unfold drop
  exact (continuous_const.div (by fun_prop) fun σ => (drop_den hw).ne').sub continuous_const

theorem antitone_drop {ε w : ℝ} (hw : 0 < w) : Antitone (drop ε w) := fun a b hab => by
  unfold drop
  have := one_div_le_one_div_of_le (drop_den (ε := ε) (σ := a) hw) (sub_le_sub_right (max_le_max_right (ε + w) hab) ε)
  linarith

theorem drop_rest {ε w : ℝ} (hw1 : w < 1) : drop ε w (1 + ε) = 0 := by
  rw [drop, max_eq_left (by linarith)]; simp

theorem drop_pos {ε w σ : ℝ} (hw : 0 < w) (hw1 : w < 1) (h : σ < 1 + ε) : 0 < drop ε w σ := by
  have h1 : max σ (ε + w) - ε < 1 := by
    have := max_lt h (show ε + w < 1 + ε by linarith)
    linarith
  have := (one_lt_div (drop_den (ε := ε) (σ := σ) hw)).2 h1
  unfold drop; linarith

theorem drop_neg {ε w σ : ℝ} (hw : 0 < w) (h : 1 + ε < σ) : drop ε w σ < 0 := by
  have h1 : 1 < max σ (ε + w) - ε := by
    have := lt_of_lt_of_le h (le_max_left σ (ε + w))
    linarith
  have := (div_lt_one (drop_den (ε := ε) (σ := σ) hw)).2 h1
  unfold drop; linarith

theorem Ok.good_short (h : C.Ok) (hγ : 0 < C.γ) (hδ : 0 < C.δ) (hd : ¬C.NoDeaths) (hν : C.ν = 0)
    (hI : C.α * C.γ < C.κ * (C.δ + C.dZ - (C.γ + C.dY))) : C.Good := by
  have hX := h.X_pos
  have hA := h.A_pos
  have hY := h.Y_pos
  have hJ := h.J_pos
  have hμ := h.μ_pos hd
  have hα := h.α_pos
  have hκ := h.κ_nonneg
  have hdA := h.dA_nonneg
  obtain ⟨n₁, n₂, hn₁, hn₁P, hPn₂, hn₂E, hr₁, hr₂⟩ := h.exists_roots hγ hδ hd hI
  refine ⟨1, 2, 1 + 1 / C.X, ⟨one_pos, one_lt_two, by have : 0 < 1 / C.X := by positivity
                                                      linarith, Or.inl ?_⟩, fun _ _ => hγ, univ, Or.inl rfl,
    _, Or.inr rfl, fun ξ hξ => ?_⟩
  · have : (1 + 1 / C.X) * C.X = C.X + 1 := by field_simp
    linarith
  -- the numbers
  obtain ⟨ε, hε'⟩ : ∃ ε, ε = C.A / C.X := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε']; positivity
  obtain ⟨R, hR'⟩ : ∃ R, R = C.α + C.κ + C.dA := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hR']; linarith
  obtain ⟨w, hw, hw1, hwξ⟩ : ∃ w > 0, w < 1 ∧ w * (1 + ε) < ξ / C.X := by
    have h0 : 0 < ξ / C.X := by positivity
    refine ⟨min (1 / 2) (ξ / C.X / (2 * (1 + ε))), by positivity,
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ξ / C.X / (2 * (1 + ε)))) (by linarith : 0 ≤ 1 + ε)
    have h2 : ξ / C.X / (2 * (1 + ε)) * (1 + ε) = ξ / C.X / 2 := by field_simp
    linarith
  obtain ⟨g₁, hg₁'⟩ : ∃ g, g = C.wt n₁ n₂ * (C.δ + C.dZ - n₁) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂'⟩ : ∃ g, g = C.wt n₂ n₁ * (C.δ + C.dZ - n₂) := ⟨_, rfl⟩
  have hg₁ : 0 ≤ g₁ := by
    rw [hg₁', wt]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
  have hg₂ : 0 ≤ g₂ := by
    rw [hg₂', wt]
    exact mul_nonneg (div_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
  have hσr : C.sig C.rest = 1 + ε := by
    rw [hε', sig, rest, add_div, div_self hX.ne']
  obtain ⟨G, hG, hG1, hG0, hGz⟩ := exists_primitive_real (g := fun σ => -drop ε w σ) (m := 1 + ε)
    (continuous_drop hw).neg (fun σ hσ => neg_neg_of_pos (drop_pos hw hw1 hσ)) fun σ hσ => neg_pos.2 (drop_neg hw hσ)
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun σ => (hG σ).continuousAt
  let R₀ := C.zoned 1 2 (1 + 1 / C.X) ξ univ
  have hR₀ : ∀ q ∈ R₀, ξ ≤ q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2.1 ∧ q.1 + q.2.1 ≤ 1 := fun q hq => by
    obtain ⟨⟨h1, -, h2, h3, h4, -⟩, h5, -⟩ := hq
    have h6 : 0 < q.2.2.2.1 := by
      rcases h4 hδ.ne' with h5 | h5
      · exact absurd h5.1 hd
      · exact h5.2.1
    have h7 := h5 hδ.ne' hd
    unfold excess at h7
    exact ⟨h1, h2, h3, h6, by linarith⟩
  have hsig : ∀ q : Pt, C.sig q = q.1 / C.X + ε * (q.2.1 / C.A) := fun q => by
    rw [hε', sig]; field_simp
  -- the domain of the potential
  have hdom : ∀ q ∈ R₀, 0 < max (C.sig q) (ε + w) ∧ 0 < q.2.1 / C.A ∧ 0 < max (C.sig q) (ε + w) - ε ∧
      0 < max (C.sig q) (ε + w) - ε * (q.2.1 / C.A) := fun q hq => by
    obtain ⟨h1, h2, -⟩ := hR₀ q hq
    have h3 : 0 < q.1 / C.X := div_pos (hξ.trans_le h1) hX
    have h4 := hsig q
    have h5 := le_max_left (C.sig q) (ε + w)
    have h6 := le_max_right (C.sig q) (ε + w)
    exact ⟨by linarith, div_pos h2 hA, by linarith, by linarith⟩
  let c₀ := C.X / (R * C.A)
  have hc₀ : 0 < c₀ := by positivity
  let P : Pt → ℝ := fun q => pot ε (max (C.sig q) (ε + w)) (q.2.1 / C.A)
  let W : Pt → ℝ := fun q => G (C.sig q) + g₁ / n₁ * G (C.past n₁ q) + g₂ / n₂ * G (C.past n₂ q)
  have hn₂ : 0 < n₂ := by linarith
  have hW0 : ∀ q, G (C.sig q) ≤ W q := fun q => by
    have h1 := mul_nonneg (div_nonneg hg₁ hn₁.le) (hG0 (C.past n₁ q))
    have h2 := mul_nonneg (div_nonneg hg₂ hn₂.le) (hG0 (C.past n₂ q))
    change _ ≤ G (C.sig q) + g₁ / n₁ * G (C.past n₁ q) + g₂ / n₂ * G (C.past n₂ q)
    linarith
  -- the lower bound
  obtain ⟨T, hT, hT0⟩ : ∃ T, (∀ q ∈ R₀, max (C.sig q) (ε + w) ≤ T) ∧ 0 < T := by
    refine ⟨max (1 / C.X) (ε + w), fun q hq => max_le_max_right _ ?_, lt_max_of_lt_left (by positivity)⟩
    exact div_le_div_of_nonneg_right (hR₀ q hq).2.2.2.2 hX.le
  have hlow : ∀ q ∈ R₀, C.A / C.J / T * hfun (q.2.1 / C.A) + c₀ * W q
      ≤ C.share q + (C.A / C.J * P q - C.X / C.J * hfun (q.1 / C.X) + c₀ * W q) := fun q hq => by
    obtain ⟨h1, h2, h3, h4⟩ := hdom q hq
    have h5 := hfun_div_le hε h1 h3 h4
    have h6 := div_le_div_of_nonneg_left (hfun_nonneg h2) h1 (hT q hq)
    have h7 := mul_le_mul_of_nonneg_left (h6.trans h5) (by positivity : 0 ≤ C.A / C.J)
    have h8 : C.share q = C.X / C.J * hfun (q.1 / C.X) + C.A / C.J * hfun (q.2.1 / C.A) := by
      rw [share]; field_simp
    have h9 : C.A / C.J / T * hfun (q.2.1 / C.A) = C.A / C.J * (hfun (q.2.1 / C.A) / T) := by field_simp
    rw [h8, h9]
    change _ ≤ _ + (C.A / C.J * pot ε (max (C.sig q) (ε + w)) (q.2.1 / C.A) - _ + _)
    linarith
  refine ⟨fun q => C.A / C.J * P q - C.X / C.J * hfun (q.1 / C.X) + c₀ * W q, ?_, ?_,
    ⟨C.A / C.J / T, by positivity, fun q hq => ?_⟩, fun q hq h0 => ?_, fun q j t hj hq hqR hql => ?_⟩
  · -- continuity
    have c1 : ContinuousOn P R₀ := (continuousOn_pot ε).comp
      (f := fun q : Pt => (max (C.sig q) (ε + w), q.2.1 / C.A))
      (Continuous.continuousOn (by have := continuous_sig (C := C); fun_prop)) hdom
    have c2 : ContinuousOn (fun q : Pt => hfun (q.1 / C.X)) R₀ := by
      have c3 : ContinuousOn (fun q : Pt => q.1 / C.X) R₀ := Continuous.continuousOn (by fun_prop)
      exact (c3.sub continuousOn_const).sub (c3.log fun q hq => (div_pos (hξ.trans_le (hR₀ q hq).1) hX).ne')
    have c4 : Continuous W := by
      have := continuous_sig (C := C); have := continuous_past (C := C) n₁; have := continuous_past (C := C) n₂
      fun_prop
    exact ((continuousOn_const.mul c1).sub (continuousOn_const.mul c2)).add (continuousOn_const.mul c4.continuousOn)
  · -- the equilibrium
    have e1 : P C.rest = 0 := by
      change pot ε (max (C.sig C.rest) (ε + w)) (C.A / C.A) = 0
      rw [div_self hA.ne', pot_one (drop_den hw).ne']
    have e2 : W C.rest = 0 := by
      change G (C.sig C.rest) + g₁ / n₁ * G (C.past n₁ C.rest) + g₂ / n₂ * G (C.past n₂ C.rest) = 0
      rw [past_rest, past_rest, hσr, hG1]; ring
    have e3 : hfun (C.rest.1 / C.X) = 0 := by
      change hfun (C.X / C.X) = 0
      rw [div_self hX.ne', FastRecovery.hfun_def]; simp
    simp only [e1, e2, e3]; ring
  · have h1 := hlow q hq
    have h2 := mul_nonneg hc₀.le ((hG0 _).trans (hW0 q))
    linarith
  · have h1 := hlow q hq
    have h2 := hdom q hq
    have h3 := hfun_nonneg h2.2.1
    have h4 : 0 < C.A / C.J / T := by positivity
    have h5 := mul_nonneg h4.le h3
    have h6 := mul_nonneg hc₀.le ((hG0 _).trans (hW0 q))
    have h7 : hfun (q.2.1 / C.A) = 0 := (mul_eq_zero.1 (show C.A / C.J / T * hfun (q.2.1 / C.A) = 0 by
      linarith)).resolve_left h4.ne'
    have h8 : W q = 0 := (mul_eq_zero.1 (show c₀ * W q = 0 by linarith)).resolve_left hc₀.ne'
    have h9 := hGz _ (le_antisymm ((hW0 q).trans h8.le) (hG0 _))
    have h10 := eq_one_of_hfun h2.2.1 h7
    rw [hsig, h10] at h9
    exact ⟨(div_eq_one_iff_eq hX.ne').1 (by linarith), (div_eq_one_iff_eq hA.ne').1 h10⟩
  · -- the inequality
    obtain ⟨hx, ha, hy, hz, -⟩ := hR₀ _ hqR
    have hx0 := hξ.trans_le hx
    obtain ⟨d1, d2, d3, d4⟩ := hdom _ hqR
    have dσ := h.sig_deriv hν hq
    have dY₁ := h.past_deriv hν hr₁ (by linarith) (by linarith) hq
    have dY₂ := h.past_deriv hν hr₂ (by linarith) (by linarith) hq
    have dx : HasDerivWithinAt (fun s => (q s).1 / C.X) (C.J / C.X
        * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J - j / C.J)) (Iic t) t := by
      refine (hq.x.div_const C.X).congr_deriv ?_
      rw [hν]; field_simp; ring
    have da : HasDerivWithinAt (fun s => (q s).2.1 / C.A) (C.J / C.A * (j / C.J - (q t).2.1 / C.A)) (Iic t) t := by
      refine (hq.a.div_const C.A).congr_deriv ?_
      have e2 : C.α + C.κ + C.μ + C.dA = C.J / C.A := by rw [eq_div_iff hA.ne']; exact h.eqA.symm
      rw [e2]; field_simp
    have hinf := h.infected_eq hν (n₁ := n₁) (n₂ := n₂) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (q t)
    rw [← hg₁', ← hg₂', ← hR'] at hinf
    have hs0 : 0 < (q t).1 / C.X := div_pos hx0 hX
    have hsξ : w * (1 + ε) < (q t).1 / C.X := hwξ.trans_le (div_le_div_of_nonneg_right hx hX.le)
    have hret : 0 < (C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J := by
      have : 0 < 1 - (q t).1 := by have := (hR₀ _ hqR).2.2.2.2; linarith
      positivity
    have hj0 : 0 < j / C.J := by positivity
    have hsg := hsig (q t)
    have ea : (q t).2.1 / C.A = 1 → (q t).2.1 = C.A := (div_eq_one_iff_eq hA.ne').1
    have eg : C.gain (q t) j = hfun (1 / ((q t).1 / C.X)) + (1 - 1 / ((q t).1 / C.X))
        * (1 - (C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J) + hfun (j / C.J / ((q t).2.1 / C.A)) := by
      rw [gain, hν, zero_mul, sub_zero]
    -- the averages
    have dW : HasDerivWithinAt (fun s => W (q s)) _ (Iic t) t :=
      (((hG _).comp_hasDerivWithinAt_of_eq t dσ rfl).add
        (((hG _).comp_hasDerivWithinAt_of_eq t dY₁ rfl).const_mul (g₁ / n₁))).add
        (((hG _).comp_hasDerivWithinAt_of_eq t dY₂ rfl).const_mul (g₂ / n₂))
    have hH := antitone_drop (ε := ε) hw
    have hH1 := drop_rest (ε := ε) hw1
    rw [hσr] at dW hinf
    have t1 := mul_le_mul_of_nonneg_left (average_term (σ := C.sig (q t)) (Y := C.past n₁ (q t)) hH hH1 hn₁ hμ.le) hg₁
    have t2 := mul_le_mul_of_nonneg_left (average_term (σ := C.sig (q t)) (Y := C.past n₂ (q t)) hH hH1 hn₂ hμ.le) hg₂
    have t3 : 0 ≤ C.μ * ((1 + ε - C.sig (q t)) * drop ε w (C.sig (q t))) := by
      refine mul_nonneg hμ.le ?_
      rcases le_total (C.sig (q t)) (1 + ε) with h1 | h1
      · exact mul_nonneg (by linarith) (by linarith [hH h1])
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hH h1])
    obtain ⟨DW, hDW, hDWle⟩ : ∃ D, HasDerivWithinAt (fun s => W (q s)) D (Iic t) t ∧
        c₀ * D ≤ ((q t).2.1 / C.A - 1) * drop ε w (C.sig (q t)) := by
      refine ⟨_, dW, ?_⟩
      have e1 : ((q t).2.1 / C.A - 1) * drop ε w (C.sig (q t))
          = c₀ * ((R * C.A / C.X * ((q t).2.1 / C.A - 1)) * drop ε w (C.sig (q t))) := by
        change _ = C.X / (R * C.A) * _
        field_simp
      rw [e1, ← hinf]
      refine mul_le_mul_of_nonneg_left ?_ hc₀.le
      have e2 : ∀ g n Q : ℝ, g / n * Q = g * (1 / n * Q) := fun g n Q => by ring
      rw [e2 g₁, e2 g₂]
      linarith
    -- the share of the susceptible
    have dh : HasDerivWithinAt (fun s => hfun ((q s).1 / C.X)) ((1 - 1 / ((q t).1 / C.X)) * (C.J / C.X
        * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J - j / C.J))) (Iic t) t := by
      refine ((dx.sub_const 1).sub (dx.log hs0.ne')).congr_deriv ?_
      field_simp
    -- the potential on both sides of the cut
    have p1 : 0 < C.sig (q t) := by rw [hsg]; positivity
    obtain ⟨dP, hdP, hdPle, hdPeq⟩ : ∃ d, LDini (fun s => P (q s)) t d ∧
        C.A / C.J * d ≤ C.gain (q t) j + (1 - 1 / ((q t).1 / C.X))
            * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J - j / C.J)
          - ((q t).2.1 / C.A - 1) * drop ε w (C.sig (q t)) ∧
        (C.A / C.J * d = C.gain (q t) j + (1 - 1 / ((q t).1 / C.X))
            * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J - j / C.J)
          - ((q t).2.1 / C.A - 1) * drop ε w (C.sig (q t)) → (q t).2.1 / C.A = 1) := by
      set e := (q t).2.1 / C.A with he
      set s := (q t).1 / C.X with hs
      set r := (C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J with hr
      set i := j / C.J with hi
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.gain (q t) j + (1 - 1 / s) * (r - i) - (e - 1) * drop ε w (C.sig (q t)) := ⟨_, rfl⟩
      have hQ' : Q = Real.log s + hfun (i / e) - (1 - 1 / s) * i - (e - 1) * drop ε w (C.sig (q t)) := by
        rw [hQ, eg, FastRecovery.hfun_def (1 / s), one_div, Real.log_inv]; ring
      have scale : ∀ d, C.A / C.J * (C.J / C.A * d) = d := fun d => by field_simp
      rw [← hQ]
      -- enough people are susceptible
      have sideA : ε + w ≤ C.sig (q t) → ∃ d, LDini (fun u => pot ε (C.sig (q u)) ((q u).2.1 / C.A)) t (C.J / C.A * d) ∧
          d ≤ Q ∧ (d = Q → e = 1) := fun hc => by
        rw [max_eq_left hc] at d1 d3 d4
        have h1 : 0 < s + ε * e - ε := by rw [← hsg]; exact d3
        have h2 := potential_ineq (ξ := r / 2) hε hs0 d2 hj0 (half_pos hret) h1
        have h3 := FastRecovery.force_nonneg d2 d3 d4
        have h4 := hfun_nonneg (show 0 < i / (s * e) by positivity)
        have h5 : drop ε w (C.sig (q t)) = 1 / (s + ε * e - ε) - 1 := by rw [drop, max_eq_left hc, hsg]
        have h6 : 1 / (C.sig (q t) - ε * e) - 1 = 1 / s - 1 := by rw [hsg]; ring_nf
        have h7 : 0 ≤ ε * force ε (C.sig (q t)) e * (r / 2) := by positivity
        rw [← hsg] at h2 h5
        refine ⟨(1 / s - 1) * (1 - 1 / e) * (i - e) - ε * force ε (C.sig (q t)) e * (r - e),
          (LDini.of_deriv (hasDerivWithinAt_pot hε dσ da d1 d2 d3 d4)).mono (le_of_eq ?_), ?_, fun h8 => ?_⟩
        · have h8 : C.J / C.X = C.J / C.A * ε := by rw [hε']; field_simp
          rw [h6, h8]; ring
        · rw [hQ', h5]; linarith
        · rw [hQ', h5] at h8
          have h9 : ε * force ε (C.sig (q t)) e * (r / 2) = 0 := le_antisymm (by linarith) h7
          have h10 : force ε (C.sig (q t)) e = 0 := by
            rcases mul_eq_zero.1 h9 with h11 | h11
            · exact (mul_eq_zero.1 h11).resolve_left hε.ne'
            · exact absurd h11 (by positivity)
          exact eq_one_of_force d1 d2 d3 d4 h10
      -- hardly anybody is susceptible
      have sideB : C.sig (q t) ≤ ε + w → ∃ d, LDini (fun u => pot ε (ε + w) ((q u).2.1 / C.A)) t (C.J / C.A * d) ∧
          d < Q := fun hc => by
        rw [max_eq_right hc] at d1 d3 d4
        have h2 := (frozen_ineq hε hw hw1 hsξ d2 hj0 (by rw [← hsg]; exact hc)).2
        have h5 : drop ε w (C.sig (q t)) = 1 / w - 1 := by rw [drop, max_eq_right hc]; ring_nf
        refine ⟨(1 / (ε + w - ε * e) - 1) * (1 - 1 / e) * (i - e),
          (LDini.of_deriv (hasDerivWithinAt_pot hε (hasDerivWithinAt_const t (Iic t) (ε + w)) da d1 d2 d3 d4)).mono
            (le_of_eq ?_), ?_⟩
        · ring
        · rw [hQ', h5]; linarith
      have hcσ := dσ.continuousWithinAt
      have c1 : ∀ u, ε + w ≤ C.sig (q u) → P (q u) = pot ε (C.sig (q u)) ((q u).2.1 / C.A) := fun u hu => by
        change pot _ _ _ = _
        rw [max_eq_left hu]
      have c2 : ∀ u, C.sig (q u) ≤ ε + w → P (q u) = pot ε (ε + w) ((q u).2.1 / C.A) := fun u hu => by
        change pot _ _ _ = _
        rw [max_eq_right hu]
      have hJA : 0 < C.J / C.A := by positivity
      rcases lt_trichotomy (C.sig (q t)) (ε + w) with hc | hc | hc
      · obtain ⟨b, hb, hb1⟩ := sideB hc.le
        refine ⟨_, LDini.cut (d₁ := 0) (d := C.J / C.A * b) hcσ c1 c2 (fun h => absurd h hc.not_ge)
          fun _ => ⟨hb, le_rfl⟩, ?_, ?_⟩
        · rw [scale]; exact hb1.le
        · rw [scale]; exact fun h => absurd h hb1.ne
      · obtain ⟨b, hb, hb1⟩ := sideB hc.le
        obtain ⟨a, ha', ha1, ha2⟩ := sideA hc.ge
        refine ⟨_, LDini.cut (d := C.J / C.A * max a b) hcσ c1 c2
          (fun _ => ⟨ha', mul_le_mul_of_nonneg_left (le_max_left a b) hJA.le⟩)
          fun _ => ⟨hb, mul_le_mul_of_nonneg_left (le_max_right a b) hJA.le⟩, ?_, ?_⟩
        · rw [scale]; exact max_le ha1 hb1.le
        · rw [scale]
          intro h
          rcases max_choice a b with h1 | h1
          · exact ha2 (h1.symm.trans h)
          · exact absurd (h1.symm.trans h) hb1.ne
      · obtain ⟨a, ha', ha1, ha2⟩ := sideA hc.le
        refine ⟨_, LDini.cut (d₂ := 0) (d := C.J / C.A * a) hcσ c1 c2 (fun _ => ⟨ha', le_rfl⟩)
          fun h => absurd h hc.not_ge, ?_, ?_⟩
        · rw [scale]; exact ha1
        · rw [scale]; exact ha2
    refine ⟨_, ((hdP.const_mul (by positivity : 0 ≤ C.A / C.J)).add (LDini.of_deriv (dh.const_mul (-(C.X / C.J))))).add
      (LDini.of_deriv (hDW.const_mul c₀)) |>.congr (Eventually.of_forall fun s => ?_) ?_, ?_, ?_⟩
    · ring
    · ring
    · have e : -(C.X / C.J) * ((1 - 1 / ((q t).1 / C.X)) * (C.J / C.X
          * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J - j / C.J))) = -((1 - 1 / ((q t).1 / C.X))
          * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J - j / C.J)) := by
        field_simp
      rw [e]; linarith
    · have e : -(C.X / C.J) * ((1 - 1 / ((q t).1 / C.X)) * (C.J / C.X
          * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J - j / C.J))) = -((1 - 1 / ((q t).1 / C.X))
          * ((C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1) / C.J - j / C.J)) := by
        field_simp
      rw [e]
      exact fun h1 => ea (hdPeq (by linarith))

end SIRS.FatalNetwork.City
