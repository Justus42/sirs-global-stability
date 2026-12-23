module

public import SIRS.VaccinatedStages.Disc

@[expose] public section

/-!
# Two infectious stages with vaccination: `κ < 1 ≤ ν`

`Rates.good_of_quick_fast`: in convenient units `Rates.Good` holds if direct recovery from the first
stage is slower and vaccination is at least as fast as the average recovery. One storage function
serves for all `R0`; the function for the susceptible people depends on the size of `R0`.
-/

namespace SIRS.VaccinatedStages.Rates

variable {R : Rates}

/-- What the storage function in terms of the immune people and the second stage is supplied with. -/
noncomputable def quickSupply (R : Rates) (w K x z v : ℝ) : ℝ :=
  K * (-z * (R.ν * x - R.δ * z - (1 - w) * (x + z)) + w * ((R.ν - 1) / (R.ν + R.δ)) * v ^ 2)

theorem exists_storesV (h : R.Normal) (hν : 1 ≤ R.ν) :
    ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ ∀ K > 0, R.StoresV (R.quickSupply w K) := by
  have hR := h.valid
  have hκ := hR.κ_nonneg
  have hB := sub_pos.2 h.κ_lt
  have hA := hR.A_pos
  have hm := h.m_pos
  obtain ⟨b, hb⟩ : ∃ b, b = (1 - R.κ) / (R.ν + R.δ + (R.α + R.γ)) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b * (R.ν + R.δ + (R.α + R.γ)) = 1 - R.κ := by rw [hb]; field_simp
  have hbA : 0 < b * (R.ν + R.δ) := by positivity
  have hbm : 0 < b * (R.α + R.γ) := by positivity
  refine ⟨b * (R.ν + R.δ), hbA.le, by linarith, fun K hK => ?_⟩
  refine StoresV.of_form (K * (1 / 2)) (K * b) (K * (b * (R.ν - R.κ) / (2 * (R.α + R.γ))))
    (fun z v => ?_) fun x z v => le_of_eq ?_
  · have h1 := quad_nonneg (a := 1 / 2) (b := b) (c := b * (R.ν - R.κ) / (2 * (R.α + R.γ)))
      (by norm_num) (by
        have h2 : b * (R.α + R.γ) ≤ R.ν - R.κ := by linarith
        have h3 : 4 * (1 / 2) * (b * (R.ν - R.κ) / (2 * (R.α + R.γ)))
            = b * (R.ν - R.κ) / (R.α + R.γ) := by field_simp; norm_num
        rw [h3, le_div_iff₀ hm]
        have := mul_le_mul_of_nonneg_left h2 hb0.le
        linarith) z v
    have h2 := mul_nonneg hK.le h1
    linarith
  · have h1 : R.κ = 1 - b * (R.ν + R.δ + (R.α + R.γ)) := by linarith
    unfold quickSupply
    rw [h1]
    field_simp
    ring

theorem quickSupply_zero (h : R.Normal) (hν : 1 ≤ R.ν) {w K : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hK : 0 < K) (n v : ℝ) : 0 ≤ R.quickSupply w K 0 n v := by
  have hA := h.valid.A_pos
  have hδ := h.δ_pos
  have h1 : R.quickSupply w K 0 n v
      = K * ((R.δ + (1 - w)) * n ^ 2 + w * ((R.ν - 1) / (R.ν + R.δ)) * v ^ 2) := by
    unfold quickSupply; ring
  have := sub_nonneg.2 hw1
  have := sub_nonneg.2 hν
  rw [h1]
  positivity

/-- The scale for which the inequalities in `Quick.lean` apply. -/
theorem quickSupply_eq (h : R.Normal) (hν : 1 ≤ R.ν) {u : ℝ} (hu : u ≠ 0) (w n v : ℝ) :
    R.quickSupply w (R.δ / (R.ν * R.X)) (R.X * u) (-n - R.X * u) v
      = u * supply R.δ (R.δ * (R.ν - 1) / (R.ν + R.δ)) w
          ((R.ν + R.δ) * (R.X * u) / (1 + R.δ)) n v
          / ((1 + R.δ * (R.ν - 1) / (R.ν + R.δ)) * ((R.ν + R.δ) * (R.X * u) / (1 + R.δ)))
        - u * ((1 + R.δ) * ((R.ν + R.δ) * (R.X * u) / (1 + R.δ)) + R.δ * n) := by
  have hA := h.valid.A_pos
  have hδ := h.δ_pos
  have hX := h.valid.X_pos
  have hν0 : 0 < R.ν := by linarith
  have h1 : 1 + R.δ * (R.ν - 1) / (R.ν + R.δ) = R.ν * (1 + R.δ) / (R.ν + R.δ) := by
    field_simp; ring
  rw [h1]
  unfold quickSupply supply
  field_simp
  ring

/-- **The case `κ < 1 ≤ ν`.** -/
theorem good_of_quick_fast (h : R.Normal) (hν : 1 ≤ R.ν) : R.Good := by
  have hR := h.valid
  have hδ := h.δ_pos
  have hA := hR.A_pos
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hY := hR.Y_pos
  have hXlt := hR.X_lt
  have hbal := h.balance
  have hν0 : 0 < R.ν := by linarith
  obtain ⟨w, hw0, hw1, hS⟩ := exists_storesV h hν
  obtain ⟨a, ha⟩ : ∃ a, a = R.δ * (R.ν - 1) / (R.ν + R.δ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    have := sub_nonneg.2 hν
    rw [ha]; positivity
  have haδ : a ≤ R.δ := by
    rw [ha, div_le_iff₀ hA]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have hK : 0 < R.δ / (R.ν * R.X) := by positivity
  have hsmooth : ∀ K, ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ => R.quickSupply w K p.1 p.2.1 p.2.2 :=
    fun K => by unfold quickSupply; fun_prop
  -- the equilibrium value of `s`
  have hone : ∀ K > 0, ∀ {e v p : ℝ} (n D : ℝ), 0 < e → 0 < v → p = 0 →
      (gain₀ 1 e p D - R.quickSupply w K (R.X * (1 - 1)) (-n - R.X * (1 - 1)) (v - 1) ≤ 0 ∧
        ((1 : ℝ) ≠ 1 →
          gain₀ 1 e p D - R.quickSupply w K (R.X * (1 - 1)) (-n - R.X * (1 - 1)) (v - 1) < 0)) ∧
      (gain₁ 1 e v p D - R.quickSupply w K (R.X * (1 - 1)) (-n - R.X * (1 - 1)) (v - 1) ≤ 0 ∧
        ((1 : ℝ) ≠ 1 →
          gain₁ 1 e v p D - R.quickSupply w K (R.X * (1 - 1)) (-n - R.X * (1 - 1)) (v - 1) < 0)) :=
    fun K hK {e v p} n D he hv hp => by
      have h1 := quickSupply_zero h hν hw0 hw1 hK (-n) (v - 1)
      have h2 := second_le (g := 1) he hv
      rw [sub_self, mul_zero, sub_zero, hp]
      unfold gain₀ gain₁
      norm_num at h2 ⊢
      constructor <;> linarith
  -- how `θ` depends on `R0`
  obtain ⟨c, hc⟩ : ∃ c, c = (R.ν + R.δ) * R.X / (1 + R.δ) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcu : ∀ u, (R.ν + R.δ) * (R.X * u) / (1 + R.δ) = c * u := fun u => by rw [hc]; ring
  have hcP : c * (R.X₀ / R.X - 1) = 1 := by
    rw [hc]; field_simp; linarith
  have hD : ∀ u n, (R.ν + R.δ) * (R.X * u) + R.δ * n = (1 + R.δ) * (c * u) + R.δ * n := fun u n => by
    rw [hc]; field_simp
  have hroot : ∀ s : ℝ, 0 ≤ s → ∃ g : ℝ, 0 ≤ g ∧ s = g ^ 2 := fun s hs =>
    ⟨√s, Real.sqrt_nonneg _, (Real.sq_sqrt hs).symm⟩
  have hM : ∀ M x : ℝ, 1 - M - x = -(M - 1) - x := fun M x => by ring
  have hu0 : ∀ {g : ℝ}, 0 ≤ g → g ≠ 1 → g ^ 2 - 1 ≠ 0 := fun {g} hg hg1 h2 =>
    hg1 (by
      have h3 : (g - 1) * (g + 1) = 0 := by linear_combination h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by positivity)))
  have hθ1 : ∀ {s : ℝ}, R.X * s ≤ R.X₀ → c * (s - 1) ≤ 1 := fun {s} h2 => by
    refine le_trans ?_ hcP.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ((le_div_iff₀' hX).2 h2) 1) hc0.le
  have hneg : ∀ {g : ℝ}, 0 ≤ g → g < 1 → c * (g ^ 2 - 1) < 0 := fun {g} hg hg1 => by
    have := mul_pos (sub_pos.2 hg1) (by linarith : 0 < 1 + g)
    exact mul_neg_of_pos_of_neg hc0 (by linarith)
  have hpos : ∀ {g : ℝ}, 1 < g → 0 < c * (g ^ 2 - 1) := fun {g} hg1 => by
    have := mul_pos (sub_pos.2 hg1) (by linarith : 0 < 1 + g)
    exact mul_pos hc0 (by linarith)
  -- the first inequality for `p = s - 1`
  have hfirst : ∀ {g e v : ℝ} (n : ℝ), 0 ≤ g → g ≠ 1 → 0 < e →
      -e * (g ^ 2 - 1) ^ 2 - (g ^ 2 - 1) * supply R.δ a w (c * (g ^ 2 - 1)) n (v - 1)
        / ((1 + a) * (c * (g ^ 2 - 1))) < 0 := fun {g e v} n hg hg1 he => by
    have h2 := hu0 hg hg1
    have h3 := supply_nonneg (θ := c * (g ^ 2 - 1)) (n := n) (y := v - 1) hδ ha0 haδ hw0 hw1
    have h4 : (g ^ 2 - 1) * supply R.δ a w (c * (g ^ 2 - 1)) n (v - 1)
        / ((1 + a) * (c * (g ^ 2 - 1))) = supply R.δ a w (c * (g ^ 2 - 1)) n (v - 1)
        / ((1 + a) * c) := by field_simp
    rw [h4]
    have h5 : 0 ≤ supply R.δ a w (c * (g ^ 2 - 1)) n (v - 1) / ((1 + a) * c) := by positivity
    have h6 : 0 < e * (g ^ 2 - 1) ^ 2 := by positivity
    linarith
  rcases le_or_gt (R.X₀ / R.X) ((a + 1 / 2) ^ 2) with hU | hU
  · -- small `R0`
    have ha2 : 1 / 2 < a := by
      have h1 : 1 < (a + 1 / 2) ^ 2 := ((one_lt_div hX).2 hXlt).trans_le hU
      by_contra! h3
      have := pow_le_one₀ (n := 2) (by positivity) (by linarith : a + 1 / 2 ≤ 1)
      linarith
    refine good_of_gain h (ψ := fun s => s - 1) (by fun_prop) (fun s _ => mul_self_nonneg _)
      (hsmooth _) (hsmooth _) (hS _ hK) (hS _ hK) fun s e v x M hs he hv h2 hx hMe => ?_
    obtain ⟨g, hg, rfl⟩ := hroot s hs
    rw [hM, hx]
    rcases eq_or_ne g 1 with rfl | hg1
    · rw [one_pow]
      exact hone _ hK _ _ he hv (sub_self _)
    · rw [quickSupply_eq h hν (hu0 hg hg1), hcu, hD, ← ha, hMe]
      have l0 := hfirst (v := v) (R.E * e + R.Y * v - 1) hg hg1 he
      have l1 : -v * (g ^ 2 - 1) ^ 2 + ((g ^ 2 - 1) + (2 - g ^ 2 * v / e - e / v))
          - (g ^ 2 - 1) * supply R.δ a w (c * (g ^ 2 - 1)) (R.E * e + R.Y * v - 1) (v - 1)
            / ((1 + a) * (c * (g ^ 2 - 1))) < 0 := by
        rcases lt_or_gt_of_ne hg1 with h7 | h7
        · exact quick_neg hδ ha0 haδ hw0 hw1 hE hY h.sum hg h7 he hv (hneg hg h7)
            (Or.inl (by linarith))
        · refine quick_pos hδ ha0 haδ hw0 hw1 hE hY h.sum h7 he hv (hpos h7) (hθ1 h2) ?_
          have h8 : g ≤ a + 1 / 2 :=
            le_of_sq_le_sq (((le_div_iff₀' hX).2 h2).trans hU) (by positivity)
          linarith
      unfold gain₀ gain₁
      exact ⟨⟨by linarith, fun _ => by linarith⟩, by linarith, fun _ => by linarith⟩
  · rcases le_or_gt (R.X₀ / R.X) 2 with hP | hP
    · -- `R0 ≤ 2`
      have ha1 : a ≤ 1 := by
        by_contra! h1
        have h2 := pow_le_pow_left₀ (by norm_num) (by linarith : 3 / 2 ≤ a + 1 / 2) 2
        norm_num at h2
        linarith
      have hc1 : 1 ≤ c := by
        by_contra! h1
        have h2 : 0 < R.X₀ / R.X - 1 := sub_pos.2 ((one_lt_div hX).2 hXlt)
        have := mul_lt_mul_of_pos_right h1 h2
        linarith
      refine good_of_gain h (ψ := fun s => (s - 1) / max s 1) ?_ (fun s hs => ?_)
        (hsmooth _) (hsmooth _) (hS _ hK) (hS _ hK) fun s e v x M hs he hv h2 hx hMe => ?_
      · have : ∀ s : ℝ, max s 1 ≠ 0 := fun s => (lt_max_of_lt_right one_pos).ne'
        fun_prop (disch := assumption)
      · rw [mul_div_assoc']
        exact div_nonneg (mul_self_nonneg _) (hs.trans (le_max_left _ _))
      · obtain ⟨g, hg, rfl⟩ := hroot s hs
        rw [hM, hx]
        rcases eq_or_ne g 1 with rfl | hg1
        · rw [one_pow]
          exact hone _ hK _ _ he hv (by norm_num)
        · rw [quickSupply_eq h hν (hu0 hg hg1), hcu, hD, ← ha, hMe]
          rcases lt_or_gt_of_ne hg1 with h7 | h7
          · have h8 : g ^ 2 ≤ 1 := by
              have := hneg hg h7
              have := neg_of_mul_neg_right this hc0.le
              linarith
            have l0 := hfirst (v := v) (R.E * e + R.Y * v - 1) hg hg1 he
            have l1 := quick_neg hδ ha0 haδ hw0 hw1 hE hY h.sum hg h7 he hv (hneg hg h7) (Or.inr (by
              have := mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 h8)
              linarith))
            simp only [max_eq_right h8, div_one]
            unfold gain₀ gain₁
            exact ⟨⟨by linarith, fun _ => by linarith⟩, by linarith, fun _ => by linarith⟩
          · have h8 : 1 ≤ g ^ 2 := by
              have := hpos h7
              have := pos_of_mul_pos_right this hc0.le
              linarith
            have hg0 : 0 < g := by linarith
            have l1 := quick_low (y := v - 1) (n := R.E * e + R.Y * v - 1) hδ ha0 haδ ha1 hw0 hw1 h7
              (((le_div_iff₀' hX).2 h2).trans hP) (hpos h7) (hθ1 h2)
              (le_mul_of_one_le_left (sub_nonneg.2 h8) hc1)
            simp only [max_eq_left h8]
            obtain ⟨t0, t1⟩ := gain_arc he hv (by field_simp) l1
            exact ⟨⟨t0.le, fun _ => t0⟩, t1.le, fun _ => t1⟩
    · -- large `R0`
      obtain ⟨G, hG0, hG⟩ := hroot (R.X₀ / R.X) (by linarith)
      rw [hG] at hU hP hcP
      have hG1 : 7 / 5 < G := lt_of_pow_lt_pow_left₀ 2 hG0 (by linarith)
      have hGa : a + 1 / 2 < G := lt_of_pow_lt_pow_left₀ 2 hG0 hU
      -- the two numbers for `Disc.lean`
      obtain ⟨d, hd⟩ : ∃ d, d = R.ν * R.X := ⟨_, rfl⟩
      have hd0 : 0 < d := by rw [hd]; positivity
      have hdc : d = (1 + a) * c := by rw [hd, ha, hc]; field_simp; ring
      have hdP : d * (G ^ 2 - 1) = 1 + a := by rw [hdc]; linear_combination (1 + a) * hcP
      have hd2 : d ≤ 2 := by
        by_contra! h1
        have h3 := mul_lt_mul_of_pos_right h1 (by linarith : 0 < G ^ 2 - 1)
        have h4 := mul_nonneg (sub_nonneg.2 hG1.le) hG0
        linarith
      have h1w := sub_nonneg.2 hw1
      have hδw : 0 < R.δ + (1 - w) := by positivity
      obtain ⟨b, hb⟩ : ∃ b, b = (1 - w) * (R.ν + R.δ) * R.X / (R.δ + (1 - w)) := ⟨_, rfl⟩
      have hb0 : 0 ≤ b := by rw [hb]; positivity
      have hbd : b ≤ d := by
        rw [hb, hd, div_le_iff₀ hδw]
        have h3 : 0 ≤ R.X * (R.δ * (R.ν - 1 + w)) := by
          have : 0 ≤ R.ν - 1 + w := by linarith
          positivity
        linarith
      have hΛ : 0 < 2 / (1 + d) := by positivity
      have hK' : 0 < 2 / (1 + d) * R.δ ^ 2 / (R.δ + (1 - w)) := by positivity
      refine good_of_gain h (continuous_cap hΛ (d + b)) (fun s hs => cap_sign hΛ (by positivity) hs)
        (hsmooth _) (hsmooth _) (hS _ hK') (hS _ hK') fun s e v x M hs he hv h2 hx hMe => ?_
      obtain ⟨g, hg, rfl⟩ := hroot s hs
      rw [hM, hx]
      rcases eq_or_ne g 1 with rfl | hg1
      · rw [one_pow]
        refine hone _ hK' _ _ he hv ?_
        unfold cap
        rw [sub_self, zero_div, mul_zero, zero_sub]
        exact max_eq_left (by linarith)
      · have hgG : g ≤ G := le_of_sq_le_sq (hG ▸ (le_div_iff₀' hX).2 h2) hG0
        have hu : R.quickSupply w (2 / (1 + d) * R.δ ^ 2 / (R.δ + (1 - w))) (R.X * (g ^ 2 - 1))
              (-(M - 1) - R.X * (g ^ 2 - 1)) (v - 1)
            = 2 / (1 + d) * (((R.ν + R.δ) * (R.X * (g ^ 2 - 1)) + R.δ * (M - 1) - d * (g ^ 2 - 1))
                * ((R.ν + R.δ) * (R.X * (g ^ 2 - 1)) + R.δ * (M - 1) - b * (g ^ 2 - 1)))
              + 2 / (1 + d) * R.δ ^ 2 / (R.δ + (1 - w))
                * (w * ((R.ν - 1) / (R.ν + R.δ)) * (v - 1) ^ 2) := by
          unfold quickSupply
          rw [hb, hd]
          field_simp
          ring
        have hu' : 0 ≤ 2 / (1 + d) * R.δ ^ 2 / (R.δ + (1 - w))
                * (w * ((R.ν - 1) / (R.ν + R.δ)) * (v - 1) ^ 2) := by
          have := sub_nonneg.2 hν
          positivity
        have hdg1 : d * (g - 1) ≤ 1 := by
          have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right hgG 1) hd0.le
          have h4 : d * (G - 1) ≤ 1 := by
            by_contra! h5
            have := mul_lt_mul_of_pos_right h5 (by linarith : 0 < G + 1)
            linarith
          linarith
        have hdg : d * (g ^ 2 - 1) ≤ g + 1 / 2 := by
          have h3 : 0 < G ^ 2 - 1 := by linarith
          refine le_of_mul_le_mul_right (a := G ^ 2 - 1) ?_ h3
          rcases le_total (g ^ 2 - 1) 0 with h4 | h4
          · have h5 := mul_nonneg hd0.le (neg_nonneg.2 h4)
            have h6 := mul_nonneg h5 h3.le
            have h7 : 0 ≤ (g + 1 / 2) * (G ^ 2 - 1) := by positivity
            linarith
          · have h5 := mul_le_mul_of_nonneg_right (by linarith : 1 + a ≤ G + 1 / 2) h4
            have h6 := mul_nonneg (sub_nonneg.2 hgG) (by positivity : 0 ≤ g * G + (G + g) / 2 + 1)
            have h7 : d * (g ^ 2 - 1) * (G ^ 2 - 1) = (1 + a) * (g ^ 2 - 1) := by rw [← hdP]; ring
            linarith
        obtain ⟨t0, t1⟩ := gain_disc hd0 hd2 hb0 hbd hg hg1 he hv hdg1 (Or.inl hdg)
          ((R.ν + R.δ) * (R.X * (g ^ 2 - 1)) + R.δ * (M - 1))
        rw [hu]
        exact ⟨⟨by linarith, fun _ => by linarith⟩, by linarith, fun _ => by linarith⟩

end SIRS.VaccinatedStages.Rates
