module

public import SIRS.VaccinatedStages.Slow

@[expose] public section

/-!
# Two infectious stages with vaccination: lifelong immunity

If immunity is never lost, `δ = 0`, the immune people do not matter for the others. The Lyapunov function
is `X h(s) + E h(e) + (q (α + κ) E / γ) h(v)` with `h r = r - 1 - log r`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages.Rates

variable {R : Rates} {s e v : ℝ → ℝ}

/-- The Lyapunov function for lifelong immunity. -/
noncomputable def lifelong (R : Rates) (s e v : ℝ) : ℝ :=
  R.X * hfun s + R.E * hfun e + R.q * ((R.α + R.κ) * R.E) / R.γ * hfun v

theorem Traj.hasDeriv_lifelong (hR : R.Valid) (hδ : R.δ = 0) (h : R.Traj s e v) {t : ℝ}
    (ht : 0 ≤ t) : ∃ V', HasDerivWithinAt (fun t => R.lifelong (s t) (e t) (v t)) V' (Ici 0) t ∧
      V' ≤ -(R.ν * R.X ^ 2 / R.X₀ * (s t - 1) ^ 2) := by
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hγ := hR.γ_pos
  have hr := hR.r_pos
  have hX₀ := hX.trans hR.X_lt
  have hν := hR.ν_nonneg
  obtain ⟨hs, he, hv, -, hsX⟩ := h.ok t ht
  refine ⟨_, ((((hasDerivAt_hfun hs).comp_hasDerivWithinAt t (h.ds t ht)).const_mul R.X).fun_add
        (((hasDerivAt_hfun he).comp_hasDerivWithinAt t (h.de t ht)).const_mul R.E)).fun_add
        (((hasDerivAt_hfun hv).comp_hasDerivWithinAt t (h.dv t ht)).const_mul _), ?_⟩
  generalize s t = s at *
  generalize e t = e at *
  generalize v t = v at *
  have h1 : R.X * ((1 - 1 / s) * R.ds s e v) + R.E * ((1 - 1 / e) * R.de s e v)
        + R.q * ((R.α + R.κ) * R.E) / R.γ * ((1 - 1 / v) * R.dv e v)
      = -(R.ν * R.X * (s - 1) ^ 2 / s) + (R.α + R.κ) * R.E * ((1 - 1 / s)
        + (-(1 - 1 / s) * (s * ((1 - R.q) * e + R.q * v))
        + (1 - 1 / e) * (s * ((1 - R.q) * e + R.q * v) - e) + R.q * ((1 - 1 / v) * (e - v)))) := by
    unfold Rates.ds Rates.de Rates.dv inc
    rw [hδ]
    field_simp
    ring
  have h2 := infection_le hR.q_nonneg hR.q_le_one hs he hv
  have h3 := Real.log_le_sub_one_of_pos (one_div_pos.2 hs)
  rw [one_div, Real.log_inv, ← one_div] at h3
  have h4 := mul_le_mul_of_nonneg_left (add_le_add_right h2 (1 - 1 / s)) (mul_pos hr hE).le
  have h5 : (R.α + R.κ) * R.E * (1 - 1 / s + -Real.log s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hr hE).le (by linarith)
  have h6 : R.ν * R.X ^ 2 / R.X₀ * (s - 1) ^ 2 ≤ R.ν * R.X * (s - 1) ^ 2 / s := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hX₀ hs]
    have := mul_le_mul_of_nonneg_left hsX.le (by positivity : 0 ≤ R.ν * R.X * (s - 1) ^ 2)
    linarith
  rw [h1]
  linarith

/-- **The case of lifelong immunity.** -/
theorem good_of_lifelong (hR : R.Valid) (hδ : R.δ = 0) : R.Good := by
  have hX := hR.X_pos
  have hE := hR.E_pos
  have hγ := hR.γ_pos
  have hr := hR.r_pos
  have hX₀ := hX.trans hR.X_lt
  have hq := hR.q_nonneg
  have hν : 0 < R.ν := by simpa [hδ] using hR.A_pos
  have hk : 0 ≤ R.q * ((R.α + R.κ) * R.E) / R.γ := by positivity
  have hdec : ∀ {s e v}, R.Traj s e v → ∃ V' : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt (fun t => R.lifelong (s t) (e t) (v t)) (V' t) (Ici 0) t) ∧
      (∀ t, 0 ≤ t → V' t ≤ -(R.ν * R.X ^ 2 / R.X₀ * (s t - 1) ^ 2)) ∧
      ∀ t, 0 ≤ t → V' t ≤ 0 := fun {s e v} h => by
    choose! V' h1 using fun t (ht : 0 ≤ t) => h.hasDeriv_lifelong hR hδ ht
    refine ⟨V', fun t ht => (h1 t ht).1, fun t ht => (h1 t ht).2, fun t ht => ?_⟩
    have : 0 ≤ R.ν * R.X ^ 2 / R.X₀ * (s t - 1) ^ 2 := by positivity
    linarith [(h1 t ht).2]
  refine ⟨fun s e v h => ?_, fun ε hε => ?_⟩
  · obtain ⟨V', h1, h2, h3⟩ := hdec h
    have hpos : ∀ t, 0 ≤ t → 0 ≤ R.X * hfun (s t) ∧ 0 ≤ R.E * hfun (e t) ∧
        0 ≤ R.q * ((R.α + R.κ) * R.E) / R.γ * hfun (v t) := fun t ht =>
      ⟨mul_nonneg hX.le (hfun_nonneg (h.ok t ht).s_pos),
        mul_nonneg hE.le (hfun_nonneg (h.ok t ht).e_pos),
        mul_nonneg hk (hfun_nonneg (h.ok t ht).v_pos)⟩
    -- the solution is bounded
    obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = R.lifelong (s 0) (e 0) (v 0) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = max (R.X₀ / R.X) (max (2 * (V₀ / R.E + 1)) (v 0)) := ⟨_, rfl⟩
    have hs : ∀ t, 0 ≤ t → s t ≤ b := fun t ht => by
      rw [hb]
      exact ((le_div_iff₀' hX).2 (h.ok t ht).s_lt.le).trans (le_max_left _ _)
    have he : ∀ t, 0 ≤ t → e t ≤ b := fun t ht => by
      have h4 := le_of_deriv_nonpos h1 h3 le_rfl ht
      rw [← hV₀] at h4
      obtain ⟨p1, p2, p3⟩ := hpos t ht
      have h5 : hfun (e t) ≤ V₀ / R.E := by
        rw [le_div_iff₀' hE]
        unfold lifelong at h4
        linarith
      have h6 := Real.log_le_sub_one_of_pos (half_pos (h.ok t ht).e_pos)
      rw [Real.log_div (h.ok t ht).e_pos.ne' two_ne_zero] at h6
      have h7 := Real.log_two_lt_d9
      unfold hfun at h5
      rw [hb]
      exact (by linarith : e t ≤ 2 * (V₀ / R.E + 1)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hv : ∀ t, 0 ≤ t → v t ≤ b := fun t ht =>
      le_of_deriv_le (c := R.γ) h.dv (fun t ht => by
        have := mul_le_mul_of_nonneg_left (he t ht) hγ.le
        unfold Rates.dv
        linarith) (by rw [hb]; exact (le_max_right _ _).trans (le_max_right _ _)) ht
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := ((0, 0, 0) : ℝ × ℝ × ℝ))
      (b := (b, b, b))).exists_bound_of_continuousOn (f := fun p => R.ds p.1 p.2.1 p.2.2) (by
        refine Continuous.continuousOn ?_
        unfold Rates.ds inc
        fun_prop)
    refine tendsto_of_loss (B := 0) h1 h3 (fun t ht => ?_) h.ds (fun t ht => hB (s t, e t, v t)
      ⟨⟨(h.ok t ht).s_pos.le, (h.ok t ht).e_pos.le, (h.ok t ht).v_pos.le⟩, hs t ht, he t ht, hv t ht⟩)
      fun ε hε => ⟨R.ν * R.X ^ 2 / R.X₀ * ε ^ 2, by positivity, fun t ht hεt => (h2 t ht).trans ?_⟩
    · obtain ⟨p1, p2, p3⟩ := hpos t ht
      unfold lifelong
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hεt 2)
        (by positivity : 0 ≤ R.ν * R.X ^ 2 / R.X₀)
      rw [sq_abs] at this
      linarith
  · obtain ⟨b, hb⟩ : ∃ b, b = min 1 (ε / 3) := ⟨_, rfl⟩
    have hb0 : 0 < b := by rw [hb]; positivity
    have hb1 : b ≤ 1 := hb ▸ min_le_left _ _
    have hb2 : b ≤ ε / 3 := hb ▸ min_le_right _ _
    have hbε : b * (b + 2) ≤ ε := by
      have := mul_le_mul_of_nonneg_left (by linarith : b + 2 ≤ 3) hb0.le
      linarith
    let f : ℝ × ℝ × ℝ → ℝ := fun p => R.lifelong p.1 p.2.1 p.2.2
    have hf1 : f (1, 1, 1) = 0 := by simp [f, lifelong, hfun]
    have hfc : ContinuousAt f (1, 1, 1) := by
      have h1 : ((1, 1, 1) : ℝ × ℝ × ℝ).1 ≠ 0 := one_ne_zero
      have h2 : ((1, 1, 1) : ℝ × ℝ × ℝ).2.1 ≠ 0 := one_ne_zero
      have h3 : ((1, 1, 1) : ℝ × ℝ × ℝ).2.2 ≠ 0 := one_ne_zero
      unfold f lifelong hfun
      fun_prop (disch := assumption)
    have h1 := hfc.tendsto
    rw [hf1] at h1
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1
      (h1.eventually_lt_const (by positivity : 0 < R.X * b ^ 2))
    refine ⟨η, hη, fun s e v h hs he hv t ht => ?_⟩
    obtain ⟨V', h3, -, h4⟩ := hdec h
    have h5 := h2 (y := (s 0, e 0, v 0)) (by
      simp only [Prod.dist_eq, Real.dist_eq]
      exact max_lt hs (max_lt he hv))
    have h6 := (le_of_deriv_nonpos h3 h4 le_rfl ht).trans_lt h5
    have p2 := mul_nonneg hE.le (hfun_nonneg (h.ok t ht).e_pos)
    have p3 := mul_nonneg hk (hfun_nonneg (h.ok t ht).v_pos)
    unfold lifelong at h6
    exact abs_lt_of_hfun_lt (h.ok t ht).s_pos hb0 hbε
      (lt_of_mul_lt_mul_left (by linarith) hX.le)

end SIRS.VaccinatedStages.Rates
