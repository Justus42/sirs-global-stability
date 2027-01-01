module

public import SIRS.AgeStructure.AEDeriv
public import SIRS.PartialProtection.Selection

@[expose] public section

/-!
# The part of the Lyapunov function that depends on the state

Section 4 of `verallgemeinerung/schutzverlauf-zwei-schritte-lean/BEWEIS.md`, for an arbitrary force of infection `F`. The state is
`(x, p)`, the fully susceptible and the partially protected fraction.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtection

open SIRS.AgeStructure

/-- The equilibrium of the three fractions with the constant force of infection `FE`. -/
structure Level (c d σ xE pE zE FE ρ : ℝ) : Prop where
  c_pos : 0 < c
  d_pos : 0 < d
  σ_pos : 0 < σ
  σ_lt : σ < 1
  xE_pos : 0 < xE
  pE_pos : 0 < pE
  zE_pos : 0 < zE
  FE_pos : 0 < FE
  sum : xE + pE + zE = 1
  ρ_eq : ρ = xE + σ * pE
  p_eq : d * pE = FE * xE
  z_eq : c * zE = ρ * FE

namespace Level

variable {c d σ xE pE zE FE ρ : ℝ}

theorem ρ_pos (L : Level c d σ xE pE zE FE ρ) : 0 < ρ := by
  rw [L.ρ_eq]; exact add_pos L.xE_pos (mul_pos L.σ_pos L.pE_pos)

theorem ρ_lt (L : Level c d σ xE pE zE FE ρ) : ρ < 1 := by
  rw [L.ρ_eq]; nlinarith [L.sum, L.zE_pos, mul_lt_mul_of_pos_right L.σ_lt L.pE_pos]

theorem consts (L : Level c d σ xE pE zE FE ρ) :
    Consts (σ * pE / ρ) (ρ / zE) ((1 / σ - 1) * (σ * pE / ρ)) := by
  have hρ := L.ρ_pos
  have h1 : 1 < 1 / σ := (one_lt_div L.σ_pos).2 L.σ_lt
  have h2 : 0 < σ * pE / ρ := div_pos (mul_pos L.σ_pos L.pE_pos) hρ
  refine ⟨h2, ?_, div_pos hρ L.zE_pos, mul_pos (by linarith) h2⟩
  rw [div_lt_one hρ]; linarith [L.ρ_eq, L.xE_pos]

theorem xOf_eq (L : Level c d σ xE pE zE FE ρ) (x p : ℝ) :
    xOf (σ * pE / ρ) (x / xE) (p / pE) = (x + σ * p) / ρ := by
  have h1 := L.ρ_pos.ne'
  have h2 := L.xE_pos.ne'
  have h3 := L.pE_pos.ne'
  have h4 : 1 - σ * pE / ρ = xE / ρ := by rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1, L.ρ_eq]; ring
  unfold xOf; rw [h4]; field_simp

theorem wOf_eq (L : Level c d σ xE pE zE FE ρ) (x p : ℝ) :
    wOf (σ * pE / ρ) (ρ / zE) ((1 / σ - 1) * (σ * pE / ρ)) (x / xE) (p / pE) = (1 - x - p) / zE := by
  have h1 := L.ρ_pos.ne'
  have h3 := L.pE_pos.ne'
  have h4 := L.zE_pos.ne'
  have h5 := L.σ_pos.ne'
  unfold wOf; rw [L.xOf_eq]
  have e1 : ρ / zE * ((x + σ * p) / ρ - 1 + (1 / σ - 1) * (σ * pE / ρ) * (p / pE - 1)) =
      (x + p - (ρ + (1 - σ) * pE)) / zE := by field_simp; ring
  rw [e1, L.ρ_eq, eq_div_iff h4, sub_mul, div_mul_cancel₀ _ h4]
  linarith [L.sum]

theorem adm (L : Level c d σ xE pE zE FE ρ) {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (h : x + p ≤ 1) :
    Adm (σ * pE / ρ) (ρ / zE) ((1 / σ - 1) * (σ * pE / ρ)) (x / xE) (p / pE) :=
  ⟨div_pos hx L.xE_pos, div_pos hp L.pE_pos, by rw [L.wOf_eq]; exact div_nonneg (by linarith) L.zE_pos.le⟩

/-- `phi` in the original variables -/
theorem Phi_eq (L : Level c d σ xE pE zE FE ρ) {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (B : ℝ) :
    ρ * FE * Phi (σ * pE / ρ) (ρ / zE) ((1 / σ - 1) * (σ * pE / ρ)) (x / xE) (p / pE) B =
      c * (1 - x - p) * (1 - B * pE / p) - ρ * d * p / x + d * pE * B * (1 + σ * p / x) -
        ρ * FE * Real.log ((x + σ * p) / ρ) := by
  have h1 := L.ρ_pos.ne'
  have h2 := L.xE_pos.ne'
  have h3 := L.pE_pos.ne'
  have h4 := L.zE_pos.ne'
  have hx' := hx.ne'
  have hp' := hp.ne'
  unfold Phi phi
  rw [L.xOf_eq, L.wOf_eq]
  have e1 : ρ * FE * ((1 - x - p) / zE * (1 - B / (p / pE))) = c * (1 - x - p) * (1 - B * pE / p) := by
    rw [← L.z_eq]; field_simp
  have e2 : ρ * FE * (p / pE / (x / xE) * (1 - B * ((x + σ * p) / ρ) / (p / pE))) =
      ρ * d * p / x - d * pE * B * (1 + σ * p / x) := by
    have e3 : ρ * FE * (p / pE / (x / xE) * (1 - B * ((x + σ * p) / ρ) / (p / pE))) =
        (FE * xE) * (ρ * p / (pE * x) - B * (x + σ * p) / x) := by field_simp
    rw [e3, ← L.p_eq]; field_simp
  linear_combination e1 - e2

theorem exists_energy (L : Level c d σ xE pE zE FE ρ) : ∃ U D : ℝ × ℝ → ℝ, ∃ B₀ : ℝ,
    ContinuousOn D (Ioi 0 ×ˢ Ioi 0) ∧
    (∀ x p, 0 < x → 0 < p → x + p ≤ 1 → 0 ≤ D (x, p) ∧ (D (x, p) = 0 → (x, p) = (xE, pE)) ∧ -B₀ ≤ U (x, p)) ∧
    ∀ (a b : ℝ) (x p F : ℝ → ℝ), a ≤ b → AEDeriv x (fun t => d * p t - F t * x t) a b →
      AEDeriv p (fun t => c * (1 - x t - p t) - d * p t - σ * F t * p t) a b →
      (∀ t ∈ Icc a b, 0 < x t) → (∀ t ∈ Icc a b, 0 < p t) →
      AEDeriv (fun t => U (x t, p t)) (fun t => ρ * FE * Real.log ((x t + σ * p t) / ρ) - (x t + σ * p t) * F t +
        ρ * F t - D (x t, p t)) a b := by
  have hρ := L.ρ_pos
  have hσ := L.σ_pos
  have hpE := L.pE_pos
  have hxE := L.xE_pos
  have hk : 1 < 1 / σ := (one_lt_div L.σ_pos).2 L.σ_lt
  have hj : 0 < ρ * FE := mul_pos hρ L.FE_pos
  obtain ⟨β, hβc, hβ, hneg⟩ := exists_choice L.consts hk
  set η := σ * pE / ρ with hη
  set μ := ρ / zE with hμ
  set e := (1 / σ - 1) * η with he
  set q : ℝ → ℝ → ℝ := fun x p => curve (1 / σ) (x / xE) (p / pE) with hq
  have hqe : ∀ x p, 0 < x → 0 < p →
      q x p = (Real.log x - Real.log xE) - 1 / σ * (Real.log p - Real.log pE) := fun x p hx hp => by
    simp only [hq, curve]
    rw [Real.log_div hx.ne' hxE.ne', Real.log_div hp.ne' hpE.ne']
  set K : ℝ → ℝ := fun y => ∫ s in 0..y, β s with hK
  have hKd : ∀ y, HasDerivAt K (β y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hβc.intervalIntegrable _ _)
      (hβc.stronglyMeasurableAtFilter _ _) hβc.continuousAt
  have hηi : σ * pE * (1 / η) = ρ := by rw [hη]; field_simp
  refine ⟨fun v => v.1 + v.2 - ρ * Real.log v.1 + σ * pE * K (q v.1 v.2),
    fun v => -(ρ * FE) * Phi η μ e (v.1 / xE) (v.2 / pE) (β (q v.1 v.2)), -(ρ * (1 / σ) * Real.log pE), ?_, ?_, ?_⟩
  · -- continuity of the loss
    have cx : ContinuousOn (fun v : ℝ × ℝ => v.1) (Ioi 0 ×ˢ Ioi 0) := by fun_prop
    have cp : ContinuousOn (fun v : ℝ × ℝ => v.2) (Ioi 0 ×ˢ Ioi 0) := by fun_prop
    have hx0 : ∀ v ∈ (Ioi 0 ×ˢ Ioi 0 : Set (ℝ × ℝ)), v.1 ≠ 0 := fun v hv => (ne_of_gt hv.1)
    have hp0 : ∀ v ∈ (Ioi 0 ×ˢ Ioi 0 : Set (ℝ × ℝ)), v.2 ≠ 0 := fun v hv => (ne_of_gt hv.2)
    have cq : ContinuousOn (fun v : ℝ × ℝ => q v.1 v.2) (Ioi 0 ×ˢ Ioi 0) := by
      refine (((cx.log hx0).sub continuousOn_const).sub
        (continuousOn_const.mul ((cp.log hp0).sub continuousOn_const))).congr fun v hv => hqe v.1 v.2 hv.1 hv.2
    have cB : ContinuousOn (fun v : ℝ × ℝ => β (q v.1 v.2)) (Ioi 0 ×ˢ Ioi 0) := hβc.comp_continuousOn cq
    have cS : ContinuousOn (fun v : ℝ × ℝ => Real.log ((v.1 + σ * v.2) / ρ)) (Ioi 0 ×ˢ Ioi 0) := by
      refine ContinuousOn.log (by fun_prop) fun v hv => ?_
      have h1 : 0 < v.1 := hv.1
      have h2 : 0 < v.2 := hv.2
      positivity
    have h1 : ContinuousOn (fun v : ℝ × ℝ => -(c * (1 - v.1 - v.2) * (1 - β (q v.1 v.2) * pE / v.2) - ρ * d * v.2 / v.1 +
        d * pE * β (q v.1 v.2) * (1 + σ * v.2 / v.1) - ρ * FE * Real.log ((v.1 + σ * v.2) / ρ))) (Ioi 0 ×ˢ Ioi 0) := by
      refine ContinuousOn.neg (((ContinuousOn.sub ?_ ?_).add ?_).sub (continuousOn_const.mul cS))
      · exact (by fun_prop : ContinuousOn (fun v : ℝ × ℝ => c * (1 - v.1 - v.2)) _).mul
          (continuousOn_const.sub ((cB.mul continuousOn_const).div cp hp0))
      · exact (continuousOn_const.mul cp).div cx hx0
      · exact (continuousOn_const.mul cB).mul (continuousOn_const.add ((continuousOn_const.mul cp).div cx hx0))
    refine h1.congr fun v hv => ?_
    simp only
    rw [neg_mul, L.Phi_eq hv.1 hv.2]
  · -- signs
    intro x p hx hp hxp
    have hA := L.adm hx hp hxp
    have hsgn : ¬(x / xE = 1 ∧ p / pE = 1) → 0 < -(ρ * FE) * Phi η μ e (x / xE) (p / pE) (β (q x p)) := fun h =>
      mul_pos_of_neg_of_neg (by linarith) (hneg _ _ hA h)
    have hat : x / xE = 1 ∧ p / pE = 1 → x = xE ∧ p = pE := fun h =>
      ⟨(div_eq_one_iff_eq hxE.ne').1 h.1, (div_eq_one_iff_eq hpE.ne').1 h.2⟩
    refine ⟨?_, fun h0 => ?_, ?_⟩
    · by_cases h : x / xE = 1 ∧ p / pE = 1
      · refine le_of_eq ?_
        have h1 : xOf η 1 1 = 1 := by unfold xOf; ring
        have h2 : wOf η μ e 1 1 = 1 := by unfold wOf; rw [h1]; ring
        simp only [h.1, h.2, Phi, h1, h2, phi, Real.log_one]
        ring
      · exact (hsgn h).le
    · by_contra h
      refine (hsgn fun h1 => h ?_).ne' h0
      rw [(hat h1).1, (hat h1).2]
    · have hlx : Real.log x ≤ 0 := Real.log_nonpos hx.le (by linarith)
      have hlp : Real.log p ≤ 0 := Real.log_nonpos hp.le (by linarith)
      have hlxE : Real.log xE ≤ 0 := Real.log_nonpos hxE.le (by linarith [L.sum, L.zE_pos])
      have hlpE : Real.log pE ≤ 0 := Real.log_nonpos hpE.le (by linarith [L.sum, L.zE_pos])
      have h1 : 0 < 1 / σ := by positivity
      have h2 : 0 ≤ -(ρ * (1 / σ) * Real.log pE) := by
        have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hρ h1).le hlpE
        linarith
      have h3 : 0 ≤ -(ρ * Real.log x) := by linarith [mul_nonpos_of_nonneg_of_nonpos hρ.le hlx]
      have hq0 := hqe x p hx hp
      simp only [neg_neg]
      rcases le_total 0 (q x p) with h4 | h4
      · have h5 : 0 ≤ K (q x p) := intervalIntegral.integral_nonneg h4 fun s _ => (hβ s).1
        have h6 := mul_nonneg (mul_pos hσ hpE).le h5
        linarith
      · have h5 : 1 / η * q x p ≤ K (q x p) := by
          have h6 : ∫ s in q x p..0, β s ≤ ∫ _ in q x p..0, 1 / η :=
            intervalIntegral.integral_mono_on h4 (hβc.intervalIntegrable _ _) intervalIntegrable_const fun s _ => (hβ s).2
          rw [intervalIntegral.integral_const, smul_eq_mul] at h6
          simp only [hK]
          rw [intervalIntegral.integral_symm]
          linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (mul_pos hσ hpE).le
        rw [← mul_assoc, hηi] at h6
        have h9 : ρ * q x p = ρ * (Real.log x - Real.log xE - 1 / σ * (Real.log p - Real.log pE)) := by rw [← hq0]
        have h7 := mul_nonpos_of_nonneg_of_nonpos hρ.le hlxE
        have h8 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hρ h1).le hlp
        linarith
  · -- the derivative
    intro a b x p F hab hx hp hx0 hp0
    have hlog : ∀ {f f' : ℝ → ℝ}, AEDeriv f f' a b → (∀ t ∈ Icc a b, 0 < f t) →
        AEDeriv (fun t => Real.log (f t)) (fun t => (f t)⁻¹ * f' t) a b := fun h h0 =>
      h.comp hab isOpen_Ioi (fun x hx => Real.hasDerivAt_log (ne_of_gt hx))
        (continuousOn_inv₀.mono fun x hx => ne_of_gt hx) h0
    have h1 := ((hlog hx hx0).sub (AEDeriv.const (Real.log xE) a b)).sub
      (((hlog hp hp0).sub (AEDeriv.const (Real.log pE) a b)).const_mul (1 / σ))
    have h2 := h1.congr_fun (h := fun t => q (x t) (p t)) hab fun t ht => (hqe _ _ (hx0 t ht) (hp0 t ht)).symm
    have h3 := h2.comp hab isOpen_univ (fun y _ => hKd y) hβc.continuousOn (mapsTo_univ _ _)
    have h4 := ((hx.add hp).sub ((hlog hx hx0).const_mul ρ)).add (h3.const_mul (σ * pE))
    refine AEDeriv.congr' h4 (ae_of_all _ fun t ht => ?_)
    have h5 := hx0 t ⟨ht.1.le, ht.2.le⟩
    have h6 := hp0 t ⟨ht.1.le, ht.2.le⟩
    have h7 := L.Phi_eq h5 h6 (β (q (x t) (p t)))
    simp only
    rw [neg_mul, h7]
    have h8 := h5.ne'
    have h9 := h6.ne'
    field_simp
    ring

end Level

end SIRS.PartialProtection
