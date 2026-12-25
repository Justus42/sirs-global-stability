module

public import SIRS.AgeStructure.ConvergenceMain

/-!
Independent check of pull request 273. The statements `helper`, `plain` and
`plain_convergence` below use no definition of
`SIRS/`, only Mathlib. Equilibria are written as integral equations, `R0` as an explicit double integral.
-/

@[expose] public section

open Set Filter Topology MeasureTheory SIRS.AgeStructure

namespace Pruefer

/-! ### The linear system with jumping rates -/

/-- For bounded measurable coefficients on `[0, T]` the integral equations have a solution, and only one. -/
theorem helper (T C : ℝ) (hT : 0 ≤ T) (g w l φ : ℝ → ℝ)
    (hgm : Measurable g) (hwm : Measurable w) (hlm : Measurable l) (hφm : Measurable φ)
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ C) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ C) (hl : ∀ t, 0 ≤ l t ∧ l t ≤ C)
    (hφ : ∀ t, |φ t| ≤ C) :
    ∃ x y : ℝ → ℝ, (ContinuousOn x (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) ∧ ∀ a ∈ Icc 0 T,
        x a = ∫ t in 0..a, (φ t - l t * (x t + y t) - g t * x t) ∧
        y a = ∫ t in 0..a, (g t * x t - w t * y t)) ∧
      ∀ x' y' : ℝ → ℝ, (ContinuousOn x' (Icc 0 T) ∧ ContinuousOn y' (Icc 0 T) ∧ ∀ a ∈ Icc 0 T,
        x' a = ∫ t in 0..a, (φ t - l t * (x' t + y' t) - g t * x' t) ∧
        y' a = ∫ t in 0..a, (g t * x' t - w t * y' t)) → EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T) := by
  have rg : Rate C g := ⟨hgm, fun t => (hg t).1, fun t => (hg t).2⟩
  have rw' : Rate C w := ⟨hwm, fun t => (hw t).1, fun t => (hw t).2⟩
  have rl : Rate C l := ⟨hlm, fun t => (hl t).1, fun t => (hl t).2⟩
  obtain ⟨x, y, h⟩ := exists_sys hT ((hg 0).1.trans (hg 0).2) rg rw' rl hφm hφ
  refine ⟨x, y, ⟨h.dx.continuousOn hT, h.dy.continuousOn hT, fun a ha => ?_⟩, ?_⟩
  · have e1 := (h.mono ha).dx.integral_eq ha.1
    have e2 := (h.mono ha).dy.integral_eq ha.1
    rw [h.x_zero, sub_zero] at e1
    rw [h.y_zero, sub_zero] at e2
    exact ⟨e1.symm, e2.symm⟩
  · rintro x' y' ⟨cx, cy, e⟩
    have hφi : IntervalIntegrable φ volume 0 T :=
      (intervalIntegrable_const (c := C)).mono_fun hφm.aestronglyMeasurable
        (ae_of_all _ fun t => (hφ t).trans (le_abs_self C))
    have m : ∀ {f u : ℝ → ℝ}, Rate C f → ContinuousOn u (Icc 0 T) →
        IntervalIntegrable (fun t => f t * u t) volume 0 T := fun hf hu =>
      (hf.intervalIntegrable 0 T).mul_continuousOn (by rwa [uIcc_of_le hT])
    have d1 := AEDeriv.integral ((hφi.sub (m rl (cx.add cy))).sub (m rg cx)) hT
    have d2 := AEDeriv.integral ((m rg cx).sub (m rw' cy)) hT
    have h' : Sys g w l φ T x' y' :=
      ⟨by simpa using (e 0 ⟨le_rfl, hT⟩).1, by simpa using (e 0 ⟨le_rfl, hT⟩).2,
        d1.congr_fun hT fun a ha => (e a ha).1.symm, d2.congr_fun hT fun a ha => (e a ha).2.symm⟩
    -- the difference has forcing `0`
    have hd : Sys g w l (fun _ => 0) T (fun t => x' t - x t) (fun t => y' t - y t) :=
      ⟨by simp [h.x_zero, h'.x_zero], by simp [h.y_zero, h'.y_zero],
        (h'.dx.sub h.dx).congr_deriv fun t => by ring, (h'.dy.sub h.dy).congr_deriv fun t => by ring⟩
    have hb := fun a (ha : a ∈ Icc 0 T) =>
      hd.bound rg rw' rl le_rfl (ae_of_all _ fun t _ => by simp) ha
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have := (hb a ha).1; rw [mul_zero, abs_nonpos_iff] at this; linarith
    · have := (hb a ha).2; rw [mul_zero, abs_nonpos_iff] at this; linarith

/-! ### The theorem -/

/-- The density of the population. -/
noncomputable def N (ω B : ℝ) (μ : ℝ → ℝ) (a : ℝ) : ℝ :=
  if a < ω then B * Real.exp (-∫ t in 0..a, μ t) else 0

/-- An equilibrium, as integral equations up to every age below `ω`. The force of infection at age `a` is
`β₁ a * ∫ β₂ * I`. -/
structure Equi (ω B : ℝ) (m μ γ δ β₁ β₂ : ℝ → ℝ) (S I R : ℝ → ℝ) : Prop where
  cont : ContinuousOn S (Icc 0 ω) ∧ ContinuousOn I (Icc 0 ω) ∧ ContinuousOn R (Icc 0 ω)
  nonneg : ∀ a ∈ Icc 0 ω, 0 ≤ S a ∧ 0 ≤ I a ∧ 0 ≤ R a
  total : ∀ a ∈ Icc 0 ω, S a + I a + R a = N ω B μ a
  births : S 0 = ∫ a in 0..ω, m a * (S a + I a + R a)
  eqS : ∀ a ∈ Ico 0 ω, S a = S 0 + ∫ t in 0..a,
    (δ t * R t - μ t * S t - β₁ t * (∫ σ in 0..ω, β₂ σ * I σ) * S t)
  eqI : ∀ a ∈ Ico 0 ω, I a = ∫ t in 0..a,
    (β₁ t * (∫ σ in 0..ω, β₂ σ * I σ) * S t - μ t * I t - γ t * I t)
  eqR : ∀ a ∈ Ico 0 ω, R a = ∫ t in 0..a, (γ t * I t - μ t * R t - δ t * R t)

/-- The parameters in the sense of the artefact. -/
def par (ω B : ℝ) (m μ γ δ β₁ β₂ : ℝ → ℝ) : Params := ⟨ω, B, m, μ, γ, δ, fun a σ => β₁ a * β₂ σ⟩

variable {ω B : ℝ} {m μ γ δ β₁ β₂ : ℝ → ℝ}

theorem N_eq (a : ℝ) : (par ω B m μ γ δ β₁ β₂).pop a = N ω B μ a := by
  by_cases h : a < ω <;> simp [Params.pop, Params.survival, N, par, h]

theorem force_eq (I : ℝ → ℝ) (a : ℝ) :
    (par ω B m μ γ δ β₁ β₂).force I a = β₁ a * ∫ σ in 0..ω, β₂ σ * I σ := by
  simp only [Params.force, par, ← intervalIntegral.integral_const_mul, mul_assoc]

/-- Both notions of an equilibrium agree. -/
theorem equi_iff (hV : (par ω B m μ γ δ β₁ β₂).Valid) (h1 : Measurable β₁) {C : ℝ}
    (hC : ∀ a ∈ Ioo 0 ω, 0 ≤ β₁ a ∧ β₁ a ≤ C) (S I R : ℝ → ℝ) :
    Equi ω B m μ γ δ β₁ β₂ S I R ↔ (par ω B m μ γ δ β₁ β₂).IsEquilibriumAE S I R := by
  have hω : 0 < ω := hV.ω_pos
  constructor
  · intro h
    obtain ⟨D, hD⟩ := hV.bounded
    set J := ∫ σ in 0..ω, β₂ σ * I σ with hJ
    -- a bounded measurable rate times a continuous function
    have key : ∀ {f : ℝ → ℝ} {K : ℝ}, Measurable f → (∀ x ∈ Ioo 0 ω, 0 ≤ f x ∧ f x ≤ K) →
        IntervalIntegrable f volume 0 ω := fun {f K} hf hb => by
      refine (intervalIntegrable_const (c := K)).mono_fun hf.aestronglyMeasurable ?_
      rw [uIoc_of_le hω.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (hb x hx).1]; exact (hb x hx).2.trans (le_abs_self K)
    have iγ := key hV.γ_measurable fun x hx => (hD x hx).2.1
    have iδ := key hV.δ_measurable fun x hx => (hD x hx).2.2.1
    have iβ := key h1 hC
    have H : ∀ a ∈ Ioo 0 ω, AEDeriv S (fun t => δ t * R t - μ t * S t - β₁ t * J * S t) 0 a ∧
        AEDeriv I (fun t => β₁ t * J * S t - μ t * I t - γ t * I t) 0 a ∧
        AEDeriv R (fun t => γ t * I t - μ t * R t - δ t * R t) 0 a := by
      intro a ha
      have hs : uIcc 0 a ⊆ uIcc 0 ω := by
        rw [uIcc_of_le ha.1.le, uIcc_of_le hω.le]; exact Icc_subset_Icc_right ha.2.le
      have mu : ∀ {f u : ℝ → ℝ}, IntervalIntegrable f volume 0 a → ContinuousOn u (Icc 0 ω) →
          IntervalIntegrable (fun t => f t * u t) volume 0 a := fun hf hu =>
        hf.mul_continuousOn (hu.mono (by rw [uIcc_of_le ha.1.le]; exact Icc_subset_Icc_right ha.2.le))
      have iμ : IntervalIntegrable μ volume 0 a := hV.μ_integrable a ha
      have iβ' := (iβ.mono_set hs).mul_const J
      have dS := AEDeriv.integral (((mu (iδ.mono_set hs) h.cont.2.2).sub (mu iμ h.cont.1)).sub
        (mu iβ' h.cont.1)) ha.1.le
      have dI := AEDeriv.integral (((mu iβ' h.cont.1).sub (mu iμ h.cont.2.1)).sub
        (mu (iγ.mono_set hs) h.cont.2.1)) ha.1.le
      have dR := AEDeriv.integral (((mu (iγ.mono_set hs) h.cont.2.1).sub (mu iμ h.cont.2.2)).sub
        (mu (iδ.mono_set hs) h.cont.2.2)) ha.1.le
      refine ⟨?_, dI.congr_fun ha.1.le fun t ht => (h.eqI t ⟨ht.1, ht.2.trans_lt ha.2⟩).symm,
        dR.congr_fun ha.1.le fun t ht => (h.eqR t ⟨ht.1, ht.2.trans_lt ha.2⟩).symm⟩
      exact (((AEDeriv.const (S 0) 0 a).add dS).congr_fun ha.1.le fun t ht =>
        (h.eqS t ⟨ht.1, ht.2.trans_lt ha.2⟩).symm).congr_deriv fun t => by simp only [par]; ring
    have z : (0 : ℝ) ∈ Ico 0 ω := ⟨le_rfl, hω⟩
    refine ⟨h.cont, fun a ha => ⟨(H a ha).1.1, (H a ha).2.1.1, (H a ha).2.2.1⟩, h.nonneg,
      fun a ha => by rw [N_eq]; exact h.total a ha, h.births,
      ⟨by simpa using h.eqI 0 z, by simpa using h.eqR 0 z⟩, ?_⟩
    -- almost everywhere below `ω - ω / (n + 2)` for every `n`
    have hq : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioo 0 (ω - ω / (n + 2)) → t ∈ Ioo 0 ω ∧
        HasDerivAt S (δ t * R t - μ t * S t - β₁ t * J * S t) t ∧
        HasDerivAt I (β₁ t * J * S t - μ t * I t - γ t * I t) t ∧
        HasDerivAt R (γ t * I t - μ t * R t - δ t * R t) t := by
      intro n
      have p : 0 < ω / (n + 2) := by positivity
      have q : ω / (n + 2) < ω := div_lt_self hω (by linarith [n.cast_nonneg (α := ℝ)])
      obtain ⟨a1, a2, a3⟩ := H (ω - ω / (n + 2)) ⟨by linarith, by linarith⟩
      filter_upwards [a1.2, a2.2, a3.2] with t b1 b2 b3 ht
      exact ⟨⟨ht.1, by linarith [ht.2]⟩, b1 ht, b2 ht, b3 ht⟩
    change ∀ᵐ a ∂volume.restrict (Ioo 0 ω), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_all_iff.2 hq] with t h2 ht
    obtain ⟨n, hn⟩ := exists_nat_gt (ω / (ω - t))
    have h5 : 0 < ω - t := sub_pos.2 ht.2
    have h6 : ω / (n + 2) < ω - t := by
      rw [div_lt_iff₀ h5] at hn
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    obtain ⟨-, b1, b2, b3⟩ := h2 n ⟨ht.1, by linarith⟩
    simp only [force_eq, ← hJ]
    exact ⟨b1.congr_deriv (by simp only [par]; ring), b2.congr_deriv (by simp only [par]; ring),
      b3.congr_deriv (by simp only [par]; ring)⟩
  · intro h
    have heq := (ae_restrict_iff' measurableSet_Ioo).1 h.equations
    simp only [force_eq] at heq
    have sub : ∀ {a t}, a ∈ Ico 0 ω → t ∈ Ioo 0 a → t ∈ Ioo 0 (par ω B m μ γ δ β₁ β₂).ω :=
      fun ha ht => ⟨ht.1, ht.2.trans ha.2⟩
    have ac : ∀ a ∈ Ico 0 ω, AbsolutelyContinuousOnInterval S 0 a ∧
        AbsolutelyContinuousOnInterval I 0 a ∧ AbsolutelyContinuousOnInterval R 0 a := by
      intro a ha
      obtain ⟨b, hb1, hb2⟩ := exists_between ha.2
      obtain ⟨c1, c2, c3⟩ := h.absolutelyContinuous b ⟨ha.1.trans_lt hb1, hb2⟩
      have hs : uIcc 0 a ⊆ uIcc 0 b := by
        rw [uIcc_of_le ha.1, uIcc_of_le (ha.1.trans hb1.le)]; exact Icc_subset_Icc_right hb1.le
      exact ⟨c1.mono hs, c2.mono hs, c3.mono hs⟩
    refine ⟨h.continuous, h.nonneg, fun a ha => (h.total a ha).trans (N_eq a), h.births, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · have d : AEDeriv S (fun t => δ t * R t - μ t * S t - β₁ t * (∫ σ in 0..ω, β₂ σ * I σ) * S t) 0 a :=
        ⟨(ac a ha).1, heq.mono fun t h1 ht => (h1 (sub ha ht)).1.congr_deriv (by simp only [par]; ring)⟩
      rw [d.integral_eq ha.1]; ring
    · have d : AEDeriv I (fun t => β₁ t * (∫ σ in 0..ω, β₂ σ * I σ) * S t - μ t * I t - γ t * I t) 0 a :=
        ⟨(ac a ha).2.1, heq.mono fun t h1 ht => (h1 (sub ha ht)).2.1.congr_deriv (by simp only [par]; ring)⟩
      rw [d.integral_eq ha.1, h.newborn.1, sub_zero]
    · have d : AEDeriv R (fun t => γ t * I t - μ t * R t - δ t * R t) 0 a :=
        ⟨(ac a ha).2.2, heq.mono fun t h1 ht => (h1 (sub ha ht)).2.2.congr_deriv (by simp only [par]; ring)⟩
      rw [d.integral_eq ha.1, h.newborn.2, sub_zero]

/-- `R0` with separable mixing, as one number. -/
noncomputable def R0 (ω B : ℝ) (μ γ β₁ β₂ : ℝ → ℝ) : ℝ :=
  ∫ σ in 0..ω, β₂ σ * N ω B μ σ * ∫ η in 0..σ, Real.exp (-∫ ξ in η..σ, γ ξ) * β₁ η

/-- The spectral radius in the artefact is this number. -/
theorem R0_eq (hV : (par ω B m μ γ δ β₁ β₂).Valid) (hS : (par ω B m μ γ δ β₁ β₂).Separable) {r : ℝ}
    (hr : (par ω B m μ γ δ β₁ β₂).HasR0 r) : r = R0 ω B μ γ β₁ β₂ := by
  obtain ⟨C, ℓ, b, h, M⟩ := exists_mix hV hS
  have hω : 0 < ω := hV.ω_pos
  have hT := hω.le
  have hC := M.setting.C_nonneg
  obtain ⟨A, y, hA⟩ : ∃ A y, Setting.First (cut (par ω B m μ γ δ β₁ β₂) γ) (cut (par ω B m μ γ δ β₁ β₂) δ) b ω A y :=
    exists_sys hT hC M.setting.hg M.setting.hw ⟨measurable_const, fun _ => le_rfl, fun _ => hC⟩
      M.setting.hb.measurable (D := C) fun t => by
        rw [abs_of_nonneg (M.setting.hb.nonneg t)]; exact M.setting.hb.le t
  have e := hr.unique (M.hasR0 hA)
  have f1 := Operator.functional_first (H := fun σ => h σ * (par ω B m μ γ δ β₁ β₂).pop σ) hT M.setting.hg hA
  obtain ⟨d, hd, c, hc, hold⟩ := hV.oldest_infect
  have hd1 : 0 < d := hd.1
  have hd2 : d < ω := hd.2
  have hold' : ∀ a ∈ Ioo 0 ω, ∀ σ ∈ Ioo (ω - d) ω, c ≤ β₁ a * β₂ σ := hold
  -- an age `s` at which people infect
  have hs : ω - d / 2 ∈ Ioo 0 ω := ⟨by linarith, by linarith⟩
  have hs' : ω - d / 2 ∈ Ioo (ω - d) ω := ⟨by linarith, by linarith⟩
  set s := ω - d / 2
  have hβ : ∀ a ∈ Ioo 0 ω, β₁ a * β₂ s = b a * h s := fun a ha => M.β_eq a ha s hs
  have hne : h s ≠ 0 := fun h0 => by
    have h1 := hold' s hs s hs'
    rw [hβ s hs, h0, mul_zero] at h1; linarith
  have hb : ∀ a ∈ Ioo 0 ω, b a = β₂ s / h s * β₁ a := fun a ha => by
    have := hβ a ha; field_simp; linarith
  set P := par ω B m μ γ δ β₁ β₂ with hP
  set F := Operator.functional ω (cut P γ) (fun σ => h σ * P.pop σ) (fun a => (β₁ a : ℂ)) with hF
  have f2 : ((β₂ s / h s : ℝ) : ℂ) * F = (r : ℂ) := by
    rw [e, hF, ← Operator.functional_smul]
    refine Eq.trans (Operator.functional_congr hT ?_) f1
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    simp only [Pi.smul_apply, smul_eq_mul, hb a ha]; push_cast; ring
  have f3 := M.nextGen_eq (fun a => (β₁ a : ℂ)) hs
  have f4 : P.nextGen (fun a => (β₁ a : ℂ)) s = ((β₁ s * R0 ω B μ γ β₁ β₂ : ℝ) : ℂ) := by
    rw [R0, ← intervalIntegral.integral_const_mul, Params.nextGen, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    have e1 : (∫ η in 0..σ, ((Real.exp (-∫ ξ in η..σ, γ ξ) : ℝ) : ℂ) * (β₁ η : ℂ))
        = ((∫ η in 0..σ, Real.exp (-∫ ξ in η..σ, γ ξ) * β₁ η : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; simp only [Complex.ofReal_mul]
    have e2 : P.pop σ = N ω B μ σ := N_eq σ
    change ((β₁ s * β₂ σ * P.pop σ : ℝ) : ℂ) * (∫ η in 0..σ, ((Real.exp (-∫ ξ in η..σ, γ ξ) : ℝ) : ℂ)
      * (β₁ η : ℂ)) = _
    rw [e1, e2, ← Complex.ofReal_mul]; congr 1; ring
  have hpos : β₁ s ≠ 0 := fun h0 => by
    have h1 := hold' s hs s hs'
    rw [h0, zero_mul] at h1; linarith
  have f5 : ((β₁ s * R0 ω B μ γ β₁ β₂ : ℝ) : ℂ) = ((β₁ s * r : ℝ) : ℂ) := by
    rw [← f4]
    refine f3.trans ?_
    change F * (b s : ℂ) = _
    rw [hb s hs, Complex.ofReal_mul, Complex.ofReal_mul (β₁ s), ← f2]; ring
  exact (mul_left_cancel₀ hpos (Complex.ofReal_injective f5)).symm

/-- The assumptions in plain terms. -/
structure Assumptions (ω B C : ℝ) (m μ γ δ β₁ β₂ : ℝ → ℝ) : Prop where
  hω : 0 < ω
  hB : 0 < B
  mm : Measurable m
  mμ : Measurable μ
  mγ : Measurable γ
  mδ : Measurable δ
  m1 : Measurable β₁
  m2 : Measurable β₂
  bm : ∀ a ∈ Ioo 0 ω, 0 ≤ m a ∧ m a ≤ C
  bγ : ∀ a ∈ Ioo 0 ω, 0 ≤ γ a ∧ γ a ≤ C
  bδ : ∀ a ∈ Ioo 0 ω, 0 ≤ δ a ∧ δ a ≤ C
  b1 : ∀ a ∈ Ioo 0 ω, 0 ≤ β₁ a ∧ β₁ a ≤ C
  b2 : ∀ a ∈ Ioo 0 ω, 0 ≤ β₂ a ∧ β₂ a ≤ C
  /-- Death is certain before `ω`, and not before any earlier age. -/
  hμ : ∀ a ∈ Ioo 0 ω, 0 ≤ μ a
  iμ : ∀ a ∈ Ioo 0 ω, IntervalIntegrable μ volume 0 a
  dμ : Tendsto (fun a => ∫ t in 0..a, μ t) (nhdsWithin ω (Iio ω)) atTop
  /-- Everybody has one child on average. -/
  net : ∫ a in 0..ω, m a * N ω B μ a = B
  /-- The oldest infect everybody. -/
  old : ∃ d ∈ Ioo 0 ω, ∃ c > 0, ∀ a ∈ Ioo 0 ω, ∀ σ ∈ Ioo (ω - d) ω, c ≤ β₁ a * β₂ σ
  /-- The susceptibility, `0` outside the ages, is continuous in the mean. -/
  mean : ∀ ε > 0, ∃ h₀ > 0, ∀ h, |h| < h₀ →
    ∫ a in 0..ω, |(Ioo 0 ω).indicator β₁ (a + h) - (Ioo 0 ω).indicator β₁ a| ≤ ε
  /-- **Recovery is at most twice as fast as the loss of immunity.** -/
  slow : ∀ a ∈ Ioo 0 ω, γ a ≤ 2 * δ a

/-- They are the assumptions of the artefact. -/
theorem Assumptions.all {ω B C : ℝ} {m μ γ δ β₁ β₂ : ℝ → ℝ} (A : Assumptions ω B C m μ γ δ β₁ β₂) :
    (par ω B m μ γ δ β₁ β₂).Valid ∧ (par ω B m μ γ δ β₁ β₂).Separable ∧
      (par ω B m μ γ δ β₁ β₂).SlowRecovery := by
  obtain ⟨hω, hB, mm, mμ, mγ, mδ, m1, m2, bm, bγ, bδ, b1, b2, hμ, iμ, dμ, net, old, mean, slow⟩ := A
  set P := par ω B m μ γ δ β₁ β₂ with hP
  have hC0 : 0 ≤ C := (bm (ω / 2) ⟨by linarith, by linarith⟩).1.trans (bm (ω / 2) ⟨by linarith, by linarith⟩).2
  have hS : P.Separable := ⟨β₁, β₂, m1, m2, ⟨C, fun a ha => ⟨b1 a ha, b2 a ha⟩⟩, fun _ _ _ _ => rfl⟩
  have hV : P.Valid :=
    { ω_pos := hω
      B_pos := hB
      m_measurable := mm
      μ_measurable := mμ
      γ_measurable := mγ
      δ_measurable := mδ
      β_measurable := (m1.comp measurable_fst).mul (m2.comp measurable_snd)
      bounded := by
        refine ⟨C + C * C, fun a ha => ?_⟩
        have hh : 0 ≤ C * C := mul_nonneg hC0 hC0
        refine ⟨⟨(bm a ha).1, (bm a ha).2.trans (le_add_of_nonneg_right hh)⟩,
          ⟨(bγ a ha).1, (bγ a ha).2.trans (le_add_of_nonneg_right hh)⟩,
          ⟨(bδ a ha).1, (bδ a ha).2.trans (le_add_of_nonneg_right hh)⟩, fun σ hσ =>
          ⟨mul_nonneg (b1 a ha).1 (b2 σ hσ).1, ?_⟩⟩
        have := mul_le_mul (b1 a ha).2 (b2 σ hσ).2 (b2 σ hσ).1 hC0
        change β₁ a * β₂ σ ≤ _
        linarith
      μ_nonneg := hμ
      μ_integrable := iμ
      μ_infinite := dμ
      net_reproduction := by
        have e : ∫ a in 0..ω, m a * N ω B μ a = B * ∫ a in 0..ω, m a * P.survival a := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun a _ => ?_
          change m a * N ω B μ a = B * (m a * P.survival a)
          rw [← N_eq (m := m) (γ := γ) (δ := δ) (β₁ := β₁) (β₂ := β₂), Params.pop]
          change m a * (B * _) = _
          ring
        rw [e] at net
        exact mul_left_cancel₀ hB.ne' (by rw [mul_one]; exact net)
      oldest_infect := old
      continuous_in_mean := by
        intro ε hε
        obtain ⟨h₀, hh, H⟩ := mean (ε / (C + 1)) (by positivity)
        refine ⟨h₀, hh, fun h hh' σ => ?_⟩
        by_cases hσ : σ ∈ Ioo 0 ω
        · have e : ∀ x, P.βext x σ = (Ioo 0 ω).indicator β₁ x * β₂ σ := fun x => by
            by_cases hx : x ∈ Ioo 0 ω
            · rw [Params.βext, ite_eq_left (show x ∈ Ioo 0 P.ω ∧ σ ∈ Ioo 0 P.ω from ⟨hx, hσ⟩),
                indicator_of_mem hx]; rfl
            · rw [Params.βext, ite_eq_right (show ¬(x ∈ Ioo 0 P.ω ∧ σ ∈ Ioo 0 P.ω) from fun q => hx q.1),
                indicator_of_notMem hx, zero_mul]
          simp only [e, ← sub_mul, abs_mul, abs_of_nonneg (b2 σ hσ).1, intervalIntegral.integral_mul_const]
          have h1 := H h hh'
          have h2 : 0 ≤ ε / (C + 1) := by positivity
          calc _ ≤ ε / (C + 1) * C := mul_le_mul h1 (b2 σ hσ).2 (b2 σ hσ).1 h2
            _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        · have e : ∀ x, P.βext x σ = 0 := fun x => by
            rw [Params.βext, ite_eq_right (show ¬(x ∈ Ioo 0 P.ω ∧ σ ∈ Ioo 0 P.ω) from fun q => hσ q.2)]
          simp only [e, sub_self, abs_zero, intervalIntegral.integral_zero]; exact hε.le }
  have hL : P.SlowRecovery := (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ slow)
  exact ⟨hV, hS, hL⟩

/-- **The first statement of pull request 273 in plain terms.** -/
theorem plain (ω B C : ℝ) (m μ γ δ β₁ β₂ : ℝ → ℝ) (A : Assumptions ω B C m μ γ δ β₁ β₂) :
    (R0 ω B μ γ β₁ β₂ ≤ 1 → ∀ S I R, Equi ω B m μ γ δ β₁ β₂ S I R → ∀ a ∈ Icc 0 ω, I a = 0) ∧
    (1 < R0 ω B μ γ β₁ β₂ → ∃ S I R, (Equi ω B m μ γ δ β₁ β₂ S I R ∧ ∃ a ∈ Icc 0 ω, I a ≠ 0) ∧
      ∀ S' I' R', Equi ω B m μ γ δ β₁ β₂ S' I' R' → (∃ a ∈ Icc 0 ω, I' a ≠ 0) →
        ∀ a ∈ Icc 0 ω, S' a = S a ∧ I' a = I a ∧ R' a = R a) := by
  obtain ⟨hV, hS, hL⟩ := A.all
  have hω := A.hω
  have m1 := A.m1
  have b1 := A.b1
  set P := par ω B m μ γ δ β₁ β₂ with hP
  obtain ⟨r, hr, a1, a2⟩ := unique_equilibrium P hV hS hL
  rw [R0_eq hV hS hr] at a1 a2
  have iff := equi_iff hV m1 b1
  -- infection at some age in `[0, ω]` is infection at some age strictly between
  have inner : ∀ {S I R}, Equi ω B m μ γ δ β₁ β₂ S I R → (∃ a ∈ Icc 0 ω, I a ≠ 0) → P.IsEndemicAE S I R := by
    rintro S I R E ⟨a, ha, hne⟩
    have E' := (iff S I R).1 E
    refine ⟨E', a, ⟨lt_of_le_of_ne ha.1 fun h0 => hne ?_, lt_of_le_of_ne ha.2 fun h0 => hne ?_⟩,
      lt_of_le_of_ne (E.nonneg a ha).2.1 (Ne.symm hne)⟩
    · rw [← h0]; exact E'.newborn.1
    · obtain ⟨n1, n2, n3⟩ := E.nonneg a ha
      have := E.total a ha
      rw [N, ite_eq_right (by rw [h0]; exact lt_irrefl _)] at this
      linarith
  refine ⟨fun h S I R E a ha => ?_, fun h => ?_⟩
  · by_contra hne
    exact a1 h S I R (inner E ⟨a, ha, hne⟩)
  · obtain ⟨S, I, R, E, U⟩ := a2 h
    obtain ⟨a, ha, hp⟩ := E.2
    refine ⟨S, I, R, ⟨(iff S I R).2 E.1, a, Ioo_subset_Icc_self ha, hp.ne'⟩, fun S' I' R' E' h' a ha => ?_⟩
    obtain ⟨u1, u2, u3⟩ := U S' I' R' (inner E' h')
    exact ⟨u1 ha, u2 ha, u3 ha⟩

/-! ### Solutions that depend on time -/

/-- A solution, as integral equations along the life of the people born at time `c`, who have age `x` at time
`c + x`. The force of infection at time `t` and age `x` is `β₁ x * ∫ β₂ σ * I t σ dσ`. -/
structure Sol (ω B : ℝ) (m μ γ δ β₁ β₂ : ℝ → ℝ) (S I R : ℝ → ℝ → ℝ) : Prop where
  meas : ∀ t > 0, AEMeasurable (S t) (volume.restrict (Ioo 0 ω)) ∧
    AEMeasurable (I t) (volume.restrict (Ioo 0 ω)) ∧ AEMeasurable (R t) (volume.restrict (Ioo 0 ω))
  cont : ∀ t > 0, ω ≤ t → ContinuousOn (S t) (Icc 0 ω) ∧ ContinuousOn (I t) (Icc 0 ω) ∧
    ContinuousOn (R t) (Icc 0 ω)
  nonneg : ∀ t > 0, ∀ a ∈ Icc 0 ω, 0 ≤ S t a ∧ 0 ≤ I t a ∧ 0 ≤ R t a
  total : ∀ t > 0, ∀ a ∈ Icc 0 ω, S t a + I t a + R t a = N ω B μ a
  births : ∀ t > 0, S t 0 = ∫ a in 0..ω, m a * (S t a + I t a + R t a)
  newborn : ∀ t > 0, I t 0 = 0 ∧ R t 0 = 0
  eqS : ∀ c a b, 0 ≤ a → a ≤ b → b < ω → 0 < c + a →
    IntervalIntegrable (fun x => δ x * R (c + x) x - μ x * S (c + x) x
      - β₁ x * (∫ σ in 0..ω, β₂ σ * I (c + x) σ) * S (c + x) x) volume a b ∧
    S (c + b) b = S (c + a) a + ∫ x in a..b, (δ x * R (c + x) x - μ x * S (c + x) x
      - β₁ x * (∫ σ in 0..ω, β₂ σ * I (c + x) σ) * S (c + x) x)
  eqI : ∀ c a b, 0 ≤ a → a ≤ b → b < ω → 0 < c + a →
    IntervalIntegrable (fun x => β₁ x * (∫ σ in 0..ω, β₂ σ * I (c + x) σ) * S (c + x) x
      - μ x * I (c + x) x - γ x * I (c + x) x) volume a b ∧
    I (c + b) b = I (c + a) a + ∫ x in a..b, (β₁ x * (∫ σ in 0..ω, β₂ σ * I (c + x) σ) * S (c + x) x
      - μ x * I (c + x) x - γ x * I (c + x) x)
  eqR : ∀ c a b, 0 ≤ a → a ≤ b → b < ω → 0 < c + a →
    IntervalIntegrable (fun x => γ x * I (c + x) x - μ x * R (c + x) x - δ x * R (c + x) x) volume a b ∧
    R (c + b) b = R (c + a) a + ∫ x in a..b, (γ x * I (c + x) x - μ x * R (c + x) x - δ x * R (c + x) x)

/-- An integral equation between any two ages gives the derivative. -/
theorem aederiv_of_integral {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hi : IntervalIntegrable f' volume a b)
    (h : ∀ y ∈ Icc a b, f y = f a + ∫ x in a..y, f' x) : AEDeriv f f' a b :=
  (((AEDeriv.const (f a) a b).add (AEDeriv.integral hi hab)).congr_fun hab
    fun y hy => (h y hy).symm).congr_deriv fun t => by ring

/-- Both notions of a solution agree. No assumption on the rates is needed. -/
theorem sol_iff (S I R : ℝ → ℝ → ℝ) :
    Sol ω B m μ γ δ β₁ β₂ S I R ↔ (par ω B m μ γ δ β₁ β₂).IsSolutionAE S I R := by
  constructor
  · intro h
    have D := fun (c a b : ℝ) (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b < ω) (hc : 0 < c + a) =>
      And.intro (aederiv_of_integral (f := fun x => S (c + x) x) hab (h.eqS c a b h0 hab hb hc).1
        fun y hy => (h.eqS c a y h0 hy.1 (hy.2.trans_lt hb) hc).2)
      (And.intro (aederiv_of_integral (f := fun x => I (c + x) x) hab (h.eqI c a b h0 hab hb hc).1
        fun y hy => (h.eqI c a y h0 hy.1 (hy.2.trans_lt hb) hc).2)
      (aederiv_of_integral (f := fun x => R (c + x) x) hab (h.eqR c a b h0 hab hb hc).1
        fun y hy => (h.eqR c a y h0 hy.1 (hy.2.trans_lt hb) hc).2))
    refine ⟨h.meas, h.cont, fun c a b h0 hab hb hc => ⟨(D c a b h0 hab hb hc).1.1,
      (D c a b h0 hab hb hc).2.1.1, (D c a b h0 hab hb hc).2.2.1⟩, h.nonneg,
      fun t ht a ha => (h.total t ht a ha).trans (N_eq a).symm, h.births, h.newborn, fun c => ?_⟩
    -- almost everywhere between any two rational ages
    have hq : ∀ p q : ℚ, ∀ᵐ t, 0 ≤ (p : ℝ) → (q : ℝ) < ω → 0 < c + p → t ∈ Ioo (p : ℝ) q →
        HasDerivAt (fun x => S (c + x) x) (δ t * R (c + t) t - μ t * S (c + t) t
          - β₁ t * (∫ σ in 0..ω, β₂ σ * I (c + t) σ) * S (c + t) t) t ∧
        HasDerivAt (fun x => I (c + x) x) (β₁ t * (∫ σ in 0..ω, β₂ σ * I (c + t) σ) * S (c + t) t
          - μ t * I (c + t) t - γ t * I (c + t) t) t ∧
        HasDerivAt (fun x => R (c + x) x) (γ t * I (c + t) t - μ t * R (c + t) t - δ t * R (c + t) t) t := by
      intro p q
      by_cases hh : 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ q ∧ (q : ℝ) < ω ∧ 0 < c + p
      · obtain ⟨d1, d2, d3⟩ := D c p q hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
        filter_upwards [d1.2, d2.2, d3.2] with t e1 e2 e3 _ _ _ ht using ⟨e1 ht, e2 ht, e3 ht⟩
      · exact ae_of_all _ fun t k1 k2 k3 ht => absurd ⟨k1, (ht.1.trans ht.2).le, k2, k3⟩ hh
    change ∀ᵐ a ∂volume.restrict (Ioo 0 ω), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_all_iff.2 fun p => ae_all_iff.2 (hq p)] with t ht h1 h2
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn (max_lt h1.1 (by linarith : -c < t))
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn h1.2
    have p3 := (le_max_left _ _).trans_lt p1
    have p4 := (le_max_right _ _).trans_lt p1
    obtain ⟨e1, e2, e3⟩ := ht p q p3.le q2 (by linarith) ⟨p2, q1⟩
    simp only [force_eq]
    exact ⟨e1.congr_deriv (by simp only [par]; ring), e2.congr_deriv (by simp only [par]; ring),
      e3.congr_deriv (by simp only [par]; ring)⟩
  · intro h
    have key : ∀ {f f' : ℝ → ℝ} {a b : ℝ}, a ≤ b → AEDeriv f f' a b →
        IntervalIntegrable f' volume a b ∧ f b = f a + ∫ x in a..b, f' x := fun hab d =>
      ⟨d.intervalIntegrable hab, by rw [d.integral_eq hab]; ring⟩
    have eq := fun c => (ae_restrict_iff' measurableSet_Ioo).1 (h.equations c)
    simp only [force_eq] at eq
    have sub : ∀ {a b t : ℝ}, 0 ≤ a → b < ω → t ∈ Ioo a b → t ∈ Ioo 0 (par ω B m μ γ δ β₁ β₂).ω :=
      fun h0 hb ht => ⟨h0.trans_lt ht.1, ht.2.trans hb⟩
    refine ⟨h.measurable, h.continuous, h.nonneg, fun t ht a ha => (h.total t ht a ha).trans (N_eq a),
      h.births, h.newborn, fun c a b h0 hab hb hc => ?_, fun c a b h0 hab hb hc => ?_,
      fun c a b h0 hab hb hc => ?_⟩
    · exact key (f := fun x => S (c + x) x) hab ⟨(h.absolutelyContinuous c a b h0 hab hb hc).1,
        (eq c).mono fun t e ht => (e (sub h0 hb ht) (by linarith [ht.1])).1.congr_deriv
          (by simp only [par]; ring)⟩
    · exact key (f := fun x => I (c + x) x) hab ⟨(h.absolutelyContinuous c a b h0 hab hb hc).2.1,
        (eq c).mono fun t e ht => (e (sub h0 hb ht) (by linarith [ht.1])).2.1.congr_deriv
          (by simp only [par]; ring)⟩
    · exact key (f := fun x => R (c + x) x) hab ⟨(h.absolutelyContinuous c a b h0 hab hb hc).2.2,
        (eq c).mono fun t e ht => (e (sub h0 hb ht) (by linarith [ht.1])).2.2.congr_deriv
          (by simp only [par]; ring)⟩

/-- **The second statement of pull request 273 in plain terms.** For `1 < R0` there is an equilibrium with
infection, and whatever equilibrium with infection and whatever solution with infected people at some time
are given: from some time on `S`, `I`, `R` differ from the equilibrium by at most `ε` at every age. -/
theorem plain_convergence (ω B C : ℝ) (m μ γ δ β₁ β₂ : ℝ → ℝ) (A : Assumptions ω B C m μ γ δ β₁ β₂)
    (hR : 1 < R0 ω B μ γ β₁ β₂) :
    (∃ S' I' R', Equi ω B m μ γ δ β₁ β₂ S' I' R' ∧ ∃ a ∈ Icc 0 ω, I' a ≠ 0) ∧
    ∀ S' I' R' : ℝ → ℝ, Equi ω B m μ γ δ β₁ β₂ S' I' R' → (∃ a ∈ Icc 0 ω, I' a ≠ 0) →
      ∀ S I R : ℝ → ℝ → ℝ, Sol ω B m μ γ δ β₁ β₂ S I R → (∃ t > 0, 0 < ∫ a in 0..ω, I t a) →
        ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ a ∈ Icc 0 ω,
          |S t a - S' a| < ε ∧ |I t a - I' a| < ε ∧ |R t a - R' a| < ε := by
  obtain ⟨hV, hS, hL⟩ := A.all
  obtain ⟨S₀, I₀, R₀, ⟨E₀, h₀⟩, U⟩ := (plain ω B C m μ γ δ β₁ β₂ A).2 hR
  refine ⟨⟨S₀, I₀, R₀, E₀, h₀⟩, fun S' I' R' E' h' S I R E hI ε hε => ?_⟩
  obtain ⟨r, hr, -⟩ := unique_equilibrium _ hV hS hL
  obtain ⟨S₁, I₁, R₁, E₁, conv⟩ := convergence _ hV hS hL ⟨r, hr, by rwa [R0_eq hV hS hr]⟩
  obtain ⟨c1, c2, c3⟩ := conv S I R ((sol_iff S I R).1 E) hI
  obtain ⟨a₁, ha₁, hp⟩ := E₁.2
  have u1 := U S₁ I₁ R₁ ((equi_iff hV A.m1 A.b1 S₁ I₁ R₁).2 E₁.1) ⟨a₁, Ioo_subset_Icc_self ha₁, hp.ne'⟩
  have u2 := U S' I' R' E' h'
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((Metric.tendstoUniformlyOn_iff.1 c1 ε hε).and
    (Metric.tendstoUniformlyOn_iff.1 c2 ε hε)).and (Metric.tendstoUniformlyOn_iff.1 c3 ε hε))
  refine ⟨T, fun t ht a ha => ?_⟩
  obtain ⟨⟨k1, k2⟩, k3⟩ := hT t ht
  obtain ⟨v1, v2, v3⟩ := u1 a ha
  obtain ⟨w1, w2, w3⟩ := u2 a ha
  rw [w1, w2, w3, ← v1, ← v2, ← v3, ← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq, dist_comm, dist_comm (I t a),
    dist_comm (R t a)]
  exact ⟨k1 a ha, k2 a ha, k3 a ha⟩

end Pruefer

#print axioms Pruefer.helper
#print axioms Pruefer.equi_iff
#print axioms Pruefer.R0_eq
#print axioms Pruefer.plain
#print axioms Pruefer.sol_iff
#print axioms Pruefer.plain_convergence
