module

public import SIRS.AgeStructure.Operator
public import SIRS.AgeStructure.UniqueStatement

@[expose] public section

/-!
# From the model to cohorts

For parameters `P` that satisfy the assumptions, with separable mixing, `exists_mix` gives the setting of
`Balance`: the rates cut off outside the ages between `0` and `ω`, the susceptibility `b` and the
weight `h * pop`. Dividing by the population turns equilibria with infection into pressures that reproduce
themselves (`IsEndemicAE.balance`) and back (`Mix.isEndemicAE`). `Mix.hasR0` computes `R0`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- `f`, set to `0` outside the ages between `0` and `ω`. -/
noncomputable def cut (P : Params) (f : ℝ → ℝ) : ℝ → ℝ := (Ioo 0 P.ω).indicator f

theorem cut_eq {P : Params} (f : ℝ → ℝ) {a : ℝ} (ha : a ∈ Ioo 0 P.ω) : cut P f a = f a :=
  indicator_of_mem ha f

theorem cut_rate {P : Params} {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f) (hC : 0 ≤ C)
    (h : ∀ a ∈ Ioo 0 P.ω, f a ∈ Icc 0 C) : Rate C (cut P f) :=
  ⟨hf.indicator measurableSet_Ioo, fun a => indicator_nonneg (fun x hx => (h x hx).1) a, fun a => by
    by_cases ha : a ∈ Ioo 0 P.ω
    · rw [cut_eq f ha]; exact (h a ha).2
    · rw [cut, indicator_of_notMem ha]; exact hC⟩

/-! ### The population -/

section population

variable {P : Params} (hV : P.Valid)
include hV

theorem pop_deriv {a : ℝ} (ha : a ∈ Ioo 0 P.ω) : AEDeriv P.pop (fun t => -P.μ t * P.pop t) 0 a := by
  have h1 := (((AEDeriv.integral (hV.μ_integrable a ha) ha.1.le).const_mul (-1)).exp ha.1.le).const_mul P.B
  have e : EqOn (fun t => P.B * Real.exp (-1 * ∫ τ in 0..t, P.μ τ)) P.pop (Icc 0 a) := fun t ht => by
    rw [Params.pop, Params.survival, ite_eq_left (ht.2.trans_lt ha.2)]
    simp only [neg_one_mul]
  refine (h1.congr_fun ha.1.le e).congr' (ae_of_all _ fun t ht => ?_)
  rw [← e (Ioo_subset_Icc_self ht)]; ring

theorem pop_pos {a : ℝ} (ha : a < P.ω) : 0 < P.pop a := by
  rw [Params.pop, Params.survival, ite_eq_left ha]
  exact mul_pos hV.B_pos (Real.exp_pos _)

omit hV in
theorem pop_end : P.pop P.ω = 0 := by simp [Params.pop, Params.survival]

theorem pop_nonneg (a : ℝ) : 0 ≤ P.pop a := by
  rcases lt_or_ge a P.ω with h | h
  · exact (pop_pos hV h).le
  · simp [Params.pop, Params.survival, h.not_gt]

theorem pop_zero : P.pop 0 = P.B := by simp [Params.pop, Params.survival, hV.ω_pos]

theorem pop_continuousOn : ContinuousOn P.pop (Icc 0 P.ω) := by
  intro a ha
  rcases ha.2.lt_or_eq with h | h
  · obtain ⟨c, hac, hc⟩ := exists_between h
    have h1 := (pop_deriv hV ⟨ha.1.trans_lt hac, hc⟩).continuousOn (ha.1.trans hac.le) a ⟨ha.1, hac.le⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hac)] with x h2 h3
      using ⟨h2.1, le_of_lt h3⟩
  · subst h
    have h1 : Tendsto P.pop (𝓝[<] P.ω) (𝓝 0) := by
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hV.μ_infinite).const_mul P.B
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Params.pop, Params.survival, ite_eq_left (show x < P.ω from hx)]; rfl
    have h3 : ContinuousWithinAt P.pop (Iio P.ω) P.ω := by rwa [ContinuousWithinAt, pop_end]
    have h4 : ContinuousWithinAt P.pop (insert P.ω (Iio P.ω)) P.ω := continuousWithinAt_insert_self.2 h3
    exact h4.mono fun x hx => hx.2.eq_or_lt.imp id id

end population

/-! ### The setting -/

/-- `β a σ = b a * h σ` on the ages between `0` and `ω`, and the rates form a setting of `Balance`. -/
structure Mix (P : Params) (C ℓ : ℝ) (b h : ℝ → ℝ) : Prop where
  valid : P.Valid
  β_eq : ∀ a ∈ Ioo 0 P.ω, ∀ σ ∈ Ioo 0 P.ω, P.β a σ = b a * h σ
  hh : Rate C h
  setting : Setting C P.ω ℓ (cut P P.γ) (cut P P.δ) b (fun σ => h σ * P.pop σ)

theorem exists_mix {P : Params} (hV : P.Valid) (hS : P.Separable) : ∃ C ℓ b h, Mix P C ℓ b h := by
  obtain ⟨β₁, β₂, hm1, hm2, ⟨C₂, hC₂⟩, hβ⟩ := hS
  obtain ⟨C₁, hC₁⟩ := hV.bounded
  obtain ⟨d, hd, c, hc, hold⟩ := hV.oldest_infect
  have hω := hV.ω_pos
  set C := max C₁ C₂ + 1 with hC
  have hmid : P.ω / 2 ∈ Ioo 0 P.ω := ⟨by linarith, by linarith⟩
  have hC0 : 0 < C := by
    have := (hC₁ _ hmid).1
    linarith [this.1, this.2, le_max_left C₁ C₂]
  have b1 : ∀ x, x ≤ C₁ → x ≤ C := fun x hx => by linarith [le_max_left C₁ C₂]
  have b2 : ∀ x, x ≤ C₂ → x ≤ C := fun x hx => by linarith [le_max_right C₁ C₂]
  have rh : Rate C (cut P β₂) :=
    cut_rate hm2 hC0.le fun a ha => ⟨(hC₂ a ha).2.1, b2 _ (hC₂ a ha).2.2⟩
  have hpos : ∀ a ∈ Ioo 0 P.ω, ∀ σ ∈ Ioo (P.ω - d) P.ω, c ≤ β₁ a * β₂ σ := fun a ha σ hσ => by
    rw [← hβ a ha σ ⟨by linarith [hσ.1, hd.2], hσ.2⟩]; exact hold a ha σ hσ
  refine ⟨C, c / C, cut P β₁, cut P β₂, hV, fun a ha σ hσ => by
    rw [cut_eq _ ha, cut_eq _ hσ]; exact hβ a ha σ hσ, rh, ?_⟩
  exact
    { T_pos := hω
      ℓ_pos := div_pos hc hC0
      hg := cut_rate hV.γ_measurable hC0.le fun a ha => ⟨(hC₁ a ha).2.1.1, b1 _ (hC₁ a ha).2.1.2⟩
      hw := cut_rate hV.δ_measurable hC0.le fun a ha => ⟨(hC₁ a ha).2.2.1.1, b1 _ (hC₁ a ha).2.2.1.2⟩
      hb := cut_rate hm1 hC0.le fun a ha => ⟨(hC₂ a ha).1.1, b2 _ (hC₂ a ha).1.2⟩
      low := fun a ha => by
        have hσ : P.ω - d / 2 ∈ Ioo (P.ω - d) P.ω := ⟨by linarith [hd.1], by linarith [hd.1]⟩
        have hσ' : P.ω - d / 2 ∈ Ioo 0 P.ω := ⟨by linarith [hd.1, hd.2], hσ.2⟩
        rw [cut_eq _ ha, div_le_iff₀ hC0]
        exact (hpos a ha _ hσ).trans (mul_le_mul_of_nonneg_left (b2 _ (hC₂ _ hσ').2.2) (hC₂ a ha).1.1)
      H_int := (rh.intervalIntegrable 0 P.ω).mul_continuousOn
        (by rw [uIcc_of_le hω.le]; exact pop_continuousOn hV)
      H_nonneg := fun t _ => mul_nonneg (rh.nonneg t) (pop_nonneg hV t)
      H_pos := ⟨P.ω - d, ⟨by linarith [hd.2], by linarith [hd.1]⟩, fun σ hσ => by
        have hσ' : σ ∈ Ioo 0 P.ω := ⟨by linarith [hσ.1, hd.2], hσ.2⟩
        rw [cut_eq _ hσ']
        have h1 := hc.trans_le (hpos _ hmid σ hσ)
        exact mul_pos (pos_of_mul_pos_right h1 (hC₂ _ hmid).1.1) (pop_pos hV hσ.2)⟩ }

namespace Mix

variable {P : Params} {C ℓ : ℝ} {b h : ℝ → ℝ}

/-- Integrals over all ages only see the ages between `0` and `ω`. -/
theorem integral_congr (M : Mix P C ℓ b h) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (e : ∀ a ∈ Ioo 0 P.ω, f a = f' a) : ∫ a in 0..P.ω, f a = ∫ a in 0..P.ω, f' a := by
  have hω := M.valid.ω_pos.le
  rw [intervalIntegral.integral_of_le hω, intervalIntegral.integral_of_le hω,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo e

theorem force_eq (M : Mix P C ℓ b h) (I : ℝ → ℝ) {a : ℝ} (ha : a ∈ Ioo 0 P.ω) :
    P.force I a = (∫ σ in 0..P.ω, h σ * I σ) * b a := by
  rw [Params.force, M.integral_congr (f' := fun σ => b a * (h σ * I σ)) fun σ hσ => by
    rw [M.β_eq a ha σ hσ]; ring, intervalIntegral.integral_const_mul, mul_comm]

theorem slow (_M : Mix P C ℓ b h) (hL : P.SlowRecovery) :
    ∀ᵐ t, t ∈ Ioo 0 P.ω → cut P P.γ t ≤ 2 * cut P P.δ t := by
  have h1 : ∀ᵐ t, t ∈ Ioo 0 P.ω → P.γ t ≤ 2 * P.δ t := (ae_restrict_iff' measurableSet_Ioo).1 hL
  filter_upwards [h1] with t h2 ht
  rw [cut_eq _ ht, cut_eq _ ht]; exact h2 ht

/-- A common bound for the rates and the pressure. -/
theorem rates (M : Mix P C ℓ b h) {J : ℝ} (hJ : 0 ≤ J) : Rate (C * max J 1) (cut P P.γ) ∧
    Rate (C * max J 1) (cut P P.δ) ∧ Rate (C * max J 1) (fun t => J * b t) :=
  ⟨M.setting.up M.setting.hg (le_max_right _ _), M.setting.up M.setting.hw (le_max_right _ _),
    M.setting.rate hJ (le_max_left _ _) (le_max_right _ _)⟩

/-- A pressure that reproduces itself gives an equilibrium with infection. -/
theorem isEndemicAE (M : Mix P C ℓ b h) {J : ℝ} (hJ : 0 < J) {i r : ℝ → ℝ}
    (H : Cohort (cut P P.γ) (cut P P.δ) (fun t => J * b t) P.ω i r)
    (e : ∫ σ in 0..P.ω, h σ * P.pop σ * i σ = J) :
    P.IsEndemicAE (fun a => P.pop a * (1 - i a - r a)) (fun a => P.pop a * i a)
      (fun a => P.pop a * r a) := by
  have hV := M.valid
  have hω := hV.ω_pos
  obtain ⟨hg, hw, hl⟩ := M.rates hJ.le
  have hpc := pop_continuousOn hV
  have hsum : ∀ a, P.pop a * (1 - i a - r a) + P.pop a * i a + P.pop a * r a = P.pop a :=
    fun a => by ring
  have hf : ∀ a ∈ Ioo 0 P.ω, P.force (fun a => P.pop a * i a) a = J * b a := fun a ha => by
    rw [M.force_eq _ ha, ← e]; congr 2; funext σ; ring
  have dS : ∀ a ∈ Ioo 0 P.ω, _ := fun a ha =>
    (pop_deriv hV ha).mul (H.mono ⟨ha.1.le, ha.2.le⟩).ds
  have dI : ∀ a ∈ Ioo 0 P.ω, _ := fun a ha =>
    (pop_deriv hV ha).mul (H.mono ⟨ha.1.le, ha.2.le⟩).dx
  have dR : ∀ a ∈ Ioo 0 P.ω, _ := fun a ha =>
    (pop_deriv hV ha).mul (H.mono ⟨ha.1.le, ha.2.le⟩).dy
  refine ⟨⟨⟨hpc.mul (H.ds.continuousOn hω.le), hpc.mul (H.dx.continuousOn hω.le),
    hpc.mul (H.dy.continuousOn hω.le)⟩, fun a ha => ⟨(dS a ha).1, (dI a ha).1, (dR a ha).1⟩, ?_,
    fun a _ => hsum a, ?_, by simp [H.x_zero, H.y_zero], ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨n1, n2, n3⟩ := H.shares_nonneg hg hw hl ha
    have := pop_nonneg hV a
    exact ⟨mul_nonneg this n3, mul_nonneg this n1, mul_nonneg this n2⟩
  · simp only [hsum, H.x_zero, H.y_zero, sub_zero, mul_one]
    have e2 : ∫ a in 0..P.ω, P.m a * P.pop a = P.B * ∫ a in 0..P.ω, P.m a * P.survival a := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun a _ => ?_
      simp only [Params.pop]; ring
    rw [e2, hV.net_reproduction, mul_one, pop_zero hV]
  · -- the equations hold almost everywhere below every age, so almost everywhere
    have hq : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioo 0 (P.ω - P.ω / (n + 2)) → HasDerivAt P.pop (-P.μ t * P.pop t) t := by
      intro n
      have h2 : P.ω / (n + 2) < P.ω := div_lt_self hω (by linarith [n.cast_nonneg (α := ℝ)])
      exact (pop_deriv hV ⟨by linarith, by linarith [div_pos hω (by positivity : (0 : ℝ) < n + 2)]⟩).2
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_all_iff.2 hq, H.ds.2, H.dx.2, H.dy.2] with t h1 h2 h3 h4 ht
    have hp : HasDerivAt P.pop (-P.μ t * P.pop t) t := by
      obtain ⟨n, hn⟩ := exists_nat_gt (P.ω / (P.ω - t))
      refine h1 n ⟨ht.1, ?_⟩
      have h5 : 0 < P.ω - t := sub_pos.2 ht.2
      have h6 : P.ω / (n + 2) < P.ω - t := by
        rw [div_lt_iff₀ h5] at hn
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    rw [hf t ht]
    have e1 := cut_eq P.γ ht
    have e2 := cut_eq P.δ ht
    refine ⟨(hp.mul (h2 ht)).congr_deriv ?_, (hp.mul (h3 ht)).congr_deriv ?_,
      (hp.mul (h4 ht)).congr_deriv ?_⟩ <;> simp only [e1, e2] <;> ring
  · by_contra hcon
    push Not at hcon
    have : ∫ σ in 0..P.ω, h σ * P.pop σ * i σ = 0 := by
      rw [M.integral_congr (f' := fun _ => 0) fun σ hσ => ?_, intervalIntegral.integral_zero]
      have n1 := (H.shares_nonneg hg hw hl (Ioo_subset_Icc_self hσ)).1
      have n2 : P.pop σ * i σ = 0 := le_antisymm (hcon σ hσ) (mul_nonneg (pop_nonneg hV σ) n1)
      rw [mul_assoc, n2, mul_zero]
    linarith

/-- An equilibrium with infection is the population times the shares of a cohort whose pressure reproduces
itself. -/
theorem balance (M : Mix P C ℓ b h) {S I R : ℝ → ℝ} (E : P.IsEndemicAE S I R) :
    ∃ J i r, 0 < J ∧ Cohort (cut P P.γ) (cut P P.δ) (fun t => J * b t) P.ω i r ∧
      ∫ σ in 0..P.ω, h σ * P.pop σ * i σ = J ∧
      ∀ a ∈ Icc 0 P.ω, S a = P.pop a * (1 - i a - r a) ∧ I a = P.pop a * i a ∧ R a = P.pop a * r a := by
  have hV := M.valid
  have hω := hV.ω_pos
  obtain ⟨E, a₀, ha₀, hIa⟩ := E
  set J := ∫ σ in 0..P.ω, h σ * I σ with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hω.le fun σ hσ =>
    mul_nonneg (M.hh.nonneg σ) (E.nonneg σ hσ).2.1
  obtain ⟨hg, hw, hl⟩ := M.rates hJ0
  -- the shares form a cohort up to every age below `ω`
  have hco : ∀ a ∈ Ioo 0 P.ω, Cohort (cut P P.γ) (cut P P.δ) (fun t => J * b t) a
      (fun t => I t * (P.pop t)⁻¹) (fun t => R t * (P.pop t)⁻¹) := by
    intro a ha
    have hpp : MapsTo P.pop (Icc 0 a) (Ioi 0) := fun x hx => pop_pos hV (hx.2.trans_lt ha.2)
    have dinv := (pop_deriv hV ha).comp ha.1.le isOpen_Ioi (F := fun x => x⁻¹)
      (F' := fun x => -(x ^ 2)⁻¹) (fun x hx => hasDerivAt_inv (ne_of_gt hx))
      ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (ne_of_gt hx)).neg hpp
    have heq := (ae_restrict_iff' measurableSet_Ioo).1 E.equations
    have hsub : ∀ {t}, t ∈ Ioo 0 a → t ∈ Ioo 0 P.ω := fun ht => ⟨ht.1, ht.2.trans ha.2⟩
    have dI : AEDeriv I _ 0 a := ⟨(E.absolutelyContinuous a ha).2.1,
      heq.mono fun t h1 ht => (h1 (hsub ht)).2.1⟩
    have dR : AEDeriv R _ 0 a := ⟨(E.absolutelyContinuous a ha).2.2,
      heq.mono fun t h1 ht => (h1 (hsub ht)).2.2⟩
    refine ⟨by simp [E.newborn.1], by simp [E.newborn.2], (dI.mul dinv).congr' (ae_of_all _ fun t ht => ?_),
      (dR.mul dinv).congr' (ae_of_all _ fun t ht => ?_)⟩
    · have hp := (hpp (Ioo_subset_Icc_self ht)).ne'
      have ht' := hsub ht
      have htot := E.total t (Ioo_subset_Icc_self ht')
      have hS : S t = P.pop t - I t - R t := by linarith
      rw [M.force_eq _ ht', cut_eq _ ht', ← hJ, hS]
      field_simp
      ring
    · have hp := (hpp (Ioo_subset_Icc_self ht)).ne'
      have ht' := hsub ht
      rw [cut_eq _ ht', cut_eq _ ht']
      field_simp
      ring
  obtain ⟨i, r, H⟩ := exists_cohort hω.le hg hw hl
  -- they are the cohort with this pressure
  have hir : ∀ a ∈ Icc 0 P.ω, I a = P.pop a * i a ∧ R a = P.pop a * r a := by
    intro a ha
    rcases ha.2.lt_or_eq with h1 | h1
    · obtain ⟨c, hac, hc⟩ := exists_between h1
      have hc' : c ∈ Ioo 0 P.ω := ⟨ha.1.trans_lt hac, hc⟩
      obtain ⟨e1, e2⟩ := (H.mono ⟨hc'.1.le, hc.le⟩).unique (hco c hc') hg hw hl hl
        (ae_of_all _ fun _ _ => rfl) ⟨ha.1, hac.le⟩
      have hp := (pop_pos hV h1).ne'
      rw [← e1, ← e2]
      constructor <;> field_simp
    · obtain ⟨n1, n2, n3⟩ := E.nonneg a ha
      have htot := E.total a ha
      rw [h1, pop_end] at htot ⊢
      rw [h1] at n1 n2 n3
      constructor <;> linarith
  have hJpos : 0 < J := by
    refine lt_of_le_of_ne hJ0 fun h0 => ?_
    have h1 : Cohort (cut P P.γ) (cut P P.δ) (fun t => J * b t) P.ω (fun _ => 0) (fun _ => 0) := by
      rw [← h0]
      exact ⟨rfl, rfl, (AEDeriv.const 0 0 P.ω).congr_deriv fun t => by ring,
        (AEDeriv.const 0 0 P.ω).congr_deriv fun t => by ring⟩
    have h2 := (h1.unique H hg hw hl hl (ae_of_all _ fun _ _ => rfl) (Ioo_subset_Icc_self ha₀)).1
    rw [(hir a₀ (Ioo_subset_Icc_self ha₀)).1, h2, mul_zero] at hIa
    exact lt_irrefl _ hIa
  refine ⟨J, i, r, hJpos, H, ?_, fun a ha => ⟨?_, hir a ha⟩⟩
  · rw [hJ]
    refine M.integral_congr fun σ hσ => ?_
    rw [(hir σ (Ioo_subset_Icc_self hσ)).1]; ring
  · have := E.total a ha
    obtain ⟨e1, e2⟩ := hir a ha
    rw [e1, e2] at this
    linarith

/-! ### `R0` -/

theorem nextGen_eq (M : Mix P C ℓ b h) (φ : ℝ → ℂ) {a : ℝ} (ha : a ∈ Ioo 0 P.ω) :
    P.nextGen φ a = Operator.functional P.ω (cut P P.γ) (fun σ => h σ * P.pop σ) φ * (b a : ℂ) := by
  have hg := M.setting.hg
  rw [Params.nextGen, Operator.functional, ← intervalIntegral.integral_mul_const]
  refine M.integral_congr fun σ hσ => ?_
  have e1 : ∫ η in 0..σ, ((Real.exp (-∫ ξ in η..σ, P.γ ξ) : ℝ) : ℂ) * φ η
      = (Real.exp (-Operator.rec (cut P P.γ) σ) : ℂ) * Operator.prim (cut P P.γ) φ σ := by
    rw [Operator.prim, ← integral_const_mul, intervalIntegral.integral_of_le hσ.1.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun η hη => ?_
    have e2 : ∫ ξ in η..σ, P.γ ξ = Operator.rec (cut P P.γ) σ - Operator.rec (cut P P.γ) η := by
      rw [Operator.rec, Operator.rec, intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le hη.2.le] at hξ
      exact (cut_eq _ ⟨hη.1.trans_le hξ.1, hξ.2.trans_lt hσ.2⟩).symm
    simp only [e2]
    rw [show -(Operator.rec (cut P P.γ) σ - Operator.rec (cut P P.γ) η)
      = -Operator.rec (cut P P.γ) σ + Operator.rec (cut P P.γ) η by ring, Real.exp_add]
    push_cast; ring
  rw [e1, M.β_eq a ha σ hσ]
  push_cast; ring

/-- `R0` is the threshold of `Balance`. -/
theorem hasR0 (M : Mix P C ℓ b h) {A y : ℝ → ℝ} (hA : Setting.First (cut P P.γ) (cut P P.δ) b P.ω A y) :
    P.HasR0 (∫ σ in 0..P.ω, h σ * P.pop σ * A σ) := by
  have hT := M.setting.T_pos.le
  have hg := M.setting.hg
  set r := ∫ σ in 0..P.ω, h σ * P.pop σ * A σ with hr
  -- the threshold is positive
  have hApos : ∀ t ∈ Ioo 0 P.ω, 0 < A t := fun t ht => by
    have hd := hA.dx.mono le_rfl ht.1.le ht.2.le
    by_contra hcon
    have hz : A t = 0 := le_antisymm (not_lt.1 hcon) (M.setting.first_nonneg hA (Ioo_subset_Icc_self ht))
    -- then `exp (C * x) * A x` is constant, but its derivative is at least `ℓ`
    have h2 := (((AEDeriv.id_mul C 0 t).exp ht.1.le).mul hd).sub (AEDeriv.id_mul ℓ 0 t)
    have h3 := h2.le_of_nonneg ht.1.le (ae_of_all _ fun x hx => by
      have n1 := M.setting.first_nonneg hA ⟨hx.1.le, hx.2.le.trans ht.2.le⟩
      have n2 := mul_nonneg (sub_nonneg.2 (hg.le x)) n1
      have n3 := M.setting.low x ⟨hx.1, hx.2.trans ht.2⟩
      have n4 : 1 ≤ Real.exp (C * x) :=
        Real.one_le_exp (mul_nonneg M.setting.C_nonneg hx.1.le)
      have n5 := mul_le_mul n4 n3 M.setting.ℓ_pos.le (Real.exp_pos _).le
      have n6 := mul_nonneg (Real.exp_pos (C * x)).le n2
      simp only [zero_mul, sub_zero]
      nlinarith)
    rw [hz, hA.x_zero] at h3
    have := mul_pos M.setting.ℓ_pos ht.1
    simp only [mul_zero] at h3; linarith
  have hr0 : 0 < r := by
    have := M.setting.integral_lt (f₁ := fun _ => 0) continuousOn_const (hA.dx.continuousOn hT) hApos
    simpa only [mul_zero, intervalIntegral.integral_zero] using this
  have hv : MemLp (fun a => (b a : ℂ)) 1 (volume.restrict (Ioo 0 P.ω)) := by
    refine MemLp.of_bound (Complex.measurable_ofReal.comp M.setting.hb.measurable).aestronglyMeasurable C
      (ae_of_all _ fun a => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (M.setting.hb.nonneg a)]
    exact M.setting.hb.le a
  set L := Operator.functionalL hT hg M.setting.H_int with hL
  have hLv : L hv.toLp = (r : ℂ) := by
    change Operator.functional _ _ _ (hv.toLp : ℝ → ℂ) = _
    rw [Operator.functional_congr hT hv.coeFn_toLp, Operator.functional_first hT hg hA]
  have hne : L hv.toLp ≠ 0 := by rw [hLv]; exact_mod_cast hr0.ne'
  refine ⟨hr0.le, L.smulRight hv.toLp, fun φ => ?_, ?_⟩
  · have h1 : (L.smulRight hv.toLp) φ
        = Operator.functional P.ω (cut P P.γ) (fun σ => h σ * P.pop σ) φ • hv.toLp := rfl
    rw [h1]
    filter_upwards [Lp.coeFn_smul (Operator.functional P.ω (cut P P.γ) (fun σ => h σ * P.pop σ) φ) hv.toLp,
      hv.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with a h2 h3 ha
    rw [h2, Pi.smul_apply, h3, M.nextGen_eq _ ha, smul_eq_mul]
  · refine (spectralRadius_smulRight L hv.toLp hne).trans ?_
    rw [hLv, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr0.le]

end Mix

end SIRS.AgeStructure
