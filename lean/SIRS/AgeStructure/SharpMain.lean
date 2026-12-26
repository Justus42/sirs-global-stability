module

public import SIRS.AgeStructure.SharpStatement
public import SIRS.AgeStructure.SharpRates
public import SIRS.AgeStructure.UniqueMain

@[expose] public section

/-!
# SIRS with age structure: the factor 2 is sharp

`sharp` proves `SharpTheorem` and `threshold` proves `ThresholdTheorem` of `SIRS/AgeStructure/SharpStatement.lean`.
-/

open Set MeasureTheory

namespace SIRS.AgeStructure

/-- A cohort only depends on the rates at the ages between `0` and `T`. -/
theorem cohort_congr {g w l g' w' l' i r : ℝ → ℝ} {T : ℝ} (h : Cohort g w l T i r)
    (e : ∀ t ∈ Ioo 0 T, g' t = g t ∧ w' t = w t ∧ l' t = l t) : Cohort g' w' l' T i r :=
  ⟨h.x_zero, h.y_zero,
    h.dx.congr' (ae_of_all _ fun t ht => by obtain ⟨e1, e2, e3⟩ := e t ht; rw [e1, e3]),
    h.dy.congr' (ae_of_all _ fun t ht => by obtain ⟨e1, e2, e3⟩ := e t ht; rw [e1, e2])⟩

/-- **The factor 2 is sharp.** -/
theorem sharp : SharpTheorem := by
  intro c hc w hw B hB
  have hg : 2 * w < c * w := mul_lt_mul_of_pos_right hc hw
  have hg0 : 0 < c * w := by linarith
  obtain ⟨a₁, a₂, T, ω, L, ε, h1, h2, h3, h4, hL, hε, hε1, hmore⟩ := exists_stages hw hg
  have hT : 0 < T := (h1.trans h2).trans h3
  have hω : 0 < ω := hT.trans h4
  obtain ⟨i, r, i', r', P⟩ := Pair.exists_pair (C := c * w + w + 2 * L) (b := steps a₁ a₂ L ε) hω.le hg0.le
    (by linarith) hw.le (by linarith) (steps_rate hL hε hε1 (by linarith))
  have ci := P.one.dx.continuousOn hω.le
  have ci' := P.two.dx.continuousOn hω.le
  have hsub : uIcc T ω ⊆ Icc 0 ω := by rw [uIcc_of_le h4.le]; exact Icc_subset_Icc_left hT.le
  -- the infected at the ages from `T` on, weighted with the population
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 ω) →
      IntervalIntegrable (fun σ => reach T ω σ * f σ) volume T ω := fun hf =>
    (StepAges.reach_continuous.continuousOn.mul (hf.mono hsub)).intervalIntegrable
  set A₁ := ∫ σ in T..ω, reach T ω σ * i σ with hA₁
  set A₂ := ∫ σ in T..ω, reach T ω σ * i' σ with hA₂
  have hreach : ∀ σ ∈ Ioo T ω, 0 < reach T ω σ := fun σ hσ =>
    lt_min one_pos (div_pos (by linarith [hσ.2]) (by linarith))
  have hA : 2 * A₁ < A₂ := by
    have h5 : 0 < ∫ σ in T..ω, (reach T ω σ * i' σ - 2 * (reach T ω σ * i σ)) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on ((hint ci').sub ((hint ci).const_mul 2))
        (fun σ hσ => by
          have := mul_pos (hreach σ hσ) (sub_pos.2 (hmore _ _ _ _ _ P σ ⟨hσ.1.le, hσ.2.le⟩))
          linarith) h4
    rw [intervalIntegral.integral_sub (hint ci') ((hint ci).const_mul 2),
      intervalIntegral.integral_const_mul] at h5
    linarith
  have hA1 : 0 ≤ A₁ := intervalIntegral.integral_nonneg h4.le fun σ hσ =>
    mul_nonneg (le_min zero_le_one (div_nonneg (by linarith [hσ.2]) (by linarith)))
      (P.shares ⟨hT.le.trans hσ.1, hσ.2⟩).1.1
  -- the infectivity
  have hsum : 0 < A₂ + 2 * A₁ := by linarith
  set q := 4 / (A₂ + 2 * A₁) with hq
  have hq0 : 0 < q := by positivity
  have hS : StepAges a₁ a₂ T ω L ε (c * w) w B q := ⟨h1, h2, h3, h4, hL, hε, hε1, hg0, hw, hB, hq0⟩
  have M := hS.mix
  have hC := M.setting.C_nonneg
  obtain ⟨A, y, hA'⟩ : ∃ A y, Setting.First (cut (stepRates a₁ a₂ T ω L ε (c * w) w B q) fun _ => c * w)
      (cut (stepRates a₁ a₂ T ω L ε (c * w) w B q) fun _ => w) (steps a₁ a₂ L ε) ω A y :=
    exists_sys hω.le hC M.setting.hg M.setting.hw ⟨measurable_const, fun _ => le_rfl, fun _ => hC⟩
      M.setting.hb.measurable (D := _) fun t => by
        rw [abs_of_nonneg (M.setting.hb.nonneg t)]; exact M.setting.hb.le t
  have hcut : ∀ t ∈ Ioo 0 ω, ∀ x : ℝ, cut (stepRates a₁ a₂ T ω L ε (c * w) w B q) (fun _ => x) t = x :=
    fun t ht x => cut_eq _ ht
  obtain ⟨hR, J₁, J₂, J₃, j1, j2, j3, hJ⟩ := M.setting.exists_three hA'
    (cohort_congr P.one fun t ht => ⟨hcut t ht _, hcut t ht _, one_mul _⟩)
    (cohort_congr P.two fun t ht => ⟨hcut t ht _, hcut t ht _, rfl⟩)
    (by
      refine (hS.integral_weight ci).trans_lt ?_
      rw [← hA₁, hq, div_mul_eq_mul_div, div_lt_one hsum]; linarith)
    (by
      refine lt_of_lt_of_eq ?_ (hS.integral_weight ci').symm
      rw [← hA₂, hq, div_mul_eq_mul_div, lt_div_iff₀ hsum]; linarith)
  refine ⟨stepRates a₁ a₂ T ω L ε (c * w) w B q, hS.valid, hS.separable, rfl, fun _ => ⟨rfl, rfl⟩,
    ⟨_, M.hasR0 hA', hR⟩, ?_⟩
  -- each pressure gives an equilibrium
  have hE : ∀ J, 0 < J → (J = J₁ ∨ J = J₂ ∨ J = J₃) → ∃ S I R : ℝ → ℝ,
      (stepRates a₁ a₂ T ω L ε (c * w) w B q).IsEndemic S I R ∧
      ∀ a, (stepRates a₁ a₂ T ω L ε (c * w) w B q).force I a = J * steps a₁ a₂ L ε a := by
    intro J hJ0 hJ'
    obtain ⟨i, r, H, e⟩ := hJ J hJ'
    refine ⟨_, _, _, StepAges.pointwise (M.isEndemicAE hJ0 H e), fun a => ?_⟩
    rw [StepAges.force]
    congr 1
    refine Eq.trans ?_ e
    exact intervalIntegral.integral_congr fun σ _ => (mul_assoc _ _ _).symm
  obtain ⟨S₁, I₁, R₁, E₁, f₁⟩ := hE J₁ j1 (Or.inl rfl)
  obtain ⟨S₂, I₂, R₂, E₂, f₂⟩ := hE J₂ (j1.trans j2) (Or.inr (Or.inl rfl))
  obtain ⟨S₃, I₃, R₃, E₃, f₃⟩ := hE J₃ ((j1.trans j2).trans j3) (Or.inr (Or.inr rfl))
  refine ⟨S₁, I₁, R₁, S₂, I₂, R₂, S₃, I₃, R₃, E₁, E₂, E₃, fun a _ => ?_⟩
  have hs : 0 < steps a₁ a₂ L ε a := hε.trans_le (steps_mem hL hε1 a).1
  rw [f₁, f₂, f₃]
  exact ⟨mul_pos j1 hs, mul_lt_mul_of_pos_right j2 hs, mul_lt_mul_of_pos_right j3 hs⟩

/-- A larger factor makes the claim stronger. -/
theorem UniquenessClaimUpTo.anti {c d : ℝ} (hcd : c ≤ d) (h : UniquenessClaimUpTo d) :
    UniquenessClaimUpTo c := by
  intro P hV hS hc
  refine h P hV hS ?_
  obtain ⟨C, hC⟩ := hV.bounded
  filter_upwards [hc, ae_restrict_mem measurableSet_Ioo] with a ha hmem
  exact ha.trans (mul_le_mul_of_nonneg_right hcd (hC a hmem).2.2.1.1)

/-- **Both sides.** -/
theorem threshold : ThresholdTheorem := by
  refine fun c => ⟨fun hU => not_lt.1 fun hc => ?_, fun hc => UniquenessClaimUpTo.anti hc uniquenessClaimSlow⟩
  obtain ⟨P, hV, hS, -, hr, hR, S₁, I₁, R₁, S₂, I₂, R₂, S₃, I₃, R₃, e₁, e₂, -, hlt⟩ :=
    sharp c hc 1 one_pos 1 one_pos
  have h12 := (hU P hV hS (ae_of_all _ fun a => by rw [(hr a).1, (hr a).2]) hR _ _ _ _ _ _ e₁ e₂).2.1
  exact (hlt 0 ⟨le_rfl, hV.ω_pos⟩).2.1.ne (force_congr P hV.ω_pos.le h12 0)

end SIRS.AgeStructure
