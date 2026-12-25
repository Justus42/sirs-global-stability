module

public import SIRS.AgeStructure.LevelsWindow
public import SIRS.AgeStructure.Solution

@[expose] public section

/-!
# SIRS with age structure: two stable levels of infection

`two_levels` proves `TwoLevelsTheorem`, and `middle_level` proves `MiddleLevelTheorem`.

`follow` is the link between a solution and `Life`: if the level stays in a window from time `t₀` to `t`, and
the solution is close to the equilibrium at time `t₀`, then the shares at time `t` are close to those of lives
whose level is that of the solution after `t₀` and that of the equilibrium before.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.AgeStructure

/-- If the level is in the open window whenever it was in the closed one since `t₀`, it stays there. -/
theorem stays {J : ℝ → ℝ} {t₀ L U : ℝ} (hJ : ContinuousOn J (Ioi 0)) (h0 : 0 < t₀)
    (h : ∀ t ≥ t₀, (∀ s ∈ Ico t₀ t, J s ∈ Icc L U) → J t ∈ Ioo L U) : ∀ t ≥ t₀, J t ∈ Icc L U := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hJt⟩ := hcon
  set A := {s | t₀ ≤ s ∧ J s ∉ Icc L U} with hA
  have hAne : A.Nonempty := ⟨t, ht, hJt⟩
  have hbd : BddBelow A := ⟨t₀, fun s hs => hs.1⟩
  have h1 : t₀ ≤ sInf A := le_csInf hAne fun s hs => hs.1
  have h2 := h _ h1 fun s hs => by
    by_contra h3
    exact absurd (csInf_le hbd ⟨hs.1, h3⟩) (not_le.2 hs.2)
  have h3 := (hJ.continuousAt (Ioi_mem_nhds (h0.trans_le h1))).eventually (Ioo_mem_nhds h2.1 h2.2)
  obtain ⟨z, hz, hball⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨s, hsA, hs⟩ := exists_lt_of_csInf_lt hAne (show sInf A < sInf A + z by linarith)
  have h4 := csInf_le hbd hsA
  exact hsA.2 (Ioo_subset_Icc_self (hball (y := s)
    (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)))

/-- The recovery rate of the example. -/
noncomputable abbrev lg (B : ℝ) : ℝ → ℝ := cut (levelRates B) (levelRates B).γ

/-- The rate of loss of immunity of the example. -/
noncomputable abbrev lw (B : ℝ) : ℝ → ℝ := cut (levelRates B) (levelRates B).δ

/-- The level that would result if everybody were infected. -/
noncomputable def levelMax (B : ℝ) : ℝ := ∫ σ in (0 : ℝ)..70, levelWeight B σ

/-- A bound for all rates. -/
noncomputable def rateMax (B : ℝ) : ℝ := (400 + 1 / B) * max (levelMax B) 5

section

variable {B : ℝ} (hB : 0 < B)
include hB

theorem rateMax_ge : 2000 ≤ rateMax B ∧ 400 + 1 / B ≤ rateMax B := by
  have h1 : 0 < 1 / B := by positivity
  have h2 := le_max_right (levelMax B) 5
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 400 + 1 / B)
  rw [rateMax]
  constructor <;> linarith

/-- A level that is measurable and between `0` and `max (levelMax B) 5` gives a rate. -/
theorem level_rate {j : ℝ → ℝ} (hm : Measurable j) (h0 : ∀ t, 0 ≤ j t) (h1 : ∀ t, j t ≤ max (levelMax B) 5) :
    Rate (rateMax B) (fun t => j t * levelSuscept t) := by
  have hb := (levels_mix hB).setting.hb
  refine ⟨hm.mul hb.measurable, fun t => mul_nonneg (h0 t) (hb.nonneg t), fun t => ?_⟩
  rw [mul_comm, rateMax]
  exact mul_le_mul (hb.le t) (h1 t) (h0 t) ((hb.nonneg 0).trans (hb.le 0))

theorem rates_max : Rate (rateMax B) (lg B) ∧ Rate (rateMax B) (lw B) := by
  have S := levels_stages B
  have h := (rateMax_ge hB).1
  exact ⟨⟨S.hg.measurable, S.hg.nonneg, fun t => by linarith [S.hg.le t]⟩,
    ⟨S.hw.measurable, S.hw.nonneg, fun t => by linarith [S.hw.le t]⟩⟩

/-- A cohort under a constant level is a life. -/
theorem life_const {L U J : ℝ} (hJ : J ∈ Icc L U) (hL : 0 ≤ L) (hU : U ≤ 5) {i r : ℝ → ℝ}
    (H : Cohort (lg B) (lw B) (fun t => J * levelSuscept t) 70 i r) :
    Life (rateMax B) L U 70 (lg B) (lw B) (fun _ => J) i r where
  st := levels_stages B
  coh := H
  rate := level_rate hB measurable_const (fun _ => hL.trans hJ.1)
    fun _ => (hJ.2.trans hU).trans (le_max_right _ _)
  mem _ _ := hJ
  L0 := hL
  U5 := hU
  M8 := by linarith [(rateMax_ge hB).1]
  T70 := le_rfl

omit hB in
theorem Life.mono_age {M L U T a : ℝ} {g w j i r : ℝ → ℝ} (H : Life M L U T g w j i r)
    (ha : a ∈ Icc 0 T) : Life M L U a g w j i r :=
  ⟨H.st, H.coh.mono ha, H.rate, fun t ht => H.mem t ⟨ht.1, ht.2.trans_le ha.2⟩, H.L0, H.U5, H.M8,
    ha.2.trans H.T70⟩

/-! ### Equilibria -/

/-- The level as a function of a constant level. -/
theorem exists_level_map : ∃ I R : ℝ → ℝ → ℝ,
    (∀ J ∈ Icc (0 : ℝ) 5, Cohort (lg B) (lw B) (fun t => J * levelSuscept t) 70 (I J) (R J)) ∧
      ContinuousOn (fun J => ∫ σ in (0 : ℝ)..70, levelWeight B σ * I J σ) (Icc 0 5) := by
  have M := levels_mix hB
  obtain ⟨hg, hw⟩ := rates_max hB
  have hl : ∀ J ∈ Icc (0 : ℝ) 5, Rate (rateMax B) (fun t => J * levelSuscept t) := fun J hJ =>
    level_rate hB measurable_const (fun _ => hJ.1) fun _ => hJ.2.trans (le_max_right _ _)
  have hex : ∀ J, ∃ i r, J ∈ Icc (0 : ℝ) 5 → Cohort (lg B) (lw B) (fun t => J * levelSuscept t) 70 i r :=
    fun J => by
      by_cases hJ : J ∈ Icc (0 : ℝ) 5
      · obtain ⟨i, r, h1⟩ := exists_cohort (by norm_num : (0 : ℝ) ≤ 70) hg hw (hl J hJ); exact ⟨i, r, fun _ => h1⟩
      · exact ⟨0, 0, fun h => absurd h hJ⟩
  choose I R hI using hex
  refine ⟨I, R, hI, ?_⟩
  have hint : ∀ J ∈ Icc (0 : ℝ) 5, IntervalIntegrable (fun σ => levelWeight B σ * I J σ) volume 0 70 :=
    fun J hJ => M.setting.int_mul ((hI J hJ).dx.continuousOn (by norm_num))
  set K := sysBound (rateMax B) 70 * 400 with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (by norm_num)
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨K / 40 + 4 * K, by linarith⟩) fun J' hJ' J hJ => ?_).continuousOn
  have hc : ∀ t ∈ Icc (0 : ℝ) 70, |I J' t - I J t| ≤ K * |J' - J| := fun t ht => by
    have := ((hI J hJ).close (hI J' hJ') hg hw (hl J hJ) (hl J' hJ') (ε := 400 * |J' - J|)
      (mul_nonneg (by norm_num) (abs_nonneg _))
      (ae_of_all _ fun t _ => by
        rw [← sub_mul, abs_mul, abs_of_nonneg (M.setting.hb.nonneg t), mul_comm]
        exact mul_le_mul_of_nonneg_right (levelSuscept_mem t).2 (abs_nonneg _)) ht).1
    rw [hK, mul_assoc]; exact this
  have e : ∀ σ, levelWeight B σ * I J' σ - levelWeight B σ * I J σ = levelWeight B σ * (I J' σ - I J σ) :=
    fun σ => by ring
  have hi := (hint J' hJ').sub (hint J hJ)
  simp only [e] at hi
  have := weight_bounds hB hi (u := -(K * |J' - J|)) (u' := K * |J' - J|) (v := -(K * |J' - J|))
    (v' := K * |J' - J|) (fun t ht => abs_le.1 (hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    fun t ht => abs_le.1 (hc t ⟨by linarith [ht.1], ht.2.le⟩)
  rw [Real.dist_eq, Real.dist_eq, ← intervalIntegral.integral_sub (hint J' hJ') (hint J hJ)]
  simp only [e]
  change _ ≤ (K / 40 + 4 * K) * |J' - J|
  exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩

/-- A constant level in a window leads to a level strictly inside. -/
theorem hold_const {L U ε : ℝ} (W : Window L U ε) (hε : 0 ≤ ε) {J : ℝ} (hJ : J ∈ Icc L U) {i r : ℝ → ℝ}
    (H : Cohort (lg B) (lw B) (fun t => J * levelSuscept t) 70 i r) :
    ∫ σ in (0 : ℝ)..70, levelWeight B σ * i σ ∈ Ioo L U := by
  obtain ⟨u, u', v, v', h1, h2, h⟩ := W.hold
  obtain ⟨h4, h7⟩ := h (life_const hB hJ W.L_pos.le W.U5 H)
  have := weight_bounds hB ((levels_mix hB).setting.int_mul (H.dx.continuousOn (by norm_num)))
    (fun t ht => h4 t ht (by linarith [ht.2])) (fun t ht => h7 t ht ht.2.le)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- An equilibrium in each window, and one between them. -/
theorem exists_equilibrium :
    (∀ {L U ε : ℝ}, Window L U ε → 0 ≤ ε → ∃ J ∈ Ioo L U, ∃ i r,
      Cohort (lg B) (lw B) (fun t => J * levelSuscept t) 70 i r ∧
        ∫ σ in (0 : ℝ)..70, levelWeight B σ * i σ = J) ∧
    ∃ J ∈ Ioo (1 / 20 : ℝ) 3, ∃ i r, Cohort (lg B) (lw B) (fun t => J * levelSuscept t) 70 i r ∧
      ∫ σ in (0 : ℝ)..70, levelWeight B σ * i σ = J := by
  obtain ⟨I, R, hI, hc⟩ := exists_level_map hB
  have hc' := hc.sub continuousOn_id
  constructor
  · intro L U ε W hε
    have hL := W.L_pos
    have hU := W.U5
    have hLU := W.L_le
    have a1 := (hold_const hB W hε (left_mem_Icc.2 hLU) (hI L ⟨hL.le, hLU.trans hU⟩)).1
    have a2 := (hold_const hB W hε (right_mem_Icc.2 hLU) (hI U ⟨hL.le.trans hLU, hU⟩)).2
    obtain ⟨J, hJ, e⟩ := intermediate_value_Icc' hLU (hc'.mono (Icc_subset_Icc hL.le hU))
      (show (0 : ℝ) ∈ _ from ⟨sub_nonpos.2 a2.le, sub_nonneg.2 a1.le⟩)
    have hJ5 : J ∈ Icc (0 : ℝ) 5 := ⟨hL.le.trans hJ.1, hJ.2.trans hU⟩
    have e' : ∫ σ in (0 : ℝ)..70, levelWeight B σ * I J σ = J := sub_eq_zero.1 e
    have := hold_const hB W hε hJ (hI J hJ5)
    rw [e'] at this
    exact ⟨J, this, I J, R J, hI J hJ5, e'⟩
  · have a1 := (hold_const hB low_window (by norm_num) (right_mem_Icc.2 low_window.L_le)
      (hI _ ⟨by norm_num, by norm_num⟩)).2
    have a2 := (hold_const hB high_window (by norm_num) (left_mem_Icc.2 high_window.L_le)
      (hI _ ⟨by norm_num, by norm_num⟩)).1
    obtain ⟨J, hJ, e⟩ := intermediate_value_Icc (by norm_num : (1 / 20 : ℝ) ≤ 3)
      (hc'.mono (Icc_subset_Icc (by norm_num) (by norm_num)))
      (show (0 : ℝ) ∈ _ from ⟨sub_nonpos.2 a1.le, sub_nonneg.2 a2.le⟩)
    have e' : ∫ σ in (0 : ℝ)..70, levelWeight B σ * I J σ = J := sub_eq_zero.1 e
    refine ⟨J, ⟨lt_of_le_of_ne hJ.1 fun h => ?_, lt_of_le_of_ne hJ.2 fun h => ?_⟩, I J, R J,
      hI J ⟨by linarith [hJ.1], by linarith [hJ.2]⟩, e'⟩
    · rw [h] at a1; exact a1.ne e'
    · rw [← h] at a2; exact a2.ne' e'

/-! ### A solution in a window -/

/-- The lives behind a solution whose level is in the window from `t₀` until `t`. -/
theorem follow {L U J₀ : ℝ} (hL : 0 < L) (hU : U ≤ 5) (hJ₀ : J₀ ∈ Icc L U) {i₀ r₀ : ℝ → ℝ}
    (H₀ : Cohort (lg B) (lw B) (fun t => J₀ * levelSuscept t) 70 i₀ r₀) {S I R : ℝ → ℝ → ℝ}
    (E : (levelRates B).IsSolutionAE S I R) {t₀ t ε : ℝ} (h0 : 0 < t₀) (ht : t₀ ≤ t)
    (hJ : ∀ s ∈ Ico t₀ t, level B (I s) ∈ Icc L U) (hε : 0 ≤ ε)
    (hnear : t < t₀ + 70 → ∀ a ∈ Ico (0 : ℝ) 70, |share (levelRates B) I t₀ a - i₀ a| ≤ ε ∧
      |share (levelRates B) R t₀ a - r₀ a| ≤ ε ∧
      |(1 - share (levelRates B) I t₀ a - share (levelRates B) R t₀ a) - (1 - i₀ a - r₀ a)| ≤ ε)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 70) :
    ∃ j i r, Life (rateMax B) L U a (lg B) (lw B) j i r ∧ |share (levelRates B) I t a - i a| ≤ ε ∧
      |share (levelRates B) R t a - r a| ≤ ε ∧
      ∀ τ ∈ Ioo 0 a, j τ = J₀ ∨ ∃ s ∈ Ico t₀ t, j τ = level B (I s) := by
  have M := levels_mix hB
  have F := M.flow E
  have hF : ∀ s, (fun s => ∫ σ in (0 : ℝ)..(levelRates B).ω, levelInfect B σ * I s σ) s = level B (I s) :=
    fun _ => rfl
  have hcont : ContinuousOn (fun s => level B (I s)) (Ioi 0) := F.continuousOn
  have hle : ∀ s > 0, level B (I s) ≤ levelMax B := F.J_le
  have hge : ∀ s > 0, 0 ≤ level B (I s) := F.J_nonneg
  obtain ⟨hg, hw⟩ := rates_max hB
  -- the level of the solution after `t₀`, and that of the equilibrium before
  let jj : ℝ → ℝ := fun s => if s < t₀ then J₀ else level B (I (max s t₀))
  have hjm : Measurable jj := by
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    have : Continuous fun s => level B (I (max s t₀)) :=
      hcont.comp_continuous (by fun_prop) fun s => h0.trans_le (le_max_right _ _)
    exact this.measurable
  have hj0 : ∀ s, 0 ≤ jj s := fun s => by
    simp only [jj]; split_ifs
    · exact hL.le.trans hJ₀.1
    · exact hge _ (h0.trans_le (le_max_right _ _))
  have hj1 : ∀ s, jj s ≤ max (levelMax B) 5 := fun s => by
    simp only [jj]; split_ifs
    · exact (hJ₀.2.trans hU).trans (le_max_right _ _)
    · exact (hle _ (h0.trans_le (le_max_right _ _))).trans (le_max_left _ _)
  have hjl : ∀ s, t₀ ≤ s → jj s = level B (I s) := fun s hs => by
    simp only [jj]; rw [ite_eq_right hs.not_gt, max_eq_left hs]
  have hje : ∀ s, s < t₀ → jj s = J₀ := fun s hs => by simp only [jj]; rw [ite_eq_left hs]
  have hrate : Rate (rateMax B) (fun τ => jj (t - a + τ) * levelSuscept τ) :=
    level_rate hB (hjm.comp (measurable_const.add measurable_id)) (fun _ => hj0 _) fun _ => hj1 _
  have hcase : ∀ τ ∈ Ioo 0 a, jj (t - a + τ) = J₀ ∨ ∃ s ∈ Ico t₀ t, jj (t - a + τ) = level B (I s) :=
    fun τ hτ => by
      rcases lt_or_ge (t - a + τ) t₀ with h | h
      · exact Or.inl (hje _ h)
      · exact Or.inr ⟨_, ⟨h, by linarith [hτ.2]⟩, hjl _ h⟩
  have hlife : ∀ {i r : ℝ → ℝ}, Cohort (lg B) (lw B) (fun τ => jj (t - a + τ) * levelSuscept τ) a i r →
      Life (rateMax B) L U a (lg B) (lw B) (fun τ => jj (t - a + τ)) i r := fun hc =>
    { st := levels_stages B
      coh := hc
      rate := hrate
      mem := fun τ hτ => by
        rcases hcase τ hτ with h | ⟨s, hs, h⟩
        · rw [h]; exact hJ₀
        · rw [h]; exact hJ s hs
      L0 := hL.le
      U5 := hU
      M8 := by linarith [(rateMax_ge hB).1]
      T70 := ha.2.le }
  rcases lt_or_ge t₀ (t - a) with hborn | hborn
  · -- born after `t₀`
    have hc := (F.cohort a ha t (by linarith)).congr_pressure
      (l' := fun τ => jj (t - a + τ) * levelSuscept τ) fun τ hτ => by
        simp only [hjl _ (by linarith [hτ.1] : t₀ ≤ t - a + τ)]; rfl
    refine ⟨_, _, _, hlife hc, ?_, ?_, hcase⟩ <;> simp only [sub_add_cancel, sub_self, abs_zero] <;> exact hε
  · -- alive at `t₀`, then of age `a₀`
    obtain ⟨i, r, hc⟩ := exists_cohort ha.1.le hg hw hrate
    refine ⟨_, i, r, hlife hc, ?_⟩
    set a₀ := t₀ - (t - a) with ha₀
    have h1 : 0 ≤ a₀ := by linarith
    have h2 : a₀ ≤ a := by linarith
    have hn := hnear (by linarith [ha.2]) a₀ ⟨h1, by linarith [ha.2]⟩
    obtain ⟨e1, e2⟩ := (hc.mono ⟨h1, h2⟩).unique (H₀.mono ⟨h1, by linarith [ha.2]⟩) hg hw
      hrate (life_const hB hJ₀ hL.le hU H₀).rate (ae_of_all _ fun τ hτ => by
        simp only [hje _ (by linarith [hτ.2] : t - a + τ < t₀)]) (⟨h1, le_rfl⟩ : a₀ ∈ Icc 0 a₀)
    obtain ⟨d1, d2⟩ := M.share_deriv E (c := t - a) h1 h2 ha.2 (by linarith)
    have D1 : Chain (lg B) (lw B) (fun τ => jj (t - a + τ) * levelSuscept τ) (fun _ => 0) a₀ a
        (fun x => 1 - share (levelRates B) I (t - a + x) x - share (levelRates B) R (t - a + x) x)
        (fun x => share (levelRates B) I (t - a + x) x) (fun x => share (levelRates B) R (t - a + x) x) := by
      have hj : ∀ τ ∈ Ioo a₀ a, ∫ σ in (0 : ℝ)..(levelRates B).ω, levelInfect B σ * I (t - a + τ) σ
          = jj (t - a + τ) := fun τ hτ => (hjl _ (by linarith [hτ.1])).symm
      refine ⟨(((AEDeriv.const 1 a₀ a).sub d1).sub d2).congr' (ae_of_all _ fun τ hτ => ?_),
        d1.congr' (ae_of_all _ fun τ hτ => ?_), d2⟩
      · simp only [hj τ hτ]; ring
      · simp only [hj τ hτ]; ring
    have D := (hc.chain.mono h1 h2 le_rfl).sub D1
    have D' := D.congr_flow (ψ := fun _ => 0) fun τ _ => by ring
    have ht₀ : t - a + a₀ = t₀ := by rw [ha₀]; ring
    have := D'.abs_le h2 (ε := ε) hg hw (fun τ _ => ⟨hrate.nonneg τ, hrate.le τ⟩) (by ring)
      (by simp only [ht₀, ← e1, ← e2]; exact hn.2.2) (by simp only [ht₀, ← e1]; exact hn.1)
      (by simp only [ht₀, ← e2]; exact hn.2.1)
    simp only [sub_add_cancel] at this
    exact ⟨this.2.1, this.2.2, hcase⟩

/-- What `follow` says about the level at time `t`: it is strictly inside the window, and its distance `d` from the
equilibrium is halved, up to the initial error of the shares; the shares are close to the equilibrium too. -/
theorem follow_level {L U ε : ℝ} (W : Window L U ε) {J₀ : ℝ} (hJ₀ : J₀ ∈ Icc L U) {i₀ r₀ : ℝ → ℝ}
    (H₀ : Cohort (lg B) (lw B) (fun t => J₀ * levelSuscept t) 70 i₀ r₀)
    (e₀ : ∫ σ in (0 : ℝ)..70, levelWeight B σ * i₀ σ = J₀) {S I R : ℝ → ℝ → ℝ}
    (E : (levelRates B).IsSolutionAE S I R) {t₀ t ε' : ℝ} (h0 : 0 < t₀) (ht : t₀ ≤ t)
    (hJ : ∀ s ∈ Ico t₀ t, level B (I s) ∈ Icc L U) (hε : 0 ≤ ε')
    (hnear : t < t₀ + 70 → ∀ a ∈ Ico (0 : ℝ) 70, |share (levelRates B) I t₀ a - i₀ a| ≤ ε' ∧
      |share (levelRates B) R t₀ a - r₀ a| ≤ ε' ∧
      |(1 - share (levelRates B) I t₀ a - share (levelRates B) R t₀ a) - (1 - i₀ a - r₀ a)| ≤ ε') :
    (ε' ≤ ε → level B (I t) ∈ Ioo L U) ∧
    ∀ d, 0 ≤ d → (∀ s ∈ Ico t₀ t, |level B (I s) - J₀| ≤ d) →
      |level B (I t) - J₀| ≤ 161 / 40 * ε' + d / 2 ∧ ∀ a ∈ Ioo (0 : ℝ) 70,
        |share (levelRates B) I t a - i₀ a| ≤ ε' + sysBound (rateMax B) 70 * (400 * d) ∧
        |share (levelRates B) R t a - r₀ a| ≤ ε' + sysBound (rateMax B) 70 * (400 * d) := by
  have M := levels_mix hB
  have F := M.flow E
  have ht0 := h0.trans_le ht
  have hint : IntervalIntegrable (fun σ => levelWeight B σ * share (levelRates B) I t σ) volume 0 70 :=
    F.integrable t ht0
  have hlev : ∫ σ in (0 : ℝ)..70, levelWeight B σ * share (levelRates B) I t σ = level B (I t) :=
    F.pressure t ht0
  have fol := fun {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 70) => follow hB W.L_pos W.U5 hJ₀ H₀ E h0 ht hJ hε hnear ha
  have L₀ := life_const hB hJ₀ W.L_pos.le W.U5 H₀
  constructor
  · intro hεε
    obtain ⟨u, u', v, v', h1, h2, h⟩ := W.hold
    have := weight_bounds hB hint (u := u - ε) (u' := u' + ε) (v := v - ε) (v' := v' + ε)
      (fun a ha => by
        obtain ⟨j, i, r, Lf, c1, -, -⟩ := fol (a := a) ⟨by linarith [ha.1], by linarith [ha.2]⟩
        have h3 := (h Lf).1 a ha le_rfl
        have h4 := abs_le.1 c1
        exact ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩)
      (fun a ha => by
        obtain ⟨j, i, r, Lf, c1, -, -⟩ := fol (a := a) ⟨by linarith [ha.1], by linarith [ha.2]⟩
        have h3 := (h Lf).2 a ha le_rfl
        have h4 := abs_le.1 c1
        exact ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩)
    rw [hlev] at this
    exact ⟨h1.trans_le this.1, this.2.trans_lt h2⟩
  · intro d hd hJd
    have dj : ∀ {a : ℝ} {j : ℝ → ℝ}, (∀ τ ∈ Ioo 0 a, j τ = J₀ ∨ ∃ s ∈ Ico t₀ t, j τ = level B (I s)) →
        ∀ τ ∈ Ioo 0 a, |j τ - J₀| ≤ d := fun h τ hτ => by
      rcases h τ hτ with h | ⟨s, hs, h⟩
      · rw [h, sub_self, abs_zero]; exact hd
      · rw [h]; exact hJd s hs
    constructor
    · obtain ⟨c, c', hcc, h⟩ := W.contract
      have hi₀ : IntervalIntegrable (fun σ => levelWeight B σ * i₀ σ) volume 0 70 :=
        M.setting.int_mul (H₀.dx.continuousOn (by norm_num))
      have hi : IntervalIntegrable (fun σ => levelWeight B σ * (share (levelRates B) I t σ - i₀ σ))
          volume 0 70 := (hint.sub hi₀).congr fun σ _ => by
        simp only [levelWeight]; ring
      have e : level B (I t) - J₀ = ∫ σ in (0 : ℝ)..70, levelWeight B σ * (share (levelRates B) I t σ - i₀ σ) := by
        rw [← hlev]
        nth_rewrite 1 [← e₀]
        rw [← intervalIntegral.integral_sub hint hi₀]
        congr 1; funext σ; ring
      have := weight_bounds hB hi (u := -(ε' + c * d)) (u' := ε' + c * d) (v := -(ε' + c' * d))
        (v' := ε' + c' * d)
        (fun a ha => by
          have ha' : a ∈ Ioo (0 : ℝ) 70 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
          obtain ⟨j, i, r, Lf, c1, -, c3⟩ := fol ha'
          have h3 := (h (L₀.mono_age ⟨ha'.1.le, ha'.2.le⟩) Lf hd (dj c3)).1 a ha le_rfl
          exact abs_le.1 (by linarith [abs_sub_le (share (levelRates B) I t a) (i a) (i₀ a)]))
        (fun a ha => by
          have ha' : a ∈ Ioo (0 : ℝ) 70 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
          obtain ⟨j, i, r, Lf, c1, -, c3⟩ := fol ha'
          have h3 := (h (L₀.mono_age ⟨ha'.1.le, ha'.2.le⟩) Lf hd (dj c3)).2 a ha le_rfl
          exact abs_le.1 (by linarith [abs_sub_le (share (levelRates B) I t a) (i a) (i₀ a)]))
      rw [← e] at this
      have h5 := mul_le_mul_of_nonneg_right hcc hd
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    · intro a ha
      obtain ⟨j, i, r, Lf, c1, c2, c3⟩ := fol ha
      obtain ⟨hg, hw⟩ := rates_max hB
      obtain ⟨q1, q2⟩ := (H₀.mono ⟨ha.1.le, ha.2.le⟩).close Lf.coh hg hw L₀.rate Lf.rate
        (ε := 400 * d) (by positivity) (ae_of_all _ fun τ hτ => by
          rw [← sub_mul, abs_mul, abs_of_nonneg (M.setting.hb.nonneg τ), mul_comm]
          exact mul_le_mul (levelSuscept_mem τ).2 (dj c3 τ hτ) (abs_nonneg _) (by norm_num))
        (⟨ha.1.le, le_rfl⟩ : a ∈ Icc 0 a)
      have q3 := mul_le_mul_of_nonneg_right
        (sysBound_mono (C := rateMax B) (by linarith [(rateMax_ge hB).1]) ha.1.le ha.2.le)
        (by positivity : 0 ≤ 400 * d)
      exact ⟨by linarith [abs_sub_le (share (levelRates B) I t a) (i a) (i₀ a)],
        by linarith [abs_sub_le (share (levelRates B) R t a) (r a) (r₀ a)]⟩

/-! ### Densities and shares -/

/-- Densities near those of the shares `i₀`, `r₀` have shares near `i₀`, `r₀`. -/
theorem near_shares {i₀ r₀ : ℝ → ℝ} {S I R : ℝ → ℝ → ℝ} (E : (levelRates B).IsSolutionAE S I R) {t ε : ℝ}
    (ht : 0 < t) (h : (levelRates B).Near ε (S t) (I t) (R t)
      (fun a => (levelRates B).pop a * (1 - i₀ a - r₀ a)) (fun a => (levelRates B).pop a * i₀ a)
      (fun a => (levelRates B).pop a * r₀ a)) :
    ∀ a ∈ Ico (0 : ℝ) 70, |share (levelRates B) I t a - i₀ a| ≤ ε ∧
      |share (levelRates B) R t a - r₀ a| ≤ ε ∧
      |(1 - share (levelRates B) I t a - share (levelRates B) R t a) - (1 - i₀ a - r₀ a)| ≤ ε := by
  intro a ha
  have M := levels_mix hB
  have ha' : a ∈ Icc 0 (levelRates B).ω := ⟨ha.1, ha.2.le⟩
  have hp : 0 < (levelRates B).pop a := pop_pos (levels_valid hB) ha.2
  obtain ⟨h1, h2, h3⟩ := h a ha'
  have key : ∀ x y : ℝ, |(levelRates B).pop a * x - (levelRates B).pop a * y| ≤ ε * (levelRates B).pop a →
      |x - y| ≤ ε := fun x y hxy => by
    rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm] at hxy
    exact le_of_mul_le_mul_right hxy hp
  have eI := M.pop_share I t ha.2
  have eR := M.pop_share R t ha.2
  have eS : (levelRates B).pop a * (1 - share (levelRates B) I t a - share (levelRates B) R t a) = S t a := by
    have := E.total t ht a ha'
    rw [mul_sub, mul_sub, eI, eR]; linarith
  exact ⟨key _ _ (by rw [eI]; exact h2), key _ _ (by rw [eR]; exact h3), key _ _ (by rw [eS]; exact h1)⟩

/-- Shares near `i₀`, `r₀` have densities near those of `i₀`, `r₀`. -/
theorem near_of_shares {i₀ r₀ : ℝ → ℝ} {S I R : ℝ → ℝ → ℝ} (E : (levelRates B).IsSolutionAE S I R) {t η : ℝ}
    (ht : 0 < t) (hη : 0 ≤ η) (hi : i₀ 0 = 0) (hr : r₀ 0 = 0)
    (h : ∀ a ∈ Ioo (0 : ℝ) 70, |share (levelRates B) I t a - i₀ a| ≤ η / 2 ∧
      |share (levelRates B) R t a - r₀ a| ≤ η / 2) :
    (levelRates B).Near η (S t) (I t) (R t)
      (fun a => (levelRates B).pop a * (1 - i₀ a - r₀ a)) (fun a => (levelRates B).pop a * i₀ a)
      (fun a => (levelRates B).pop a * r₀ a) := by
  intro a ha
  have M := levels_mix hB
  have hp := pop_nonneg (levels_valid hB) a
  have tot := E.total t ht a ha
  have hηp := mul_nonneg hη hp
  -- it suffices to bound the infected and the immune
  suffices hs : |I t a - (levelRates B).pop a * i₀ a| ≤ η / 2 * (levelRates B).pop a ∧
      |R t a - (levelRates B).pop a * r₀ a| ≤ η / 2 * (levelRates B).pop a by
    obtain ⟨b1, b2⟩ := abs_le.1 hs.1
    obtain ⟨b3, b4⟩ := abs_le.1 hs.2
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  rcases ha.1.eq_or_lt with h1 | h1
  · obtain ⟨n1, n2⟩ := E.newborn t ht
    rw [← h1] at hηp ⊢
    rw [n1, n2, hi, hr, mul_zero, sub_zero, abs_zero]
    constructor <;> linarith
  rcases ha.2.lt_or_eq with h3 | h3
  · obtain ⟨c1, c2⟩ := h a ⟨h1, h3⟩
    rw [← M.pop_share I t h3, ← M.pop_share R t h3, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hp,
      mul_comm (η / 2)]
    exact ⟨mul_le_mul_of_nonneg_left c1 hp, mul_le_mul_of_nonneg_left c2 hp⟩
  · obtain ⟨n1, n2, n3⟩ := E.nonneg t ht a ha
    have k3 : (levelRates B).pop a = 0 := by rw [h3, pop_end]
    rw [k3] at tot ⊢
    rw [show I t a = 0 by linarith, show R t a = 0 by linarith]
    simp

/-- Everything about one window. -/
theorem window_main {L U ε : ℝ} (W : Window L U ε) (hε : 0 < ε) :
    ∃ S₀ I₀ R₀ : ℝ → ℝ, (levelRates B).IsEndemicAE S₀ I₀ R₀ ∧ level B I₀ ∈ Ioo L U ∧
      (levelRates B).IsStable S₀ I₀ R₀ ∧ (levelRates B).AttractsNear ε S₀ I₀ R₀ ∧
      AttractsLevel B L U S₀ I₀ R₀ := by
  have M := levels_mix hB
  obtain ⟨J₀, hJ₀, i₀, r₀, H₀, e₀⟩ := (exists_equilibrium hB).1 W hε.le
  have hJc := Ioo_subset_Icc_self hJ₀
  set K := sysBound (rateMax B) 70 with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hlevel : level B (fun a => (levelRates B).pop a * i₀ a) = J₀ := by
    rw [← e₀, level]; congr 1; funext σ; rw [levelWeight]; ring
  -- once in the window for good, the solution settles
  have settle : ∀ S I R : ℝ → ℝ → ℝ, (levelRates B).IsSolutionAE S I R → ∀ t₀ > 0,
      (∀ t ≥ t₀, level B (I t) ∈ Icc L U) → (levelRates B).TendsTo S I R
        (fun a => (levelRates B).pop a * (1 - i₀ a - r₀ a)) (fun a => (levelRates B).pop a * i₀ a)
        (fun a => (levelRates B).pop a * r₀ a) := by
    intro S I R E t₀ h0 hin
    have step := fun (t : ℝ) (ht : t₀ + 70 ≤ t) => (follow_level hB W hJc H₀ e₀ E (t₀ := t - 70) (t := t)
      (ε' := 0) (by linarith) (by linarith) (fun s hs => hin s (by linarith [hs.1])) le_rfl
      (fun h => absurd h (by linarith))).2
    have hpow : ∀ n : ℕ, ∀ t ≥ t₀ + n * 70, |level B (I t) - J₀| ≤ 5 / 2 ^ n := by
      intro n
      induction n with
      | zero =>
        intro t ht
        have h1 := hin t (by simpa using ht)
        have := W.L_pos
        have := W.U5
        rw [pow_zero, div_one, abs_le]
        constructor <;> linarith [h1.1, h1.2, hJc.1, hJc.2]
      | succ n ih =>
        intro t ht
        push_cast at ht
        have hn : (0 : ℝ) ≤ n * 70 := by positivity
        have := (step t (by linarith) (5 / 2 ^ n) (by positivity) fun s hs => ih s (by linarith [hs.1])).1
        rw [pow_succ]
        refine this.trans (le_of_eq ?_)
        field_simp; ring
    have hnear : ∀ η > 0, ∃ t₂ > 0, ∀ t ≥ t₂, (levelRates B).Near η (S t) (I t) (R t)
        (fun a => (levelRates B).pop a * (1 - i₀ a - r₀ a)) (fun a => (levelRates B).pop a * i₀ a)
        (fun a => (levelRates B).pop a * r₀ a) := by
      intro η hη
      obtain ⟨n, hn⟩ := exists_nat_gt (K * (400 * 5) / (η / 2))
      have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
      have hn0 : (0 : ℝ) ≤ n * 70 := by positivity
      have hsmall : K * (400 * (5 / 2 ^ n)) ≤ η / 2 := by
        have h1 := (div_lt_iff₀ (by positivity)).1 (hn.trans_le hn2)
        rw [show K * (400 * (5 / 2 ^ n)) = K * (400 * 5) / 2 ^ n by ring, div_le_iff₀ (by positivity)]
        linarith
      refine ⟨t₀ + n * 70 + 70, by linarith, fun t ht => ?_⟩
      refine near_of_shares hB E (by linarith) hη.le H₀.x_zero H₀.y_zero fun a ha => ?_
      have := (step t (by linarith) (5 / 2 ^ n) (by positivity) fun s hs => hpow n s (by linarith [hs.1])).2 a ha
      rw [zero_add] at this
      exact ⟨this.1.trans hsmall, this.2.trans hsmall⟩
    have hBp : ∀ a ∈ Icc 0 (levelRates B).ω, (levelRates B).pop a ≤ B := fun a ha => pop_le (levels_valid hB) ha
    refine ⟨?_, ?_, ?_⟩ <;> rw [Metric.tendstoUniformlyOn_iff] <;> intro η hη <;>
      obtain ⟨t₂, -, h2⟩ := hnear (η / (2 * B)) (by positivity) <;>
      filter_upwards [eventually_ge_atTop t₂] with t ht a ha <;>
      have h3 := h2 t ht a ha <;>
      have h4 := mul_le_mul_of_nonneg_left (hBp a ha) (by positivity : 0 ≤ η / (2 * B)) <;>
      have h5 : η / (2 * B) * B < η := by
        rw [show η / (2 * B) * B = η / 2 by field_simp]; linarith
    · rw [dist_comm, Real.dist_eq]; exact (h3.1.trans h4).trans_lt h5
    · rw [dist_comm, Real.dist_eq]; exact (h3.2.1.trans h4).trans_lt h5
    · rw [dist_comm, Real.dist_eq]; exact (h3.2.2.trans h4).trans_lt h5
  -- a solution that starts near the equilibrium stays in the window
  have trap : ∀ S I R : ℝ → ℝ → ℝ, (levelRates B).IsSolutionAE S I R → ∀ t₀ > 0,
      (levelRates B).Near ε (S t₀) (I t₀) (R t₀)
        (fun a => (levelRates B).pop a * (1 - i₀ a - r₀ a)) (fun a => (levelRates B).pop a * i₀ a)
        (fun a => (levelRates B).pop a * r₀ a) → ∀ t ≥ t₀, level B (I t) ∈ Icc L U := by
    intro S I R E t₀ h0 hN
    exact stays (M.flow E).continuousOn h0 fun t ht hin =>
      (follow_level hB W hJc H₀ e₀ E h0 ht hin hε.le fun _ => near_shares hB E h0 hN).1 le_rfl
  refine ⟨_, _, _, M.isEndemicAE (W.L_pos.trans hJ₀.1) H₀ e₀, by rw [hlevel]; exact hJ₀, ?_, ?_, ?_⟩
  · -- stability
    intro η hη
    set ε' := min ε (η / 2 / (1 + K * (400 * 13))) with hε'
    have hD : 0 < 1 + K * (400 * 13) := by positivity
    have hε0 : 0 < ε' := lt_min hε (by positivity)
    refine ⟨ε', hε0, fun S I R E t₀ h0 hN t ht => ?_⟩
    have hN' : (levelRates B).Near ε (S t₀) (I t₀) (R t₀) _ _ _ := fun a ha => by
      have h1 := hN a ha
      have h2 := mul_le_mul_of_nonneg_right (min_le_left ε (η / 2 / (1 + K * (400 * 13))))
        (pop_nonneg (levels_valid hB) a)
      exact ⟨h1.1.trans h2, h1.2.1.trans h2, h1.2.2.trans h2⟩
    have hin := trap S I R E t₀ h0 hN'
    have fl := fun (t : ℝ) (ht : t₀ ≤ t) => (follow_level hB W hJc H₀ e₀ E h0 ht
      (fun s hs => hin s hs.1) hε0.le fun _ => near_shares hB E h0 hN).2 (13 * ε') (by positivity)
    have hclose : ∀ t ≥ t₀, level B (I t) ∈ Icc (J₀ - 13 * ε') (J₀ + 13 * ε') :=
      stays (M.flow E).continuousOn h0 fun t ht hs => by
        have := abs_le.1 (fl t ht fun s hs' => by
          have := hs s hs'
          exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩).1
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    refine near_of_shares hB E (h0.trans_le ht) hη.le H₀.x_zero H₀.y_zero fun a ha => ?_
    have := (fl t ht fun s hs' => by
      have := hclose s hs'.1
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩).2 a ha
    have h5 : ε' + K * (400 * (13 * ε')) ≤ η / 2 := by
      have := (le_div_iff₀ hD).1 (min_le_right ε (η / 2 / (1 + K * (400 * 13))))
      calc _ = ε' * (1 + K * (400 * 13)) := by ring
        _ ≤ _ := this
    exact ⟨this.1.trans h5, this.2.trans h5⟩
  · rintro S I R E ⟨t₀, h0, hN⟩
    exact settle S I R E t₀ h0 (trap S I R E t₀ h0 hN)
  · rintro S I R E ⟨t₀, h0, hin⟩
    refine settle S I R E (t₀ + 70) (by linarith) (stays (M.flow E).continuousOn (by linarith) fun t ht hs => ?_)
    refine (follow_level hB W hJc H₀ e₀ E (t₀ := t - 70) (t := t) (ε' := 0) (by linarith) (by linarith)
      (fun s hs' => ?_) le_rfl (fun h => absurd h (by linarith))).1 hε.le
    rcases lt_or_ge s (t₀ + 70) with h | h
    · exact hin s ⟨by linarith [hs'.1], h.le⟩
    · exact hs s ⟨h, hs'.2⟩

end

theorem two_levels : TwoLevelsTheorem := by
  intro B hB
  obtain ⟨S₁, I₁, R₁, h₁⟩ := window_main hB low_window (by norm_num)
  obtain ⟨S₂, I₂, R₂, h₂⟩ := window_main hB high_window (by norm_num)
  exact ⟨levels_valid hB, levels_separable hB, levels_R0 hB, S₁, I₁, R₁, S₂, I₂, R₂, h₁, h₂⟩

theorem middle_level : MiddleLevelTheorem := by
  intro B hB
  obtain ⟨J, hJ, i, r, H, e⟩ := (exists_equilibrium hB).2
  refine ⟨_, _, _, (levels_mix hB).isEndemicAE (lt_trans (by norm_num) hJ.1) H e, ?_⟩
  have : level B (fun a => (levelRates B).pop a * i a) = J := by
    rw [← e, level]; congr 1; funext σ; rw [levelWeight]; ring
  rw [this]; exact hJ

end SIRS.AgeStructure
