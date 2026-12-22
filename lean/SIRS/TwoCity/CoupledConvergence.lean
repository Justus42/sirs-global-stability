module

public import SIRS.TwoCity.CoupledExamples
public import SIRS.Dynamics.ClassicalV

@[expose] public section

/-!
# Coupled function: every solution converges to the endemic equilibrium

* `tendsto_of_coupledStrictlyDecreasing`: from "the coupled `V` strictly decreases" to convergence,
  for any number of cities.
* `TwoCity.globallyStable_of_condB0`, `TwoCity.globallyStable_of_condB`: two cities under the
  conditions of `CoupledTheorem.lean`.
* `TwoCity.globallyStable_of_rankOne`: rank one and equal recovery rates, a condition on the rates
  only. This case is **known** (Gatti and Como, arXiv:2604.21065, Prop. 2).

The coupled `V` only makes sense where `h > 0`: Lean's `Real.log 0 = 0` gives it a finite value at
`y = 0`, where the true `V` is infinite. All arguments therefore stay in the set `SomeInfected`.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-- The states on which the coupled `V` makes sense: admissible, infection in at least one city. -/
def SomeInfected (ι : Type*) : Set (State ι) := {s | s.Admissible ∧ s.y ≠ 0}

theorem CoupledWeights.h_pos_of_mem {w : CoupledWeights ι} (hw : w.Pos) {s : State ι}
    (hs : s ∈ SomeInfected ι) : 0 < w.h s :=
  CoupledWeights.h_pos hw.p_pos hs.1.y_nonneg hs.2

theorem CoupledWeights.continuous_h (w : CoupledWeights ι) : Continuous w.h :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (State.continuous_y i)

theorem continuousOn_coupledV {w : CoupledWeights ι} (hw : w.Pos) (he : 0 < w.h e) :
    ContinuousOn (coupledV w e) (SomeInfected ι) := by
  have hh := w.continuous_h.continuousOn (s := SomeInfected ι)
  have hlog : ContinuousOn (fun s : State ι => Real.log (w.h s / w.h e)) (SomeInfected ι) :=
    (hh.div_const _).log fun s hs => (div_pos (CoupledWeights.h_pos_of_mem hw hs) he).ne'
  refine ContinuousOn.add (continuousOn_finsetSum _ fun i _ => ?_)
    ((hh.sub continuousOn_const).sub (continuousOn_const.mul hlog))
  exact ((continuous_const.mul (((State.continuous_x i).sub continuous_const).pow 2)).add
    (continuous_const.mul (((State.continuous_z i).sub continuous_const).pow 2))).continuousOn

theorem continuousOn_coupledVdot (P : Params ι) {w : CoupledWeights ι} (hw : w.Pos) (e : State ι) :
    ContinuousOn (coupledVdot P w e) (SomeInfected ι) := by
  have hf := P.contDiff_field.continuous
  have hdy : ∀ i, Continuous fun s => P.dy s i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp hf)
  have hdz : ∀ i, Continuous fun s => P.dz s i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp hf)
  refine ContinuousOn.add (continuous_finsetSum _ fun i _ => ?_).continuousOn
    ((continuousOn_const.sub (continuousOn_const.div w.continuous_h.continuousOn fun s hs =>
      (CoupledWeights.h_pos_of_mem hw hs).ne')).mul
      (continuous_finsetSum _ fun i _ => continuous_const.mul (hdy i)).continuousOn)
  exact ((continuous_const.mul ((State.continuous_x i).sub continuous_const)).mul
    ((hdy i).add (hdz i)).neg).add
    ((continuous_const.mul ((State.continuous_z i).sub continuous_const)).mul (hdz i))

/-- A bound on the coupled `V` keeps the weighted infection `h` away from zero. -/
theorem exists_lower_bound_h {w : CoupledWeights ι} (hw : w.Pos) (he : 0 < w.h e) (c : ℝ) :
    ∃ ε > 0, ∀ s : State ι, 0 < w.h s → coupledV w e s ≤ c → ε ≤ w.h s := by
  refine ⟨w.h e * Real.exp (-(c / w.h e + 1)), mul_pos he (Real.exp_pos _), fun s hs hV => ?_⟩
  have h1 := (coupledV_ge hw e hs).trans hV
  have h2 : Real.log (w.h e / w.h s) ≤ c / w.h e + 1 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ he]
    linarith
  have h3 : -(c / w.h e + 1) ≤ Real.log (w.h s / w.h e) := by
    rw [← inv_div, Real.log_inv] at h2
    linarith
  have h4 := (Real.le_log_iff_exp_le (div_pos hs he)).1 h3
  rw [le_div_iff₀ he] at h4
  linarith

/-- **From "the coupled `V` strictly decreases" to convergence**, for any number of cities. The
start may have a single infected city. -/
theorem tendsto_of_coupledStrictlyDecreasing (hP : P.Valid) (he : P.IsEndemic e)
    {w : CoupledWeights ι} (hw : w.Pos) (hV : CoupledStrictlyDecreasing P w e)
    {u : ℝ → State ι} (hu : P.IsSolution u) (h0 : (u 0).Admissible) (hy : (u 0).y ≠ 0) :
    Tendsto u atTop (𝓝 e) := by
  have heG : e ∈ SomeInfected ι := ⟨he.admissible, he.y_ne_zero⟩
  have hhe : 0 < w.h e := CoupledWeights.h_pos_of_mem hw heG
  have hG : ∀ s : State ι, s.Admissible → (∀ i, 0 < s.y i) → s ∈ SomeInfected ι := by
    intro s hs hpos
    obtain ⟨i, -⟩ := Function.ne_iff.1 he.y_ne_zero
    exact ⟨hs, fun h => (hpos i).ne' (congrFun h i)⟩
  refine Params.tendsto_of_strictLyapunov hP he.stationary hG heG
    (continuousOn_coupledV hw hhe) (continuousOn_coupledVdot P hw e) (fun s hs hne => ?_)
    (fun c => ?_) (fun s hs hne => hV s hs.1.y_nonneg hs.2 hne)
    (fun v hv t ht hvt =>
      hasDerivWithinAt_coupledV hv hhe ht (CoupledWeights.h_pos_of_mem hw hvt)) hu h0 hy
  · rw [coupledV_self w hhe]
    exact coupledV_pos hw hhe (CoupledWeights.h_pos_of_mem hw hs) hne
  · obtain ⟨ε, hε0, hε⟩ := exists_lower_bound_h hw hhe c
    refine ⟨{s | s.Admissible} ∩ {s | ε ≤ w.h s}, fun s hs => ⟨hs.1, fun h => ?_⟩,
      isCompact_admissible.inter_right (isClosed_le continuous_const w.continuous_h),
      fun s hs hc => ⟨hs.1, hε s (CoupledWeights.h_pos_of_mem hw hs) hc⟩⟩
    have h1 : w.h s = 0 := Finset.sum_eq_zero fun i _ => by rw [h, Pi.zero_apply, mul_zero]
    exact (hε0.trans_le hs.2).ne' h1

/-- Positive weights with strictly decreasing coupled `V` at one endemic equilibrium give the full
statement `GloballyStable`, including uniqueness of the equilibrium. -/
theorem globallyStable_of_coupledStrictlyDecreasing (hP : P.Valid) (he : P.IsEndemic e)
    {w : CoupledWeights ι} (hw : w.Pos) (hV : CoupledStrictlyDecreasing P w e) :
    GloballyStable P :=
  globallyStable_of_tendsto he fun _ hu h0 hy =>
    tendsto_of_coupledStrictlyDecreasing hP he hw hV hu h0 hy

namespace TwoCity

variable {P : Params (Fin 2)} {e : State (Fin 2)} {μ : Fin 2 → ℝ}

/-- **Satz 3 under B0:** every solution with an admissible start and `y ≠ 0` converges to `e`. -/
theorem tendsto_of_condB0 (hP : P.Valid) (he : P.IsEndemic e) (hB : CondB0 P e)
    {u : ℝ → State (Fin 2)} (hu : P.IsSolution u) (h0 : (u 0).Admissible) (hy : (u 0).y ≠ 0) :
    Tendsto u atTop (𝓝 e) :=
  tendsto_of_coupledStrictlyDecreasing hP he (weights_pos_of_κ hP he)
    (strictlyDecreasing_of_condB0 hP he hB) hu h0 hy

/-- **Satz 3 under B:** every solution with an admissible start and `y ≠ 0` converges to `e`. -/
theorem tendsto_of_condB (hP : P.Valid) (he : P.IsEndemic e) {η : ℝ} (hB : CondB P e μ η)
    {u : ℝ → State (Fin 2)} (hu : P.IsSolution u) (h0 : (u 0).Admissible) (hy : (u 0).y ≠ 0) :
    Tendsto u atTop (𝓝 e) :=
  tendsto_of_coupledStrictlyDecreasing hP he (weights_pos hP he hB.μ_lt)
    (strictlyDecreasing_of_condB hP he hB) hu h0 hy

/-- **Satz 3 under B0**, as the statement of the conjecture for these rates. The condition contains
the equilibrium `e`, so `e` is given here. -/
theorem globallyStable_of_condB0 (hP : P.Valid) (he : P.IsEndemic e) (hB : CondB0 P e) :
    GloballyStable P :=
  globallyStable_of_tendsto he fun _ hu h0 hy => tendsto_of_condB0 hP he hB hu h0 hy

/-- **Satz 3 under B**, as the statement of the conjecture for these rates. The condition contains
the equilibrium `e`, so `e` is given here. -/
theorem globallyStable_of_condB (hP : P.Valid) (he : P.IsEndemic e) {η : ℝ}
    (hB : CondB P e μ η) : GloballyStable P :=
  globallyStable_of_tendsto he fun _ hu h0 hy => tendsto_of_condB hP he hB hu h0 hy

/-- **Known case** (Gatti and Como, Prop. 2, for two cities), as a control: rank one, equal
recovery rates and `1 < R0`. Nothing about the equilibrium or about solutions is assumed. -/
theorem globallyStable_of_rankOne (hP : P.Valid) (hR : 1 < P.R0) {u v : Fin 2 → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hW : ∀ i j, P.W i j = u i * v j)
    (hγ : P.γ 0 = P.γ 1) : GloballyStable P ∧ GlobalExistence P := by
  obtain ⟨e, he⟩ := exists_isEndemic hP hR
  exact ⟨globallyStable_of_condB0 hP he (condB0_of_rankOne hP he hu hv hW hγ),
    Params.globalExistence hP.nonneg⟩

/-- Example E1, condition B. -/
theorem ex1_globallyStable : GloballyStable ex1 ∧ GlobalExistence ex1 :=
  ⟨globallyStable_of_condB ex1_valid ex1Eq_isEndemic ex1_condB,
    Params.globalExistence ex1_valid.nonneg⟩

/-- Example E2, condition B: slow loss of immunity. -/
theorem ex2_globallyStable : GloballyStable ex2 ∧ GlobalExistence ex2 :=
  ⟨globallyStable_of_condB ex2_valid ex2Eq_isEndemic ex2_condB,
    Params.globalExistence ex2_valid.nonneg⟩

/-- Example E3, condition B0. -/
theorem ex3_globallyStable : GloballyStable ex3 ∧ GlobalExistence ex3 :=
  ⟨globallyStable_of_condB0 ex3_valid ex3Eq_isEndemic ex3_condB0,
    Params.globalExistence ex3_valid.nonneg⟩

end TwoCity

end SIRS
