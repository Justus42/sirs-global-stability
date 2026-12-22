module

public import SIRS.Lyapunov
public import SIRS.Dynamics.Convergence
public import SIRS.Dynamics.Equilibrium

@[expose] public section

/-!
# Convergence from the classical function `V`, for any number of cities

If positive weights make the classical `V` of `SIRS/Lyapunov.lean` strictly decreasing
(`VStrictlyDecreasing`), then every solution with an admissible start and `y ≠ 0` converges to the
equilibrium. `VStrictlyDecreasing` only speaks about states with infection in *every* city; that is
enough, because the infection reaches every city at once.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-- The states on which the classical `V` makes sense: admissible, infection in every city. -/
def Infected (ι : Type*) : Set (State ι) := {s | s.Admissible ∧ ∀ i, 0 < s.y i}

theorem continuousOn_V (w : Weights ι) (he : ∀ i, 0 < e.y i) :
    ContinuousOn (V w e) (Infected ι) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hy := (State.continuous_y (ι := ι) i).continuousOn (s := Infected ι)
  have hx := (State.continuous_x (ι := ι) i).continuousOn (s := Infected ι)
  have hz := (State.continuous_z (ι := ι) i).continuousOn (s := Infected ι)
  have hlog : ContinuousOn (fun s : State ι => Real.log (s.y i / e.y i)) (Infected ι) :=
    (hy.div_const _).log fun s hs => (div_pos (hs.2 i) (he i)).ne'
  exact ((continuousOn_const.mul ((hx.sub continuousOn_const).pow 2)).add
    (continuousOn_const.mul ((hz.sub continuousOn_const).pow 2))).add
    (continuousOn_const.mul ((hy.sub continuousOn_const).sub (continuousOn_const.mul hlog)))

theorem continuousOn_Vdot (P : Params ι) (w : Weights ι) (e : State ι) :
    ContinuousOn (Vdot P w e) (Infected ι) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hy := (State.continuous_y (ι := ι) i).continuousOn (s := Infected ι)
  have hx := (State.continuous_x (ι := ι) i).continuousOn (s := Infected ι)
  have hz := (State.continuous_z (ι := ι) i).continuousOn (s := Infected ι)
  have hf := P.contDiff_field.continuous
  have hdy : ContinuousOn (fun s => P.dy s i) (Infected ι) :=
    ((continuous_apply i).comp (continuous_fst.comp hf)).continuousOn
  have hdz : ContinuousOn (fun s => P.dz s i) (Infected ι) :=
    ((continuous_apply i).comp (continuous_snd.comp hf)).continuousOn
  exact (((continuousOn_const.mul (hx.sub continuousOn_const)).mul (hdy.add hdz).neg).add
    ((continuousOn_const.mul (hz.sub continuousOn_const)).mul hdz)).add
    ((continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.div hy fun s hs => (hs.2 i).ne'))).mul hdy)

/-- A bound on `V` keeps every `y i` away from zero. -/
theorem exists_lower_bound {w : Weights ι} (hw : w.Pos) (he : ∀ i, 0 < e.y i) (c : ℝ) (i : ι) :
    ∃ ε > 0, ∀ s : State ι, (∀ i, 0 < s.y i) → V w e s ≤ c → ε ≤ s.y i := by
  refine ⟨e.y i * Real.exp (-(c / (w.c i * e.y i) + 1)),
    mul_pos (he i) (Real.exp_pos _), fun s hs hV => ?_⟩
  have hent : ∀ j, 0 ≤ s.y j - e.y j - e.y j * Real.log (s.y j / e.y j) := fun j => by
    have := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hs j) (he j))) (he j).le
    rw [mul_sub, mul_div_cancel₀ _ (he j).ne'] at this
    linarith
  have hterm : ∀ j, w.c j * (s.y j - e.y j - e.y j * Real.log (s.y j / e.y j)) ≤
      w.a j / 2 * (s.x j - e.x j) ^ 2 + w.b j / 2 * (s.z j - e.z j) ^ 2
        + w.c j * (s.y j - e.y j - e.y j * Real.log (s.y j / e.y j)) := fun j => by
    have h1 := hw.a_pos j
    have h2 := hw.b_pos j
    have : 0 ≤ w.a j / 2 * (s.x j - e.x j) ^ 2 + w.b j / 2 * (s.z j - e.z j) ^ 2 := by positivity
    linarith
  have h1 : w.c i * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i)) ≤ c :=
    ((hterm i).trans (Finset.single_le_sum
      (fun j _ => (mul_nonneg (hw.c_pos j).le (hent j)).trans (hterm j))
      (Finset.mem_univ i))).trans hV
  have hci := hw.c_pos i
  have hei := he i
  have h2 : -(c / (w.c i * e.y i) + 1) ≤ Real.log (s.y i / e.y i) := by
    have h3 : -(Real.log (s.y i / e.y i)) - 1 ≤ c / (w.c i * e.y i) := by
      rw [le_div_iff₀ (mul_pos hci hei)]
      have := mul_pos hci (hs i)
      linarith
    linarith
  have h4 := (Real.le_log_iff_exp_le (div_pos (hs i) hei)).1 h2
  rw [le_div_iff₀ hei] at h4
  linarith

/-- **From "`V` strictly decreases" to convergence**, for any number of cities and any positive
weights. -/
theorem tendsto_of_VStrictlyDecreasing (hP : P.Valid) (he : P.IsEndemic e) {w : Weights ι}
    (hw : w.Pos) (hV : VStrictlyDecreasing P w e) {u : ℝ → State ι} (hu : P.IsSolution u)
    (h0 : (u 0).Admissible) (hy : (u 0).y ≠ 0) : Tendsto u atTop (𝓝 e) := by
  have hey := he.y_pos hP
  refine Params.tendsto_of_strictLyapunov hP he.stationary (G := Infected ι)
    (L := V w e) (D := Vdot P w e) (fun s h1 h2 => ⟨h1, h2⟩) ⟨he.admissible, hey⟩
    (continuousOn_V w hey) (continuousOn_Vdot P w e) (fun s hs hne => ?_) (fun c => ?_)
    (fun s hs hne => hV s hs.1 hs.2 hne)
    (fun v hv t ht hvt => hasDerivWithinAt_V hv hey ht hvt.2) hu h0 hy
  · rw [V_self w hey]
    exact V_pos hw hey hs.2 hne
  · choose ε hε0 hε using exists_lower_bound hw hey c
    refine ⟨{s | s.Admissible} ∩ ⋂ i, {s | ε i ≤ s.y i},
      fun s hs => ⟨hs.1, fun i => (hε0 i).trans_le (mem_iInter.1 hs.2 i)⟩,
      isCompact_admissible.inter_right
        (isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_y i)),
      fun s hs hc => ⟨hs.1, mem_iInter.2 fun i => hε i s hs.2 hc⟩⟩

/-- If all solutions converge to `e`, then `e` is the only endemic equilibrium. -/
theorem globallyStable_of_tendsto (he : P.IsEndemic e)
    (h : ∀ u : ℝ → State ι, P.IsSolution u → (u 0).Admissible → (u 0).y ≠ 0 →
      Tendsto u atTop (𝓝 e)) : GloballyStable P :=
  ⟨e, he, fun _ he' => tendsto_nhds_unique tendsto_const_nhds
    (h _ (P.isSolution_const he'.stationary) he'.admissible he'.y_ne_zero), h⟩

/-- Positive weights with strictly decreasing `V` at one endemic equilibrium give the full
statement `GloballyStable`, including uniqueness of the equilibrium. -/
theorem globallyStable_of_VStrictlyDecreasing (hP : P.Valid) (he : P.IsEndemic e)
    {w : Weights ι} (hw : w.Pos) (hV : VStrictlyDecreasing P w e) : GloballyStable P :=
  globallyStable_of_tendsto he fun _ hu h0 hy => tendsto_of_VStrictlyDecreasing hP he hw hV hu h0 hy

end SIRS
