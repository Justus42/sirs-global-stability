module

public import SIRS.Threshold.Extinction
public import SIRS.Threshold.Stability

@[expose] public section

/-!
# The full threshold theorem

`thresholdTheorem`: a proof of `ThresholdTheorem` as stated in `SIRS/Threshold/Statement.lean`. The
case `R0 ≤ 1` is `Extinction.lean`, the convergence for `1 < R0` is `SIRS/Global/Main.lean`, and the
stability of the endemic equilibrium is `Stability.lean`.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι] {P : Params ι}

/-- If `1 < R0`, the disease-free state is not stable: starts with little infection, arbitrarily
close to it, lead to the endemic equilibrium. -/
theorem not_lyapunovStable_diseaseFree [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ¬ LyapunovStable P (diseaseFree ι) := by
  intro hstab
  obtain ⟨e, he, -, hconv⟩ := globallyStable hP hR
  have hne : e ≠ diseaseFree ι := fun h => he.y_ne_zero (by rw [h]; rfl)
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 he.y_ne_zero
  have hd : 0 < dist e (diseaseFree ι) := dist_pos.2 hne
  obtain ⟨η, hη, h⟩ := hstab _ (half_pos hd)
  -- the same small infected fraction `a` in every city
  obtain ⟨a, ha0, ha⟩ := exists_between (lt_min hη one_pos)
  let s : State ι := (fun _ => a, 0)
  have hs : s.Admissible := by
    refine ⟨fun i => ?_, fun _ => ha0.le, fun _ => le_rfl⟩
    have h1 : s.x i = 1 - a - 0 := rfl
    linarith [ha.trans_le (min_le_right _ _)]
  obtain ⟨u, hu0, hu, -⟩ := Params.globalExistence hP.nonneg s hs
  have hlim := hconv u hu (hu0 ▸ hs) fun h0 => by
    rw [hu0] at h0
    exact ha0.ne' (congrFun h0 i₀)
  have hclose : dist (u 0) (diseaseFree ι) < η := by
    rw [hu0]
    exact (dist_diseaseFree_lt hs hη).2 fun _ => ⟨ha.trans_le (min_le_left _ _), hη⟩
  have h2 : dist e (diseaseFree ι) ≤ dist e (diseaseFree ι) / 2 :=
    le_of_tendsto (hlim.dist tendsto_const_nhds) <| by
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (h u hu (hu0 ▸ hs) hclose t ht).le
  linarith

/-- **The full threshold behaviour**, for any finite set of cities and all valid rates. -/
theorem thresholdBehaviour [DecidableEq ι] (hP : P.Valid) : ThresholdBehaviour P := by
  refine ⟨fun s hs => ?_, fun hR => ?_, fun hR => ?_⟩
  · obtain ⟨u, hu0, hu, hadm⟩ := Params.globalExistence hP.nonneg s hs
    exact ⟨u, hu0, hu, hadm, fun v hv0 hv t ht => hv.eq_of_eq hu (hv0.trans hu0.symm) ht⟩
  · exact ⟨not_isEndemic hP hR, lyapunovStable_diseaseFree hP hR,
      fun u hu h0 => tendsto_diseaseFree hP hR hu h0⟩
  · obtain ⟨e, he, huniq, hconv⟩ := globallyStable hP hR
    exact ⟨not_lyapunovStable_diseaseFree hP hR,
      fun u hu h0 hy => tendsto_diseaseFree_of_y_eq_zero hP hu h0 hy,
      e, he, huniq, he.lyapunovStable hP, hconv⟩

/-- **The threshold theorem**, exactly as stated in `SIRS/Threshold/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP => thresholdBehaviour hP

end SIRS
