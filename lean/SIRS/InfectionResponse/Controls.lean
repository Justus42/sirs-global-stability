module

public import SIRS.InfectionResponse.Main
public import SIRS.InfectionNetwork.Controls

@[expose] public section

/-!
# The control statements with responses

`exampleResponses`, `noResponse` and `onePopulation` prove the statements of the same name in `Statement.lean`. The proofs were
written by the session that read the statement (report in `pruefungen/schutzverlauf-vorsicht-lean-aussage/`).
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionResponse

/-- The four examples are responses. -/
theorem exampleResponses : ExampleResponses := by
  refine ⟨⟨rfl, fun x _ y _ h => h, fun x y _ _ => (mul_comm y x).le, one_pos, hasDerivWithinAt_id 0 _⟩, fun b hb =>
    ⟨⟨min_eq_left hb.le, fun x _ y _ h => min_le_min_right b h, fun x y hx hxy => ?_, one_pos, ?_⟩,
     ⟨by simp, fun x hx y hy h => ?_, fun x y hx hxy => ?_, one_pos, ?_⟩,
     ⟨by simp, fun x _ y _ h => ?_, fun x y hx hxy => ?_, one_pos, ?_⟩⟩⟩
  · have hy := hx.trans_le hxy
    rcases le_total x b with h | h
    · rw [min_eq_left h]; have := mul_le_mul_of_nonneg_right (min_le_left y b) hx.le; linarith
    · rw [min_eq_right h, min_eq_right (h.trans hxy)]; exact mul_le_mul_of_nonneg_left hxy hb.le
  · refine (hasDerivWithinAt_id 0 _).congr_of_eventuallyEq ?_ (min_eq_left hb.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with x hx using min_eq_left (le_of_lt hx)
  · have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · have hy := hx.trans_le hxy
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ x * y * b * (y - x) := by have := sub_nonneg.2 hxy; positivity
    nlinarith
  · have h1 := (hasDerivAt_id (0 : ℝ)).div (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add 1) (by simp)
    exact (h1.congr_deriv (by simp)).hasDerivWithinAt
  · have h1 : Real.exp (-b * y) ≤ Real.exp (-b * x) := Real.exp_le_exp.2 (by nlinarith)
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  · -- the exponential is convex: `exp (-b x)` lies below the chord from `0` to `y`
    have hy := hx.trans_le hxy
    have h1 := convexOn_exp.2 (mem_univ (-b * y)) (mem_univ 0) (div_nonneg hx.le hy.le)
      (sub_nonneg.2 ((div_le_one hy).2 hxy)) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h1
    have e : x / y * (-b * y) = -b * x := by field_simp
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hy.le
    have e2 : (x / y * Real.exp (-b * y) + (1 - x / y)) * y = x * Real.exp (-b * y) + (y - x) := by field_simp
    rw [e2] at h2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  · have h1 := ((((hasDerivAt_id (0 : ℝ)).const_mul (-b)).exp).const_sub 1).div_const b
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    simp [hb.ne']

/-- Without a response this is the model of `SIRS/InfectionNetwork/Statement.lean`. -/
theorem noResponse : NoResponse := by
  intro n N hN N'
  have hr : IsResponse (fun x : ℝ => x) 1 := exampleResponses.1
  have hK : N'.nextGen = N.nextGen := by
    ext i j; exact one_mul _
  refine ⟨⟨hN, fun _ => hr⟩, by unfold Net.R0; rw [hK]; rfl, fun A hA y z F => ⟨fun h => ?_, fun h => ?_⟩,
    fun y z F => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨h.y_continuous, h.z_continuous, h.F_measurable, fun i T => (h.F_bounded i T).imp fun C hC t ht => by
      rw [abs_of_nonneg (h.F_nonneg i t ht.1)]; exact hC t ht, h.y_eq, h.z_eq, h.F_eq⟩
  · obtain ⟨y', z', F', -, h2, h3⟩ := InfectionNetwork.exactlyOneCourse n N hN A hA
    exact ⟨h.y_continuous, h.z_continuous, h.F_measurable, fun i t ht => by
      rw [(h3 y z F h i).2.2 ht]; exact (h2 i t ht).2.2.2, fun i T => (h.F_bounded i T).imp fun C hC t ht =>
        (le_abs_self _).trans (hC t ht), h.y_eq, h.z_eq, h.F_eq⟩
  · exact ⟨h.y_nonneg, h.z_nonneg, h.sum_le_one, h.y_eq, h.z_eq, h.F_eq, h.F_ne_zero⟩
  · refine ⟨h.y_nonneg, h.z_nonneg, h.sum_le_one, fun i => ?_, h.y_eq, h.z_eq, h.F_eq, h.F_ne_zero⟩
    rw [h.F_eq i]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (InfectionNetwork.nextGen_nonneg hN i j) ?_
    rw [h.y_eq j]
    exact mul_nonneg (InfectionNetwork.cm_pos hN j).le (h.y_nonneg j)

/-- One population: the equilibrium solves an explicit equation, also with births and deaths. -/
theorem onePopulation : OnePopulation := by
  intro P hP g r hg hR
  set N := single P g r with hNdef
  have hN : N.Valid := ⟨fun _ _ => hP, fun _ => hg⟩
  have hR0 : 0 < P.R0 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hg.slope_pos.le h
    linarith
  obtain ⟨-, -, hirr, -, -⟩ := InfectionNetwork.onePopulation P
  have hK : N.net.nextGen.IsIrreducible := hirr hR0
  have hR1 : 1 < N.R0 := by
    have h1 : N.nextGen.map (algebraMap ℝ ℂ) = algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) ((r * P.R0 : ℝ) : ℂ) := by
      ext i j
      rw [Subsingleton.elim i j]
      simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply, ite_true]
      rfl
    rw [Net.R0, h1, spectralRadius_eq_of_unital, spectrum.scalar_eq]
    have h2 : 0 ≤ r * P.R0 := by linarith
    simp only [mem_singleton_iff, iSup_iSup_eq_left]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h2]
    exact ENNReal.one_lt_ofReal.2 hR
  obtain ⟨y, z, F, h1, h2, h3⟩ := endemicLevel 1 N hN hK hR1
  have hT : T N 0 = P.duration := rfl
  have hTp : 0 < P.duration := hT ▸ T_pos hN 0
  have hS0 : 1 - y 0 - z 0 = 1 / (1 + P.duration * g (F 0)) := S_eq hN h1 0
  have hc : 0 < P.c + P.m := InfectionNetwork.cm_pos hN.net 0
  have hd : 0 < P.d + P.m := InfectionNetwork.dm_pos hN.net 0
  refine ⟨F 0, (h2 0).2.2.2, ?_, fun F' hF' e => ?_, fun A hA hI y' z' F' hC => ?_⟩
  · have e := h1.F_eq 0
    rw [Fin.sum_univ_one] at e
    change F 0 = P.R0 * ((1 - y 0 - z 0) * g (F 0)) at e
    rw [hS0] at e
    conv_lhs => rw [e]
    ring
  · -- a solution of the equation is an equilibrium
    have hg' := hg.pos hF'
    have hD : 0 < 1 + P.duration * g F' := by positivity
    set q := g F' / (1 + P.duration * g F') with hq
    have hq0 : 0 < q := div_pos hg' hD
    have hsum : 1 - q / (P.c + P.m) - P.c * q / ((P.c + P.m) * (P.d + P.m)) = 1 / (1 + P.duration * g F') := by
      have e1 : q / (P.c + P.m) + P.c * q / ((P.c + P.m) * (P.d + P.m)) = P.duration * q := by
        unfold InfectionAge.Params.duration; field_simp; ring
      have e2 : P.duration * q = 1 - 1 / (1 + P.duration * g F') := by rw [hq]; field_simp; ring
      linarith
    have hcp := hP.c_pos
    have hE' : IsEndemic N (fun _ => q / (P.c + P.m)) (fun _ => P.c * q / ((P.c + P.m) * (P.d + P.m))) (fun _ => F') := by
      refine ⟨fun _ => by positivity, fun _ => by positivity, fun _ => ?_, fun _ => hF'.le, fun _ => ?_, fun _ => ?_,
        fun _ => ?_, fun h => hF'.ne' (congrFun h 0)⟩
      · have : 0 < 1 / (1 + P.duration * g F') := by positivity
        linarith
      · change (1 - q / (P.c + P.m) - P.c * q / ((P.c + P.m) * (P.d + P.m))) * g F' = (P.c + P.m) * (q / (P.c + P.m))
        rw [hsum, hq]; field_simp
      · change P.c * (q / (P.c + P.m)) = (P.d + P.m) * (P.c * q / ((P.c + P.m) * (P.d + P.m)))
        field_simp
      · rw [Fin.sum_univ_one]
        change F' = P.R0 * ((1 - q / (P.c + P.m) - P.c * q / ((P.c + P.m) * (P.d + P.m))) * g F')
        rw [hsum]
        conv_lhs => rw [e]
        ring
    exact congrFun (h3 _ _ _ hE').2.2 0
  · obtain ⟨a, b, c⟩ := settling 1 N hN hK hR1 y z F h1 (fun _ => A) (fun _ => hA) ⟨0, hI⟩ _ _ _ hC 0
    refine ⟨c, ?_⟩
    rw [← hS0]
    exact (tendsto_const_nhds.sub a).sub b

end SIRS.InfectionResponse
