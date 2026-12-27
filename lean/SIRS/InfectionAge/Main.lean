module

public import SIRS.InfectionAge.Convergence

@[expose] public section

/-!
# The three main statements

`exactlyOneCourse`, `endemicLevel` and `settling` prove the statements of the same name in `Statement.lean`. The proof of
`endemicLevel` was written by the session that read the statement (report in
`pruefungen/schutzverlauf-sirs-lean-aussage/`), the other two by the session that wrote the statement.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionAge

/-- Every start has exactly one course, and in it no fraction is negative. -/
theorem exactlyOneCourse : ExactlyOneCourse := by
  intro P hP A hA
  obtain ⟨y, z, F, J, M, R⟩ := exists_regular hP hA
  exact ⟨y, z, F, R.course, fun t ht => ⟨R.y_nonneg t ht, R.z_nonneg t ht, R.S_nonneg t ht, R.F_nonneg t ht⟩,
    fun y' z' F' h' => IsCourse.eqOn hP R.course h'⟩

/-- For `1 < R0` there is exactly one equilibrium with infection. -/
theorem endemicLevel : EndemicLevel := by
  rintro ⟨c, d, m, l⟩ hP hR
  have hc : 0 < c := hP.c_pos
  have hd : 0 < d := hP.d_pos
  have hm : 0 ≤ m := hP.m_nonneg
  set P : Params := ⟨c, d, m, l⟩ with hPd
  have hR0 : 0 < P.R0 := one_pos.trans hR
  have hT : 0 < P.duration := by
    show 0 < (c + d + m) / ((c + m) * (d + m))
    positivity
  have hr : 0 < P.endemicRate := div_pos (sub_pos.2 ((div_lt_one hR0).2 hR)) hT
  have hTr : P.endemicRate * P.duration = 1 - 1 / P.R0 := div_mul_cancel₀ _ hT.ne'
  have hy : P.endemicY = P.endemicRate / (c + m) := rfl
  have hz : P.endemicZ = c * P.endemicRate / ((c + m) * (d + m)) := rfl
  have hF : P.endemicF = P.R0 * P.endemicRate := by
    show (P.R0 - 1) / P.duration = P.R0 * ((1 - 1 / P.R0) / P.duration)
    field_simp
  have hyz : P.endemicY + P.endemicZ = P.endemicRate * P.duration := by
    rw [hy, hz]
    show _ = P.endemicRate * ((c + d + m) / ((c + m) * (d + m)))
    field_simp
    ring
  have hS : 1 - P.endemicY - P.endemicZ = 1 / P.R0 := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hS, ?_⟩
  · rw [hS, hF, hy]; show _ = (c + m) * _; field_simp
  · rw [hy, hz]; show c * _ = (d + m) * _; field_simp
  · rw [hS, hF]; field_simp
  · rw [hy]; positivity
  · rw [hz]; positivity
  · rw [hF]; positivity
  · rintro y z F ⟨h1, h2, h3⟩ hF0
    change _ = (c + m) * y at h1
    change c * y = (d + m) * z at h2
    have hs : 1 - y - z = 1 / P.R0 := by
      have : F * (P.R0 * (1 - y - z) - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hF0
      · field_simp; linarith
    have h4 : (c + m) * y * P.duration = P.endemicRate * P.duration := by
      rw [hTr]
      have hz' : z = c * y / (d + m) := by field_simp; linarith
      have h5 : (c + m) * y * P.duration = y + z := by
        rw [hz']
        show (c + m) * y * ((c + d + m) / ((c + m) * (d + m))) = _
        field_simp
        ring
      linarith
    have h5 : (c + m) * y = P.endemicRate := mul_right_cancel₀ hT.ne' h4
    have hy' : y = P.endemicY := by rw [hy, ← h5]; field_simp
    refine ⟨hy', ?_, ?_⟩
    · rw [hz, ← h5]; field_simp; linarith
    · rw [h3, h1, h5, hF]

/-- For `1 < R0` every course whose start contains infection tends to the equilibrium with infection. -/
theorem settling : Settling := by
  intro P hP hR A hA hI y' z' F' h'
  obtain ⟨y, z, F, J, M, R⟩ := exists_regular hP hA
  obtain ⟨ey, ez, eF⟩ := IsCourse.eqOn hP R.course h'
  have hc := hP.c_pos
  have hd := hP.d_pos
  have hm := hP.m_nonneg
  have hR0 : 0 < P.R0 := one_pos.trans hR
  have hs := R.state hP hA hI hR
  have hS : Tendsto (fun t => 1 - y t - z t) atTop (𝓝 (1 / P.R0)) := (continuous_fst.tendsto _).comp hs
  have hz : Tendsto z atTop (𝓝 P.endemicZ) := by
    have h1 : Tendsto z atTop (𝓝 (P.c * (1 - 1 / P.R0) / (P.c + P.d + P.m))) := (continuous_snd.tendsto _).comp hs
    have e : P.endemicZ = P.c * (1 - 1 / P.R0) / (P.c + P.d + P.m) := by
      unfold Params.endemicZ Params.endemicRate Params.duration
      field_simp
    rwa [e]
  have hE := endemicLevel P hP hR
  have hy : Tendsto y atTop (𝓝 P.endemicY) := by
    have h1 := (hS.const_sub 1).sub hz
    have e : 1 - 1 / P.R0 - P.endemicZ = P.endemicY := by linarith [hE.2.2.2.2.1]
    rw [e] at h1
    exact h1.congr fun t => by ring
  have hF : Tendsto F atTop (𝓝 P.endemicF) := by
    have h1 := R.force hP hA (one_div_pos.2 hR0) hS hy
    have e : (P.c + P.m) * P.endemicY / (1 / P.R0) = P.endemicF := by
      rw [← hE.1.y_eq, hE.2.2.2.2.1]
      field_simp
    rwa [e] at h1
  have hev : ∀ᶠ t : ℝ in atTop, t ∈ Ici (0 : ℝ) := eventually_ge_atTop 0
  refine ⟨hy.congr' ?_, hz.congr' ?_, hS.congr' ?_, hF.congr' ?_⟩
  · filter_upwards [hev] with t ht using (ey ht).symm
  · filter_upwards [hev] with t ht using (ez ht).symm
  · filter_upwards [hev] with t ht
    rw [ey ht, ez ht]
  · filter_upwards [hev] with t ht using (eF ht).symm

end SIRS.InfectionAge
