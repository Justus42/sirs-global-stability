module

public import SIRS.InfectionNetwork.Convergence
public import SIRS.Global.Main
public import SIRS.TwoStage.Reduction

@[expose] public section

/-!
# The three main statements for networks

`exactlyOneCourse`, `endemicLevel` and `settling` prove the statements of the same name in `Statement.lean`. The proof of
`endemicLevel`, from `kernel_nonneg` on, was written by the session that read the statement (report in
`pruefungen/schutzverlauf-sirs-netz-lean-aussage/`). It reduces the equilibrium to the one of the classical network. The
other two proofs were written by the session that wrote the statement.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionNetwork

variable {n : ℕ}

/-- Every start has exactly one course, and in it no fraction is negative. -/
theorem exactlyOneCourse : ExactlyOneCourse := by
  intro n N hN A hA
  obtain ⟨y, z, F, J, M, R⟩ := exists_regular hN hA
  exact ⟨y, z, F, R.course hN, fun i t ht => ⟨(R.city i).y_nonneg t ht, (R.city i).z_nonneg t ht,
    (R.city i).S_nonneg t ht, (R.city i).F_nonneg t ht⟩, fun y' z' F' h' => IsCourse.eqOn hN (R.course hN) h'⟩

theorem kernel_nonneg {P : InfectionAge.Params} (h : P.Valid) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ P.kernel a :=
  mul_nonneg (Real.exp_pos _).le (h.lam_nonneg a ha)

theorem nextGen_nonneg {N : Net (Fin n)} (h : N.Valid) (i j : Fin n) : 0 ≤ N.nextGen i j :=
  setIntegral_nonneg measurableSet_Ioi fun _ ha => kernel_nonneg (h i j) (le_of_lt ha)

/-- The classical network with the same equilibria. -/
noncomputable def classical (N : Net (Fin n)) : SIRS.Params (Fin n) where
  W := Matrix.of fun i j => N.nextGen i j * (N.c j + N.m j)
  γ := fun i => N.c i + N.m i
  δ := fun i => (N.c i + N.m i) * (N.d i + N.m i) / N.c i

theorem irreducible_of_pos_iff {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsIrreducible)
    (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, 0 < A i j ↔ 0 < B i j) : B.IsIrreducible := by
  refine ⟨hB, ?_⟩
  have : Matrix.toQuiver B = Matrix.toQuiver A := by
    unfold Matrix.toQuiver
    congr 1
    funext i j
    rw [propext (h i j)]
  rw [this]
  exact hA.connected

section
variable {N : Net (Fin n)} (hN : N.Valid)
include hN

theorem cm_pos (i : Fin n) : 0 < N.c i + N.m i := add_pos_of_pos_of_nonneg (hN i i).c_pos (hN i i).m_nonneg
theorem dm_pos (i : Fin n) : 0 < N.d i + N.m i := add_pos_of_pos_of_nonneg (hN i i).d_pos (hN i i).m_nonneg

theorem classical_valid (hI : N.nextGen.IsIrreducible) : (classical N).Valid where
  irreducible := irreducible_of_pos_iff hI
    (fun i j => mul_nonneg (nextGen_nonneg hN i j) (cm_pos hN j).le)
    (fun _ j => (mul_pos_iff_of_pos_right (cm_pos hN j)).symm)
  γ_pos := cm_pos hN
  δ_pos := fun i => div_pos (mul_pos (cm_pos hN i) (dm_pos hN i)) (hN i i).c_pos

theorem classical_R0 : (classical N).R0 = N.R0 := by
  have h := spectralRadius_div_eq_R0 (classical N).W (fun i => (cm_pos hN i).ne') (classical N).δ
  have h2 : (Matrix.of fun i j => (classical N).W i j / (N.c j + N.m j)) = N.nextGen := by
    ext i j
    exact mul_div_cancel_right₀ _ (cm_pos hN j).ne'
  rw [h2] at h
  exact h.symm

theorem to_classical {y z F : Fin n → ℝ} (h : IsEndemic N y z F) : (classical N).IsEndemic (y, z) := by
  refine ⟨⟨fun i => ?_, h.y_nonneg, h.z_nonneg⟩, fun h0 => h.F_ne_zero (funext fun i => ?_), ?_⟩
  · have := h.sum_le_one i; show 0 ≤ 1 - y i - z i; linarith
  · rw [h.F_eq i]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h.y_eq j, show y j = 0 from congrFun h0 j]; ring
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show (1 - y i - z i) * ∑ j, N.nextGen i j * (N.c j + N.m j) * y j - (N.c i + N.m i) * y i = 0
      have : ∑ j, N.nextGen i j * (N.c j + N.m j) * y j = F i := by
        rw [h.F_eq i]; exact Finset.sum_congr rfl fun j _ => by rw [h.y_eq j]; ring
      rw [this, h.y_eq i]; ring
    · show (N.c i + N.m i) * y i - (N.c i + N.m i) * (N.d i + N.m i) / N.c i * z i = 0
      have hc := (hN i i).c_pos
      have := h.z_eq i
      change N.c i * y i = _ at this
      change 0 < N.c i at hc
      field_simp
      linear_combination (N.c i + N.m i) * this

theorem of_classical {e : SIRS.State (Fin n)} (h : (classical N).IsEndemic e) :
    IsEndemic N e.1 e.2 (fun i => ∑ j, N.nextGen i j * ((N.c j + N.m j) * e.1 j)) := by
  have hy : ∀ i, (1 - e.1 i - e.2 i) * ∑ j, N.nextGen i j * ((N.c j + N.m j) * e.1 j) =
      (N.c i + N.m i) * e.1 i := fun i => by
    have h1 := h.dy_eq_zero i
    change (1 - e.1 i - e.2 i) * ∑ j, N.nextGen i j * (N.c j + N.m j) * e.1 j - (N.c i + N.m i) * e.1 i = 0 at h1
    simp only [mul_assoc] at h1
    linarith
  refine ⟨h.admissible.y_nonneg, h.admissible.z_nonneg, fun i => ?_, hy, fun i => ?_, fun i => ?_, fun h0 => ?_⟩
  · have := h.admissible.x_nonneg i; change 0 ≤ 1 - e.1 i - e.2 i at this; linarith
  · have h1 := h.dz_eq_zero i
    change (N.c i + N.m i) * e.1 i - (N.c i + N.m i) * (N.d i + N.m i) / N.c i * e.2 i = 0 at h1
    have hc : 0 < N.c i := (hN i i).c_pos
    have h3 := cm_pos hN i
    have h4 : (N.c i + N.m i) * (N.d i + N.m i) / N.c i * e.2 i * N.c i = (N.c i + N.m i) * ((N.d i + N.m i) * e.2 i) := by
      field_simp
    refine mul_left_cancel₀ h3.ne' ?_
    rw [← h4]
    linear_combination N.c i * h1
  · exact Finset.sum_congr rfl fun j _ => by rw [hy j]
  · refine h.y_ne_zero (funext fun i => ?_)
    have h1 := hy i
    rw [show (∑ j, N.nextGen i j * ((N.c j + N.m j) * e.1 j)) = 0 from congrFun h0 i, mul_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (cm_pos hN i).ne'

end

/-- `EndemicLevel` follows from the network theorem on the classical SIRS model that is in the repository. -/
theorem endemicLevel : EndemicLevel := by
  intro n N hN hI hR
  have hV := classical_valid hN hI
  obtain ⟨e, he, hu, -⟩ := SIRS.globallyStable hV ((classical_R0 hN).symm ▸ hR)
  have hE := of_classical hN he
  refine ⟨_, _, _, hE, fun i => ?_, fun y' z' F' h' => ?_⟩
  · have hy := he.y_pos hV i
    have hx := he.x_pos hV i
    refine ⟨hy, he.z_pos hV i, hx, ?_⟩
    have h1 := hE.y_eq i
    exact pos_of_mul_pos_right (h1 ▸ mul_pos (cm_pos hN i) hy) (le_of_lt hx)
  · have h1 := hu _ (to_classical hN h')
    have h2 : y' = e.1 := congrArg Prod.fst h1
    refine ⟨h2, congrArg Prod.snd h1, funext fun i => ?_⟩
    rw [h'.F_eq i]
    exact Finset.sum_congr rfl fun j _ => by rw [h'.y_eq j, h2]

/-- For an irreducible network with `1 < R0` every course with infection at the start in at least one city tends to the
equilibrium with infection in every city. -/
theorem settling : Settling := by
  intro n N hN hK hR y₁ z₁ F₁ hE A hA hI y' z' F' h' i
  obtain ⟨y, z, F, J, M, R⟩ := exists_regular hN hA
  obtain ⟨ey, ez, eF⟩ := IsCourse.eqOn hN (R.course hN) h' i
  have hpos : ∀ i, 0 < y₁ i ∧ 0 < z₁ i ∧ 0 < 1 - y₁ i - z₁ i ∧ 0 < F₁ i := by
    obtain ⟨y₂, z₂, F₂, -, h2, h3⟩ := endemicLevel n N hN hK hR
    obtain ⟨rfl, rfl, rfl⟩ := h3 y₁ z₁ F₁ hE
    exact h2
  have hs := R.state hN hA hI hK hE hpos i
  have hS : Tendsto (fun t => 1 - y i t - z i t) atTop (𝓝 (1 - y₁ i - z₁ i)) := (continuous_fst.tendsto _).comp hs
  have hz : Tendsto (z i) atTop (𝓝 (z₁ i)) := (continuous_snd.tendsto _).comp hs
  have hy : Tendsto (y i) atTop (𝓝 (y₁ i)) := by
    have h1 := (hS.const_sub 1).sub hz
    rw [show 1 - (1 - y₁ i - z₁ i) - z₁ i = y₁ i by ring] at h1
    exact h1.congr fun t => by ring
  have hF : Tendsto (F i) atTop (𝓝 (F₁ i)) := by
    have h1 := R.force hN hA (hpos i).2.2.1 hS hy
    rwa [← hE.y_eq i, mul_div_cancel_left₀ _ (hpos i).2.2.1.ne'] at h1
  have hev : ∀ᶠ t : ℝ in atTop, t ∈ Ici (0 : ℝ) := eventually_ge_atTop 0
  refine ⟨hy.congr' ?_, hz.congr' ?_, hF.congr' ?_⟩
  · filter_upwards [hev] with t ht using (ey ht).symm
  · filter_upwards [hev] with t ht using (ez ht).symm
  · filter_upwards [hev] with t ht using (eF ht).symm

end SIRS.InfectionNetwork
