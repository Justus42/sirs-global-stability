module

public import SIRS.Latency.Dynamics
public import SIRS.TwoStage.Reduction
public import SIRS.VaccinatedNetwork.Conditions
public import SIRS.VaccinatedStages.Time

@[expose] public section

/-!
# Cities with two infectious stages and vaccination: solutions, and distance from the boundary

* `Params.Basic.hasSolutions`: every admissible start has exactly one solution, and it stays admissible.
* `domain_of_infected`: if at time `0` somebody in a single city can still infect others, then for
  `t > 0` the fractions `x i`, `a i`, `y i` are positive in every city, and so is `δ i * z i + μ i`. The
  fraction `z i` itself may vanish if there are births.
* `x_lt_of_lt`, `eventually_x_lt`: the susceptible fraction `x i` ends up below any number above its value
  `x₀ i` without infection, and it stays there.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible fractions adm_eq)

variable {ι : Type*} [Fintype ι] {P : Params ι} {u : ℝ → State ι}

/-- The states where the function `V` makes sense. -/
def Params.domain (P : Params ι) : Set (State ι) :=
  {s | ∀ i, 0 < s.x i ∧ 0 < s.a i ∧ 0 < s.y i ∧ 0 < P.δ i * s.z i + P.μ i}

theorem Params.isOpen_domain (P : Params ι) : IsOpen P.domain := by
  have : P.domain = ⋂ i, ({s | 0 < s.x i} ∩ ({s | 0 < s.a i} ∩ ({s | 0 < s.y i}
      ∩ {s | 0 < P.δ i * s.z i + P.μ i}))) := by
    ext s; simp [Params.domain]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (Latency.State.continuous_x i)).inter
    ((isOpen_lt continuous_const (Latency.State.continuous_a i)).inter
    ((isOpen_lt continuous_const (Latency.State.continuous_y i)).inter
    (isOpen_lt continuous_const ((continuous_const.mul (Latency.State.continuous_z i)).add continuous_const))))

theorem Params.contDiff_field (P : Params ι) : ContDiff ℝ 1 P.field := by
  unfold field TwoStage.Params.da TwoStage.Params.dy dz TwoStage.Params.force Latency.State.x
    Latency.State.a Latency.State.y Latency.State.z
  fun_prop

namespace Params.Basic

variable (hP : P.Basic)

include hP

theorem force_nonneg {s : State ι} (hs : s ∈ admissible ι) (i : ι) : 0 ≤ P.toParams.force s i :=
  Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (hP.WA_nonneg i j) (hs j).2.1)
    (mul_nonneg (hP.WI_nonneg i j) (hs j).2.2.1)

omit [Fintype ι] in
theorem A_pos (i : ι) : 0 < P.δ i + P.μ i + P.ν i := by
  linarith [hP.δμ_pos i, hP.ν_nonneg i]

/-- **Existence and uniqueness** of solutions for all times. -/
theorem hasSolutions : P.HasSolutions := fun s hs => by
  rw [← adm_eq] at hs ⊢
  obtain ⟨u, hu0, hu, hadm⟩ := (fractions ι).exists_solution (F := P.field)
    (G := fun p => (fun i => p (i, 0) * ∑ j, (P.WA i j * p (j, 1) + P.WI i j * p (j, 2))
        - (P.α i + P.κ i + P.μ i) * p (i, 1),
      fun i => P.α i * p (i, 1) - (P.γ i + P.μ i) * p (i, 2),
      fun i => P.κ i * p (i, 1) + P.γ i * p (i, 2) + P.ν i * p (i, 0)
        - (P.δ i + P.μ i) * p (i, 3)))
    (by fun_prop) (fun s => rfl) (fun p hp k hk => by
      obtain ⟨i, l⟩ := k
      have hf : 0 ≤ ∑ j, (P.WA i j * p (j, 1) + P.WI i j * p (j, 2)) :=
        Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (hP.WA_nonneg i j) (hp _))
          (mul_nonneg (hP.WI_nonneg i j) (hp _))
      have hκ := mul_nonneg (hP.κ_nonneg i) (hp (i, 1))
      have hγ := mul_nonneg (hP.γ_nonneg i) (hp (i, 2))
      have hν := mul_nonneg (hP.ν_nonneg i) (hp (i, 0))
      fin_cases l
      · replace hk : p (i, 0) = 0 := hk
        change 0 ≤ -(p (i, 0) * ∑ j, (P.WA i j * p (j, 1) + P.WI i j * p (j, 2))
            - (P.α i + P.κ i + P.μ i) * p (i, 1)
          + (P.α i * p (i, 1) - (P.γ i + P.μ i) * p (i, 2))
          + (P.κ i * p (i, 1) + P.γ i * p (i, 2) + P.ν i * p (i, 0)
            - (P.δ i + P.μ i) * p (i, 3)))
        have h1 := mul_nonneg (hP.μ_nonneg i) (hp (i, 1))
        have h2 := mul_nonneg (hP.μ_nonneg i) (hp (i, 2))
        have h3 := mul_nonneg ((hP.δμ_pos i).le) (hp (i, 3))
        rw [hk]
        linarith
      · replace hk : p (i, 1) = 0 := hk
        change 0 ≤ p (i, 0) * ∑ j, (P.WA i j * p (j, 1) + P.WI i j * p (j, 2))
          - (P.α i + P.κ i + P.μ i) * p (i, 1)
        have h1 := mul_nonneg (hp (i, 0)) hf
        rw [hk]
        linarith
      · replace hk : p (i, 2) = 0 := hk
        change 0 ≤ P.α i * p (i, 1) - (P.γ i + P.μ i) * p (i, 2)
        have h1 := mul_nonneg (hP.α_pos i).le (hp (i, 1))
        rw [hk]
        linarith
      · replace hk : p (i, 3) = 0 := hk
        change 0 ≤ P.κ i * p (i, 1) + P.γ i * p (i, 2) + P.ν i * p (i, 0)
          - (P.δ i + P.μ i) * p (i, 3)
        rw [hk]
        linarith) hs
  exact ⟨u, hu0, hu, hadm, fun v hv0 hv t ht =>
    hv.eq_of_eq P.contDiff_field.locallyLipschitz hu (hv0.trans hu0.symm) ht⟩

/-- Solutions stay admissible. -/
theorem stays_admissible (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) {t : ℝ}
    (ht : 0 ≤ t) : u t ∈ admissible ι := by
  obtain ⟨v, -, -, hv, huniq⟩ := hP.hasSolutions _ h0
  exact huniq u rfl hu t ht ▸ hv t ht

/-- **The infection reaches every city at once, and no solution touches the boundary.** -/
theorem domain_of_infected (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI : u 0 ∈ P.toParams.infected) {t : ℝ} (ht : 0 < t) : u t ∈ P.domain := by
  have hadm' : ∀ t, 0 ≤ t → u t ∈ admissible ι := fun t ht => hP.stays_admissible hu h0 ht
  have hadm : ∀ t, 0 ≤ t → u t ∈ (fractions ι).adm := fun t ht => by
    rw [adm_eq]; exact hadm' t ht
  have hs := hadm' t ht.le
  -- what the vanishing of a fraction at time `t` implies
  have hz : ∀ i, P.μ i = 0 → (u t).z i = 0 → (u t).y i = 0 := fun i hμ hi => by
    have h1 : P.dz (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 3)) hu hadm ht hi
    have hγ : 0 < P.γ i := by linarith [hP.γμ_pos i]
    simp only [Params.dz, hi, mul_zero, sub_zero] at h1
    have h2 := mul_nonneg (hP.κ_nonneg i) (hs i).2.1
    have h3 := mul_nonneg hγ.le (hs i).2.2.1
    have h4 := mul_nonneg (hP.ν_nonneg i) (hs i).1
    exact (mul_eq_zero.1 (by linarith : P.γ i * (u t).y i = 0)).resolve_left hγ.ne'
  have hy : ∀ i, (u t).y i = 0 → (u t).a i = 0 := fun i hi => by
    have h1 : P.toParams.dy (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 2)) hu hadm ht hi
    simp only [TwoStage.Params.dy, hi, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hP.α_pos i).ne'
  have hx : ∀ i, (u t).x i ≠ 0 := fun i hi => by
    have h1 : -(P.toParams.da (u t) i + P.toParams.dy (u t) i + P.dz (u t) i) = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 0)) hu hadm ht hi
    rw [P.dx_eq, hi, zero_mul, mul_zero, sub_zero, sub_zero, sub_zero, mul_one] at h1
    have h2 := mul_nonneg (hP.δ_nonneg i) (hs i).2.2.2
    have h3 := hP.μ_nonneg i
    have hδ : 0 < P.δ i := by linarith [hP.δμ_pos i]
    have h4 : (u t).z i = 0 :=
      (mul_eq_zero.1 (by linarith : P.δ i * (u t).z i = 0)).resolve_left hδ.ne'
    have h6 := hz i (by linarith) h4
    have h5 := (u t).sum_eq_one i
    rw [hi, h4, h6, hy i h6] at h5
    norm_num at h5
  -- where nobody is in the first stage, nobody who infects this city is left anywhere
  have hf : ∀ i, (u t).a i = 0 → ∀ j, P.WA i j * (u t).a j = 0 ∧ P.WI i j * (u t).y j = 0 := by
    intro i hi j
    have h1 : P.toParams.da (u t) i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 1)) hu hadm ht hi
    simp only [TwoStage.Params.da, hi, mul_zero, sub_zero] at h1
    have hA := fun k => mul_nonneg (hP.WA_nonneg i k) (hs k).2.1
    have hB := fun k => mul_nonneg (hP.WI_nonneg i k) (hs k).2.2.1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => add_nonneg (hA k) (hB k)).1
      ((mul_eq_zero.1 h1).resolve_left (hx i)) j (Finset.mem_univ j)
    exact ⟨by linarith [hA j, hB j], by linarith [hA j, hB j]⟩
  have ha : ∀ i j, 0 < (P.WA + P.WI) i j → (u t).a i = 0 → (u t).a j = 0 := fun i j hW hi => by
    have hW' : 0 < P.WA i j + P.WI i j := hW
    rcases (hP.WA_nonneg i j).eq_or_lt with h | h
    · exact hy j ((mul_eq_zero.1 (hf i hi j).2).resolve_left (by linarith : 0 < P.WI i j).ne')
    · exact (mul_eq_zero.1 (hf i hi j).1).resolve_left h.ne'
  have ha' : ∀ i, (u t).a i ≠ 0 := fun i hi => by
    let _ := Matrix.toQuiver (P.WA + P.WI)
    have hall : ∀ {b : ι} (_ : Quiver.Path i b), (u t).a b = 0 := by
      intro b p
      induction p with
      | nil => exact hi
      | cons _ a ih => exact ha _ _ a.down ih
    have hzero : ∀ j, (u t).a j = 0 := fun j => hall (hP.irreducible.connected i j).choose
    -- in the city infected at time `0` somebody is still infected
    obtain ⟨j₀, h | ⟨h, k, hk⟩⟩ := hI
    · refine (Fractions.pos_of_pos (C := fractions ι) (k := (j₀, 1))
        (c := P.α j₀ + P.κ j₀ + P.μ j₀) hu hadm
        (fun s hs => ?_) ((h0 j₀).2.1.lt_of_ne' h) ht.le).ne' (hzero j₀)
      rw [adm_eq] at hs
      change -((P.α j₀ + P.κ j₀ + P.μ j₀) * s.a j₀) ≤ P.toParams.da s j₀
      have := mul_nonneg (hs j₀).1 (hP.force_nonneg hs j₀)
      simp only [TwoStage.Params.da]
      linarith
    · refine (Fractions.pos_of_pos (C := fractions ι) (k := (j₀, 2)) (c := P.γ j₀ + P.μ j₀) hu hadm
        (fun s hs => ?_) ((h0 j₀).2.2.1.lt_of_ne' h) ht.le).ne'
        ((mul_eq_zero.1 (hf k (hzero k) j₀).2).resolve_left hk.ne')
      rw [adm_eq] at hs
      change -((P.γ j₀ + P.μ j₀) * s.y j₀) ≤ P.toParams.dy s j₀
      have := mul_nonneg (hP.α_pos j₀).le (hs j₀).2.1
      simp only [TwoStage.Params.dy]
      linarith
  have hy' : ∀ i, (u t).y i ≠ 0 := fun i h => ha' i (hy i h)
  refine fun i => ⟨(hs i).1.lt_of_ne' (hx i), (hs i).2.1.lt_of_ne' (ha' i),
    (hs i).2.2.1.lt_of_ne' (hy' i), ?_⟩
  rcases (hP.μ_nonneg i).eq_or_lt with h | h
  · rw [← h, add_zero]
    exact mul_pos (by linarith [hP.δμ_pos i])
      ((hs i).2.2.2.lt_of_ne' fun h' => hy' i (hz i h.symm h'))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (hP.δ_nonneg i) (hs i).2.2.2) h

/-! ### The susceptible fraction -/

theorem hasDeriv_x (hu : Solves P.field u) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => (u τ).x i) ((P.δ i + P.μ i + P.ν i) * (P.x₀ i - (u t).x i)
      - P.δ i * ((u t).a i + (u t).y i) - (u t).x i * P.toParams.force (u t) i) (Ici 0) t := by
  refine (Latency.State.hasDerivWithinAt_x (hu t ht) i).congr_deriv ?_
  change -(P.toParams.da (u t) i + P.toParams.dy (u t) i + P.dz (u t) i) = _
  have h1 : (P.δ i + P.μ i + P.ν i) * P.x₀ i = P.δ i + P.μ i := by
    have := (hP.A_pos i).ne'
    rw [Params.x₀]; field_simp
  rw [P.dx_eq]
  simp only [Latency.State.x]
  linear_combination -h1

theorem x_deriv_le {s : State ι} (hs : s ∈ admissible ι) (i : ι) :
    (P.δ i + P.μ i + P.ν i) * (P.x₀ i - s.x i) - P.δ i * (s.a i + s.y i)
      - s.x i * P.toParams.force s i ≤ (P.δ i + P.μ i + P.ν i) * (P.x₀ i - s.x i) := by
  have h1 := mul_nonneg (hP.δ_nonneg i) (add_nonneg (hs i).2.1 (hs i).2.2.1)
  have h2 := mul_nonneg (hs i).1 (hP.force_nonneg hs i)
  linarith

theorem x_lt_of_lt (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) {i : ι} {b : ℝ}
    (hb : P.x₀ i ≤ b) (h : (u 0).x i < b) {t : ℝ} (ht : 0 ≤ t) : (u t).x i < b := by
  have key := VaccinatedStages.pos_of_deriv_ge (c := P.δ i + P.μ i + P.ν i)
    (fun τ hτ => (hP.hasDeriv_x hu i hτ).const_sub b) (fun τ hτ => ?_) (sub_pos.2 h) ht
  · exact sub_pos.1 key
  · have h1 := hP.x_deriv_le (hP.stays_admissible hu h0 hτ) i
    have h2 := mul_le_mul_of_nonneg_left hb (hP.A_pos i).le
    linarith

theorem eventually_x_lt (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) {i : ι} {b : ℝ}
    (hb : P.x₀ i < b) : ∀ᶠ t in atTop, (u t).x i < b := by
  have hA := hP.A_pos i
  have h1 := fun t (ht : 0 ≤ t) => le_exp_of_deriv_le (t₀ := 0)
    (c := P.δ i + P.μ i + P.ν i) (a := P.x₀ i)
    (fun t ht => hP.hasDeriv_x hu i ht) (fun t ht => by
      have := hP.x_deriv_le (hP.stays_admissible hu h0 ht) i
      linarith) ht
  have h2 : Tendsto (fun t : ℝ => P.x₀ i + ((u 0).x i - P.x₀ i)
      * Real.exp (-(P.δ i + P.μ i + P.ν i) * t)) atTop (𝓝 (P.x₀ i)) := by
    have h3 : Tendsto (fun t : ℝ => -(P.δ i + P.μ i + P.ν i) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hA)
    simpa using ((Real.tendsto_exp_atBot.comp h3).const_mul ((u 0).x i - P.x₀ i)).const_add
      (P.x₀ i)
  filter_upwards [h2.eventually_lt_const hb, eventually_ge_atTop 0] with t h3 h4
  have h5 := h1 t h4
  rw [sub_zero] at h5
  exact h5.trans_lt h3

end Params.Basic

end SIRS.VaccinatedNetwork
