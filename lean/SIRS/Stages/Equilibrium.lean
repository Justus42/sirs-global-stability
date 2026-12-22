module

public import SIRS.Demography.Reduction
public import SIRS.Stages.Dynamics

@[expose] public section

/-!
# Any number of stages: equilibria and `R0` come from the model with one stage

At an equilibrium the stages of city `i` are filled in proportion to the times `stay i q` that a
newly infected person spends in them. So the equilibria are those of the SIRS model with births and
deaths (`SIRS/Demography/`), if there each infected person of city `j` infects at the average rate
over the whole infection (`Params.lumped`). Both models have the same next-generation matrix.
-/

open Set Filter Topology

namespace SIRS.Stages

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {P : Params κ}

/-- Irreducibility depends only on which entries are positive. -/
theorem isIrreducible_of_pos_iff {A B : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, 0 < A i j ↔ 0 < B i j) : B.IsIrreducible := by
  refine ⟨hB, ?_⟩
  have h1 : Matrix.toQuiver B = Matrix.toQuiver A := by
    unfold Matrix.toQuiver
    congr 1
    funext i j
    exact congrArg PLift (propext (h i j)).symm
  rw [h1]
  exact hA.connected

/-- The model with a single stage that has the same `R0` and the same equilibria. -/
noncomputable def Params.lumped (P : Params κ) : Demography.Params ι :=
  { W := Matrix.of fun i j => P.nextGen i j * (P.r j + P.μ j), γ := P.r, δ := P.δ, μ := P.μ }

theorem Params.Valid.lumped (hP : P.Valid) : P.lumped.Valid where
  rates := ⟨isIrreducible_of_pos_iff hP.irreducible
      (fun i j => mul_nonneg (hP.irreducible.nonneg i j) (hP.rμ_pos j).le)
      (fun _ j => (mul_pos_iff_of_pos_right (hP.rμ_pos j)).symm), hP.r_pos, hP.δ_pos⟩
  μ_nonneg := hP.μ_nonneg

variable [Fintype ι]

theorem Params.Valid.R0_eq [DecidableEq ι] (hP : P.Valid) : P.R0 = P.lumped.R0 := by
  have h : P.lumped.nextGen = P.nextGen := by
    ext i j
    exact mul_div_cancel_right₀ _ (hP.rμ_pos j).ne'
  rw [Demography.Params.R0, h, R0]

variable {e : State κ}

/-- The stages at an equilibrium. -/
theorem Params.Valid.I_eq (hP : P.Valid) (hF : P.field e = 0) (i : ι) (q : κ i) :
    e.I i q = P.newInf e i * P.stay i q := by
  have h := hP.eq_of_balance (i := i) (f := fun q => P.b i q * P.newInf e i) (v := e.I i)
    (fun q => by
      have h1 : P.dI e i q = 0 := congrFun (congrFun (congrArg Prod.fst hF) i) q
      rw [Params.dI] at h1
      linarith) q
  rw [h, Params.stay, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- An admissible equilibrium with infection: everything that a newly infected person can reach is
positive. -/
theorem pos_of_equilibrium (hP : P.Valid) (he : e ∈ admissible κ) (hI : e ∈ P.infected)
    (hF : P.field e = 0) (i : ι) : 0 < e.x i ∧ 0 < e.z i ∧ 0 < P.newInf e i ∧ 0 < P.force e i :=
  have h := pos_of_infected hP (solves_const hF) he one_pos hI i
  ⟨h.1, h.2.1, h.2.2.1, force_pos hP (solves_const hF) he one_pos hI i⟩

omit [Fintype ι] in
/-- From every city somebody can be infected. -/
theorem Params.Valid.exists_infects (hP : P.Valid) (j : ι) : ∃ i, 0 < P.nextGen i j := by
  let _ := Matrix.toQuiver P.nextGen
  obtain ⟨p, hp⟩ := hP.irreducible.connected j j
  cases p with
  | nil => exact absurd hp (by simp)
  | cons _ a => exact ⟨_, a.down⟩

omit [Fintype ι] in
/-- A state is a state with infection if in some city the stages are filled in proportion to the
times of a newly infected person. -/
theorem infected_of_stay (hP : P.Valid) {s : State κ} {j : ι}
    (h : ∀ q, 0 < P.stay j q → s.I j q ≠ 0) :
    s ∈ P.infected := by
  obtain ⟨i, hi⟩ := hP.exists_infects j
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero 
    (show ∑ p, P.b j p * P.offspring i j p ≠ 0 from hi.ne')
  have hb : 0 < P.b j p := (hP.b_nonneg j p).lt_of_ne' (left_ne_zero_of_mul hp)
  refine ⟨j, p, h p ?_, i, right_ne_zero_of_mul hp⟩
  exact (mul_pos hb (hP.time_self_pos j p)).trans_le (Finset.single_le_sum
    (f := fun k => P.b j k * P.time j k p)
    (fun k _ => mul_nonneg (hP.b_nonneg j k) (hP.time_nonneg j k p)) (Finset.mem_univ p))

/-- **If `1 < R0`, there is an admissible equilibrium with infection.** -/
theorem exists_equilibrium [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ e ∈ admissible κ, e ∈ P.infected ∧ P.field e = 0 := by
  have hL := hP.lumped
  obtain ⟨d, hd⟩ := exists_isEndemic hL.reduced (hL.R0_eq ▸ hP.R0_eq ▸ hR)
  have hy := hd.y_pos hL.reduced
  obtain ⟨hadm, ⟨j, -⟩, hF⟩ := hL.isEndemic_iff.1 hd
  let e : State κ := (fun i q => (P.r i + P.μ i) * d.y i * P.stay i q, d.z)
  have hN : ∀ i, e.N i = d.y i := fun i => by
    change ∑ q, (P.r i + P.μ i) * d.y i * P.stay i q = _
    rw [← Finset.mul_sum, hP.sum_stay]
    have := (hP.rμ_pos i).ne'
    field_simp
  have hx : ∀ i, e.x i = SIRS.State.x d i := fun i => by
    change 1 - e.N i - d.z i = 1 - d.y i - d.z i
    rw [hN]
  have hforce : ∀ i, P.force e i = ∑ j, P.lumped.W i j * d.y j := fun i => by
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ q, P.W i j q * ((P.r j + P.μ j) * d.y j * P.stay j q)
      = P.nextGen i j * (P.r j + P.μ j) * d.y j
    rw [Params.nextGen_eq, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hJ : ∀ i, P.newInf e i = (P.r i + P.μ i) * d.y i := fun i => by
    have h1 : SIRS.State.x d i * ∑ j, P.lumped.W i j * d.y j - (P.r i + P.μ i) * d.y i = 0 :=
      congrFun (congrArg Prod.fst hF) i
    change e.x i * P.force e i = _
    rw [hforce, hx]
    linarith
  have hr := fun i => hP.rμ_pos i
  refine ⟨e, fun i => ⟨hx i ▸ (hadm i).1, fun q => ?_, (hadm i).2.2⟩, ?_, ?_⟩
  · exact mul_nonneg (mul_pos (hr i) (hy i)).le (hP.stay_nonneg i q)
  · exact infected_of_stay hP (j := j) fun q hq => (mul_pos (mul_pos (hr j) (hy j)) hq).ne'
  · refine Prod.ext (funext fun i => funext fun q => ?_) (funext fun i => ?_)
    · change P.b i q * P.newInf e i + ∑ k, P.T i k q * ((P.r i + P.μ i) * d.y i * P.stay i k)
        - P.outRate i q * ((P.r i + P.μ i) * d.y i * P.stay i q) = 0
      have h1 : P.outRate i q * P.stay i q = P.b i q + ∑ k, P.T i k q * P.stay i k :=
        hP.time_mul_left (P.b i) q
      have h2 : ∑ k, P.T i k q * ((P.r i + P.μ i) * d.y i * P.stay i k)
          = (P.r i + P.μ i) * d.y i * ∑ k, P.T i k q * P.stay i k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hJ, h2]
      linear_combination (-((P.r i + P.μ i) * d.y i)) * h1
    · change P.r i * e.N i - (P.δ i + P.μ i) * d.z i = 0
      rw [hN]
      exact congrFun (congrArg Prod.snd hF) i

end SIRS.Stages
