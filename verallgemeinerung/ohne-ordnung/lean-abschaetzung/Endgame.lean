import SIRS.Unordered.Main

/-!
Feasibility probe, not part of the library. What a counterexample has to contain, and the last step of a
proof: a state that the flow turns into its own rotation around the ring after some time `T > 0`.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

/-- The statement to be proved: for arbitrary positive death rates, an infection need not settle. -/
def Counterexample : Prop :=
  ∃ (n : ℕ) (P : Params (Fin n)), Valid P ∧ (∀ i j y, P.g i j y = y) ∧ (∀ i, P.ν i = 0) ∧
    (∀ i, 0 < P.μS i) ∧ 1 < P.R0 ∧
    ∃ u : ℝ → State (Fin n), Solves P.field u ∧ u 0 ∈ P.admissible ∧ u 0 ∈ infected (Fin n) ∧
      ∀ e, ¬ Tendsto u atTop (𝓝 e)

variable {ι : Type*} [Fintype ι]

/-- Rotation of a state. -/
def rot (σ : Equiv.Perm ι) (s : State ι) : State ι := (s.x ∘ σ, s.y ∘ σ, s.z ∘ σ)

/-- The network looks the same from city `i` and from city `σ i`. -/
structure Symmetric (P : Params ι) (σ : Equiv.Perm ι) : Prop where
  W : ∀ i j, P.W (σ i) (σ j) = P.W i j
  g : ∀ i j, P.g (σ i) (σ j) = P.g i j
  γ : ∀ i, P.γ (σ i) = P.γ i
  δ : ∀ i, P.δ (σ i) = P.δ i
  ν : ∀ i, P.ν (σ i) = P.ν i
  μS : ∀ i, P.μS (σ i) = P.μS i
  μI : ∀ i, P.μI (σ i) = P.μI i
  μR : ∀ i, P.μR (σ i) = P.μR i

theorem Symmetric.field_rot {P : Params ι} {σ : Equiv.Perm ι} (h : Symmetric P σ) (s : State ι) :
    P.field (rot σ s) = rot σ (P.field s) := by
  have hn : ∀ i, P.newInfections (rot σ s) i = P.newInfections s (σ i) := fun i => by
    change s.x (σ i) * ∑ j, P.W i j * P.g i j (s.y (σ j)) = s.x (σ i) * ∑ j, P.W (σ i) j * P.g (σ i) j (s.y j)
    rw [← Equiv.sum_comp σ (fun j => P.W (σ i) j * P.g (σ i) j (s.y j))]
    simp only [h.W, h.g]
  refine State.ext fun i => ⟨?_, ?_, ?_⟩
  · change _ - P.newInfections (rot σ s) i = P.μS (σ i) * (1 - s.x (σ i)) - P.ν (σ i) * s.x (σ i)
      + P.δ (σ i) * s.z (σ i) - P.newInfections s (σ i)
    rw [hn, h.μS, h.ν, h.δ]; rfl
  · change P.newInfections (rot σ s) i - _ = P.newInfections s (σ i) - (P.γ (σ i) + P.μI (σ i)) * s.y (σ i)
    rw [hn, h.γ, h.μI]; rfl
  · change _ = P.γ (σ i) * s.y (σ i) + P.ν (σ i) * s.x (σ i) - (P.δ (σ i) + P.μR (σ i)) * s.z (σ i)
    rw [h.γ, h.ν, h.δ, h.μR]; rfl

/-- Rotation as a continuous linear map. -/
noncomputable def rotL (σ : Equiv.Perm ι) : State ι →L[ℝ] State ι :=
  LinearMap.toContinuousLinearMap
    { toFun := rot σ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- **The last step.** One time `T > 0` at which one solution is its own rotation refutes convergence, and
it forces `1 < R0`. No period, no derivative and no property of nearby solutions is needed. -/
theorem not_tendsto_of_rot [DecidableEq ι] {P : Params ι} (hP : Valid P) {σ : Equiv.Perm ι}
    (hσ : Symmetric P σ) {u : ℝ → State ι} (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (hne : P.field (u 0) ≠ 0) {T : ℝ} (hT : 0 < T)
    (h : u T = rot σ (u 0)) : 1 < P.R0 ∧ ∀ e, ¬ Tendsto u atTop (𝓝 e) := by
  have hrot : ∀ t, 0 ≤ t → u (T + t) = rot σ (u t) := by
    have h1 : Solves P.field fun t => rot σ (u t) := fun t ht => by
      have := (rotL σ).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
      rw [hσ.field_rot]; exact this
    intro t ht
    refine (solves_shift hu hT.le).eq_of_eq hP.locallyLipschitz_field h1 ?_ ht
    simpa using h
  have hiter : ∀ k : ℕ, u (k * T) = rot (σ ^ k) (u 0) := fun k => by
    induction k with
    | zero => simp [rot, State.x, State.y, State.z]
    | succ k ih =>
      have := hrot (k * T) (by positivity)
      rw [show ((k + 1 : ℕ) : ℝ) * T = T + k * T by push_cast; ring, this, ih, pow_succ]
      rfl
  have hper : ∀ k : ℕ, u ((k * orderOf σ : ℕ) * T) = u 0 := fun k => by
    rw [hiter, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
  have key : ∀ e, ¬ Tendsto u atTop (𝓝 e) := fun e he => by
    have h2 : Tendsto (fun k : ℕ => ((k * orderOf σ : ℕ) : ℝ) * T) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_id.atTop_mul_const' (orderOf_pos σ))).atTop_mul_const hT
    have h3 : e = u 0 := by
      refine tendsto_nhds_unique (he.comp h2) ?_
      simp only [Function.comp_def, hper]; exact tendsto_const_nhds
    -- the limit of a solution is an equilibrium: compare with the solution shifted by `t`
    have h4 : ∀ t, 0 ≤ t → u t = u 0 := fun t ht => by
      have h5 : ∀ k : ℕ, u (((k * orderOf σ : ℕ) : ℝ) * T + t) = u t := fun k => by
        have h0k : (0 : ℝ) ≤ ((k * orderOf σ : ℕ) : ℝ) * T := by positivity
        exact (solves_shift hu h0k).eq_of_eq hP.locallyLipschitz_field hu (by simpa using hper k) ht
      have h6 : Tendsto (fun k : ℕ => ((k * orderOf σ : ℕ) : ℝ) * T + t) atTop atTop :=
        tendsto_atTop_add_const_right _ _ h2
      have h7 := he.comp h6
      simp only [Function.comp_def, h5] at h7
      exact (tendsto_nhds_unique h7 tendsto_const_nhds).symm.trans h3 |>.symm ▸ rfl
    have h8 : HasDerivWithinAt u 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (u 0)).congr (fun t ht => h4 t ht) rfl
    exact hne ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hu 0 le_rfl) h8)
  refine ⟨?_, key⟩
  by_contra hR
  exact key _ ((extinction_of_R0_le_one hP (not_lt.1 hR)).2 u hu h0)

end SIRS.Unified.Unordered

#print axioms SIRS.Unified.Unordered.not_tendsto_of_rot
