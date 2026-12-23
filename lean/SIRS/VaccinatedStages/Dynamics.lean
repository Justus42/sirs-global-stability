module

public import SIRS.Demography.Fractions
public import SIRS.VaccinatedStages.Statement
public import SIRS.VaccinatedStages.Time

@[expose] public section

/-!
# One city, two infectious stages and vaccination: solutions

* `Params.hasSolutions`: existence, uniqueness, and the fractions stay nonnegative.
* `x_pos`, `infected_pos`: for `t > 0` the susceptible fraction is positive, and with infection at time
  `0` both infected fractions are positive.
* `exists_x_lt`: if `1 < R0`, the susceptible fraction falls below its value `x₀` without infection.
* `x_lt_of_lt`: from then on it stays below `x₀`.
-/

open Set Filter Topology

namespace SIRS.VaccinatedStages

/-- The four fractions of a state. -/
def fractions : Fractions State (Fin 4) where
  q k s := ![s.x, s.a, s.y, s.z] k
  dq k s := ![-(s.a + s.y + s.z), s.a, s.y, s.z] k
  hasDeriv := by
    intro k u u' S t h
    have h1 : HasDerivWithinAt (fun τ => (u τ).1) u'.1 S t := h.fst
    have h2 : HasDerivWithinAt (fun τ => (u τ).2.1) u'.2.1 S t := h.snd.fst
    have h3 : HasDerivWithinAt (fun τ => (u τ).2.2) u'.2.2 S t := h.snd.snd
    fin_cases k
    · exact (((h1.const_sub 1).sub h2).sub h3).congr_deriv (by
        change -u'.1 - u'.2.1 - u'.2.2 = -(u'.1 + u'.2.1 + u'.2.2)
        ring)
    · exact h1
    · exact h2
    · exact h3
  smooth := by
    intro k
    fin_cases k
    · change ContDiff ℝ 1 fun s : State => 1 - s.1 - s.2.1 - s.2.2
      fun_prop
    · change ContDiff ℝ 1 fun s : State => s.1
      fun_prop
    · change ContDiff ℝ 1 fun s : State => s.2.1
      fun_prop
    · change ContDiff ℝ 1 fun s : State => s.2.2
      fun_prop
  continuous_dq := by
    intro k
    fin_cases k
    · change Continuous fun s : State => -(s.1 + s.2.1 + s.2.2)
      fun_prop
    · change Continuous fun s : State => s.1
      fun_prop
    · change Continuous fun s : State => s.2.1
      fun_prop
    · change Continuous fun s : State => s.2.2
      fun_prop
  inj s s' h := Prod.ext (h 1) (Prod.ext (h 2) (h 3))
  compact := by
    refine (isCompact_Icc (a := (0 : State)) (b := 1)).of_isClosed_subset ?_ fun s hs => ?_
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k => isClosed_le continuous_const ?_
      fin_cases k
      · change Continuous fun s : State => 1 - s.1 - s.2.1 - s.2.2
        fun_prop
      · change Continuous fun s : State => s.1
        fun_prop
      · change Continuous fun s : State => s.2.1
        fun_prop
      · change Continuous fun s : State => s.2.2
        fun_prop
    · have h0 : 0 ≤ 1 - s.1 - s.2.1 - s.2.2 := hs 0
      have h1 : 0 ≤ s.1 := hs 1
      have h2 : 0 ≤ s.2.1 := hs 2
      have h3 : 0 ≤ s.2.2 := hs 3
      exact ⟨⟨h1, h2, h3⟩, (by linarith : s.1 ≤ 1), (by linarith : s.2.1 ≤ 1),
        (by linarith : s.2.2 ≤ 1)⟩
  le_one s hs k := by
    have h0 : 0 ≤ 1 - s.1 - s.2.1 - s.2.2 := hs 0
    have h1 : 0 ≤ s.1 := hs 1
    have h2 : 0 ≤ s.2.1 := hs 2
    have h3 : 0 ≤ s.2.2 := hs 3
    fin_cases k
    · change 1 - s.1 - s.2.1 - s.2.2 ≤ 1
      linarith
    · change s.1 ≤ 1
      linarith
    · change s.2.1 ≤ 1
      linarith
    · change s.2.2 ≤ 1
      linarith

theorem adm_eq : fractions.adm = admissible := by
  ext s
  simp [Fractions.adm, admissible, fractions, Fin.forall_fin_succ]

variable {P : Params}

theorem Params.Valid.r_pos (hP : P.Valid) : 0 < P.α + P.κ + P.μ := by
  have := hP.α_pos; have := hP.κ_nonneg; have := hP.μ_nonneg
  linarith

/-- Without births and without loss of immunity, `R0 = 0`. -/
theorem Params.Valid.inflow_pos (hP : P.Valid) (hR : 1 < P.R0) : 0 < P.δ + P.μ := by
  refine lt_of_le_of_ne (add_nonneg hP.δ_nonneg hP.μ_nonneg) fun h => ?_
  rw [Params.R0, Params.x₀, ← h, zero_div, zero_mul] at hR
  linarith

theorem Params.Valid.A_pos (hP : P.Valid) (h : 0 < P.δ + P.μ) : 0 < P.δ + P.μ + P.ν :=
  add_pos_of_pos_of_nonneg h hP.ν_nonneg

theorem Params.locallyLipschitz (P : Params) : LocallyLipschitz P.field := by
  have h : ContDiff ℝ 1 P.field := by
    unfold Params.field Params.newInfections State.x State.a State.y State.z
    fun_prop
  exact h.locallyLipschitz

theorem Params.exists_solution (hP : P.Valid) {s : State} (hs : s ∈ admissible) :
    ∃ u : ℝ → State, u 0 = s ∧ Solves P.field u ∧ ∀ t, 0 ≤ t → u t ∈ admissible := by
  rw [← adm_eq] at hs ⊢
  have hα := hP.α_pos.le
  have hκ := hP.κ_nonneg
  have hγ := hP.γ_nonneg
  have hδ := hP.δ_nonneg
  have hν := hP.ν_nonneg
  have hμ := hP.μ_nonneg
  have hA := hP.βA_nonneg
  have hI := hP.βI_nonneg
  -- `μ` is written as `μ` times the sum of the fractions
  refine fractions.exists_solution (F := P.field)
    (G := fun p => (p 0 * (P.βA * p 1 + P.βI * p 2) - (P.α + P.κ + P.μ) * p 1,
      P.α * p 1 - (P.γ + P.μ) * p 2,
      P.κ * p 1 + P.γ * p 2 + P.ν * p 0 - (P.δ + P.μ) * p 3)) (by fun_prop) (fun s => rfl)
    (fun p hp k hk => ?_) hs
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  fin_cases k
  · replace hk : p 0 = 0 := hk
    change 0 ≤ -(p 0 * (P.βA * p 1 + P.βI * p 2) - (P.α + P.κ + P.μ) * p 1
      + (P.α * p 1 - (P.γ + P.μ) * p 2)
      + (P.κ * p 1 + P.γ * p 2 + P.ν * p 0 - (P.δ + P.μ) * p 3))
    rw [hk]
    have : 0 ≤ P.μ * p 1 + P.μ * p 2 + P.δ * p 3 + P.μ * p 3 := by positivity
    linarith
  · replace hk : p 1 = 0 := hk
    change 0 ≤ p 0 * (P.βA * p 1 + P.βI * p 2) - (P.α + P.κ + P.μ) * p 1
    rw [hk]
    have : 0 ≤ p 0 * (P.βI * p 2) := by positivity
    linarith
  · replace hk : p 2 = 0 := hk
    change 0 ≤ P.α * p 1 - (P.γ + P.μ) * p 2
    rw [hk]
    have : 0 ≤ P.α * p 1 := by positivity
    linarith
  · replace hk : p 3 = 0 := hk
    change 0 ≤ P.κ * p 1 + P.γ * p 2 + P.ν * p 0 - (P.δ + P.μ) * p 3
    rw [hk]
    have : 0 ≤ P.κ * p 1 + P.γ * p 2 + P.ν * p 0 := by positivity
    linarith

theorem Params.hasSolutions (hP : P.Valid) : P.HasSolutions := fun s hs => by
  obtain ⟨u, h0, hu, hadm⟩ := P.exists_solution hP hs
  exact ⟨u, h0, hu, hadm, fun v hv0 hv t ht =>
    hv.eq_of_eq P.locallyLipschitz hu (hv0.trans h0.symm) ht⟩

theorem mem_admissible (hP : P.Valid) {u : ℝ → State} (hu : Solves P.field u)
    (h0 : u 0 ∈ admissible) {t : ℝ} (ht : 0 ≤ t) : u t ∈ admissible := by
  obtain ⟨v, -, -, hadm, huniq⟩ := P.hasSolutions hP _ h0
  rw [huniq u rfl hu t ht]
  exact hadm t ht

/-! ### Derivatives of the fractions -/

section

variable {u : ℝ → State} (hu : Solves P.field u) {t : ℝ} (ht : 0 ≤ t)

include hu ht

theorem hasDeriv_a : HasDerivWithinAt (fun τ => (u τ).a)
    (P.newInfections (u t) - (P.α + P.κ + P.μ) * (u t).a) (Ici 0) t :=
  fractions.hasDeriv 1 (hu t ht)

theorem hasDeriv_y : HasDerivWithinAt (fun τ => (u τ).y)
    (P.α * (u t).a - (P.γ + P.μ) * (u t).y) (Ici 0) t :=
  fractions.hasDeriv 2 (hu t ht)

theorem hasDeriv_x : HasDerivWithinAt (fun τ => (u τ).x)
    ((P.δ + P.μ) - (P.δ + P.μ + P.ν) * (u t).x - P.δ * ((u t).a + (u t).y)
      - P.newInfections (u t)) (Ici 0) t := by
  have h1 : HasDerivWithinAt (fun τ => (u τ).x)
      (-((P.field (u t)).a + (P.field (u t)).y + (P.field (u t)).z)) (Ici 0) t :=
    fractions.hasDeriv 0 (hu t ht)
  refine h1.congr_deriv ?_
  rw [P.dx_eq]
  simp only [State.x]
  ring

end

theorem newInfections_nonneg (hP : P.Valid) {s : State} (hs : s ∈ admissible) :
    0 ≤ P.newInfections s :=
  mul_nonneg hs.1 (add_nonneg (mul_nonneg hP.βA_nonneg hs.2.1) (mul_nonneg hP.βI_nonneg hs.2.2.1))

/-! ### Positivity -/

section

variable (hP : P.Valid) {u : ℝ → State} (hu : Solves P.field u) (h0 : u 0 ∈ admissible)

include hP hu h0

theorem adm_all : ∀ t, 0 ≤ t → u t ∈ fractions.adm := fun t ht => by
  rw [adm_eq]; exact mem_admissible hP hu h0 ht

theorem x_pos (hδμ : 0 < P.δ + P.μ) {t : ℝ} (ht : 0 < t) : 0 < (u t).x := by
  have hs := mem_admissible hP hu h0 ht.le
  refine lt_of_le_of_ne hs.1 fun h => ?_
  have h1 : -((P.field (u t)).a + (P.field (u t)).y + (P.field (u t)).z) = 0 :=
    Fractions.dq_eq_zero (C := fractions) hu (adm_all hP hu h0) ht (k := 0) h.symm
  rw [P.dx_eq, Params.newInfections, ← h] at h1
  have h2 := mul_nonneg hP.δ_nonneg hs.2.2.2
  have hμ : P.μ = 0 := by linarith [hP.μ_nonneg]
  have hδ : 0 < P.δ := by linarith
  have hz : (u t).z = 0 := by
    have : P.δ * (u t).z = 0 := by linarith [hP.μ_nonneg]
    exact (mul_eq_zero.1 this).resolve_left hδ.ne'
  have h3 : P.κ * (u t).a + P.γ * (u t).y + P.ν * (u t).x - (P.δ + P.μ) * (u t).z = 0 :=
    Fractions.dq_eq_zero (C := fractions) hu (adm_all hP hu h0) ht (k := 3) hz
  have hγ : 0 < P.γ := by linarith [hP.γμ_pos]
  have hy : (u t).y = 0 := by
    have h4 := mul_nonneg hP.κ_nonneg hs.2.1
    have h5 := mul_nonneg hγ.le hs.2.2.1
    rw [hz, ← h] at h3
    exact (mul_eq_zero.1 (by linarith : P.γ * (u t).y = 0)).resolve_left hγ.ne'
  have h4 : P.α * (u t).a - (P.γ + P.μ) * (u t).y = 0 :=
    Fractions.dq_eq_zero (C := fractions) hu (adm_all hP hu h0) ht (k := 2) hy
  have ha : (u t).a = 0 := by
    rw [hy] at h4
    exact (mul_eq_zero.1 (by linarith : P.α * (u t).a = 0)).resolve_left hP.α_pos.ne'
  have h5 : (u t).x = 1 - (u t).a - (u t).y - (u t).z := rfl
  linarith

theorem a_pos_of_pos (h : 0 < (u 0).a) {t : ℝ} (ht : 0 ≤ t) : 0 < (u t).a := by
  refine Fractions.pos_of_pos (C := fractions) hu (adm_all hP hu h0) (k := 1)
    (c := P.α + P.κ + P.μ) (fun s hs => ?_) h ht
  rw [adm_eq] at hs
  change -((P.α + P.κ + P.μ) * s.a) ≤ P.newInfections s - (P.α + P.κ + P.μ) * s.a
  linarith [newInfections_nonneg hP hs]

theorem y_pos_of_pos (h : 0 < (u 0).y) {t : ℝ} (ht : 0 ≤ t) : 0 < (u t).y := by
  refine Fractions.pos_of_pos (C := fractions) hu (adm_all hP hu h0) (k := 2)
    (c := P.γ + P.μ) (fun s hs => ?_) h ht
  rw [adm_eq] at hs
  change -((P.γ + P.μ) * s.y) ≤ P.α * s.a - (P.γ + P.μ) * s.y
  linarith [mul_nonneg hP.α_pos.le hs.2.1]

theorem infected_pos (hδμ : 0 < P.δ + P.μ) (hI : u 0 ∈ P.infected) {t : ℝ} (ht : 0 < t) :
    0 < (u t).a ∧ 0 < (u t).y := by
  have hs := mem_admissible hP hu h0 ht.le
  have ha : 0 < (u t).a := by
    rcases hI with h | ⟨h, hβ⟩
    · exact a_pos_of_pos hP hu h0 (lt_of_le_of_ne h0.2.1 h.symm) ht.le
    · have hy := y_pos_of_pos hP hu h0 (lt_of_le_of_ne h0.2.2.1 h.symm) ht.le
      refine lt_of_le_of_ne hs.2.1 fun h => ?_
      have h1 : P.newInfections (u t) - (P.α + P.κ + P.μ) * (u t).a = 0 :=
        Fractions.dq_eq_zero (C := fractions) hu (adm_all hP hu h0) ht (k := 1) h.symm
      rw [Params.newInfections, ← h] at h1
      have := mul_pos (x_pos hP hu h0 hδμ ht) (mul_pos hβ hy)
      linarith
  refine ⟨ha, lt_of_le_of_ne hs.2.2.1 fun h => ?_⟩
  have h1 : P.α * (u t).a - (P.γ + P.μ) * (u t).y = 0 :=
    Fractions.dq_eq_zero (C := fractions) hu (adm_all hP hu h0) ht (k := 2) h.symm
  rw [← h] at h1
  linarith [mul_pos hP.α_pos ha]

/-! ### The susceptible fraction falls below `x₀` -/

theorem x_lt_of_lt (hδμ : 0 < P.δ + P.μ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (h : (u t₀).x < P.x₀) {t : ℝ} (ht : t₀ ≤ t) :
    (u t).x < P.x₀ := by
  have hA := hP.A_pos hδμ
  have hx₀ : (P.δ + P.μ + P.ν) * P.x₀ = P.δ + P.μ := by
    rw [Params.x₀]; field_simp
  have key := pos_of_deriv_ge (f := fun τ => P.x₀ - (u (t₀ + τ)).x) (c := P.δ + P.μ + P.ν)
    (f' := fun τ => -((P.δ + P.μ) - (P.δ + P.μ + P.ν) * (u (t₀ + τ)).x
      - P.δ * ((u (t₀ + τ)).a + (u (t₀ + τ)).y) - P.newInfections (u (t₀ + τ))))
    (fun τ hτ => ?_) (fun τ hτ => ?_) (by simpa using h) (sub_nonneg.2 ht)
  · simpa using key
  · have h1 : HasDerivWithinAt (fun τ => t₀ + τ) 1 (Ici 0) τ :=
      ((hasDerivAt_id τ).const_add t₀).hasDerivWithinAt
    have h2 := (hasDeriv_x hu (add_nonneg ht₀ hτ)).comp τ h1
      (fun x (hx : 0 ≤ x) => add_nonneg ht₀ hx)
    simpa [Function.comp_def] using h2.const_sub P.x₀
  · have hs := mem_admissible hP hu h0 (add_nonneg ht₀ hτ)
    have h1 := newInfections_nonneg hP hs
    have h2 := mul_nonneg hP.δ_nonneg (add_nonneg hs.2.1 hs.2.2.1)
    linarith

theorem exists_x_lt (hI : u 0 ∈ P.infected) (hR : 1 < P.R0) :
    ∃ t, 0 < t ∧ (u t).x < P.x₀ := by
  by_contra! hge
  have hδμ := hP.inflow_pos hR
  have hA := hP.A_pos hδμ
  have hr := hP.r_pos
  have hg := hP.γμ_pos
  have hα := hP.α_pos
  have hβI := hP.βI_nonneg
  have hx₀p : 0 < P.x₀ := div_pos hδμ hA
  have hA0 := mul_nonneg hx₀p.le hP.βA_nonneg
  have hI0 := mul_nonneg hx₀p.le hβI
  -- `L = a + c y` grows, for a suitable `c`
  obtain ⟨K, hK⟩ : ∃ K, K = P.x₀ * P.βA + P.x₀ * P.βI / (P.γ + P.μ) * P.α := ⟨_, rfl⟩
  have hKr : P.α + P.κ + P.μ < K := by
    have h1 : P.R0 = K / (P.α + P.κ + P.μ) := by
      rw [Params.R0, hK]; field_simp
    rwa [h1, one_lt_div hr] at hR
  have hK0 : 0 < K := hr.trans hKr
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ((P.α + P.κ + P.μ) / K + 1) / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by
    have := (div_lt_one hK0).2 hKr
    rw [hθ]; linarith
  have hθK : P.α + P.κ + P.μ < θ * K := by
    have h1 : θ * K = ((P.α + P.κ + P.μ) + K) / 2 := by rw [hθ]; field_simp
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = θ * (P.x₀ * P.βI / (P.γ + P.μ)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcg : c * (P.γ + P.μ) = θ * (P.x₀ * P.βI) := by rw [hc]; field_simp
  obtain ⟨k, hk⟩ : ∃ k, k = min (θ * K - (P.α + P.κ + P.μ)) ((1 - θ) * (P.γ + P.μ) / θ) := ⟨_, rfl⟩
  have hk0 : 0 < k := by
    rw [hk]
    have := sub_pos.2 hθ1
    exact lt_min (sub_pos.2 hθK) (by positivity)
  have hk1 : k ≤ θ * K - (P.α + P.κ + P.μ) := hk ▸ min_le_left _ _
  have hk2 : k * c ≤ (1 - θ) * (P.x₀ * P.βI) := by
    refine (mul_le_mul_of_nonneg_right (hk ▸ min_le_right _ _ :
      k ≤ (1 - θ) * (P.γ + P.μ) / θ) hc0).trans_eq ?_
    rw [hc]; field_simp
  have hgrow : ∀ s ∈ admissible, P.x₀ ≤ s.x → k * (s.a + c * s.y)
      ≤ (P.newInfections s - (P.α + P.κ + P.μ) * s.a)
        + c * (P.α * s.a - (P.γ + P.μ) * s.y) := fun s hs hx => by
    have h1 : P.x₀ * (P.βA * s.a + P.βI * s.y) ≤ P.newInfections s :=
      mul_le_mul_of_nonneg_right hx
        (add_nonneg (mul_nonneg hP.βA_nonneg hs.2.1) (mul_nonneg hβI hs.2.2.1))
    have h2 : θ * K ≤ P.x₀ * P.βA + c * P.α := by
      have := mul_le_of_le_one_left hA0 hθ1.le
      rw [hK, hc]; linarith
    have h3 := mul_le_mul_of_nonneg_right (hk1.trans (sub_le_sub_right h2 _)) hs.2.1
    have h4 := mul_le_mul_of_nonneg_right hk2 hs.2.2.1
    have h5 : c * ((P.γ + P.μ) * s.y) = θ * (P.x₀ * P.βI) * s.y := by rw [← hcg]; ring
    linarith
  have hu1 : ∀ {t : ℝ}, 0 ≤ t → 0 < 1 + t := fun ht => by linarith
  have hshift : ∀ {f : ℝ → ℝ} {f' t : ℝ}, 0 ≤ t → HasDerivWithinAt f f' (Ici 0) (1 + t) →
      HasDerivWithinAt (fun t => f (1 + t)) f' (Ici 0) t := fun {f f' t} ht hf => by
    have h1 : HasDerivWithinAt (fun t => 1 + t) 1 (Ici 0) t :=
      ((hasDerivAt_id t).const_add 1).hasDerivWithinAt
    simpa [Function.comp_def] using hf.comp t h1 fun x (hx : 0 ≤ x) => (hu1 hx).le
  have hadm : ∀ {t : ℝ}, 0 ≤ t → u (1 + t) ∈ admissible := fun ht =>
    mem_admissible hP hu h0 (hu1 ht).le
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => -((u (1 + t)).a + c * (u (1 + t)).y))
      (-((P.newInfections (u (1 + t)) - (P.α + P.κ + P.μ) * (u (1 + t)).a)
        + c * (P.α * (u (1 + t)).a - (P.γ + P.μ) * (u (1 + t)).y))) (Ici 0) t := fun t ht =>
    ((hshift ht (hasDeriv_a hu (hu1 ht).le)).fun_add
      ((hshift ht (hasDeriv_y hu (hu1 ht).le)).const_mul c)).fun_neg
  have hL : ∀ t, 0 ≤ t → (u 1).a + c * (u 1).y ≤ (u (1 + t)).a + c * (u (1 + t)).y := by
    intro t ht
    have h1 := le_of_deriv_nonpos hd (fun t ht => ?_) le_rfl ht
    · simp only [add_zero] at h1
      linarith
    · have h2 := hgrow _ (hadm ht) (hge _ (hu1 ht))
      have h3 := (hadm ht).2.1
      have h4 := (hadm ht).2.2.1
      have : 0 ≤ k * ((u (1 + t)).a + c * (u (1 + t)).y) := by positivity
      linarith
  -- so it would become too large
  obtain ⟨ha1, hy1⟩ := infected_pos hP hu h0 hδμ hI one_pos
  obtain ⟨m, hm⟩ : ∃ m, m = k * ((u 1).a + c * (u 1).y) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hT : 0 ≤ (1 + c) / m := by positivity
  have h1 := le_add_of_deriv_le (c := -m) (t := 0) (t' := (1 + c) / m) hd le_rfl hT fun t ht => by
    have h2 := hgrow _ (hadm ht.1) (hge _ (hu1 ht.1))
    have h3 := mul_le_mul_of_nonneg_left (hL t ht.1) hk0.le
    linarith
  have h2 : -m * ((1 + c) / m - 0) = -(1 + c) := by field_simp; ring
  rw [h2, add_zero] at h1
  have h3 := hadm hT
  have h5 : (u (1 + (1 + c) / m)).x = 1 - (u (1 + (1 + c) / m)).a - (u (1 + (1 + c) / m)).y
    - (u (1 + (1 + c) / m)).z := rfl
  have h6 : (u (1 + (1 + c) / m)).a ≤ 1 := by linarith [h3.1, h3.2.2.1, h3.2.2.2]
  have h7 : (u (1 + (1 + c) / m)).y ≤ 1 := by linarith [h3.1, h3.2.1, h3.2.2.2]
  have h8 := mul_le_mul_of_nonneg_left h7 hc0
  have h9 : 0 < c * (u 1).y + (u 1).a := by positivity
  linarith

end

end SIRS.VaccinatedStages
