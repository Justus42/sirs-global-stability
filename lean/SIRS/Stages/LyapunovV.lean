module

public import SIRS.Demography.LyapunovV
public import SIRS.Stages.Equilibrium

@[expose] public section

/-!
# Any number of stages: the function `V`

  `V = ∑ i, c i * G (x i) + ∑ j, ∑ q, w j q * G (I j q) + ∑ i, c i * δ i * N* i / (δ i + μ i) * G (z i)`

with `G r = r - r* - r* * log (r / r*)`; for `r* = 0` this is `G r = r`. The weight `w j q` is the
expected number of infections that a person in stage `q` of city `j` will still cause, where an
infection in city `i` counts `c i * x* i` (`Params.value`). The `c i > 0` are chosen such that
`c j = ∑ i, c i * x* i * nextGen i j`.

* `value_deriv`: the linear part of the derivative, for any weights.
* `Vdot_le`: `V' ≤ -∑ i, c i * loss i` with an explicit `loss i ≥ 0`, without any condition on the
  rates. The stages enter only through `stage_bound`, which holds for any course of the infection.
* `loss_eq_zero`: `loss i = 0` only if `x i = x* i` and `z i = z* i`.
-/

open Set Filter Topology

namespace SIRS.Stages

/-- `G r = r - a - a * log (r / a)`; for `a = 0` this is `r`. -/
noncomputable def goh (a r : ℝ) : ℝ := r - a - a * Real.log (r / a)

theorem goh_zero (r : ℝ) : goh 0 r = r := by simp [goh]

theorem goh_self (a : ℝ) : goh a a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [goh]
  · simp [goh, div_self h]

theorem goh_nonneg' {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (h : 0 < a → 0 < r) : 0 ≤ goh a r := by
  rcases ha.eq_or_lt with rfl | ha
  · rwa [goh_zero]
  · exact goh_nonneg ha (h ha)

theorem goh_eq_zero {a r : ℝ} (ha : 0 ≤ a) (h : 0 < a → 0 < r) (h0 : goh a r = 0) : r = a := by
  rcases ha.eq_or_lt with rfl | ha
  · rwa [goh_zero] at h0
  · by_contra hne
    exact (goh_pos ha (h ha) hne).ne' h0

theorem hasDerivWithinAt_goh {f : ℝ → ℝ} {f' a t : ℝ} {S : Set ℝ} (hf : HasDerivWithinAt f f' S t)
    (h : a ≠ 0 → f t ≠ 0) : HasDerivWithinAt (fun τ => goh a (f τ)) ((1 - a / f t) * f') S t := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa [goh] using hf
  · have h1 := h ha
    have h2 := (hf.div_const a).log (div_ne_zero h1 ha)
    refine ((hf.sub_const a).sub (h2.const_mul a)).congr_deriv ?_
    field_simp

/-- One flow of people, of size `t * a` at the equilibrium: from a group with ratio `r / a` into a
group with ratio `q / b`. -/
theorem flow_le {t a r b q : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hra : 0 < a → 0 < r) (hqb : 0 < b → 0 < q) (hab : 0 < t * a → 0 < b) :
    t * a - b / q * (t * r) ≤ t * a * (Real.log (q / b) - Real.log (r / a)) := by
  rcases (mul_nonneg ht ha).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg (div_nonneg hb hq) (mul_nonneg ht hr))
  · have ha' : 0 < a := pos_of_mul_pos_right h ht
    have hr' := hra ha'
    have hb' := hab h
    have hq' := hqb hb'
    have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hr' ha') (div_pos hq' hb'))
    rw [Real.log_div (div_pos hr' ha').ne' (div_pos hq' hb').ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : t * a * (r / a / (q / b) - 1) = b / q * (t * r) - t * a := by field_simp
    linarith

/-- **The infected stages of one city.** `I` are the stages, `J` the new infections, `IE` and `JE`
their values at the equilibrium, `w` the weights and `Q` the source of the weights. No condition on
the rates `T`, `R` is used. -/
theorem stage_bound {α : Type*} [Fintype α] {T : Matrix α α ℝ} {R b w Q I IE : α → ℝ} {J JE : ℝ}
    (hT : ∀ p q, 0 ≤ T p q) (hb : ∀ q, 0 ≤ b q) (hw : ∀ q, 0 ≤ w q) (hI : ∀ q, 0 ≤ I q)
    (hIE : ∀ q, 0 ≤ IE q) (hpos : ∀ q, 0 < IE q → 0 < I q) (hJ : 0 < J) (hJE : 0 < JE)
    (hwR : ∀ q, R q * w q = Q q + ∑ p, T q p * w p)
    (hE : ∀ q, b q * JE + ∑ p, T p q * IE p = R q * IE q) :
    ∑ q, w q * (R q * IE q - IE q / I q * (b q * J + ∑ p, T p q * I p))
      ≤ ∑ q, Q q * IE q * Real.log (I q / IE q)
        - (∑ q, b q * w q) * JE * Real.log (J / JE) := by
  have hflow : ∀ q, 0 < b q * JE + ∑ p, T p q * IE p → 0 < IE q := fun q h =>
    (hIE q).lt_of_ne' fun h0 => by rw [hE, h0, mul_zero] at h; exact lt_irrefl _ h
  have h1 : ∀ q, R q * IE q - IE q / I q * (b q * J + ∑ p, T p q * I p)
      ≤ b q * JE * (Real.log (I q / IE q) - Real.log (J / JE))
        + ∑ p, T p q * IE p * (Real.log (I q / IE q) - Real.log (I p / IE p)) := fun q => by
    have hs : ∀ p ∈ Finset.univ, 0 ≤ T p q * IE p := fun p _ => mul_nonneg (hT p q) (hIE p)
    have h2 := flow_le (hb q) hJE.le hJ.le (hIE q) (hI q) (fun _ => hJ) (hpos q) fun h =>
      hflow q (add_pos_of_pos_of_nonneg h (Finset.sum_nonneg hs))
    have h3 : ∑ p, (T p q * IE p - IE q / I q * (T p q * I p))
        ≤ ∑ p, T p q * IE p * (Real.log (I q / IE q) - Real.log (I p / IE p)) :=
      Finset.sum_le_sum fun p _ => flow_le (hT p q) (hIE p) (hI p) (hIE q) (hI q) (hpos p) (hpos q)
        fun h => hflow q (add_pos_of_nonneg_of_pos (mul_nonneg (hb q) hJE.le)
          (h.trans_le (Finset.single_le_sum hs (Finset.mem_univ p))))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
    rw [← hE q]
    linarith
  refine (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (h1 q) (hw q)).trans (le_of_eq ?_)
  -- the logarithms: use the balance of the stages and the equation for the weights
  have h2 : ∀ q, w q * (b q * JE * (Real.log (I q / IE q) - Real.log (J / JE))
        + ∑ p, T p q * IE p * (Real.log (I q / IE q) - Real.log (I p / IE p)))
      = w q * R q * IE q * Real.log (I q / IE q) - b q * w q * JE * Real.log (J / JE)
        - ∑ p, T p q * w q * (IE p * Real.log (I p / IE p)) := fun q => by
    have h3 : ∑ p, T p q * IE p * (Real.log (I q / IE q) - Real.log (I p / IE p))
        = (∑ p, T p q * IE p) * Real.log (I q / IE q)
          - ∑ p, T p q * (IE p * Real.log (I p / IE p)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have h4 : ∑ p, T p q * w q * (IE p * Real.log (I p / IE p))
        = w q * ∑ p, T p q * (IE p * Real.log (I p / IE p)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h3, h4]
    linear_combination (w q * Real.log (I q / IE q)) * hE q
  simp only [h2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun q p => T p q * w q * (IE p * Real.log (I p / IE p)))]
  simp only [← Finset.sum_mul]
  have h5 : ∑ q, w q * R q * IE q * Real.log (I q / IE q)
      = ∑ q, Q q * IE q * Real.log (I q / IE q)
        + ∑ q, (∑ p, T q p * w p) * (IE q * Real.log (I q / IE q)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by
      linear_combination (IE q * Real.log (I q / IE q)) * hwR q
  rw [h5]
  ring

/-- The logarithm of a weighted mean is at least the mean of the logarithms. -/
theorem log_sum_le {α : Type*} [Fintype α] {W I IE : α → ℝ} (hW : ∀ q, 0 ≤ W q) (hI : ∀ q, 0 ≤ I q)
    (hIE : ∀ q, 0 ≤ IE q) (hpos : ∀ q, 0 < IE q → 0 < I q) (h : 0 < ∑ q, W q * I q)
    (hE : 0 < ∑ q, W q * IE q) :
    ∑ q, W q * IE q * Real.log (I q / IE q)
      ≤ (∑ q, W q * IE q) * Real.log ((∑ q, W q * I q) / ∑ q, W q * IE q) := by
  set F := ∑ q, W q * I q
  set FE := ∑ q, W q * IE q with hFE
  have h1 : ∀ q, W q * IE q * Real.log (I q / IE q)
      ≤ W q * IE q * Real.log (F / FE) + (FE / F * (W q * I q) - W q * IE q) := fun q => by
    rcases (hIE q).eq_or_lt with h0 | h0
    · rw [← h0]
      have := mul_nonneg (div_nonneg hE.le h.le) (mul_nonneg (hW q) (hI q))
      simpa using this
    · have h2 := Real.log_le_sub_one_of_pos (div_pos (div_pos (hpos q h0) h0) (div_pos h hE))
      rw [Real.log_div (div_pos (hpos q h0) h0).ne' (div_pos h hE).ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hW q) h0.le)
      have h4 : W q * IE q * (I q / IE q / (F / FE) - 1) = FE / F * (W q * I q) - W q * IE q := by
        field_simp
      linarith
  refine (Finset.sum_le_sum fun q _ => h1 q).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change FE * _ + (FE / F * F - FE) = _
  rw [div_mul_cancel₀ _ h.ne']
  ring

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype ι]
  {P : Params κ}

/-! ### The weights of the stages -/

/-- The expected number of infections that a person in stage `q` of city `j` will still cause, where
an infection in city `i` counts `a i`. -/
noncomputable def Params.value (P : Params κ) (a : ι → ℝ) (j : ι) (q : κ j) : ℝ :=
  ∑ i, a i * P.offspring i j q

variable {a : ι → ℝ}

theorem Params.Valid.value_nonneg (hP : P.Valid) (ha : ∀ i, 0 ≤ a i) (j : ι) (q : κ j) :
    0 ≤ P.value a j q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hP.offspring_nonneg i j q)

theorem Params.Valid.outRate_mul_value (hP : P.Valid) (a : ι → ℝ) (j : ι) (q : κ j) :
    P.outRate j q * P.value a j q
      = ∑ i, a i * P.W i j q + ∑ p, P.T j q p * P.value a j p := by
  simp only [Params.value, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := κ j)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ p, P.T j q p * (a i * P.offspring i j p)
      = a i * ∑ p, P.T j q p * P.offspring i j p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h1]
  linear_combination a i * hP.outRate_mul_offspring i j q

/-- Whoever infects somebody now has a positive weight. -/
theorem Params.Valid.value_pos (hP : P.Valid) (ha : ∀ i, 0 < a i) {i j : ι} {q : κ j}
    (h : 0 < P.W i j q) : 0 < P.value a j q := by
  have h1 := hP.outRate_mul_value a j q
  have h2 : a i * P.W i j q ≤ ∑ i, a i * P.W i j q := Finset.single_le_sum
    (f := fun i => a i * P.W i j q) (fun i _ => mul_nonneg (ha i).le (hP.W_nonneg i j q))
    (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ p, P.T j q p * P.value a j p := Finset.sum_nonneg fun p _ =>
    mul_nonneg (hP.T_nonneg j q p) (hP.value_nonneg (fun i => (ha i).le) j p)
  have h4 := mul_pos (ha i) h
  exact pos_of_mul_pos_right (by linarith) (hP.outRate_pos j q).le

omit [∀ i, DecidableEq (κ i)] in
theorem sum_force (P : Params κ) (a : ι → ℝ) (s : State κ) :
    ∑ j, ∑ q, (∑ i, a i * P.W i j q) * s.I j q = ∑ i, a i * P.force s i := by
  simp only [Params.force, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun q _ => by ring

/-- **The linear part of the derivative.** New infections add to the total value, and infecting others
uses it up. -/
theorem value_deriv (hP : P.Valid) (a : ι → ℝ) (s : State κ) :
    ∑ j, ∑ q, P.value a j q * P.dI s j q
      = ∑ j, (∑ i, a i * P.nextGen i j) * P.newInf s j - ∑ i, a i * P.force s i := by
  rw [← sum_force, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∑ i, a i * P.nextGen i j = ∑ q, P.b j q * P.value a j q := by
    simp only [Params.nextGen, Params.value, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ q, P.value a j q * ∑ p, P.T j p q * s.I j p
      = ∑ p, (∑ q, P.T j p q * P.value a j q) * s.I j p := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ q, P.value a j q * P.dI s j q = ∑ q, P.b j q * P.value a j q * P.newInf s j
      + ∑ q, P.value a j q * ∑ p, P.T j p q * s.I j p
      - ∑ q, P.outRate j q * P.value a j q * s.I j q := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by simp only [Params.dI]; ring
  rw [h3, h2, h1, ← Finset.sum_mul, add_sub_assoc, ← Finset.sum_sub_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun q _ => by rw [hP.outRate_mul_value]; ring

/-! ### `V` and its derivative -/

/-- The function `V`; `e` is the equilibrium. -/
noncomputable def V (P : Params κ) (c : ι → ℝ) (e s : State κ) : ℝ :=
  ∑ i, (c i * goh (e.x i) (s.x i)
      + c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i))
    + ∑ j, ∑ q, P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q)

/-- The derivative of `V` along the model. -/
noncomputable def Vdot (P : Params κ) (c : ι → ℝ) (e s : State κ) : ℝ :=
  ∑ i, (c i * ((1 - e.x i / s.x i) * -(∑ q, P.dI s i q + P.dz s i))
      + c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * ((1 - e.z i / s.z i) * P.dz s i))
    + ∑ j, ∑ q, P.value (fun i => c i * e.x i) j q * ((1 - e.I j q / s.I j q) * P.dI s j q)

/-- The states on which `V` is used: `x i`, `z i` and all stages that are present at the equilibrium
are positive. The other stages may be empty or not. -/
def good (e : State κ) : Set (State κ) :=
  {s | s ∈ admissible κ ∧ (∀ i, 0 < s.x i ∧ 0 < s.z i) ∧ ∀ i q, 0 < e.I i q → 0 < s.I i q}

/-- What `V` loses in city `i`, for births and deaths and for the loss of immunity. -/
noncomputable def loss (P : Params κ) (e s : State κ) (i : ι) : ℝ :=
  P.μ i * (hfun (e.x i / s.x i) + e.x i * hfun (s.x i / e.x i))
    + P.δ i * e.z i * ((1 - s.x i) * (hfun (s.z i / e.z i / (s.x i / e.x i))
        + hfun (e.z i / s.z i)) + s.x i * hfun (e.x i / s.x i))

variable {e s : State κ}

omit [Fintype ι] in
theorem loss_nonneg (hP : P.Valid) (he : e ∈ good e) (hsa : s ∈ admissible κ)
    (hs : ∀ i, 0 < s.x i ∧ 0 < s.z i) (i : ι) :
    0 ≤ loss P e s i ∧ (loss P e s i = 0 → s.x i = e.x i ∧ s.z i = e.z i) := by
  obtain ⟨X0, Z0⟩ := he.2.1 i
  obtain ⟨x0, z0⟩ := hs i
  have h1 := hfun_nonneg (div_pos X0 x0)
  have h2 := hfun_nonneg (div_pos x0 X0)
  have h3 := hfun_nonneg (div_pos (div_pos z0 Z0) (div_pos x0 X0))
  have h4 := hfun_nonneg (div_pos Z0 z0)
  have hx1 : 0 < 1 - s.x i := by linarith [s.x_add_N_add_z i, N_nonneg hsa i]
  have hD : 0 < P.δ i * e.z i := mul_pos (hP.δ_pos i) Z0
  have k1 : 0 ≤ P.μ i * (hfun (e.x i / s.x i) + e.x i * hfun (s.x i / e.x i)) :=
    mul_nonneg (hP.μ_nonneg i) (add_nonneg h1 (mul_nonneg X0.le h2))
  have k2 : 0 ≤ (1 - s.x i) * (hfun (s.z i / e.z i / (s.x i / e.x i)) + hfun (e.z i / s.z i)) :=
    mul_nonneg hx1.le (add_nonneg h3 h4)
  have k3 : 0 ≤ s.x i * hfun (e.x i / s.x i) := mul_nonneg x0.le h1
  have k4 := mul_nonneg hD.le (add_nonneg k2 k3)
  refine ⟨add_nonneg k1 k4, fun h => ?_⟩
  have h5 := (mul_eq_zero.1 (by unfold loss at h; linarith :
    P.δ i * e.z i * ((1 - s.x i) * (hfun (s.z i / e.z i / (s.x i / e.x i)) + hfun (e.z i / s.z i))
      + s.x i * hfun (e.x i / s.x i)) = 0)).resolve_left hD.ne'
  have h6 : hfun (e.x i / s.x i) = 0 :=
    (mul_eq_zero.1 (by linarith : s.x i * hfun (e.x i / s.x i) = 0)).resolve_left x0.ne'
  have h7 := (mul_eq_zero.1 (by linarith : (1 - s.x i)
    * (hfun (s.z i / e.z i / (s.x i / e.x i)) + hfun (e.z i / s.z i)) = 0)).resolve_left hx1.ne'
  have h8 : hfun (e.z i / s.z i) = 0 := by linarith
  constructor
  · by_contra hne
    exact (hfun_pos (div_pos X0 x0) fun h => hne ((div_eq_one_iff_eq x0.ne').1 h).symm).ne' h6
  · by_contra hne
    exact (hfun_pos (div_pos Z0 z0) fun h => hne ((div_eq_one_iff_eq z0.ne').1 h).symm).ne' h8

theorem equilibrium_eqs (hP : P.Valid) (hF : P.field e = 0) (i : ι) :
    P.newInf e i = P.μ i * (1 - e.x i) + P.δ i * e.z i ∧
      P.r i * e.N i = (P.δ i + P.μ i) * e.z i := by
  have h1 : P.dz e i = 0 := congrFun (congrArg Prod.snd hF) i
  have h2 : ∀ q, P.dI e i q = 0 := fun q => congrFun (congrFun (congrArg Prod.fst hF) i) q
  have h3 := P.dx_eq e (hP.b_sum i)
  simp only [h1, h2, Finset.sum_const_zero, add_zero, neg_zero] at h3
  exact ⟨by linarith, sub_eq_zero.1 h1⟩

/-- Births, deaths and loss of immunity in one city. The stages enter only through their sum. -/
theorem city_identity (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ good e) (hs : s ∈ good e)
    (i : ι) : -(P.newInf e i * Real.log (s.x i / e.x i))
        + (1 - e.x i / s.x i) * (P.μ i * (1 - s.x i) + P.δ i * s.z i)
        + P.δ i * e.N i / (P.δ i + P.μ i) * ((1 - e.z i / s.z i) * P.dz s i)
      = -loss P e s i := by
  obtain ⟨X0, Z0⟩ := he.2.1 i
  obtain ⟨x0, z0⟩ := hs.2.1 i
  obtain ⟨hJ, hz⟩ := equilibrium_eqs hP hF i
  have hδμ := hP.δμ_pos i
  have N0 : 0 < e.N i := pos_of_mul_pos_right (hz ▸ mul_pos hδμ Z0) (hP.r_pos i).le
  obtain ⟨a, ha⟩ : ∃ a, a = s.x i / e.x i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s.N i / e.N i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = s.z i / e.z i := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ div_pos x0 X0
  have w0 : 0 < w := hw ▸ div_pos z0 Z0
  have hx' : s.x i = e.x i * a := by rw [ha, mul_div_cancel₀ _ X0.ne']
  have hN' : s.N i = e.N i * v := by rw [hv, mul_div_cancel₀ _ N0.ne']
  have hz' : s.z i = e.z i * w := by rw [hw, mul_div_cancel₀ _ Z0.ne']
  have hxi : e.x i / s.x i = 1 / a := by rw [hx']; field_simp
  have hzi : e.z i / s.z i = 1 / w := by rw [hz']; field_simp
  have h1 := Demography.demography_identity (e.x i) a0
  have h2 := Demography.waning_identity (X := e.x i) (Y := e.N i) (v := v) a0 w0 (by
    have := s.x_add_N_add_z i
    have := e.x_add_N_add_z i
    rw [← hx', ← hN']
    have h3 : 1 - e.x i - e.N i = e.z i := by linarith
    rw [h3, ← hz']
    linarith)
  have h3 : P.δ i * e.N i / (P.δ i + P.μ i) * ((1 - 1 / w) * P.dz s i)
      = P.δ i * e.z i * (e.N i * ((1 - 1 / w) * (v - w))) := by
    have : P.dz s i = (P.δ i + P.μ i) * e.z i * (v - w) := by
      simp only [Params.dz]
      rw [hN', hz']
      linear_combination v * hz
    rw [this]
    field_simp
  unfold loss
  rw [← ha, ← hw, hxi, hzi, h3, hJ, hz', hx']
  linear_combination P.μ i * h1 + P.δ i * e.z i * h2

omit [∀ i, DecidableEq (κ i)] in
/-- The people who infect at the equilibrium are there in every state of `good e`. -/
theorem force_pos_of_good {P : Params κ} (hW : ∀ i j q, 0 ≤ P.W i j q) (hs : s ∈ good e) {i : ι}
    (h : 0 < P.force e i) (he : ∀ j q, 0 ≤ e.I j q) : 0 < P.force s i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have h1 : 0 < P.W i j q := (hW i j q).lt_of_ne' (left_ne_zero_of_mul hq)
  have h2 := hs.2.2 j q ((he j q).lt_of_ne' (right_ne_zero_of_mul hq))
  have h3 : ∀ j, ∀ q ∈ Finset.univ, 0 ≤ P.W i j q * s.I j q := fun j q _ =>
    mul_nonneg (hW i j q) ((hs.1 j).2.1 q)
  exact (mul_pos h1 h2).trans_le ((Finset.single_le_sum (h3 j) (Finset.mem_univ q)).trans
    (Finset.single_le_sum (f := fun j => ∑ q, P.W i j q * s.I j q)
      (fun j _ => Finset.sum_nonneg (h3 j)) (Finset.mem_univ j)))

/-- **`V` decreases**, at least by the losses of the single cities. No condition on the rates. -/
theorem Vdot_le (hP : P.Valid) {c : ι → ℝ} (hc0 : ∀ i, 0 < c i)
    (hc : ∀ j, ∑ i, c i * e.x i * P.nextGen i j = c j) (hF : P.field e = 0) (he : e ∈ good e)
    (hforce : ∀ i, 0 < P.force e i) (hs : s ∈ good e) :
    Vdot P c e s ≤ -∑ i, c i * loss P e s i := by
  have hJE : ∀ i, 0 < P.newInf e i := fun i => mul_pos (he.2.1 i).1 (hforce i)
  have hf : ∀ i, 0 < P.force s i := fun i =>
    force_pos_of_good hP.W_nonneg hs (hforce i) fun j q => (he.1 j).2.1 q
  have hJ : ∀ i, 0 < P.newInf s i := fun i => mul_pos (hs.2.1 i).1 (hf i)
  have ha : ∀ i, 0 ≤ c i * e.x i := fun i => (mul_pos (hc0 i) (he.2.1 i).1).le
  obtain ⟨w, hw⟩ : ∃ w : (j : ι) → κ j → ℝ, w = P.value fun i => c i * e.x i := ⟨_, rfl⟩
  have hw0 : ∀ j q, 0 ≤ w j q := fun j q => hw ▸ hP.value_nonneg ha j q
  have hbw : ∀ j, ∑ q, P.b j q * w j q = c j := fun j => by
    rw [← hc j, hw]
    simp only [Params.nextGen, Params.value, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
  -- the stages, city by city
  have h1 : ∀ j, ∑ q, w j q * (P.outRate j q * e.I j q - e.I j q / s.I j q
        * (P.b j q * P.newInf s j + ∑ p, P.T j p q * s.I j p))
      ≤ ∑ q, (∑ i, c i * e.x i * P.W i j q) * e.I j q * Real.log (s.I j q / e.I j q)
        - c j * P.newInf e j * Real.log (P.newInf s j / P.newInf e j) := fun j => by
    rw [← hbw j]
    exact stage_bound (hP.T_nonneg j) (hP.b_nonneg j) (hw0 j) (hs.1 j).2.1 (he.1 j).2.1
      (hs.2.2 j) (hJ j) (hJE j) (fun q => by rw [hw]; exact hP.outRate_mul_value _ j q) fun q => by
        have : P.dI e j q = 0 := congrFun (congrFun (congrArg Prod.fst hF) j) q
        rw [Params.dI] at this
        linarith
  -- the logarithms of the infecting stages, summed over all cities
  have h2 : ∑ j, ∑ q, (∑ i, c i * e.x i * P.W i j q) * e.I j q * Real.log (s.I j q / e.I j q)
      ≤ ∑ i, c i * P.newInf e i * Real.log (P.force s i / P.force e i) := by
    have h3 := sum_force P (fun i => c i * e.x i)
      ((fun j q => e.I j q * Real.log (s.I j q / e.I j q), 0) : State κ)
    refine le_trans (le_of_eq ?_) (h3.le.trans (Finset.sum_le_sum fun i _ => ?_))
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by
        rw [mul_assoc]; rfl
    · have h4 := log_sum_le (α := Σ j, κ j) (W := fun p => P.W i p.1 p.2)
        (I := fun p => s.I p.1 p.2) (IE := fun p => e.I p.1 p.2) (fun p => hP.W_nonneg i p.1 p.2)
        (fun p => (hs.1 p.1).2.1 p.2) (fun p => (he.1 p.1).2.1 p.2) (fun p => hs.2.2 p.1 p.2)
        (by rw [Fintype.sum_sigma]; exact hf i) (by rw [Fintype.sum_sigma]; exact hforce i)
      simp only [Fintype.sum_sigma] at h4
      have h5 : P.force ((fun j q => e.I j q * Real.log (s.I j q / e.I j q), 0) : State κ) i
          = ∑ j, ∑ q, P.W i j q * e.I j q * Real.log (s.I j q / e.I j q) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
      rw [h5]
      calc c i * e.x i * ∑ j, ∑ q, P.W i j q * e.I j q * Real.log (s.I j q / e.I j q)
          ≤ c i * e.x i * (P.force e i * Real.log (P.force s i / P.force e i)) :=
            mul_le_mul_of_nonneg_left h4 (ha i)
        _ = _ := by simp only [Params.newInf, Params.force]; ring
  have h3 := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j)
  rw [Finset.sum_sub_distrib] at h3
  -- the linear part
  have h4 := value_deriv hP (fun i => c i * e.x i) s
  simp only [hc, ← hw] at h4
  have h5 : ∑ j, ∑ q, w j q * ((1 - e.I j q / s.I j q) * P.dI s j q)
      = ∑ j, ∑ q, w j q * P.dI s j q
        + ∑ j, ∑ q, w j q * (P.outRate j q * e.I j q - e.I j q / s.I j q
          * (P.b j q * P.newInf s j + ∑ p, P.T j p q * s.I j p)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
    have h6 : e.I j q / s.I j q * (P.outRate j q * s.I j q) = P.outRate j q * e.I j q := by
      rcases ((he.1 j).2.1 q).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have := (hs.2.2 j q h0).ne'
        field_simp
    rw [← h6]
    simp only [Params.dI]
    ring
  rw [Vdot, ← hw, h5, h4]
  have h6 : ∀ i, c i * ((1 - e.x i / s.x i) * -(∑ q, P.dI s i q + P.dz s i))
        + c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * ((1 - e.z i / s.z i) * P.dz s i)
      = -(c i * P.newInf s i) + c i * e.x i * P.force s i
        + c i * P.newInf e i * Real.log (P.newInf s i / P.newInf e i)
        - c i * P.newInf e i * Real.log (P.force s i / P.force e i) - c i * loss P e s i :=
    fun i => by
      have x0 := (hs.2.1 i).1
      have X0 := (he.2.1 i).1
      have h7 : P.newInf s i / P.newInf e i
          = s.x i / e.x i * (P.force s i / P.force e i) := by
        change s.x i * P.force s i / (e.x i * P.force e i) = _
        rw [mul_div_mul_comm]
      have h8 : (1 - e.x i / s.x i) * P.newInf s i = P.newInf s i - e.x i * P.force s i := by
        change (1 - e.x i / s.x i) * (s.x i * P.force s i) = s.x i * P.force s i - _
        field_simp
      rw [h7, Real.log_mul (div_pos x0 X0).ne' (div_pos (hf i) (hforce i)).ne',
        P.dx_eq s (hP.b_sum i)]
      linear_combination c i * city_identity hP hF he hs i - c i * h8
  simp only [h6, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  linarith

end SIRS.Stages
