module

public import SIRS.FatalNetwork.Counterexample.Reduced
public import SIRS.FatalNetwork.Main

/-!
# The network of the counterexample

The cities are `M j` and `C j` for the pairs `j`. City `M j` is infected by `C (pr j)` only, and `C j` by `M j` only.
All rates are functions of one large number `K`.

* In all cities the birth rate is `1 / K`, people recover from both infectious stages with the rate `K - 1 / K`, and
  both stages are equally infectious.
* In the cities `M` the susceptible are vaccinated (rate `K ^ 4`), the immune die from the additional causes (rate
  `m * K ^ 2`) and lose their immunity (rate about `K ^ 5`). In the cities `C` these three rates are zero.

Main results: `net_valid`, `one_lt_R0`, and `solves_red`: the numbers `red` of a solution, with both infectious stages
added up, solve the reduced system of `Reduced.lean`.

The cities are indexed by a type `α` with `e : α ≃ ι ⊕ ι`, where `inl j` stands for `M j` and `inr j` for `C j`.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.FatalNetwork.Counterexample

open SIRS.Unified.Unordered.Counterexample (m c)

variable {ι α : Type*} [DecidableEq ι]

/-- Reciprocals of the equilibrium values of the susceptible, the infected and the immune in the cities `M`. -/
noncomputable def aM (K : ℝ) : Fin 3 → ℝ :=
  ![K ^ 2 * (1 + m * K) / (K - 1), K * (1 + m * K) / (K - 1), K ^ 2 * (1 + m * K)]

/-- Reciprocals of the equilibrium values of the susceptible and the infected in the cities `C`. -/
noncomputable def aC (K : ℝ) : Fin 2 → ℝ := ![1 + c * K, K * (1 + c * K) / c]

/-- Infection rates. -/
noncomputable def ringW (K : ℝ) (pr : ι → ι) : ι ⊕ ι → ι ⊕ ι → ℝ
  | .inl j, .inr i => if i = pr j then K ^ 2 * aC K 1 else 0
  | .inr j, .inl i => if i = j then c * aM K 1 else 0
  | _, _ => 0

/-- The rate of loss of immunity in the cities `M`. -/
noncomputable def loss (K : ℝ) : ℝ := (K - 1) * (K ^ 4 + K ^ 2 - 1) - m * K ^ 2 - 1 / K

/-- The network. -/
noncomputable def net (K : ℝ) (pr : ι → ι) (e : α ≃ ι ⊕ ι) : Params α where
  WA := Matrix.of fun a b => ringW K pr (e a) (e b)
  WI := Matrix.of fun a b => ringW K pr (e a) (e b)
  α _ := 1
  κ _ := K - 1 / K
  γ _ := K - 1 / K
  δ a := Sum.elim (fun _ => loss K) (fun _ => 0) (e a)
  ν a := Sum.elim (fun _ => K ^ 4) (fun _ => 0) (e a)
  μ _ := 1 / K
  p _ := 0
  dA _ := 0
  dY _ := 0
  dZ a := Sum.elim (fun _ => m * K ^ 2) (fun _ => 0) (e a)

/-- The five numbers per pair of the reduced system. -/
noncomputable def red (K : ℝ) (e : α ≃ ι ⊕ ι) (s : State α) : Fin 5 → ι → ℝ
  | 0 => fun j => aM K 0 * s.x (e.symm (.inl j))
  | 1 => fun j => aM K 1 * (s.a (e.symm (.inl j)) + s.y (e.symm (.inl j)))
  | 2 => fun j => aM K 2 * s.z (e.symm (.inl j))
  | 3 => fun j => aC K 0 * s.x (e.symm (.inr j))
  | 4 => fun j => aC K 1 * (s.a (e.symm (.inr j)) + s.y (e.symm (.inr j)))

/-- A state with given five numbers per pair. All infected are in the first stage, and nobody is immune in the
cities `C`. -/
noncomputable def lift (K : ℝ) (e : α ≃ ι ⊕ ι) (r : Fin 5 → ι → ℝ) : State α :=
  (fun k => Sum.elim (fun j => r 0 j / aM K 0) (fun j => r 3 j / aC K 0) (e k),
    fun k => Sum.elim (fun j => r 1 j / aM K 1) (fun j => r 4 j / aC K 1) (e k), 0,
    fun k => Sum.elim (fun j => r 2 j / aM K 2) (fun _ => 0) (e k))

/-- The equilibrium with infection. -/
noncomputable def eq (K : ℝ) (e : α ≃ ι ⊕ ι) : State α :=
  (fun k => Sum.elim (fun _ => 1 / aM K 0) (fun _ => 1 / aC K 0) (e k),
    fun k => Sum.elim (fun _ => K / (K + 1) / aM K 1) (fun _ => K / (K + 1) / aC K 1) (e k),
    fun k => Sum.elim (fun _ => 1 / (K + 1) / aM K 1) (fun _ => 1 / (K + 1) / aC K 1) (e k),
    fun k => Sum.elim (fun _ => 1 / aM K 2) (fun _ => (K ^ 2 - 1) / aC K 1) (e k))

variable {K : ℝ} {pr : ι → ι} {e : α ≃ ι ⊕ ι}

theorem m_pos : 0 < m := by unfold m; norm_num

theorem c_pos : 0 < c := by unfold c; norm_num

theorem aM_pos (hK : 10 ^ 32 ≤ K) (i : Fin 3) : 0 < aM K i := by
  obtain ⟨h1, h2⟩ := K_facts hK
  have := m_pos
  fin_cases i
  · change 0 < K ^ 2 * (1 + m * K) / (K - 1); positivity
  · change 0 < K * (1 + m * K) / (K - 1); positivity
  · change 0 < K ^ 2 * (1 + m * K); positivity

theorem aC_pos (hK : 10 ^ 32 ≤ K) (i : Fin 2) : 0 < aC K i := by
  obtain ⟨h1, h2⟩ := K_facts hK
  have := c_pos
  fin_cases i
  · change 0 < 1 + c * K; positivity
  · change 0 < K * (1 + c * K) / c; positivity

theorem recovery_pos (hK : 10 ^ 32 ≤ K) : 0 < K - 1 / K := by
  have h1 : (10 : ℝ) ≤ K := le_trans (by norm_num) hK
  have : 1 / K ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

theorem loss_pos (hK : 10 ^ 32 ≤ K) : 0 < loss K := by
  have h1 : (10 : ℝ) ≤ K := le_trans (by norm_num) hK
  have h2 : 1 / K ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h3 : (10 : ℝ) * 10 ≤ K ^ 2 := by nlinarith
  have h4 : 1 * (K ^ 4 + K ^ 2 - 1) ≤ (K - 1) * (K ^ 4 + K ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  unfold loss m; nlinarith

theorem net_irreducible (hK : 10 ^ 32 ≤ K) (hpr : ∀ i j, ∃ n : ℕ, pr^[n] i = j) :
    ((net K pr e).WA + (net K pr e).WI).IsIrreducible := by
  obtain ⟨h1, h2⟩ := K_facts hK
  have hc := c_pos
  have a1 := aM_pos hK 1; have b1 := aC_pos hK 1
  have w1 : 0 < K ^ 2 * aC K 1 := by positivity
  have w2 : 0 < c * aM K 1 := by positivity
  refine ⟨fun a b => ?_, ?_⟩
  · change 0 ≤ ringW K pr (e a) (e b) + ringW K pr (e a) (e b)
    rcases e a with i | i <;> rcases e b with j | j <;> simp only [ringW] <;> (try split_ifs) <;> linarith
  · let _ := Matrix.toQuiver ((net K pr e).WA + (net K pr e).WI)
    -- one step around the ring, first half and second half
    have e1 : ∀ j, e.symm (.inl j) ⟶ e.symm (.inr (pr j)) := fun j =>
      ⟨by change 0 < ringW K pr (e _) (e _) + ringW K pr (e _) (e _); simpa [ringW] using w1⟩
    have e2 : ∀ j, e.symm (.inr j) ⟶ e.symm (.inl j) := fun j =>
      ⟨by change 0 < ringW K pr (e _) (e _) + ringW K pr (e _) (e _); simpa [ringW] using w2⟩
    have steps : ∀ (n : ℕ) i, Nonempty (Quiver.Path (e.symm (.inr i)) (e.symm (.inr (pr^[n] i)))) := fun n => by
      induction n with
      | zero => exact fun i => ⟨Quiver.Path.nil⟩
      | succ n ih => exact fun i => ⟨(((e2 i).toPath).cons (e1 i)).comp (ih (pr i)).some⟩
    have CC : ∀ i j, Nonempty (Quiver.Path (e.symm (.inr i)) (e.symm (.inr j))) := fun i j => by
      obtain ⟨n, hn⟩ := hpr i j; exact hn ▸ steps n i
    have start : ∀ a, ∃ i, ∃ p : Quiver.Path a (e.symm (.inr i)), 0 < p.length := fun a => by
      obtain ⟨k, rfl⟩ := e.symm.surjective a
      rcases k with i | i
      · exact ⟨pr i, (e1 i).toPath, by simp⟩
      · exact ⟨pr i, ((e2 i).toPath).cons (e1 i), by simp⟩
    have stop : ∀ b, ∃ j, Nonempty (Quiver.Path (e.symm (.inr j)) b) := fun b => by
      obtain ⟨k, rfl⟩ := e.symm.surjective b
      rcases k with j | j
      exacts [⟨j, ⟨(e2 j).toPath⟩⟩, ⟨j, ⟨Quiver.Path.nil⟩⟩]
    intro a b
    obtain ⟨i, p, hp⟩ := start a; obtain ⟨j, ⟨q⟩⟩ := stop b; obtain ⟨r⟩ := CC i j
    exact ⟨(p.comp r).comp q, by rw [Quiver.Path.length_comp, Quiver.Path.length_comp]; omega⟩

theorem ringW_nonneg (hK : 10 ^ 32 ≤ K) (a b : ι ⊕ ι) : 0 ≤ ringW K pr a b := by
  have hc := c_pos; have a1 := aM_pos hK 1; have b1 := aC_pos hK 1; have h1 := (K_facts hK).1
  rcases a with i | i <;> rcases b with j | j <;> simp only [ringW] <;> (try split_ifs) <;> positivity

theorem net_valid (hK : 10 ^ 32 ≤ K) (hpr : ∀ i j, ∃ n : ℕ, pr^[n] i = j) : (net K pr e).Valid := by
  have h1 := (K_facts hK).1; have h2 := recovery_pos hK; have h3 := loss_pos hK; have hm := m_pos
  have hμ : 0 < 1 / K := by positivity
  have el : ∀ {A : ℝ}, 0 ≤ A → ∀ a, 0 ≤ Sum.elim (fun _ : ι => A) (fun _ : ι => 0) (e a) := fun hA a => by
    rcases e a with j | j
    exacts [hA, le_rfl]
  have hδ := el h3.le
  exact {
    WA_nonneg := fun _ _ => ringW_nonneg hK _ _
    WI_nonneg := fun _ _ => ringW_nonneg hK _ _
    irreducible := net_irreducible hK hpr
    α_pos := fun _ => one_pos
    κ_nonneg := fun _ => h2.le
    γ_nonneg := fun _ => h2.le
    δ_nonneg := hδ
    ν_nonneg := el (by positivity)
    μ_nonneg := fun _ => hμ.le
    p_nonneg := fun _ => le_rfl
    p_le_one := fun _ => zero_le_one
    dA_nonneg := fun _ => le_rfl
    dY_nonneg := fun _ => le_rfl
    dZ_nonneg := el (by positivity)
    γμ_pos := fun _ => add_pos h2 hμ
    δμ_pos := fun a => add_pos_of_nonneg_of_pos (hδ a) (by simpa [net] using h1)
    closed := fun _ h => absurd h hμ.ne' }

/-- The two kinds of cities. -/
theorem net_kinds (hK : 10 ^ 32 ≤ K) (a : α) :
    (0 < (net K pr e).δ a ∧ 0 < (net K pr e).ν a ∧ 0 < (net K pr e).dZ a) ∨
      ((net K pr e).δ a = 0 ∧ (net K pr e).ν a = 0 ∧ (net K pr e).dZ a = 0) := by
  have h1 := (K_facts hK).1; have h3 := loss_pos hK; have hm := m_pos
  simp only [net]
  rcases e a with j | j
  · exact Or.inl ⟨h3, by simp only [Sum.elim_inl]; positivity, by simp only [Sum.elim_inl]; positivity⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩

section Field

variable [Fintype ι] [Fintype α]

theorem force_M (s : State α) (j : ι) : (net K pr e).force s (e.symm (.inl j)) =
    K ^ 2 * (aC K 1 * (s.a (e.symm (.inr (pr j))) + s.y (e.symm (.inr (pr j))))) := by
  unfold Params.force
  rw [← Equiv.sum_comp e.symm]
  simp [net, ringW, Fintype.sum_sum_type, Finset.sum_add_distrib]; ring

theorem force_C (s : State α) (j : ι) : (net K pr e).force s (e.symm (.inr j)) =
    c * (aM K 1 * (s.a (e.symm (.inl j)) + s.y (e.symm (.inl j)))) := by
  unfold Params.force
  rw [← Equiv.sum_comp e.symm]
  simp [net, ringW, Fintype.sum_sum_type, Finset.sum_add_distrib]; ring

/-- The five numbers of the vector field, seen as a state, are the reduced field. -/
theorem red_field (hK : 10 ^ 32 ≤ K) (s : State α) :
    red K e ((net K pr e).field s) = redField K pr (red K e s) := by
  have h1 := (K_facts hK).1.ne'; have h2 := (K_facts hK).2.ne'
  have hm : 1 + m * K ≠ 0 := by have := m_pos; have := (K_facts hK).1; positivity
  have hc := c_pos.ne'
  have hc' : 1 + c * K ≠ 0 := by have := c_pos; have := (K_facts hK).1; positivity
  funext k j
  fin_cases k
  · change aM K 0 * ((net K pr e).μ _ * (1 - (net K pr e).p _) - (net K pr e).μ _ * s.x _ + (net K pr e).δ _ * s.z _ -
      (net K pr e).ν _ * s.x _ - s.x _ * (net K pr e).force s _) = _
    rw [force_M]
    simp only [net, Equiv.apply_symm_apply, Sum.elim_inl, redField, red, aM, loss, Matrix.cons_val]
    field_simp; ring
  · change aM K 1 * (s.x _ * (net K pr e).force s _ - ((net K pr e).α _ + (net K pr e).κ _ + (net K pr e).μ _ +
      (net K pr e).dA _) * s.a _ + ((net K pr e).α _ * s.a _ - ((net K pr e).γ _ + (net K pr e).μ _ +
      (net K pr e).dY _) * s.y _)) = _
    rw [force_M]
    simp only [net, redField, red, aM, Matrix.cons_val]
    field_simp; ring
  · change aM K 2 * ((net K pr e).μ _ * (net K pr e).p _ + (net K pr e).κ _ * s.a _ + (net K pr e).γ _ * s.y _ +
      (net K pr e).ν _ * s.x _ - ((net K pr e).δ _ + (net K pr e).μ _ + (net K pr e).dZ _) * s.z _) = _
    simp only [net, Equiv.apply_symm_apply, Sum.elim_inl, redField, red, aM, loss, Matrix.cons_val]
    field_simp; ring
  · change aC K 0 * ((net K pr e).μ _ * (1 - (net K pr e).p _) - (net K pr e).μ _ * s.x _ + (net K pr e).δ _ * s.z _ -
      (net K pr e).ν _ * s.x _ - s.x _ * (net K pr e).force s _) = _
    rw [force_C]
    simp only [net, Equiv.apply_symm_apply, Sum.elim_inr, redField, red, aC, Matrix.cons_val]
    field_simp; ring
  · change aC K 1 * (s.x _ * (net K pr e).force s _ - ((net K pr e).α _ + (net K pr e).κ _ + (net K pr e).μ _ +
      (net K pr e).dA _) * s.a _ + ((net K pr e).α _ * s.a _ - ((net K pr e).γ _ + (net K pr e).μ _ +
      (net K pr e).dY _) * s.y _)) = _
    rw [force_C]
    simp only [net, redField, red, aC, Matrix.cons_val]
    field_simp; ring

/-- **The five numbers per pair of a solution solve the reduced system.** -/
theorem solves_red (hK : 10 ^ 32 ≤ K) {w : ℝ → State α} (hw : Solves (net K pr e).field w) :
    Solves (redField K pr) fun t => red K e (w t) := fun t ht => by
  rw [← red_field hK]
  refine hasDerivWithinAt_pi.2 fun k => hasDerivWithinAt_pi.2 fun j => ?_
  have h := hw t ht
  fin_cases k
  · exact (State.deriv_x h _).const_mul _
  · exact ((State.deriv_a h _).add (State.deriv_y h _)).const_mul _
  · exact (State.deriv_z h _).const_mul _
  · exact (State.deriv_x h _).const_mul _
  · exact ((State.deriv_a h _).add (State.deriv_y h _)).const_mul _

omit [DecidableEq ι] [Fintype ι] [Fintype α] in
theorem continuous_red : Continuous (red K e : State α → _) := by
  refine continuous_pi fun k => continuous_pi fun j => ?_
  fin_cases k <;> simp only [red] <;> fun_prop

omit [DecidableEq ι] [Fintype ι] [Fintype α] in
theorem red_lift (hK : 10 ^ 32 ≤ K) (r : Fin 5 → ι → ℝ) : red K e (lift K e r) = r := by
  have h1 := fun i => (aM_pos hK i).ne'; have h2 := fun i => (aC_pos hK i).ne'
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have b0 := h2 0; have b1 := h2 1
  funext k j
  fin_cases k <;> simp [red, lift, State.x, State.a, State.y, State.z] <;> field_simp

omit [Fintype ι] in
/-- The equilibrium. -/
theorem field_eq [Finite ι] (hK : 10 ^ 32 ≤ K) : (net K pr e).field (eq K e) = 0 := by
  have := Fintype.ofFinite ι
  have h1 := (K_facts hK).1.ne'; have h2 := (K_facts hK).2.ne'
  have h3 : K + 1 ≠ 0 := by have := (K_facts hK).1; positivity
  have hm : 1 + K * m ≠ 0 := by have := m_pos; have := (K_facts hK).1; positivity
  have hc := c_pos.ne'
  have hc' : 1 + K * c ≠ 0 := by have := c_pos; have := (K_facts hK).1; positivity
  have sum : ∀ {A : ℝ}, 0 < A → A * (K / (K + 1) / A + 1 / (K + 1) / A) = 1 := fun hA => by
    have := hA.ne'; field_simp
  have fM : ∀ j, (net K pr e).force (eq K e) (e.symm (.inl j)) = K ^ 2 := fun j => by
    rw [force_M]
    simp only [eq, State.a, State.y, Equiv.apply_symm_apply, Sum.elim_inr]
    rw [sum (aC_pos hK 1), mul_one]
  have fC : ∀ j, (net K pr e).force (eq K e) (e.symm (.inr j)) = c := fun j => by
    rw [force_C]
    simp only [eq, State.a, State.y, Equiv.apply_symm_apply, Sum.elim_inl]
    rw [sum (aM_pos hK 1), mul_one]
  refine State.ext' fun a => ?_
  obtain ⟨k, rfl⟩ := e.symm.surjective a
  rcases k with j | j
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change (net K pr e).μ _ * (1 - (net K pr e).p _) - (net K pr e).μ _ * _ + (net K pr e).δ _ * _ -
        (net K pr e).ν _ * _ - _ * (net K pr e).force _ _ = 0
      rw [fM]
      simp only [net, eq, State.x, State.z, Equiv.apply_symm_apply, Sum.elim_inl, aM, loss, Matrix.cons_val]
      field_simp; ring
    · change _ * (net K pr e).force _ _ - ((net K pr e).α _ + (net K pr e).κ _ + (net K pr e).μ _ + (net K pr e).dA _) * _ = 0
      rw [fM]
      simp only [net, eq, State.x, State.a, Equiv.apply_symm_apply, Sum.elim_inl, aM, Matrix.cons_val]
      field_simp; ring
    · change (net K pr e).α _ * _ - ((net K pr e).γ _ + (net K pr e).μ _ + (net K pr e).dY _) * _ = 0
      simp only [net, eq, State.a, State.y, Equiv.apply_symm_apply, Sum.elim_inl, aM, Matrix.cons_val]
      field_simp; ring
    · change (net K pr e).μ _ * (net K pr e).p _ + (net K pr e).κ _ * _ + (net K pr e).γ _ * _ +
        (net K pr e).ν _ * _ - ((net K pr e).δ _ + (net K pr e).μ _ + (net K pr e).dZ _) * _ = 0
      simp only [net, eq, State.x, State.a, State.y, State.z, Equiv.apply_symm_apply, Sum.elim_inl, aM, loss, Matrix.cons_val]
      field_simp; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change (net K pr e).μ _ * (1 - (net K pr e).p _) - (net K pr e).μ _ * _ + (net K pr e).δ _ * _ -
        (net K pr e).ν _ * _ - _ * (net K pr e).force _ _ = 0
      rw [fC]
      simp only [net, eq, State.x, State.z, Equiv.apply_symm_apply, Sum.elim_inr, aC, Matrix.cons_val]
      field_simp; ring
    · change _ * (net K pr e).force _ _ - ((net K pr e).α _ + (net K pr e).κ _ + (net K pr e).μ _ + (net K pr e).dA _) * _ = 0
      rw [fC]
      simp only [net, eq, State.x, State.a, Equiv.apply_symm_apply, Sum.elim_inr, aC, Matrix.cons_val]
      field_simp; ring
    · change (net K pr e).α _ * _ - ((net K pr e).γ _ + (net K pr e).μ _ + (net K pr e).dY _) * _ = 0
      simp only [net, eq, State.a, State.y, Equiv.apply_symm_apply, Sum.elim_inr, aC, Matrix.cons_val]
      field_simp; ring
    · change (net K pr e).μ _ * (net K pr e).p _ + (net K pr e).κ _ * _ + (net K pr e).γ _ * _ +
        (net K pr e).ν _ * _ - ((net K pr e).δ _ + (net K pr e).μ _ + (net K pr e).dZ _) * _ = 0
      simp only [net, eq, State.x, State.a, State.y, State.z, Equiv.apply_symm_apply, Sum.elim_inr, aC, Matrix.cons_val]
      field_simp; ring

omit [Fintype ι] in
/-- **The basic reproduction number is larger than one**, because there is an equilibrium with infection. -/
theorem one_lt_R0 [Finite ι] [Nonempty ι] [DecidableEq α] (hK : 10 ^ 32 ≤ K)
    (hpr : ∀ i j, ∃ n : ℕ, pr^[n] i = j) : 1 < (net K pr e).R0 := by
  by_contra h
  have h1 := (K_facts hK).1; have h2 := aM_pos hK; have h3 := aC_pos hK
  have hK2 : 0 < K ^ 2 - 1 := by nlinarith [(K_facts hK).2]
  have pos : ∀ {A B : ℝ}, 0 < A → 0 < B → ∀ a, 0 < Sum.elim (fun _ : ι => A) (fun _ : ι => B) (e a) :=
    fun hA hB a => by
      rcases e a with j | j
      exacts [hA, hB]
  have ha : ∀ a, 0 < (eq K e).a a := pos (div_pos (by positivity) (h2 1)) (div_pos (by positivity) (h3 1))
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine (net_valid (e := e) hK hpr).not_endemic (not_lt.1 h) (eq K e) (fun a => ⟨?_, (ha a).le, ?_, ?_, fun h0 => ?_⟩)
    ⟨e.symm (.inl j), Or.inl (ha _).ne'⟩ (field_eq hK)
  · exact (pos (one_div_pos.2 (h2 0)) (one_div_pos.2 (h3 0)) a).le
  · exact (pos (div_pos (by positivity) (h2 1)) (div_pos (by positivity) (h3 1)) a).le
  · exact (pos (one_div_pos.2 (h2 2)) (div_pos hK2 (h3 1)) a).le
  · exact absurd h0 (one_div_pos.2 h1).ne'

end Field

end SIRS.FatalNetwork.Counterexample
