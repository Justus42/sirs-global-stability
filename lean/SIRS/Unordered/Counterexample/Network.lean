module

public import SIRS.Unordered.Counterexample.FastSlow
public import SIRS.Unordered.Main
public import SIRS.Unified.SpecialCases

/-!
# The network of the counterexample

The cities are `M j` and `C j` for the pairs `j`. City `M j` is infected by `C (pr j)` only, and `C j` by
`M j` only. All rates are functions of one large number `K`. After division by the equilibrium values the
model turns into the equations of `FastSlow.lean`: `isTraj_chart`.

The cities are indexed by a type `α` with `e : α ≃ ι ⊕ ι`, where `inl j` stands for `M j` and `inr j` for `C j`.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.Unified.Unordered.Counterexample

variable {ι α : Type*} [DecidableEq ι]

/-- Force of infection in the cities `M`, at the equilibrium. -/
noncomputable def FM (K : ℝ) : ℝ := K ^ 2 / (2 * m)

/-- Reciprocals of the equilibrium values of `x`, `y`, `z` in the cities `M` and `C`. -/
noncomputable def aM (K : ℝ) : Fin 3 → ℝ :=
  ![(K + 1) / K, 2 * m * (K + 1) / K ^ 2, 2 * m * (K + 1) / (K ^ 2 - m)]
/-- See `aM`. -/
noncomputable def aC (K : ℝ) : Fin 3 → ℝ := ![1 + c * K, K ^ 2, 2 * K ^ 2]

/-- Infection rates. -/
noncomputable def ringW (K : ℝ) (pr : ι → ι) : ι ⊕ ι → ι ⊕ ι → ℝ
  | .inl j, .inr i => if i = pr j then FM K * aC K 1 else 0
  | .inr j, .inl i => if i = j then (c + 1 / K) * aM K 1 else 0
  | _, _ => 0

/-- The network. -/
noncomputable def net (K : ℝ) (pr : ι → ι) (e : α ≃ ι ⊕ ι) : Params α where
  W := Matrix.of fun a b => ringW K pr (e a) (e b)
  g _ _ y := y
  γ a := Sum.elim (fun _ => K - m / K) (fun _ => K / 2) (e a)
  δ a := Sum.elim (fun _ => K * (K ^ 2 - 2 * m) / (K ^ 2 - m)) (fun _ => 2 * K / (c * K + 1)) (e a)
  ν _ := 0
  μS a := Sum.elim (fun _ => K) (fun _ => 1 / K) (e a)
  μI a := Sum.elim (fun _ => m / K) (fun _ => K / 2) (e a)
  μR a := Sum.elim (fun _ => K * m / (K ^ 2 - m)) (fun _ => K * (c * K - 1) / (c * K + 1)) (e a)

/-- Fast and slow coordinates of a state. -/
noncomputable def chart (K : ℝ) (pr : ι → ι) (e : α ≃ ι ⊕ ι) (s : State α) : Pt ι where
  u j := aM K 2 * s.z (e.symm (.inl j))
  P j := aC K 0 * s.x (e.symm (.inr j))
  p j := aM K 0 * s.x (e.symm (.inl j))
  Y j := K * (aM K 0 * s.x (e.symm (.inl j)) * (aC K 1 * s.y (e.symm (.inr (pr j)))) - aM K 2 * s.z (e.symm (.inl j)))
  W j := K * (aM K 1 * s.y (e.symm (.inl j)) - aM K 2 * s.z (e.symm (.inl j)))
  G j := K * (aC K 1 * s.y (e.symm (.inr j)) - aC K 0 * s.x (e.symm (.inr j)) * (aM K 1 * s.y (e.symm (.inl j))))
  Z j := K * (aC K 2 * s.z (e.symm (.inr j)) - aC K 1 * s.y (e.symm (.inr j)))

/-- The state with given coordinates. -/
noncomputable def unchart (K : ℝ) (e : α ≃ ι ⊕ ι) (a : Pt ι) : State α :=
  (fun k => Sum.elim (fun j => a.p j / aM K 0) (fun j => a.P j / aC K 0) (e k),
    fun k => Sum.elim (fun j => a.v K j / aM K 1) (fun j => a.V K j / aC K 1) (e k),
    fun k => Sum.elim (fun j => a.u j / aM K 2) (fun j => (a.V K j + a.Z j / K) / aC K 2) (e k))

variable {K : ℝ} {pr : ι → ι} {e : α ≃ ι ⊕ ι}

theorem m_pos : 0 < m := by unfold m; norm_num

theorem c_pos : 0 < c := by unfold c; norm_num

theorem K_facts (hK : 10 ^ 32 ≤ K) : 0 < K ∧ 0 < K ^ 2 - m ∧ 0 < K ^ 2 - 2 * m ∧ 0 < c * K - 1 := by
  have h1 : (1 : ℝ) ≤ 10 ^ 32 := by norm_num
  have h2 : K ≤ K ^ 2 := by nlinarith
  unfold m c; refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem aM_pos (hK : 10 ^ 32 ≤ K) (i : Fin 3) : 0 < aM K i := by
  obtain ⟨h1, h2, -, -⟩ := K_facts hK
  have := m_pos
  fin_cases i
  · change 0 < (K + 1) / K; positivity
  · change 0 < 2 * m * (K + 1) / K ^ 2; positivity
  · change 0 < 2 * m * (K + 1) / (K ^ 2 - m); positivity

theorem aC_pos (hK : 10 ^ 32 ≤ K) (i : Fin 3) : 0 < aC K i := by
  obtain ⟨h1, h2, -, -⟩ := K_facts hK
  have := c_pos
  fin_cases i
  · change 0 < 1 + c * K; positivity
  · change 0 < K ^ 2; positivity
  · change 0 < 2 * K ^ 2; positivity

omit [DecidableEq ι] in
theorem chart_v (hK : K ≠ 0) (s : State α) (j : ι) : (chart K pr e s).v K j = aM K 1 * s.y (e.symm (.inl j)) := by
  simp only [Pt.v, chart]; field_simp; ring

omit [DecidableEq ι] in
theorem chart_V (hK : K ≠ 0) (s : State α) (j : ι) : (chart K pr e s).V K j = aC K 1 * s.y (e.symm (.inr j)) := by
  simp only [Pt.V, chart_v hK]; simp only [chart]; field_simp; ring

omit [DecidableEq ι] in
theorem chart_unchart (hK : 10 ^ 32 ≤ K) {a : Pt ι} (ha : a.Slow K pr) : chart K pr e (unchart K e a) = a := by
  have h0 : K ≠ 0 := (K_facts hK).1.ne'
  have h1 := fun i => (aM_pos hK i).ne'; have h2 := fun i => (aC_pos hK i).ne'
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have b0 := h2 0; have b1 := h2 1; have b2 := h2 2
  have hrel := ha.rel
  rcases a with ⟨u, P, Y, W, G, Z, p⟩
  simp only [chart, unchart, State.x, State.y, State.z, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
    mul_div_cancel₀ _ a0, mul_div_cancel₀ _ a1, mul_div_cancel₀ _ a2, mul_div_cancel₀ _ b0,
    mul_div_cancel₀ _ b1, mul_div_cancel₀ _ b2, Pt.mk.injEq, true_and, and_true]
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · have := hrel j; simp only [Pt.φ] at this; rw [this]; field_simp; ring
  · simp only [Pt.v]; field_simp; ring
  · simp only [Pt.V]; field_simp; ring
  · field_simp; ring

theorem net_irreducible (hK : 10 ^ 32 ≤ K) (hpr : ∀ i j, ∃ n : ℕ, pr^[n] i = j) :
    (net K pr e).W.IsIrreducible := by
  obtain ⟨h1, h2, h3, h4⟩ := K_facts hK
  have hm := m_pos; have hc := c_pos
  have a1 := aM_pos hK 1; have b1 := aC_pos hK 1
  have w1 : 0 < FM K * aC K 1 := by unfold FM; positivity
  have w2 : 0 < (c + 1 / K) * aM K 1 := by positivity
  refine ⟨fun a b => ?_, ?_⟩
  · change 0 ≤ ringW K pr (e a) (e b)
    rcases e a with i | i <;> rcases e b with j | j <;> simp only [ringW] <;> (try split_ifs) <;> linarith
  · let _ := Matrix.toQuiver (net K pr e).W
    -- one step around the ring, first half and second half
    have e1 : ∀ j, e.symm (.inl j) ⟶ e.symm (.inr (pr j)) := fun j =>
      ⟨by change 0 < ringW K pr (e _) (e _); simpa [ringW] using w1⟩
    have e2 : ∀ j, e.symm (.inr j) ⟶ e.symm (.inl j) := fun j =>
      ⟨by change 0 < ringW K pr (e _) (e _); simpa [ringW] using w2⟩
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

theorem net_open (hK : 10 ^ 32 ≤ K) (a : α) : 0 < (net K pr e).μS a := by
  obtain ⟨h1, -, -, -⟩ := K_facts hK
  change 0 < Sum.elim (fun _ => K) (fun _ => 1 / K) (e a)
  rcases e a with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity

theorem net_valid (hK : 10 ^ 32 ≤ K) (hpr : ∀ i j, ∃ n : ℕ, pr^[n] i = j) : Valid (net K pr e) := by
  obtain ⟨h1, h2, h3, h4⟩ := K_facts hK
  have hm := m_pos; have hc := c_pos
  have g1 : 0 < K - m / K := by
    rw [show K - m / K = (K ^ 2 - m) / K by field_simp]; positivity
  refine ⟨net_irreducible hK hpr, fun _ _ => isSaturating_id, fun a => ?_, fun a => ?_, fun _ => le_rfl,
    fun a => Or.inl ⟨net_open hK a, ?_, ?_⟩⟩ <;> simp only [net] <;>
    rcases e a with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> first | exact g1 | positivity

section Field

variable [Fintype ι] [Fintype α]

theorem newInfections_M (s : State α) (j : ι) : (net K pr e).newInfections s (e.symm (.inl j)) =
    s.x (e.symm (.inl j)) * (FM K * aC K 1 * s.y (e.symm (.inr (pr j)))) := by
  unfold Params.newInfections
  rw [← Equiv.sum_comp e.symm]
  simp [net, ringW, Fintype.sum_sum_type]

theorem newInfections_C (s : State α) (j : ι) : (net K pr e).newInfections s (e.symm (.inr j)) =
    s.x (e.symm (.inr j)) * ((c + 1 / K) * aM K 1 * s.y (e.symm (.inl j))) := by
  unfold Params.newInfections
  rw [← Equiv.sum_comp e.symm]
  simp [net, ringW, Fintype.sum_sum_type]

/-- The field in scaled variables, cities `M`. -/
theorem field_M (hK : 10 ^ 32 ≤ K) (s : State α) (j : ι) :
    let p := aM K 0 * s.x (e.symm (.inl j))
    let v := aM K 1 * s.y (e.symm (.inl j))
    let u := aM K 2 * s.z (e.symm (.inl j))
    let φ := aC K 1 * s.y (e.symm (.inr (pr j)))
    aM K 0 * ((net K pr e).field s).x (e.symm (.inl j)) =
        K * (1 - p) - FM K * (p * φ - 1) + (FM K - 1) * (u - 1) ∧
      aM K 1 * ((net K pr e).field s).y (e.symm (.inl j)) = K * (p * φ - v) ∧
      aM K 2 * ((net K pr e).field s).z (e.symm (.inl j)) = K * (v - u) := by
  obtain ⟨h1, h2, h3, h4⟩ := K_facts hK
  have h5 := m_pos; have h2' := h2.ne'; have h6 : K + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · change aM K 0 * ((net K pr e).μS _ * (1 - s.x _) - (net K pr e).ν _ * s.x _ + (net K pr e).δ _ * s.z _ -
      (net K pr e).newInfections s _) = _
    rw [newInfections_M]
    simp only [net, Equiv.apply_symm_apply, Sum.elim_inl, aM, aC, FM, Matrix.cons_val]
    field_simp; ring
  · change aM K 1 * ((net K pr e).newInfections s _ - ((net K pr e).γ _ + (net K pr e).μI _) * s.y _) = _
    rw [newInfections_M]
    simp only [net, Equiv.apply_symm_apply, Sum.elim_inl, aM, aC, FM, Matrix.cons_val]
    field_simp; ring
  · change aM K 2 * ((net K pr e).γ _ * s.y _ + (net K pr e).ν _ * s.x _ -
      ((net K pr e).δ _ + (net K pr e).μR _) * s.z _) = _
    simp only [net, Equiv.apply_symm_apply, Sum.elim_inl, aM, Matrix.cons_val]
    field_simp; ring

/-- The field in scaled variables, cities `C`. -/
theorem field_C (hK : 10 ^ 32 ≤ K) (s : State α) (j : ι) :
    let P := aC K 0 * s.x (e.symm (.inr j))
    let V := aC K 1 * s.y (e.symm (.inr j))
    let U := aC K 2 * s.z (e.symm (.inr j))
    let v := aM K 1 * s.y (e.symm (.inl j))
    aC K 0 * ((net K pr e).field s).x (e.symm (.inr j)) =
        (1 - P) / K - (c + 1 / K) * (P * v - 1) + (U - 1) / K ∧
      aC K 1 * ((net K pr e).field s).y (e.symm (.inr j)) = K * (P * v - V) ∧
      aC K 2 * ((net K pr e).field s).z (e.symm (.inr j)) = K * (V - U) := by
  obtain ⟨h1, h2, h3, h4⟩ := K_facts hK
  have h5 := m_pos; have h6 : c * K + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · change aC K 0 * ((net K pr e).μS _ * (1 - s.x _) - (net K pr e).ν _ * s.x _ + (net K pr e).δ _ * s.z _ -
      (net K pr e).newInfections s _) = _
    rw [newInfections_C]
    simp only [net, Equiv.apply_symm_apply, Sum.elim_inr, aM, aC, Matrix.cons_val]
    field_simp; ring
  · change aC K 1 * ((net K pr e).newInfections s _ - ((net K pr e).γ _ + (net K pr e).μI _) * s.y _) = _
    rw [newInfections_C]
    simp only [net, Equiv.apply_symm_apply, Sum.elim_inr, aM, aC, Matrix.cons_val]
    field_simp; ring
  · change aC K 2 * ((net K pr e).γ _ * s.y _ + (net K pr e).ν _ * s.x _ -
      ((net K pr e).δ _ + (net K pr e).μR _) * s.z _) = _
    simp only [net, Equiv.apply_symm_apply, Sum.elim_inr, aC, Matrix.cons_val]
    rw [show 2 * K / (c * K + 1) + K * (c * K - 1) / (c * K + 1) = K by
      rw [← add_div, div_eq_iff h6]; ring]
    ring

/-- **A solution of the model, in fast and slow coordinates and in the time `s = t / τ`, solves the
equations of `FastSlow.lean`.** -/
theorem isTraj_chart (hK : 10 ^ 32 ≤ K) {w : ℝ → State α} (hw : Solves (net K pr e).field w) {τ : ℝ} (hτ : 0 < τ) :
    IsTraj K pr τ fun s => chart K pr e (w (τ * s)) := by
  have h0 := (K_facts hK).1
  have hK0 : K ≠ 0 := h0.ne'
  have hm := m_pos.ne'
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => w (τ * s)) (τ • (net K pr e).field (w (τ * s))) (Ici 0) s :=
    fun s hs => by
      have h1 : HasDerivWithinAt (fun s => τ * s) τ (Ici 0) s := by
        simpa using ((hasDerivAt_id s).const_mul τ).hasDerivWithinAt
      exact (hw _ (mul_nonneg hτ.le hs.1)).scomp s h1 fun x hx => mul_nonneg hτ.le hx
  have hx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a (k : ℝ), HasDerivWithinAt (fun s => k * (w (τ * s)).x a)
      (τ * (k * ((net K pr e).field (w (τ * s))).x a)) (Ici 0) s := fun s hs a k =>
    ((State.hasDerivWithinAt_x (hd s hs) a).const_mul k).congr_deriv (mul_left_comm _ _ _)
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a (k : ℝ), HasDerivWithinAt (fun s => k * (w (τ * s)).y a)
      (τ * (k * ((net K pr e).field (w (τ * s))).y a)) (Ici 0) s := fun s hs a k =>
    ((State.hasDerivWithinAt_y (hd s hs) a).const_mul k).congr_deriv (mul_left_comm _ _ _)
  have hz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a (k : ℝ), HasDerivWithinAt (fun s => k * (w (τ * s)).z a)
      (τ * (k * ((net K pr e).field (w (τ * s))).z a)) (Ici 0) s := fun s hs a k =>
    ((State.hasDerivWithinAt_z (hd s hs) a).const_mul k).congr_deriv (mul_left_comm _ _ _)
  have dM := fun s j => field_M (pr := pr) (e := e) hK (w (τ * s)) j
  have dC := fun s j => field_C (pr := pr) (e := e) hK (w (τ * s)) j
  refine ⟨fun s hs j => ?_, fun s hs j => ?_, fun s hs j => ?_, fun s hs j => ?_, fun s hs j => ?_,
    fun s hs j => ?_, fun s hs j => ?_, fun s hs j => ?_⟩
  · simp only [Pt.φ, chart_V hK0]; simp only [chart]; field_simp; ring
  · refine (hz s hs (e.symm (.inl j)) (aM K 2)).congr_deriv ?_
    rw [(dM s j).2.2]; simp only [chart]
  · refine (hx s hs (e.symm (.inr j)) (aC K 0)).congr_deriv ?_
    rw [(dC s j).1]; simp only [Pt.fP, chart_v hK0]; simp only [chart]; field_simp; ring
  · refine ((((hx s hs (e.symm (.inl j)) (aM K 0)).mul (hy s hs (e.symm (.inr (pr j))) (aC K 1))).sub
      (hz s hs (e.symm (.inl j)) (aM K 2))).const_mul K).congr_deriv ?_
    rw [(dM s j).1, (dM s j).2.2, (dC s (pr j)).2.1]
    simp only [Pt.bY, Pt.φ, chart_V hK0]; simp only [chart, FM]; field_simp; ring
  · refine (((hy s hs (e.symm (.inl j)) (aM K 1)).sub (hz s hs (e.symm (.inl j)) (aM K 2))).const_mul K).congr_deriv ?_
    rw [(dM s j).2.1, (dM s j).2.2]; simp only [Pt.bW, chart]; ring
  · refine (((hy s hs (e.symm (.inr j)) (aC K 1)).sub ((hx s hs (e.symm (.inr j)) (aC K 0)).mul
      (hy s hs (e.symm (.inl j)) (aM K 1)))).const_mul K).congr_deriv ?_
    rw [(dC s j).1, (dC s j).2.1, (dM s j).2.1]
    simp only [Pt.bG, Pt.fP, chart_v hK0]; simp only [chart]; field_simp; ring
  · refine (((hz s hs (e.symm (.inr j)) (aC K 2)).sub (hy s hs (e.symm (.inr j)) (aC K 1))).const_mul K).congr_deriv ?_
    rw [(dC s j).2.1, (dC s j).2.2]; simp only [Pt.bZ, chart]; ring
  · have h1 := (((hx s hs (e.symm (.inl j)) (aM K 0)).const_mul (m / K)).add
      ((hy s hs (e.symm (.inl j)) (aM K 1)).const_mul (1 / 2))).add
      ((hz s hs (e.symm (.inl j)) (aM K 2)).const_mul (1 / 2 - m / K ^ 2))
    refine (h1.congr_deriv ?_).congr (fun t ht => ?_) ?_
    · rw [(dM s j).1, (dM s j).2.1, (dM s j).2.2]; simp only [chart_v hK0]; simp only [chart, FM]; field_simp; ring
    · simp only [Pt.ζ, chart, Pi.add_apply]; field_simp; ring
    · simp only [Pt.ζ, chart, Pi.add_apply]; field_simp; ring

end Field

end SIRS.Unified.Unordered.Counterexample
