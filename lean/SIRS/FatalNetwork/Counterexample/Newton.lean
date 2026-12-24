module

public import SIRS.FatalNetwork.Counterexample.Step
public import SIRS.Unordered.Counterexample.Newton

/-!
# A solution that is its own rotation after one step

One step of Newton's method with the fixed matrix `C.A`, applied to the start of the slow variables and the
duration, together with "the fast variables at the end are the new start", is a contraction near the
certified wave. Its fixed point is a solution of the true model whose state after the time `τ` is the
initial state, moved by one pair (`exists_rotating`).
-/

@[expose] public section

open Set Filter Topology Real

namespace SIRS.FatalNetwork.Counterexample

open SIRS.Unified.Unordered.Counterexample (K_ge mul_bd logs Certificate tube near_range)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pr : Equiv.Perm ι} {K S : ℝ}

/-- What the true model has to provide: solutions of any duration near `1` from every tame state. -/
structure Flow (K : ℝ) (pr : ι → ι) (Sol : ℝ → (ℝ → Pt ι) → Prop) : Prop where
  traj : ∀ τ x, Sol τ x → IsTraj K pr τ x
  exists_sol : ∀ τ, 9 / 10 ≤ τ → τ ≤ 11 / 10 → ∀ a : Pt ι, a.Slow K pr → a.Fast → ∃ x, Sol τ x ∧ x 0 = a

/-- Unknowns: start of the slow variables and duration, and the scaled fast variables. -/
abbrev Unknown (ι : Type*) := ((ι ⊕ ι) ⊕ Unit → ℝ) × (ι × Fin 3 → ℝ)

/-- The state that belongs to the unknowns, except for `q`. -/
noncomputable def toPt₀ (S : ℝ) (ω : Unknown ι) : Pt ι where
  v j := exp (ω.1 (.inl (.inl j)))
  P j := exp (ω.1 (.inl (.inr j)) / 20)
  Y j := diffSize 0 * (S * ω.2 (j, 0))
  G j := diffSize 1 * (S * ω.2 (j, 1))
  Z j := diffSize 2 * (S * ω.2 (j, 2))
  q _ := 0

/-- The state that belongs to the unknowns. -/
noncomputable def toPt (K S : ℝ) (pr : ι → ι) (ω : Unknown ι) : Pt ι :=
  { toPt₀ S ω with q := fun j => ((toPt₀ S ω).v j + (toPt₀ S ω).Y j / K) / (toPt₀ S ω).φ K pr j }

omit [Fintype ι] [DecidableEq ι] in
theorem toPt_start (ω : Unknown ι) (i : ι ⊕ ι) : (toPt K S pr ω).start i = ω.1 (.inl i) := by
  rcases i with j | j
  · exact log_exp _
  · change 20 * log (exp _) = _; rw [log_exp]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem toPt_fast (ω : Unknown ι) (k : ι × Fin 3) : (toPt K S pr ω).fast k = diffSize k.2 * (S * ω.2 k) := by
  rcases k with ⟨i, k⟩; fin_cases k <;> rfl

theorem diffSize_pos (a : Fin 3) : 0 < diffSize a := by fin_cases a <;> norm_num [diffSize]

/-- The set on which the map is a contraction. -/
def Ω (C : Certificate ι pr) (S : ℝ) : Set (Unknown ι) :=
  {ω | (∀ n, |ω.1 n - C.center n| ≤ 5 / 10 ^ 8) ∧ ∀ k, |diffSize k.2 * (S * ω.2 k)| ≤ boxSize k.2}

theorem isClosed_Ω (C : Certificate ι pr) (S : ℝ) : IsClosed (Ω C S) := by
  simp only [Ω, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun n => ?_).inter (isClosed_iInter fun k => ?_)
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) continuous_const

theorem toPt_tame (hK : 10 ^ 32 ≤ K) {C : Certificate ι pr} {ω : Unknown ι} (hω : ω ∈ Ω C S) :
    (toPt K S pr ω).Slow K pr ∧ (toPt K S pr ω).Fast := by
  have hf : (toPt K S pr ω).Fast := Pt.fast_iff.2 fun k => by rw [toPt_fast]; exact hω.2 k
  have hn := near_range (u := (toPt K S pr ω).v) (P := (toPt K S pr ω).P) (C.range 0 ⟨le_rfl, zero_le_one⟩)
    (fun j => exp_pos _) (fun j => exp_pos _) (fun i => by
      have := hω.1 (.inl i)
      rw [show logs (toPt K S pr ω).v (toPt K S pr ω).P i = ω.1 (.inl i) from toPt_start (K := K) (S := S) (pr := pr) ω i]
      exact this.trans (by unfold tube; norm_num))
  have hr : (toPt K S pr ω).Range := ⟨fun j => by linarith [hn j], fun j => by linarith [hn j],
    fun j => by linarith [hn j], fun j => by linarith [hn j]⟩
  refine ⟨⟨hr, fun j => ?_⟩, hf⟩
  have h1 := Pt.φ_bd (pr := pr) hK hr hf j
  exact div_mul_cancel₀ _ (by linarith : (toPt K S pr ω).φ K pr j ≠ 0)

/-- **Fixed point.** Some solution of the true model is, after the time `τ`, its own start moved by one
pair, and it is not constant. -/
theorem exists_rotating (C : Certificate ι pr) (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) {Sol : ℝ → (ℝ → Pt ι) → Prop}
    (F : Flow K pr Sol) : ∃ τ x, 0 < τ ∧ Sol τ x ∧ (x 0).Slow K pr ∧ (x 0).Fast ∧
      (∀ j, (x 1).v j = (x 0).v (pr j)) ∧ (∀ j, (x 1).P j = (x 0).P (pr j)) ∧
      (∀ j a, (x 1).fast (j, a) = (x 0).fast (pr j, a)) ∧ ∃ i j, (x 0).v i ≠ (x 0).v j := by
  have hK' := K_ge hS hK
  have hS0 : 0 < S := by linarith [show (0 : ℝ) < 10 ^ 16 by norm_num]
  have hτC := abs_le.1 C.τ_near
  have hτ : ∀ ω ∈ Ω C S, 9 / 10 ≤ ω.1 (.inr ()) ∧ ω.1 (.inr ()) ≤ 11 / 10 := fun ω hω => by
    have := abs_le.1 (hω.1 (.inr ())); simp only [Certificate.center, Sum.elim_inr] at this
    constructor <;> linarith
  have hex : ∀ ω ∈ Ω C S, ∃ x, Sol (ω.1 (.inr ())) x ∧ x 0 = toPt K S pr ω := fun ω hω =>
    F.exists_sol _ (hτ ω hω).1 (hτ ω hω).2 _ (toPt_tame hK' hω).1 (toPt_tame hK' hω).2
  have : Nonempty (ℝ → Pt ι) := ⟨fun _ => toPt K S pr 0⟩
  choose! sol hsol hsol0 using hex
  have good : ∀ ω ∈ Ω C S, Good C K (ω.1 (.inr ())) (sol ω) := fun ω hω =>
    { traj := F.traj _ _ (hsol ω hω)
      τ_near := hω.1 (.inr ())
      start := fun i => by rw [hsol0 ω hω, toPt_start]; exact hω.1 (.inl i)
      range := by rw [hsol0 ω hω]; exact (toPt_tame hK' hω).1.toRange
      fast := by rw [hsol0 ω hω]; exact (toPt_tame hK' hω).2 }
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the residual of Newton's method and the map
  let y : Unknown ι → (ι ⊕ ι) ⊕ Unit → ℝ := fun ω =>
    Sum.elim (fun i => (sol ω 1).start i - ω.1 (.inl (Sum.map pr pr i))) fun _ => ∑ i, C.ℓ i * (ω.1 (.inl i) - C.X 0 i)
  let Φ : Unknown ι → Unknown ι := fun ω =>
    (ω.1 - C.A.mulVec (y ω), fun k => (sol ω 1).fast (pr.symm k.1, k.2) / (diffSize k.2 * S))
  have maps : MapsTo Φ (Ω C S) (Ω C S) := by
    intro ω hω
    have hg := good ω hω
    obtain ⟨h1, h2, h3⟩ := hg.tame hK' 1 h01
    refine ⟨fun n => ?_, fun k => ?_⟩
    · have := C.newton (δ := fun n => ω.1 n - C.center n) (w := fun i => (sol ω 1).start i - ω.1 (.inl (Sum.map pr pr i)))
        (η := 92 / 10 ^ 13) hω.1 (by norm_num) (fun i => by
          have a1 := abs_le.1 (Pt.start_near hK' h1 h2 i); have a2 := abs_le.1 (h3 i)
          have a3 := abs_le.1 (C.X_close i)
          simp only [hsol0 ω hω, toPt_start] at a2
          simp only [Certificate.center, Sum.elim_inl, Sum.elim_inr]
          exact abs_le.2 ⟨by linarith, by linarith⟩) n
      change |ω.1 n - C.A.mulVec (y ω) n - C.center n| ≤ _
      rw [sub_right_comm]
      exact this.trans (by norm_num)
    · have h4 : diffSize k.2 * (S * ((sol ω 1).fast (pr.symm k.1, k.2) / (diffSize k.2 * S))) =
          (sol ω 1).fast (pr.symm k.1, k.2) := by
        have := (diffSize_pos k.2).ne'; field_simp
      change |diffSize k.2 * (S * ((sol ω 1).fast (pr.symm k.1, k.2) / (diffSize k.2 * S)))| ≤ _
      rw [h4]; exact Pt.fast_iff.1 h2 (pr.symm k.1, k.2)
  have contr : ∀ ω ∈ Ω C S, ∀ ω' ∈ Ω C S, dist (Φ ω) (Φ ω') ≤ 3 / 4 * dist ω ω' := by
    intro ω hω ω' hω'
    rcases (dist_nonneg (x := ω) (y := ω')).eq_or_lt with h0 | h0
    · rw [dist_eq_zero.1 h0.symm]; simp
    set D := dist ω ω'
    have d1 : ∀ n, |ω.1 n - ω'.1 n| ≤ D := fun n => (dist_le_pi_dist ω.1 ω'.1 n).trans (le_max_left _ _)
    have d2 : ∀ k, |ω.2 k - ω'.2 k| ≤ D := fun k => (dist_le_pi_dist ω.2 ω'.2 k).trans (le_max_right _ _)
    obtain ⟨s1, s2⟩ := step hS hK (good ω hω) (good ω' hω') h0 (d1 (.inr ()))
      (fun i => by rw [hsol0 ω hω, hsol0 ω' hω', toPt_start, toPt_start]; exact d1 (.inl i))
      (fun k => by
        rw [hsol0 ω hω, hsol0 ω' hω', toPt_fast, toPt_fast, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
          abs_of_pos (diffSize_pos _), abs_of_pos hS0]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d2 k) hS0.le) (diffSize_pos _).le)
    refine max_le ((dist_pi_le_iff (by positivity)).2 fun n => ?_) ((dist_pi_le_iff (by positivity)).2 fun k => ?_)
    · have := C.newton (δ := fun n => ω.1 n - ω'.1 n)
        (w := fun i => (sol ω 1).start i - ω.1 (.inl (Sum.map pr pr i)) -
          ((sol ω' 1).start i - ω'.1 (.inl (Sum.map pr pr i))))
        (η := 144 / 10 ^ 6 * D) d1 (by positivity) (fun i => by
          have a1 := s1 i
          simp only [hsol0 ω hω, hsol0 ω' hω', toPt_start] at a1
          convert a1 using 2; ring) n
      have e : y ω - y ω' = Sum.elim (fun i => (sol ω 1).start i - ω.1 (.inl (Sum.map pr pr i)) -
          ((sol ω' 1).start i - ω'.1 (.inl (Sum.map pr pr i)))) fun _ => ∑ i, C.ℓ i * (ω.1 (.inl i) - ω'.1 (.inl i)) := by
        funext n
        rcases n with i | i
        · rfl
        · simp only [y, Pi.sub_apply, Sum.elim_inr, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      rw [← e, Matrix.mulVec_sub] at this
      change |ω.1 n - C.A.mulVec (y ω) n - (ω'.1 n - C.A.mulVec (y ω') n)| ≤ _
      rw [sub_sub_sub_comm]
      exact this.trans (by linarith)
    · have hd := diffSize_pos k.2
      change |_ / _ - _ / _| ≤ _
      rw [← sub_div, abs_div, abs_of_pos (mul_pos hd hS0), div_le_iff₀ (mul_pos hd hS0)]
      refine (s2 (pr.symm k.1, k.2)).trans ?_
      have : diffSize k.2 * (20 * D) ≤ diffSize k.2 * (3 / 4 * D * S) := by
        refine mul_le_mul_of_nonneg_left ?_ hd.le
        nlinarith [show (100 : ℝ) ≤ 10 ^ 16 by norm_num]
      linarith
  have hc : ContractingWith (3 / 4) (maps.restrict Φ (Ω C S) (Ω C S)) :=
    ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => by
      exact contr a a.2 b b.2⟩
  have hmem : ((C.center, 0) : Unknown ι) ∈ Ω C S := ⟨fun n => by simp; norm_num, fun k => by
    rcases k with ⟨i, k⟩; fin_cases k <;> simp [boxSize]⟩
  obtain ⟨ω, hω, hfix, -⟩ := hc.exists_fixedPoint' (isClosed_Ω C S).isComplete maps hmem (edist_ne_top _ _)
  have hfix : Φ ω = ω := hfix
  have hx0 := hsol0 ω hω
  obtain ⟨h1, h2, -⟩ := (good ω hω).tame hK' 1 h01
  have hsl := (toPt_tame hK' hω).1
  have hy : y ω = 0 := C.A_injective (by
    have := congrArg Prod.fst hfix
    exact sub_eq_self.1 this)
  have hst : ∀ i, (sol ω 1).start i = (sol ω 0).start (Sum.map pr pr i) := fun i => by
    have := congrFun hy (.inl i)
    rw [hx0, toPt_start]; exact sub_eq_zero.1 this
  refine ⟨ω.1 (.inr ()), sol ω, by linarith [hτ ω hω], hsol ω hω, hx0 ▸ hsl, hx0 ▸ (toPt_tame hK' hω).2,
    fun j => ?_, fun j => ?_, fun j a => ?_, ?_⟩
  · refine log_injOn_pos (by simpa using by linarith [h1.v_ge j]) ?_ (hst (.inl j))
    rw [hx0]; exact exp_pos _
  · refine log_injOn_pos (by simpa using by linarith [h1.P_ge j]) ?_ (mul_left_cancel₀ (by norm_num) (hst (.inr j)))
    rw [hx0]; exact exp_pos _
  · have := congrFun (congrArg Prod.snd hfix) (pr j, a)
    have h3 : (sol ω 1).fast (pr.symm (pr j), a) / (diffSize a * S) = ω.2 (pr j, a) := this
    rw [Equiv.symm_apply_apply, div_eq_iff (mul_pos (diffSize_pos a) hS0).ne'] at h3
    rw [hx0, toPt_fast, h3]; ring
  · obtain ⟨i, j, hij⟩ := C.not_const
    refine ⟨i, j, fun he => ?_⟩
    have a1 := abs_le.1 (hω.1 (.inl (.inl i))); have a2 := abs_le.1 (hω.1 (.inl (.inl j)))
    have he' : ω.1 (.inl (.inl i)) = ω.1 (.inl (.inl j)) := by
      rw [hx0] at he; exact exp_injective he
    simp only [Certificate.center, Sum.elim_inl, Certificate.X, logs] at a1 a2
    have hz := (C.range 0 ⟨le_rfl, zero_le_one⟩).z_ge i; have hz' := (C.range 0 ⟨le_rfl, zero_le_one⟩).z_ge j
    have b1 := one_sub_inv_le_log_of_pos (show 0 < C.z 0 j / C.z 0 i by
      exact div_pos (by linarith) (by linarith))
    rw [log_div (by linarith) (by linarith), inv_div] at b1
    have b2 : C.z 0 i / C.z 0 j ≤ 100 / 101 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith

end SIRS.FatalNetwork.Counterexample
