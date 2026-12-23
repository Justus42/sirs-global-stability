module

public import SIRS.Unordered.Counterexample.Statement
public import SIRS.Unordered.Counterexample.Rotation
public import SIRS.Unordered.Counterexample.Network
public import SIRS.Unordered.Counterexample.Newton

/-!
# The counterexample, given a certificate for the limit model

`counterexample_of_certificate`: from a certified wave of the limit model to a network in which an infection
never settles. The existence of the certificate is an assumption here; `CertificateData/Main.lean` proves it.

The network has `K = 10 ^ 32`. Its rates are extreme: `R0` is about `5 * 10 ^ 14`, and in half of the cities
the susceptible die about `5 * 10 ^ 64` times as fast as the infected and the immune. It is a mathematical
example, not a model of a disease.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.Unified.Unordered.Counterexample

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α] {K : ℝ} {pr : Equiv.Perm ι} {e : α ≃ ι ⊕ ι}

/-- The rotation of the ring by one pair. -/
def turn (pr : Equiv.Perm ι) (e : α ≃ ι ⊕ ι) : Equiv.Perm α := (e.trans (Equiv.sumCongr pr pr)).trans e.symm

omit [DecidableEq ι] [Fintype ι] [Fintype α] in
theorem e_turn (a : α) : e (turn pr e a) = Sum.map pr pr (e a) := by simp [turn]

omit [Fintype ι] [Fintype α] in
theorem net_symmetric : Symmetric (net K pr e) (turn pr e) := by
  refine ⟨fun a b => ?_, fun _ _ => rfl, fun a => ?_, fun a => ?_, fun _ => rfl, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · change ringW K pr (e _) (e _) = ringW K pr (e a) (e b)
    rw [e_turn, e_turn]
    rcases e a with i | i <;> rcases e b with j | j <;> simp [ringW]
  all_goals simp only [net, e_turn]; rcases e a with i | i <;> rfl

/-- Solutions of the true model with positive start, in fast and slow coordinates. -/
def Sol (K : ℝ) (pr : ι → ι) (e : α ≃ ι ⊕ ι) (τ : ℝ) (x : ℝ → Pt ι) : Prop :=
  ∃ w : ℝ → State α, Solves (net K pr e).field w ∧ w 0 ∈ (net K pr e).admissible ∧ (∀ a, 0 < (w 0).y a) ∧ 0 < τ ∧
    x = fun s => chart K pr e (w (τ * s))

theorem flow (hK : 10 ^ 32 ≤ K) (hpr : ∀ i j, ∃ n : ℕ, pr^[n] i = j) : Flow K pr (Sol K pr e) where
  traj := by
    rintro τ x ⟨w, hw, -, -, hτ, rfl⟩
    exact isTraj_chart hK hw hτ
  exists_sol := by
    intro τ hτ _ a ha hf
    have hp := fun j => (Pt.p_bd hK ha hf j).1
    have hv : ∀ j, 0 < a.v K j := fun j => by linarith [Pt.v_bd hK ha.toRange hf j]
    have hV : ∀ j, 0 < a.V K j := fun j => by linarith [Pt.V_bd hK ha.toRange hf j]
    have hU : ∀ j, 0 < a.V K j + a.Z j / K := fun j => by
      linarith [Pt.V_bd hK ha.toRange hf j, abs_le.1 (small hK ((hf.Z j).trans (by norm_num)))]
    have hu : ∀ j, 0 < a.u j := fun j => by linarith [ha.u_ge j]
    have hP : ∀ j, 0 < a.P j := fun j => by linarith [ha.P_ge j]
    have pos : ∀ {f g : ι → ℝ} {A B : ℝ}, (∀ j, 0 < f j) → (∀ j, 0 < g j) → 0 < A → 0 < B → ∀ k,
        0 < Sum.elim (fun j => f j / A) (fun j => g j / B) k := fun {f g A B} hf hg hA hB k => by
      rcases k with j | j
      exacts [div_pos (hf j) hA, div_pos (hg j) hB]
    have adm : unchart K e a ∈ (net K pr e).admissible := fun k =>
      ⟨(pos hp hP (aM_pos hK 0) (aC_pos hK 0) (e k)).le, (pos hv hV (aM_pos hK 1) (aC_pos hK 1) (e k)).le,
        (pos hu hU (aM_pos hK 2) (aC_pos hK 2) (e k)).le, fun h => absurd h (net_open hK k).ne'⟩
    obtain ⟨w, hw0, hw, -, -⟩ := exists_unique_solution (net_valid (e := e) hK hpr) adm
    refine ⟨_, ⟨w, hw, hw0 ▸ adm, fun k => ?_, by linarith, rfl⟩, ?_⟩
    · rw [hw0]; exact pos hv hV (aM_pos hK 1) (aC_pos hK 1) (e k)
    · simp only [mul_zero, hw0]; exact chart_unchart hK ha

omit [DecidableEq ι] [Fintype ι] [Fintype α] in
/-- If the coordinates of `s` are those of `t`, moved by one pair, then `s` is the rotation of `t`. -/
theorem eq_rot (hK : 10 ^ 32 ≤ K) {s t : State α} (hφ : ∀ j, (chart K pr e t).φ K pr j ≠ 0)
    (hu : ∀ j, (chart K pr e s).u j = (chart K pr e t).u (pr j))
    (hP : ∀ j, (chart K pr e s).P j = (chart K pr e t).P (pr j))
    (hf : ∀ j a, (chart K pr e s).fast (j, a) = (chart K pr e t).fast (pr j, a)) : s = rot (turn pr e) t := by
  have h0 : K ≠ 0 := (K_facts hK).1.ne'
  have ha := fun i => (aM_pos hK i).ne'; have hb := fun i => (aC_pos hK i).ne'
  have z1 : ∀ j, s.z (e.symm (.inl j)) = t.z (e.symm (.inl (pr j))) := fun j => mul_left_cancel₀ (ha 2) (hu j)
  have x2 : ∀ j, s.x (e.symm (.inr j)) = t.x (e.symm (.inr (pr j))) := fun j => mul_left_cancel₀ (hb 0) (hP j)
  have y1 : ∀ j, s.y (e.symm (.inl j)) = t.y (e.symm (.inl (pr j))) := fun j => by
    have h := mul_left_cancel₀ h0 (hf j 1)
    rw [z1 j] at h; exact mul_left_cancel₀ (ha 1) (sub_left_injective h)
  have y2 : ∀ j, s.y (e.symm (.inr j)) = t.y (e.symm (.inr (pr j))) := fun j => by
    have h := mul_left_cancel₀ h0 (hf j 2)
    rw [x2 j, y1 j] at h; exact mul_left_cancel₀ (hb 1) (sub_left_injective h)
  have z2 : ∀ j, s.z (e.symm (.inr j)) = t.z (e.symm (.inr (pr j))) := fun j => by
    have h := mul_left_cancel₀ h0 (hf j 3)
    rw [y2 j] at h; exact mul_left_cancel₀ (hb 2) (sub_left_injective h)
  have x1 : ∀ j, s.x (e.symm (.inl j)) = t.x (e.symm (.inl (pr j))) := fun j => by
    have h := mul_left_cancel₀ h0 (hf j 0)
    rw [z1 j, y2 (pr j)] at h
    have h3 := hφ (pr j)
    rw [Pt.φ, chart_V h0] at h3
    exact mul_left_cancel₀ (ha 0) (mul_right_cancel₀ h3 (sub_left_injective h))
  refine State.ext fun a => ?_
  obtain ⟨k, rfl⟩ := e.symm.surjective a
  have ht : turn pr e (e.symm k) = e.symm (Sum.map pr pr k) := by simp [turn]
  change _ = t.x (turn pr e _) ∧ _ = t.y (turn pr e _) ∧ _ = t.z (turn pr e _)
  rw [ht]
  rcases k with j | j
  exacts [⟨x1 j, y1 j, z1 j⟩, ⟨x2 j, y2 j, z2 j⟩]

/-- **The counterexample**, given a certificate for a ring of pairs. -/
theorem counterexample_of_certificate (C : Certificate ι pr) (hpr : ∀ i j, ∃ n : ℕ, pr^[n] i = j) :
    CounterexampleStatement := by
  have hK : (10 : ℝ) ^ 32 ≤ (10 ^ 16) ^ 2 := by norm_num
  set K : ℝ := (10 ^ 16) ^ 2 with hKdef
  let e : Fin (Fintype.card (ι ⊕ ι)) ≃ ι ⊕ ι := (Fintype.equivFin _).symm
  obtain ⟨τ, x, hτ, ⟨w, hw, hw0, hwy, -, rfl⟩, h1, h2, h3, h4, h5, i, j, hij⟩ :=
    exists_rotating C (le_refl ((10 : ℝ) ^ 16)) hKdef (flow (e := e) hK hpr)
  simp only [mul_zero, mul_one] at h1 h2 h3 h4 h5 hij
  have hP := net_valid (K := K) (pr := pr) (e := e) hK hpr
  have hne : (net K pr e).field (w 0) ≠ 0 := fun h => by
    have hc : Solves (net K pr e).field fun _ => w 0 := fun t _ => by
      rw [h]; exact hasDerivWithinAt_const _ _ _
    have h6 : w τ = w 0 := hw.eq_of_eq hP.locallyLipschitz_field hc rfl hτ.le
    rw [h6] at h3
    obtain ⟨n, hn⟩ := hpr i j
    have h7 : ∀ (n : ℕ) i, (chart K pr e (w 0)).u (pr^[n] i) = (chart K pr e (w 0)).u i := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun i => (ih (pr i)).trans (h3 i).symm
    exact hij (hn ▸ (h7 n i).symm)
  have hrot := eq_rot (s := w τ) (t := w 0) hK
    (fun j => (lt_of_lt_of_le (by norm_num) (Pt.φ_bd (pr := pr) hK h1.toRange h2 j).1).ne' : ∀ j, (chart K pr e (w 0)).φ K pr j ≠ 0) h3 h4 h5
  obtain ⟨h6, h7⟩ := not_tendsto_of_rot hP net_symmetric hw hw0 hne hτ hrot
  exact ⟨_, net K pr e, hP, net_open hK, fun _ => rfl, fun _ _ _ => rfl, h6, w, hw, hw0,
    ⟨e.symm (.inl i), (hwy _).ne'⟩, h7⟩

open Fin.CommRing in
theorem prev_transitive : ∀ i j : Fin 200, ∃ n : ℕ, prev^[n] i = j := by
  have h : ∀ (n : ℕ) (i : Fin 200), prev^[n] i = i - (n : Fin 200) := fun n => by
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply, ih, Nat.cast_succ]; change i - 1 - _ = _; abel
  intro i j
  exact ⟨(i - j).val, by rw [h, Fin.cast_val_eq_self]; abel⟩

/-- The ring of 200 pairs: the only thing left to supply is the certificate. -/
theorem counterexample_of_certificate_200 (C : Certificate (Fin 200) prev) : CounterexampleStatement :=
  counterexample_of_certificate C prev_transitive

end SIRS.Unified.Unordered.Counterexample
