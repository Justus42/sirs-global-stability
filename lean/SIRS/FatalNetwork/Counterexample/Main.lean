module

public import SIRS.FatalNetwork.Counterexample.Network
public import SIRS.FatalNetwork.Counterexample.Newton
public import SIRS.FatalNetwork.Counterexample.Statement

/-!
# The counterexample with deaths, given a certificate for the limit model

`counterexample_of_certificate`: from a certified wave of the limit model to a network with deaths among the immune
in which an infection never settles. The limit model and its certificate are those of the older counterexample in
`SIRS/Unordered/Counterexample/`. The existence of the certificate is an assumption here.

The network has `K = 10 ^ 32`. Its rates are extreme: in half of the cities the susceptible are vaccinated with the rate
`10 ^ 128` and the immune die with the rate `2 * 10 ^ 63`, while an infection lasts for the time `10 ^ (-32)`. It is a
mathematical example, not a model of a disease.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.FatalNetwork.Counterexample

open SIRS.Unified.Unordered.Counterexample (Certificate)

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α] {K : ℝ} {pr : ι → ι} {e : α ≃ ι ⊕ ι}

/-- Solutions of the true model with infection, in fast and slow coordinates. -/
def Sol (K : ℝ) (pr : ι → ι) (e : α ≃ ι ⊕ ι) (τ : ℝ) (x : ℝ → Pt ι) : Prop :=
  ∃ w : ℝ → State α, Solves (net K pr e).field w ∧ w 0 ∈ (net K pr e).admissible ∧ w 0 ∈ (net K pr e).infected ∧
    0 < τ ∧ x = fun s => chart K pr (red K e (w (τ * s)))

theorem flow [Nonempty ι] (hK : 10 ^ 32 ≤ K) (hpr : ∀ i j, ∃ n : ℕ, pr^[n] i = j) : Flow K pr (Sol K pr e) where
  traj := by
    rintro τ x ⟨w, hw, -, -, hτ, rfl⟩
    exact isTraj_chart hK (solves_red hK hw) hτ
  exists_sol := by
    intro τ hτ _ a ha hf
    have hp : ∀ j, 0 < a.p K j := fun j => by linarith [Pt.p_bd hK ha hf j]
    have hu : ∀ j, 0 < a.u K j := fun j => by linarith [Pt.u_bd hK ha hf j]
    have hv : ∀ j, 0 < a.v j := fun j => by linarith [ha.v_ge j]
    have hP : ∀ j, 0 < a.P j := fun j => by linarith [ha.P_ge j]
    have hV : ∀ j, 0 < a.V K j := fun j => by linarith [Pt.V_bd hK ha.toRange hf j]
    have pos : ∀ {f g : ι → ℝ} {A B : ℝ}, (∀ j, 0 < f j) → (∀ j, 0 < g j) → 0 < A → 0 < B → ∀ k,
        0 < Sum.elim (fun j => f j / A) (fun j => g j / B) k := fun {f g A B} hf hg hA hB k => by
      rcases k with j | j
      exacts [div_pos (hf j) hA, div_pos (hg j) hB]
    have ha' : ∀ k, 0 < (lift K e (unchart K a)).a k := fun k => pos hv hV (aM_pos hK 1) (aC_pos hK 1) (e k)
    have adm : lift K e (unchart K a) ∈ (net K pr e).admissible := fun k => by
      refine ⟨(pos hp hP (aM_pos hK 0) (aC_pos hK 0) (e k)).le, (ha' k).le, le_rfl, ?_,
        fun h => absurd h (one_div_pos.2 (K_facts hK).1).ne'⟩
      change 0 ≤ Sum.elim _ _ (e k)
      rcases e k with j | j
      exacts [(div_pos (hu j) (aM_pos hK 2)).le, le_rfl]
    have inf : lift K e (unchart K a) ∈ (net K pr e).infected :=
      ⟨e.symm (.inl (Classical.arbitrary ι)), Or.inl (ha' _).ne'⟩
    obtain ⟨w, hw0, hw, -, -⟩ := (net_valid (e := e) hK hpr).solutions adm
    refine ⟨_, ⟨w, hw, hw0 ▸ adm, hw0 ▸ inf, by linarith, rfl⟩, ?_⟩
    simp only [mul_zero, hw0, red_lift hK, chart_unchart hK ha]

/-- **The counterexample**, given a certificate for a ring of pairs. -/
theorem counterexample_of_certificate {pr : Equiv.Perm ι} (C : Certificate ι pr)
    (hpr : ∀ i j, ∃ n : ℕ, pr^[n] i = j) : CounterexampleStatement := by
  have hK : (10 : ℝ) ^ 32 ≤ (10 ^ 16) ^ 2 := by norm_num
  set K : ℝ := (10 ^ 16) ^ 2 with hKdef
  let e : Fin (Fintype.card (ι ⊕ ι)) ≃ ι ⊕ ι := (Fintype.equivFin _).symm
  have : Nonempty ι := let ⟨i, _⟩ := C.not_const; ⟨i⟩
  obtain ⟨τ, x, hτ, ⟨w, hw, hw0, hwi, -, rfl⟩, h1, h2, h3, h4, h5, i, j, hij⟩ :=
    exists_rotating C (le_refl ((10 : ℝ) ^ 16)) hKdef (flow (e := e) hK hpr)
  simp only [mul_zero, mul_one] at h1 h2 h3 h4 h5 hij
  have hturn := eq_turn (r := red K e (w τ)) (r' := red K e (w 0)) hK
    (fun j => (lt_of_lt_of_le (by norm_num) (Pt.φ_bd (pr := pr) hK h1.toRange h2 j).1).ne') h3 h4 h5
  refine ⟨_, net K pr e, net_valid hK hpr, one_lt_R0 hK hpr, fun _ => ⟨one_div_pos.2 (K_facts hK).1, rfl, rfl, rfl,
    recovery_pos hK, rfl⟩, rfl, net_kinds hK, w, hw, hw0, hwi, fun s hs => hij ?_⟩
  -- a limit would make all pairs equal
  have h6 := start_eq_of_tendsto (solves_red hK hw) hτ hturn ((continuous_red.tendsto s).comp hs) 1
  have h7 : ∀ (n : ℕ) i, red K e (w 0) 1 (pr^[n] i) = red K e (w 0) 1 i := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun i => (ih (pr i)).trans (h6 i).symm
  obtain ⟨n, hn⟩ := hpr i j
  exact hn ▸ (h7 n i).symm

end SIRS.FatalNetwork.Counterexample
