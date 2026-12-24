module

public import SIRS.FatalNetwork.NetEquilibrium

@[expose] public section

/-!
# `R0 ≤ 1`, and starts without infection

* `Valid.no_infection`, `Valid.tendsto_of_not_infected`: without infection at time `0` there is none later, and the solution
  converges to the state without infection.
* `Valid.stable_free`, `Valid.tendsto_of_R0_le_one`: if `R0 ≤ 1`, the state without infection is stable and attracts all solutions,
  if every city has no vaccination of the susceptible, or no additional deaths among the immune, or lifelong immunity.

The function is `∑ i, c i * a i + ∑ i, k i * y i` with weights from the Perron-Frobenius theory (`Valid.exists_left_weights`),
plus a multiple of the functions of `Valid.exists_excess`.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.Net

variable {ι : Type*} [Fintype ι] {N : Net ι}

namespace Valid

variable (hN : N.Valid)

include hN

/-! ### Starts without infection -/

omit [Fintype ι] in
theorem not_infected_iff [Fintype ι] {s : State ι} :
    s ∉ N.infected ↔ ∀ i, s.a i = 0 ∧ (∑ k, N.WI k i) * s.y i = 0 := by
  constructor
  · refine fun h i => ⟨by_contra fun h1 => h ⟨i, Or.inl h1⟩, by_contra fun h1 => ?_⟩
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h1
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    exact h ⟨i, Or.inr ⟨h3, k, (hN.WI_nonneg k i).lt_of_ne' hk⟩⟩
  · rintro h ⟨i, hi | ⟨hi, k, hk⟩⟩
    · exact hi (h i).1
    · have : 0 < ∑ k, N.WI k i := Finset.sum_pos' (fun k _ => hN.WI_nonneg k i) ⟨k, Finset.mem_univ k, hk⟩
      exact hi ((mul_eq_zero.1 (h i).2).resolve_left this.ne')

variable {u : ℝ → State ι}

/-- **If nobody can infect others at time `0`, nobody can later.** -/
theorem no_infection (hu : Solves N.field u) (h0 : u 0 ∈ N.adm) (hI : u 0 ∉ N.infected) {t : ℝ} (ht : 0 ≤ t) :
    u t ∉ N.infected := by
  rw [hN.not_infected_iff] at hI ⊢
  obtain ⟨M, hM, hsM, hM'⟩ := hN.exists_bound (u 0)
  have hbox := fun t (ht : 0 ≤ t) => hN.stays_box hu hM hM' ⟨h0, hsM⟩ ht
  obtain ⟨X, hX, hXi⟩ : ∃ X, 0 ≤ X ∧ ∀ i, M + N.ζ i ≤ X := by
    have h1 : ∀ i, N.ζ i ≤ ∑ i, N.ζ i := fun i =>
      Finset.single_le_sum (fun i _ => hN.ζ_nonneg i) (Finset.mem_univ i)
    exact ⟨M + ∑ i, N.ζ i, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hN.ζ_nonneg i],
      fun i => by linarith [h1 i]⟩
  let q : ι → ℝ := fun i => ∑ k, N.WI k i
  have hq : ∀ i, 0 ≤ q i := fun i => Finset.sum_nonneg fun k _ => hN.WI_nonneg k i
  let S : State ι → ℝ := fun s => ∑ i, (s.a i + q i * s.y i)
  let C : ℝ := X * (∑ i, ∑ j, N.WA i j + 1) + ∑ i, q i * N.α i
  have hterm : ∀ s ∈ N.adm, ∀ i, 0 ≤ s.a i + q i * s.y i := fun s hs i =>
    add_nonneg (hs i).2.1 (mul_nonneg (hq i) (hs i).2.2.1)
  have hS : ∀ t, 0 ≤ t → HasDerivWithinAt (fun τ => S (u τ))
      (∑ i, ((N.field (u t)).a i + q i * (N.field (u t)).y i)) (Ici 0) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun i _ => (State.deriv_a (hu t ht) i).add ((State.deriv_y (hu t ht) i).const_mul (q i))
  have hbound : ∀ s ∈ N.box M, ∑ i, ((N.field s).a i + q i * (N.field s).y i) ≤ C * S s := fun s hsb => by
    have hs := hsb.1
    have hS0 : 0 ≤ S s := Finset.sum_nonneg fun i _ => hterm s hs i
    have ha : ∀ j, s.a j ≤ S s := fun j =>
      (le_add_of_nonneg_right (mul_nonneg (hq j) (hs j).2.2.1)).trans
        (Finset.single_le_sum (f := fun i => s.a i + q i * s.y i) (fun i _ => hterm s hs i) (Finset.mem_univ j))
    have h1 : ∀ i, (N.field s).a i + q i * (N.field s).y i
        ≤ X * (∑ j, N.WA i j * S s + ∑ j, N.WI i j * s.y j) + q i * N.α i * S s := fun i => by
      have h2 := mul_le_mul_of_nonneg_right ((hN.coord_le hsb i).1.trans (hXi i))
        (hN.force_nonneg (fun j => (hs j).2.1) (fun j => (hs j).2.2.1) i)
      have h3 : N.force s i ≤ ∑ j, N.WA i j * S s + ∑ j, N.WI i j * s.y j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => add_le_add (mul_le_mul_of_nonneg_left (ha j) (hN.WA_nonneg i j)) le_rfl
      have h4 := mul_nonneg (hN.r_pos i).le (hs i).2.1
      have h5 := mul_nonneg (hq i) (mul_nonneg (hN.g_pos i).le (hs i).2.2.1)
      have h6 := mul_le_mul_of_nonneg_left (ha i) (mul_nonneg (hq i) (hN.α_pos i).le)
      have h7 := mul_le_mul_of_nonneg_left h3 hX
      rw [field_a, field_y]
      linarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    have h2 : ∑ i, ∑ j, N.WI i j * s.y j = ∑ j, q j * s.y j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    have h3 : ∑ j, q j * s.y j ≤ S s :=
      Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (hs j).2.1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h2, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left h3 hX
    simp only [C]
    linarith
  have hle := le_exp_of_deriv_le (t₀ := 0) (c := -C) (a := 0) hS (fun t ht => by
    have := hbound _ (hbox t ht)
    linarith) ht
  have hS0 : S (u 0) = 0 := Finset.sum_eq_zero fun i _ => by rw [(hI i).1, zero_add]; exact (hI i).2
  rw [hS0, sub_zero, zero_mul, add_zero] at hle
  have hadm := (hbox t ht).1
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm _ hadm i).1
    (le_antisymm hle (Finset.sum_nonneg fun i _ => hterm _ hadm i))
  intro i
  have h2 := h1 i (Finset.mem_univ i)
  have h3 := (hadm i).2.1
  have h4 := mul_nonneg (hq i) (hadm i).2.2.1
  exact ⟨by linarith, by change q i * _ = 0; linarith⟩

/-- **Without infection at time `0`** the solution converges to the state without infection, for all rates. -/
theorem tendsto_of_not_infected (hu : Solves N.field u) (h0 : u 0 ∈ N.adm) (hI : u 0 ∉ N.infected) :
    Tendsto u atTop (𝓝 N.free) := by
  have ha : ∀ i, Tendsto (fun t => (u t).a i) atTop (𝓝 0) := fun i => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ((hN.not_infected_iff.1 (hN.no_infection hu h0 hI ht) i).1).symm
  exact hN.tendsto_free hu h0 ha fun i => hN.tendsto_y_of_a hu (ha i)

/-! ### Weights -/

/-- **Weights for `R0 ≤ 1`.** -/
theorem exists_left_weights [DecidableEq ι] (hR : N.R0 ≤ 1) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ j, ∑ i, c i * (N.x₀ i * N.W i j) ≤ c j * N.r j := by
  obtain ⟨v, hv, hvW⟩ := exists_subinvariant_vector hN.reduced_valid (hN.R0_eq ▸ hR)
  replace hvW : ∀ i, ∑ j, N.x₀ i * N.W i j * v j ≤ N.r i * v i := hvW
  rcases isEmpty_or_nonempty ι with h0 | h0
  · exact ⟨fun _ => 1, fun _ => one_pos, fun j => (h0.false j).elim⟩
  have hr := hN.r_pos
  -- a matrix with row sums at most `1`, and the missing part added on the diagonal
  let B : ι → ι → ℝ := fun i j => N.x₀ i * N.W i j * v j / (N.r i * v i)
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => div_nonneg (mul_nonneg (mul_nonneg (hN.x₀_pos i).le
    (hN.W_isIrreducible.nonneg i j)) (hv j).le) (mul_pos (hr i) (hv i)).le
  have hB1 : ∀ i, ∑ j, B i j ≤ 1 := fun i => by
    rw [← Finset.sum_div, div_le_one (mul_pos (hr i) (hv i))]
    exact hvW i
  let A : Matrix ι ι ℝ := fun i j => B i j + if i = j then 1 - ∑ l, B i l else 0
  have hAB : ∀ i j, B i j ≤ A i j := fun i j => by
    change _ ≤ _ + _
    split_ifs
    · linarith [hB1 i]
    · linarith
  have hA1 : ∀ i, ∑ j, A i j = 1 := fun i => by
    change ∑ j, (_ + _) = _
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  obtain ⟨d, hd, hdA⟩ := exists_balancing_weights (A := A) hN.W_isIrreducible
    (fun i j => (hB0 i j).trans (hAB i j)) fun i j h => (div_pos (mul_pos (mul_pos (hN.x₀_pos i) h)
      (hv j)) (mul_pos (hr i) (hv i))).trans_le (hAB i j)
  refine ⟨fun i => d i / (N.r i * v i), fun i => div_pos (hd i) (mul_pos (hr i) (hv i)), fun j => ?_⟩
  have h1 : ∑ i, d i * B i j ≤ d j := by
    have h2 := hdA j
    rw [← Finset.mul_sum, hA1, mul_one] at h2
    rw [h2]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAB i j) (hd i).le
  refine le_of_mul_le_mul_right ?_ (hv j)
  rw [Finset.sum_mul]
  refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans (h1.trans (le_of_eq ?_))
  · simp only [B]; ring
  · have h3 := (hv j).ne'
    have h4 := (hr j).ne'
    field_simp

/-! ### The function -/

/-- **The function for `R0 ≤ 1`.** -/
theorem exists_function [DecidableEq ι] (hR : N.R0 ≤ 1) (hc : ∀ i, N.ν i = 0 ∨ N.dZ i = 0 ∨ N.δ i = 0) {M : ℝ}
    (hM : 1 ≤ M) (hM' : ∀ i, N.μ i + N.dZ i * N.ζ i ≤ N.μ i * M) :
    ∃ L : State ι → ℝ, ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ Continuous L ∧ L N.free = 0 ∧
      (∀ s ∈ N.adm, ∀ i, c i * s.a i ≤ L s) ∧
      ∀ u : ℝ → State ι, Solves N.field u → u 0 ∈ N.box M → ∀ t, 0 < t → ∃ D ≤ 0, LDini (fun τ => L (u τ)) t D ∧
        (D = 0 → ∀ i, ((u t).x i - N.x₀ i) * N.force (u t) i = 0 ∧ (N.δ i = 0 ∨ size (u t) i ≤ N.x₀ i + N.free.z i)) := by
  obtain ⟨c, hcp, hcW⟩ := hN.exists_left_weights hR
  choose E d hd hE hE0 hEf hEx hEz hEd using fun i => hN.exists_excess (hc i)
  -- a bound for the forces
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ s ∈ N.box M, ∀ i, N.force s i ≤ B := by
    have h1 : ∀ i, ∃ B, ∀ s ∈ N.box M, N.force s i ≤ B := fun i => by
      have : Continuous fun s : State ι => N.force s i := by unfold force; fun_prop
      obtain ⟨B, hB⟩ := (N.isCompact_box M).exists_bound_of_continuousOn this.continuousOn
      exact ⟨B, fun s hs => (le_abs_self _).trans (hB s hs)⟩
    choose B hB using h1
    refine ⟨∑ i, |B i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun s hs i => (hB i s hs).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  let k : ι → ℝ := fun j => (∑ i, c i * (N.x₀ i * N.WI i j)) / N.g j
  have hk : ∀ j, 0 ≤ k j := fun j => div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hcp i).le (mul_nonneg (hN.x₀_pos i).le (hN.WI_nonneg i j))) (hN.g_pos j).le
  have hkg : ∀ j, k j * N.g j = ∑ i, c i * (N.x₀ i * N.WI i j) := fun j => div_mul_cancel₀ _ (hN.g_pos j).ne'
  let K : ι → ℝ := fun i => (c i * B + 1) / d i
  have hK : ∀ i, 0 < K i := fun i => div_pos (by linarith [mul_nonneg (hcp i).le hB0]) (hd i)
  have hKd : ∀ i, K i * d i = c i * B + 1 := fun i => div_mul_cancel₀ _ (hd i).ne'
  refine ⟨fun s => ∑ i, (c i * s.a i + k i * s.y i + K i * E i s), c, hcp, ?_, ?_, fun s hs i => ?_,
    fun u hu h0 t ht => ?_⟩
  · exact continuous_finsetSum _ fun i _ => by have := hE i; fun_prop
  · refine Finset.sum_eq_zero fun i _ => ?_
    change c i * 0 + k i * 0 + K i * E i N.free = 0
    rw [hEf i]; ring
  · have h1 : ∀ i, c i * s.a i ≤ c i * s.a i + k i * s.y i + K i * E i s := fun i => by
      have := mul_nonneg (hk i) (hs i).2.2.1
      have := mul_nonneg (hK i).le (hE0 i s)
      linarith
    exact (h1 i).trans (Finset.single_le_sum (f := fun i => c i * s.a i + k i * s.y i + K i * E i s)
      (fun i _ => (mul_nonneg (hcp i).le (hs i).2.1).trans (h1 i)) (Finset.mem_univ i))
  · have hbox := hN.stays_box hu hM hM' h0 ht.le
    obtain ⟨s, hs⟩ : ∃ s, s = u t := ⟨_, rfl⟩
    rw [← hs] at hbox
    have hadm := hbox.1
    have hF := hN.force_nonneg (fun j => (hadm j).2.1) fun j => (hadm j).2.2.1
    -- the terms of the bound
    have hterm : ∀ i, c i * ((s.x i - N.x₀ i) * N.force s i) - K i * (d i * E i s) ≤ -E i s := fun i => by
      have h1 := mul_le_mul_of_nonneg_right (hEx i s hadm) (hF i)
      have h2 := mul_le_mul_of_nonneg_left (hB s hbox i) (hE0 i s)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (hcp i).le
      have h4 : K i * (d i * E i s) = (c i * B + 1) * E i s := by rw [← hKd]; ring
      linarith
    -- the sum of the forces
    have hsum : ∑ i, (c i * (N.x₀ i * N.force s i) + (-(c i * (N.r i * s.a i)) + k i * (N.α i * s.a i - N.g i * s.y i))) ≤ 0 := by
      have h1 : ∑ i, c i * (N.x₀ i * N.force s i)
          = ∑ j, ((∑ i, c i * (N.x₀ i * N.WA i j)) * s.a j + k j * N.g j * s.y j) := by
        simp only [hkg, Finset.sum_mul, ← Finset.sum_add_distrib, force, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib]
      refine Finset.sum_nonpos fun j _ => ?_
      have h2 := hcW j
      have h3 : ∑ i, c i * (N.x₀ i * N.W i j) = ∑ i, c i * (N.x₀ i * N.WA i j) + k j * N.α j := by
        have h4 : k j * N.α j = ∑ i, c i * (N.x₀ i * N.WI i j) * N.q j := by
          rw [← Finset.sum_mul, ← hkg, ← hN.g_mul_q j]; ring
        rw [h4, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [W, Matrix.of_apply]; ring
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_right h2 (hadm j).2.1
      linarith
    refine ⟨∑ i, (c i * ((s.x i - N.x₀ i) * N.force s i) - K i * (d i * E i s)),
      Finset.sum_nonpos fun i _ => (hterm i).trans (neg_nonpos.2 (hE0 i s)), ?_, fun hD i => ?_⟩
    · have h1 := LDini.sum (s := Finset.univ) (F := fun i τ => c i * (u τ).a i + k i * (u τ).y i + K i * E i (u τ))
        (t := t) (D := fun i => c i * (N.field (u t)).a i + k i * (N.field (u t)).y i + K i * -(d i * E i (u t)))
        fun i _ => (LDini.of_deriv (left_deriv (((State.deriv_a (hu t ht.le) i).const_mul (c i)).add
          ((State.deriv_y (hu t ht.le) i).const_mul (k i))) ht)).add ((hEd i u hu h0.1 t ht).const_mul (hK i).le)
      refine h1.mono ?_
      rw [← hs]
      have h2 : ∑ i, (c i * (N.field s).a i + k i * (N.field s).y i + K i * -(d i * E i s))
          = ∑ i, (c i * ((s.x i - N.x₀ i) * N.force s i) - K i * (d i * E i s))
            + ∑ i, (c i * (N.x₀ i * N.force s i) + (-(c i * (N.r i * s.a i)) + k i * (N.α i * s.a i - N.g i * s.y i))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [field_a, field_y]; ring
      linarith
    · rw [← hs]
      have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => (hterm i).trans (neg_nonpos.2 (hE0 i s))).1 hD i
        (Finset.mem_univ i)
      have h2 := hterm i
      have h3 : E i s = 0 := le_antisymm (by linarith) (hE0 i s)
      rw [h3, mul_zero, mul_zero, sub_zero] at h1
      exact ⟨(mul_eq_zero.1 h1).resolve_left (hcp i).ne', hEz i s hadm h3⟩

/-! ### Extinction -/

section

variable [DecidableEq ι] (hR : N.R0 ≤ 1) (hc : ∀ i, N.ν i = 0 ∨ N.dZ i = 0 ∨ N.δ i = 0)

include hR hc

/-- **Stability of the state without infection if `R0 ≤ 1`.** -/
theorem stable_free : StableIn N.field N.adm N.free := by
  intro ε hε
  obtain ⟨M₀, hM₀, hs₀, hM₀'⟩ := hN.exists_bound N.free
  have hM : 1 ≤ M₀ + 1 := by linarith
  have hM' : ∀ i, N.μ i + N.dZ i * N.ζ i ≤ N.μ i * (M₀ + 1) := fun i => by linarith [hM₀' i, hN.μ_nonneg i]
  obtain ⟨C, hC, hclose⟩ := hN.close_free hM hM'
  obtain ⟨L, c, hcp, hL, hL0, hLa, hLd⟩ := hN.exists_function hR hc hM hM'
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, C * η < ε := ⟨ε / (2 * C), by positivity, by field_simp; linarith⟩
  -- the neighbourhood
  have n1 : ∀ᶠ s in 𝓝 N.free, ∀ i, size s i ≤ M₀ + 1 := eventually_all.2 fun i => by
    have : Continuous fun s : State ι => size s i := by unfold size; fun_prop
    exact (this.continuousAt.eventually (gt_mem_nhds (by linarith [hs₀ i] : size N.free i < M₀ + 1))).mono
      fun s hs => hs.le
  have n2 : ∀ᶠ s in 𝓝 N.free, ∀ i, L s < c i * η := eventually_all.2 fun i =>
    hL.continuousAt.eventually (gt_mem_nhds (by rw [hL0]; exact mul_pos (hcp i) hη))
  have n3 : ∀ᶠ s in 𝓝 N.free, dist s N.free < η := Metric.ball_mem_nhds _ hη
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (n1.and (n2.and n3))
  refine ⟨r, hr, fun u hu h0 hd t ht => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hball hd
  have hbox : u 0 ∈ N.box (M₀ + 1) := ⟨h0, k1⟩
  have hanti : AntitoneOn (fun t => L (u t)) (Ici 0) :=
    antitoneOn_of_lDini (hL.comp_continuousOn hu.continuousOn) fun t ht => by
      obtain ⟨D, hD, h1, -⟩ := hLd u hu hbox t ht
      exact h1.mono hD
  have ha : ∀ t, 0 ≤ t → ∀ i, (u t).a i ≤ η := fun t ht i => by
    have h1 := hLa _ (hN.stays hu h0 ht) i
    have h2 : L (u t) ≤ L (u 0) := hanti self_mem_Ici ht ht
    exact le_of_mul_le_mul_left (by linarith [k2 i]) (hcp i)
  refine (State.dist_lt_iff hε).2 fun i => ?_
  have k4 := (State.dist_lt_iff hη).1 k3
  obtain ⟨c1, c2, c3, c4⟩ := hclose u hu hbox η hη (fun i => ⟨(k4 i).1.le, by
    have h1 := (k4 i).2.2.1
    have h2 : N.free.y i = 0 := rfl
    rw [h2, sub_zero] at h1
    exact (le_abs_self _).trans h1.le, (k4 i).2.2.2.le⟩) ha t ht i
  have h2 : N.free.y i = 0 := rfl
  have h3 : N.free.a i = 0 := rfl
  rw [h2, h3, sub_zero, sub_zero]
  exact ⟨c1.trans_lt hηε, c2.trans_lt hηε, c3.trans_lt hηε, c4.trans_lt hηε⟩

/-- **The infection dies out if `R0 ≤ 1`.** -/
theorem tendsto_of_R0_le_one (hu : Solves N.field u) (h0 : u 0 ∈ N.adm) : Tendsto u atTop (𝓝 N.free) := by
  obtain ⟨M, hM, hsM, hM'⟩ := hN.exists_bound (u 0)
  obtain ⟨L, c, hcp, hL, hL0, hLa, hLd⟩ := hN.exists_function hR hc hM hM'
  have hdesc : ∀ v : ℝ → State ι, Solves N.field v → v 0 ∈ N.box M → AntitoneOn (fun t => L (v t)) (Ici 0) :=
    fun v hv h0 => antitoneOn_of_lDini (hL.comp_continuousOn hv.continuousOn) fun t ht => by
      obtain ⟨D, hD, h1, -⟩ := hLd v hv h0 t ht
      exact h1.mono hD
  obtain ⟨w, hw, hwK, hwL, hlim⟩ := exists_limit_solution N.contDiff_field.locallyLipschitz (N.isCompact_box M) hu
    (fun t ht => hN.stays_box hu hM hM' ⟨h0, hsM⟩ ht)
    (fun s hs => by obtain ⟨w, h1, h2, -⟩ := hN.exists_solution_le hM hM' hs; exact ⟨w, h1, h2⟩)
    hL.continuousOn (hdesc u hu ⟨h0, hsM⟩)
  have hw0 := hwK 0 le_rfl
  -- on the limit solution there is no infection
  have hcase : ∀ t, 0 < t → ∀ i, ((w t).x i - N.x₀ i) * N.force (w t) i = 0 ∧
      (N.δ i = 0 ∨ size (w t) i ≤ N.x₀ i + N.free.z i) := fun t ht => by
    obtain ⟨D, hD, h1, h2⟩ := hLd w hw hw0 t ht
    refine h2 (le_antisymm hD (h1.nonneg_of_const ?_))
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    rw [hwL s hs.1.le, hwL t ht.le]
  have hI : w 0 ∉ N.infected := fun hI => by
    obtain ⟨i, -⟩ := id hI
    have hpos := fun t (ht : 0 < t) => hN.pos_of_infected hw hw0.1 hI ht
    have hF : ∀ t, 0 < t → 0 < N.force (w t) i := fun t ht =>
      hN.force_pos (fun j => (hpos t ht j).1) (fun j => (hpos t ht j).2) i
    have hx : ∀ t, 0 < t → (w t).x i = N.x₀ i := fun t ht => by
      linarith [(mul_eq_zero.1 (hcase t ht i).1).resolve_right (hF t ht).ne']
    have h1 : (N.field (w 1)).x i = 0 := by
      have h2 := (State.deriv_x (hw 1 zero_le_one) i).hasDerivAt (Ici_mem_nhds one_pos)
      refine h2.unique ((hasDerivAt_const (1 : ℝ) (N.x₀ i)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioi_mem_nhds one_pos] with t ht using hx t ht
    rw [field_x, hx 1 one_pos] at h1
    have h2 := hN.x₀_eq i
    have h3 := mul_pos (hN.x₀_pos i) (hF 1 one_pos)
    rcases (hcase 1 one_pos i).2 with h4 | h4
    · rw [h4] at h1 h2; linarith
    · unfold size at h4
      rw [hx 1 one_pos] at h4
      have h5 := mul_nonneg (hN.δ_nonneg i) (by linarith [(hpos 1 one_pos i).1, (hpos 1 one_pos i).2] :
        0 ≤ N.free.z i - (w 1).z i)
      linarith
  have hwf := hN.tendsto_of_not_infected hw hw0.1 hI
  -- so the solution comes close to the state without infection, and stays there
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨η, hη, hst⟩ := hN.stable_free hR hc ε hε
  obtain ⟨t, h1, h2⟩ := ((hwf.eventually (Metric.ball_mem_nhds _ (half_pos hη))).and (eventually_ge_atTop 0)).exists
  obtain ⟨s, -, hs0, h3⟩ := hlim t h2 (η / 2) (half_pos hη) 0
  refine ⟨s, fun τ hτ => ?_⟩
  have h4 := hst (fun τ => u (s + τ)) (VaccinatedNetwork.solves_translate hu hs0)
    (by simpa using hN.stays hu h0 hs0) (by
      have := dist_triangle (u s) (w t) N.free
      have h5 : dist (w t) N.free < η / 2 := h1
      simp only [add_zero]
      linarith) (τ - s) (sub_nonneg.2 hτ)
  simpa using h4

end

end Valid

end SIRS.FatalNetwork.Net
