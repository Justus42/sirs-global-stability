module

public import SIRS.FatalNetwork.NetFree
public import SIRS.FatalNetwork.LimitSolution

@[expose] public section

/-!
# Positive numbers, and how the infection spreads

* `Valid.x_pos`, `Valid.pos_of_infected`: for `t > 0` there are susceptible people in every city, and if somebody can infect
  others at time `0`, there are infected people of both stages in every city.
* `Valid.exists_x_lower`: a lower bound for all `x i` from time `1` on.
* `Valid.tendsto_free_of_a`: if the infection dies out in one city, it dies out in all.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

open Unified (deriv_eq_zero_of_zero pos_of_deriv nonneg_of_deriv)

/-- **A sink forgets a source only if the source dries up**: if `y' ≥ c * f - g * y` and `y → 0`, then `f → 0`. -/
theorem tendsto_zero_of_sink {f f' y y' : ℝ → ℝ} {c g r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hg : 0 ≤ g)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (hfr : ∀ t, 0 ≤ t → -(r * f t) ≤ f' t)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (y' t) (Ici 0) t) (hyc : ∀ t, 0 ≤ t → c * f t - g * y t ≤ y' t)
    (hlim : Tendsto y atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have shift : ∀ {φ φ' : ℝ → ℝ}, (∀ t, 0 ≤ t → HasDerivWithinAt φ (φ' t) (Ici 0) t) → ∀ t, 0 ≤ t → ∀ s, 0 ≤ s →
      HasDerivWithinAt (fun s => φ (t + s)) (φ' (t + s)) (Ici 0) s := fun h t ht s hs => by
    have h1 : HasDerivWithinAt (fun s : ℝ => t + s) 1 (Ici 0) s := (hasDerivWithinAt_id s _).const_add t
    have h2 := (h (t + s) (add_nonneg ht hs)).comp s h1 fun τ hτ => add_nonneg ht hτ
    rwa [mul_one] at h2
  have dexp : ∀ (k s : ℝ), HasDerivWithinAt (fun s => Real.exp (-k * s)) (-k * Real.exp (-k * s)) (Ici 0) s :=
    fun k s => by
      have h1 : HasDerivAt (fun s : ℝ => -k * s) (-k) s := by simpa using (hasDerivAt_id s).const_mul (-k)
      exact (h1.exp.congr_deriv (by ring)).hasDerivWithinAt
  -- a lower bound for `f` after the time `t`
  have low : ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → f t * Real.exp (-r * s) ≤ f (t + s) := fun t ht s hs => by
    refine sub_nonneg.1 (nonneg_of_deriv (f := fun s => f (t + s) - f t * Real.exp (-r * s))
      (fun s hs => (shift hf t ht s hs).sub ((dexp r s).const_mul (f t))) (by simp) (fun s hs hneg => ?_) hs)
    have h1 := hfr (t + s) (add_nonneg ht hs)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hr hneg.le
    linarith
  -- a lower bound for `y` one time unit later
  have key : ∀ t, 0 ≤ t → y t * Real.exp (-g * 1) + c * f t * (1 * Real.exp (-(r + g) * 1)) ≤ y (t + 1) := fun t ht => by
    refine sub_nonneg.1 (nonneg_of_deriv (f := fun s => y (t + s) - (y t * Real.exp (-g * s)
        + c * f t * (s * Real.exp (-(r + g) * s))))
      (fun s hs => (shift hy t ht s hs).sub (((dexp g s).const_mul (y t)).add
        (((hasDerivWithinAt_id s _).mul (dexp (r + g) s)).const_mul (c * f t)))) (by simp) (fun s hs hneg => ?_)
        zero_le_one)
    simp only [id_eq] at hneg ⊢
    have h1 := hyc (t + s) (add_nonneg ht hs)
    have h2 := mul_le_mul_of_nonneg_left (low t ht s hs) hc.le
    have hE : Real.exp (-(r + g) * s) ≤ Real.exp (-r * s) := Real.exp_le_exp.2 (by
      have := mul_nonneg hg hs
      linarith)
    have h3 := mul_le_mul_of_nonneg_left hE (mul_nonneg hc.le (hf0 t ht))
    have hE0 := (Real.exp_pos (-(r + g) * s)).le
    have h4 : 0 ≤ c * f t * (s * Real.exp (-(r + g) * s)) := mul_nonneg (mul_nonneg hc.le (hf0 t ht)) (mul_nonneg hs hE0)
    have h5 := mul_nonneg hr h4
    have h6 := mul_nonpos_of_nonneg_of_nonpos hg hneg.le
    linarith
  have h1 : Tendsto (fun t => (y (t + 1) - y t * Real.exp (-g * 1)) * (Real.exp (r + g) / c)) atTop (𝓝 0) := by
    have := ((hlim.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub
      (hlim.mul_const (Real.exp (-g * 1)))).mul_const (Real.exp (r + g) / c)
    simpa using this
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with t ht using hf0 t ht
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have h2 := key t ht
    have h3 : Real.exp (-(r + g) * 1) * Real.exp (r + g) = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_right (sub_nonneg.2 h2) (div_nonneg (Real.exp_pos (r + g)).le hc.le)
    rw [zero_mul] at h4
    have h5 : c * f t * (1 * Real.exp (-(r + g) * 1)) * (Real.exp (r + g) / c) = f t := by
      have h6 : c * f t * (1 * Real.exp (-(r + g) * 1)) * (Real.exp (r + g) / c)
          = f t * (Real.exp (-(r + g) * 1) * Real.exp (r + g)) * (c / c) := by ring
      rw [h6, h3, div_self hc.ne']; ring
    linarith

namespace Net.Valid

variable {ι : Type*} [Fintype ι] {N : Net ι} (hN : N.Valid) {u : ℝ → State ι}

include hN

section

variable (hu : Solves N.field u) (h0 : u 0 ∈ N.adm)

include hu h0

/-- What it means at a time `t > 0` that `z` has its lowest value. -/
theorem of_z_eq {i : ι} {t : ℝ} (ht : 0 < t) (hz : (u t).z i = -N.ζ i) :
    N.ζ i = 0 ∧ N.κ i * (u t).a i = 0 ∧ N.γ i * (u t).y i = 0 ∧ N.ν i * (u t).x i = 0 := by
  have hs := hN.stays hu h0 ht.le i
  have h1 : N.κ i * (u t).a i + N.γ i * (u t).y i + N.ν i * (u t).x i - N.e i * (u t).z i = 0 :=
    deriv_eq_zero_of_zero (f := fun t => (u t).z i + N.ζ i)
      (fun t ht => (State.deriv_z (hu t ht) i).add_const _)
      (fun t ht => by linarith [(hN.stays hu h0 ht i).2.2.2.1]) ht (by rw [hz]; ring)
  have h2 := mul_nonneg (hN.κ_nonneg i) hs.2.1
  have h3 := mul_nonneg (hN.γ_nonneg i) hs.2.2.1
  have h4 := mul_nonneg (hN.ν_nonneg i) hs.1
  have h5 := mul_nonneg (hN.e_pos i).le (hN.ζ_nonneg i)
  rw [hz] at h1
  exact ⟨(mul_eq_zero.1 (by linarith : N.e i * N.ζ i = 0)).resolve_left (hN.e_pos i).ne',
    by linarith, by linarith, by linarith⟩

/-- If nobody is in the second stage at a time `t > 0`, nobody is in the first one. -/
theorem a_zero_of_y {i : ι} {t : ℝ} (ht : 0 < t) (hy : (u t).y i = 0) : (u t).a i = 0 := by
  have h1 : N.α i * (u t).a i - N.g i * (u t).y i = 0 :=
    deriv_eq_zero_of_zero (fun t ht => State.deriv_y (hu t ht) i) (fun t ht => (hN.stays hu h0 ht i).2.2.1) ht hy
  rw [hy, mul_zero, sub_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (hN.α_pos i).ne'

/-- **There are susceptible people at every time `t > 0`.** -/
theorem x_pos {t : ℝ} (ht : 0 < t) (i : ι) : 0 < (u t).x i := by
  have hs := hN.stays hu h0 ht.le i
  refine hs.1.lt_of_ne' fun hi => ?_
  have h1 : N.μ i * (1 - (u t).x i) + N.δ i * (u t).z i - N.ν i * (u t).x i - (u t).x i * N.force (u t) i = 0 :=
    deriv_eq_zero_of_zero (fun t ht => State.deriv_x (hu t ht) i) (fun t ht => (hN.stays hu h0 ht i).1) ht hi
  rw [hi, zero_mul, mul_zero, sub_zero, sub_zero, sub_zero, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_left hs.2.2.2.1 (hN.δ_nonneg i)
  have h3 := hN.ζ_le i
  have hδ : N.δ i ≠ 0 := fun h => by
    have := hN.δμ_pos i
    rw [h, zero_mul, add_zero] at h1
    rw [h, h1] at this
    linarith
  have h4 : (u t).z i = -N.ζ i := mul_left_cancel₀ hδ (by linarith)
  obtain ⟨h5, h6, h7, -⟩ := hN.of_z_eq hu h0 ht h4
  have hμ : N.μ i = 0 := by rw [h4, h5] at h1; linarith
  have hγ : 0 < N.γ i := by linarith [hN.γμ_pos i]
  have h8 := (mul_eq_zero.1 h7).resolve_left hγ.ne'
  have h9 := hs.2.2.2.2 hμ
  unfold size at h9
  rw [hi, h4, h5, h8, hN.a_zero_of_y hu h0 ht h8] at h9
  norm_num at h9

/-- **The infection reaches every city at once.** -/
theorem pos_of_infected (hI : u 0 ∈ N.infected) {t : ℝ} (ht : 0 < t) (i : ι) : 0 < (u t).a i ∧ 0 < (u t).y i := by
  have hs := hN.stays hu h0 ht.le
  have hF : ∀ t, 0 ≤ t → ∀ i, 0 ≤ N.force (u t) i := fun t ht =>
    hN.force_nonneg (fun j => (hN.stays hu h0 ht j).2.1) fun j => (hN.stays hu h0 ht j).2.2.1
  -- where nobody is in the first stage, nobody who infects this city is left anywhere
  have hf : ∀ i, (u t).a i = 0 → ∀ j, N.WA i j * (u t).a j = 0 ∧ N.WI i j * (u t).y j = 0 := by
    intro i hi j
    have h1 : (u t).x i * N.force (u t) i - N.r i * (u t).a i = 0 :=
      deriv_eq_zero_of_zero (fun t ht => State.deriv_a (hu t ht) i) (fun t ht => (hN.stays hu h0 ht i).2.1) ht hi
    rw [hi, mul_zero, sub_zero] at h1
    have hA := fun k => mul_nonneg (hN.WA_nonneg i k) (hs k).2.1
    have hB := fun k => mul_nonneg (hN.WI_nonneg i k) (hs k).2.2.1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => add_nonneg (hA k) (hB k)).1
      ((mul_eq_zero.1 h1).resolve_left (hN.x_pos hu h0 ht i).ne') j (Finset.mem_univ j)
    exact ⟨by linarith [hA j, hB j], by linarith [hA j, hB j]⟩
  have ha : ∀ i j, 0 < (N.WA + N.WI) i j → (u t).a i = 0 → (u t).a j = 0 := fun i j hW hi => by
    have hW' : 0 < N.WA i j + N.WI i j := hW
    rcases (hN.WA_nonneg i j).eq_or_lt with h | h
    · exact hN.a_zero_of_y hu h0 ht ((mul_eq_zero.1 (hf i hi j).2).resolve_left (by linarith : 0 < N.WI i j).ne')
    · exact (mul_eq_zero.1 (hf i hi j).1).resolve_left h.ne'
  have ha' : ∀ i, (u t).a i ≠ 0 := fun i hi => by
    let _ := Matrix.toQuiver (N.WA + N.WI)
    have hall : ∀ {b : ι} (_ : Quiver.Path i b), (u t).a b = 0 := by
      intro b p
      induction p with
      | nil => exact hi
      | cons _ a ih => exact ha _ _ a.down ih
    have hzero : ∀ j, (u t).a j = 0 := fun j => hall (hN.irreducible.connected i j).choose
    -- in the city infected at time `0` somebody is still infected
    obtain ⟨j₀, h | ⟨h, k, hk⟩⟩ := hI
    · refine (pos_of_deriv (c := N.r j₀) (fun t ht => State.deriv_a (hu t ht) j₀) (fun t ht => ?_)
        ((h0 j₀).2.1.lt_of_ne' h) ht.le).ne' (hzero j₀)
      have := mul_nonneg (hN.stays hu h0 ht j₀).1 (hF t ht j₀)
      rw [field_a]; linarith
    · refine (pos_of_deriv (c := N.g j₀) (fun t ht => State.deriv_y (hu t ht) j₀) (fun t ht => ?_)
        ((h0 j₀).2.2.1.lt_of_ne' h) ht.le).ne' ((mul_eq_zero.1 (hf k (hzero k) j₀).2).resolve_left hk.ne')
      have := mul_nonneg (hN.α_pos j₀).le (hN.stays hu h0 ht j₀).2.1
      rw [field_y]; linarith
  exact ⟨(hs i).2.1.lt_of_ne' (ha' i), (hs i).2.2.1.lt_of_ne' fun h => ha' i (hN.a_zero_of_y hu h0 ht h)⟩

end

omit [Fintype ι] in
/-- Every city is infected by some city. -/
theorem exists_edge (i : ι) : ∃ j, 0 < N.WA i j + N.WI i j := by
  let _ := Matrix.toQuiver (N.WA + N.WI)
  obtain ⟨p, hp⟩ := hN.irreducible.connected i i
  have key : ∀ {b : ι} (p : Quiver.Path i b), 0 < p.length → ∃ j, 0 < N.WA i j + N.WI i j := by
    intro b p
    induction p with
    | nil => exact fun h => absurd h (lt_irrefl 0)
    | cons q a ih =>
      intro _
      cases q with
      | nil => exact ⟨_, a.down⟩
      | cons _ _ => exact ih (Nat.succ_pos _)
  exact key p hp

theorem force_pos {s : State ι} (ha : ∀ j, 0 < s.a j) (hy : ∀ j, 0 < s.y j) (i : ι) : 0 < N.force s i := by
  obtain ⟨j, hj⟩ := hN.exists_edge i
  refine Finset.sum_pos' (fun k _ => add_nonneg (mul_nonneg (hN.WA_nonneg i k) (ha k).le)
    (mul_nonneg (hN.WI_nonneg i k) (hy k).le)) ⟨j, Finset.mem_univ j, ?_⟩
  rcases (hN.WA_nonneg i j).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_add]
    exact mul_pos (by linarith) (hy j)
  · exact add_pos_of_pos_of_nonneg (mul_pos h (ha j)) (mul_nonneg (hN.WI_nonneg i j) (hy j).le)

/-- **A lower bound for the susceptible** from time `1` on, the same for all solutions in a box. -/
theorem exists_x_lower {M : ℝ} (hM : 1 ≤ M) (hM' : ∀ i, N.μ i + N.dZ i * N.ζ i ≤ N.μ i * M) :
    ∃ ξ > 0, ∀ u : ℝ → State ι, Solves N.field u → u 0 ∈ N.box M → ∀ t, 1 ≤ t → ∀ i, ξ ≤ (u t).x i := by
  choose! U hU0 hU hUb using fun s (hs : s ∈ N.box M) => hN.exists_solution_le hM hM' hs
  obtain ⟨C, hC, hdist⟩ := exists_dist_le N.contDiff_field.locallyLipschitz (N.isCompact_box M) zero_le_one
  have hcont : ContinuousOn (fun s => U s 1) (N.box M) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := C.toNNReal) fun s hs s' hs' => ?_).continuousOn
    rw [Real.coe_toNNReal _ hC.le]
    have := hdist (U s) (U s') (hU s hs) (hU s' hs') (fun t ht _ => hUb s hs t ht) fun t ht _ => hUb s' hs' t ht
    rwa [hU0 s hs, hU0 s' hs'] at this
  have key : ∀ i, ∃ ξ > 0, ∀ s ∈ N.box M, ξ ≤ (U s 1).x i := fun i => by
    rcases (N.box M).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun s hs => by simp [h] at hs⟩
    · obtain ⟨m, hm, hmin⟩ := (N.isCompact_box M).exists_isMinOn h
        ((State.continuous_x i).comp_continuousOn hcont)
      exact ⟨_, hN.x_pos (hU m hm) (by rw [hU0 m hm]; exact hm.1) one_pos i, fun s hs => hmin hs⟩
  choose ξ hξ hle using key
  obtain ⟨ξ₀, h₀, hξ₀⟩ : ∃ ξ₀ > 0, ∀ i, ξ₀ ≤ ξ i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min ξ
      exact ⟨ξ j, hξ j, hj⟩
  refine ⟨ξ₀, h₀, fun u hu h0 t ht i => ?_⟩
  have ht' : 0 ≤ t - 1 := by linarith
  have h1 := hN.stays_box hu hM hM' h0 ht'
  have h2 : Solves N.field fun τ => u (t - 1 + τ) := VaccinatedNetwork.solves_translate hu ht'
  have h3 := h2.eq_of_eq N.contDiff_field.locallyLipschitz (hU _ h1) (by simp [hU0 _ h1]) zero_le_one
  have h4 := hle i _ h1
  rw [← h3] at h4
  refine (hξ₀ i).trans (h4.trans (le_of_eq ?_))
  simp

/-! ### The infection dies out everywhere or nowhere -/

section

variable (hu : Solves N.field u) (h0 : u 0 ∈ N.adm)

include hu h0

theorem tendsto_a_of_y {i : ι} (h : Tendsto (fun t => (u t).y i) atTop (𝓝 0)) :
    Tendsto (fun t => (u t).a i) atTop (𝓝 0) :=
  tendsto_zero_of_sink (hN.α_pos i) (hN.r_pos i).le (hN.g_pos i).le (fun t ht => (hN.stays hu h0 ht i).2.1)
    (fun t ht => State.deriv_a (hu t ht) i) (fun t ht => by
      have := mul_nonneg (hN.stays hu h0 ht i).1 (hN.force_nonneg (fun j => (hN.stays hu h0 ht j).2.1)
        (fun j => (hN.stays hu h0 ht j).2.2.1) i)
      rw [field_a]; linarith)
    (fun t ht => State.deriv_y (hu t ht) i) (fun t _ => by rw [field_y]) h

omit h0 in
theorem tendsto_y_of_a {i : ι} (h : Tendsto (fun t => (u t).a i) atTop (𝓝 0)) :
    Tendsto (fun t => (u t).y i) atTop (𝓝 0) :=
  tendsto_of_input (g := fun t => N.α i * (u t).a i) (hN.g_pos i) (by simpa using h.const_mul (N.α i))
    fun t ht => State.deriv_y (hu t ht) i

/-- **If the infection dies out in one city, the solution converges to the state without infection.** -/
theorem tendsto_free_of_a {i : ι} (h : Tendsto (fun t => (u t).a i) atTop (𝓝 0)) : Tendsto u atTop (𝓝 N.free) := by
  obtain ⟨M, hM, hsM, hM'⟩ := hN.exists_bound (u 0)
  obtain ⟨ξ, hξ, hx⟩ := hN.exists_x_lower hM hM'
  -- start one time unit later
  let v : ℝ → State ι := fun t => u (1 + t)
  have hv : Solves N.field v := VaccinatedNetwork.solves_translate hu zero_le_one
  have hvb : ∀ t, 0 ≤ t → v t ∈ N.adm := fun t ht => hN.stays hu h0 (by linarith)
  have hvx : ∀ t, 0 ≤ t → ∀ i, ξ ≤ (v t).x i := fun t ht => hx u hu ⟨h0, hsM⟩ _ (by linarith)
  have hstep : ∀ i j, 0 < (N.WA + N.WI) i j → Tendsto (fun t => (v t).a i) atTop (𝓝 0) →
      Tendsto (fun t => (v t).a j) atTop (𝓝 0) := fun i j hW hi => by
    have hW' : 0 < N.WA i j + N.WI i j := hW
    have hF : ∀ t, 0 ≤ t → ξ * (N.WA i j * (v t).a j + N.WI i j * (v t).y j) ≤ (v t).x i * N.force (v t) i :=
      fun t ht => by
        have h1 : ∀ k, 0 ≤ N.WA i k * (v t).a k + N.WI i k * (v t).y k := fun k =>
          add_nonneg (mul_nonneg (hN.WA_nonneg i k) (hvb t ht k).2.1) (mul_nonneg (hN.WI_nonneg i k) (hvb t ht k).2.2.1)
        exact mul_le_mul (hvx t ht i) (Finset.single_le_sum (f := fun k => N.WA i k * (v t).a k + N.WI i k * (v t).y k)
          (fun k _ => h1 k) (Finset.mem_univ j)) (h1 j) (hvb t ht i).1
    rcases (hN.WA_nonneg i j).eq_or_lt with h1 | h1
    · refine hN.tendsto_a_of_y hv (hvb 0 le_rfl) ?_
      refine tendsto_zero_of_sink (c := ξ * N.WI i j) (r := N.g j) (g := N.r i) (mul_pos hξ (by linarith))
        (hN.g_pos j).le (hN.r_pos i).le (fun t ht => (hvb t ht j).2.2.1) (fun t ht => State.deriv_y (hv t ht) j)
        (fun t ht => ?_) (fun t ht => State.deriv_a (hv t ht) i) (fun t ht => ?_) hi
      · have := mul_nonneg (hN.α_pos j).le (hvb t ht j).2.1
        rw [field_y]; linarith
      · have := hF t ht
        have := mul_nonneg hξ.le (mul_nonneg (hN.WA_nonneg i j) (hvb t ht j).2.1)
        rw [field_a]; linarith
    · refine tendsto_zero_of_sink (c := ξ * N.WA i j) (r := N.r j) (g := N.r i) (mul_pos hξ h1)
        (hN.r_pos j).le (hN.r_pos i).le (fun t ht => (hvb t ht j).2.1) (fun t ht => State.deriv_a (hv t ht) j)
        (fun t ht => ?_) (fun t ht => State.deriv_a (hv t ht) i) (fun t ht => ?_) hi
      · have := mul_nonneg (hvb t ht j).1 (hN.force_nonneg (fun j => (hvb t ht j).2.1) (fun j => (hvb t ht j).2.2.1) j)
        rw [field_a]; linarith
      · have := hF t ht
        have := mul_nonneg hξ.le (mul_nonneg (hN.WI_nonneg i j) (hvb t ht j).2.2.1)
        rw [field_a]; linarith
  have hshift : Tendsto (fun t : ℝ => 1 + t) atTop atTop := tendsto_atTop_add_const_left _ 1 tendsto_id
  have hall : ∀ j, Tendsto (fun t => (v t).a j) atTop (𝓝 0) := fun j => by
    let _ := Matrix.toQuiver (N.WA + N.WI)
    have hpath : ∀ {b : ι} (_ : Quiver.Path i b), Tendsto (fun t => (v t).a b) atTop (𝓝 0) := by
      intro b p
      induction p with
      | nil => exact h.comp hshift
      | cons _ a ih => exact hstep _ _ a.down ih
    exact hpath (hN.irreducible.connected i j).choose
  have hv' := hN.tendsto_free hv (hvb 0 le_rfl) hall fun j => hN.tendsto_y_of_a hv (hall j)
  have hback : Tendsto (fun t : ℝ => t - 1) atTop atTop := tendsto_atTop_add_const_right _ (-1) tendsto_id
  refine (hv'.comp hback).congr fun t => ?_
  simp [v]

end

end Net.Valid

end SIRS.FatalNetwork
