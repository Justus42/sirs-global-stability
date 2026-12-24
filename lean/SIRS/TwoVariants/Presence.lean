module

public import SIRS.TwoVariants.Invasion
public import SIRS.TwoVariants.Semiflow
public import SIRS.TwoStage.Reduction

@[expose] public section

/-!
# Two variants: presence in all cities, invasion numbers, and persistence of one variant

* `x_pos`, `u_pos`, `p_pos`: at every positive time there are susceptible people in every city, and
  if variant 1 is present at time `0`, it has reached every city;
* `exists_left_vector`: if `1 < R0`, some positive weights satisfy `w j * γ j < ∑ i, w i * W i j`.
  So an invasion number larger than `1` implies invasion (`invades₁_of_number`);
* `persists_of_boundary`: if every solution without variant 1 converges to a state that variant 1 can
  invade, then variant 1 persists, with a bound that does not depend on the start.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

/-! ### Two comparisons with exponential functions -/

section Exponential

variable {f f' : ℝ → ℝ} {c : ℝ} (h : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)

include h

theorem le_exp_mul_of_deriv_le (hle : ∀ t, 0 ≤ t → f' t ≤ c * f t) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ Real.exp (c * t) * f 0 := by
  have hd : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => f τ * Real.exp (-c * τ))
      (f' τ * Real.exp (-c * τ) + f τ * (Real.exp (-c * τ) * -c)) (Ici 0) τ := fun τ hτ => by
    have he : HasDerivAt (fun τ => Real.exp (-c * τ)) (Real.exp (-c * τ) * -c) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-c)).exp
    exact (h τ hτ).mul he.hasDerivWithinAt
  have hanti : AntitoneOn (fun τ => f τ * Real.exp (-c * τ)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun τ hτ => (hd τ hτ).continuousWithinAt)
      (fun τ hτ => (hd τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
    have h1 := mul_le_mul_of_nonneg_right (hle τ (interior_subset hτ)) (Real.exp_pos (-c * τ)).le
    linarith
  have h1 := hanti self_mem_Ici ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  calc f t = Real.exp (c * t) * (f t * Real.exp (-c * t)) := by
        rw [mul_left_comm, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ Real.exp (c * t) * f 0 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

theorem exp_mul_le_of_le_deriv (hle : ∀ t, 0 ≤ t → c * f t ≤ f' t) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (c * t) * f 0 ≤ f t := by
  have h1 := le_exp_mul_of_deriv_le (f := fun t => -f t) (f' := fun t => -f' t) (c := c)
    (fun t ht => (h t ht).neg) (fun t ht => by linarith [hle t ht]) ht
  linarith

end Exponential

variable {ι : Type*} [Fintype ι] {P : Params ι}

omit [Fintype ι] in
theorem nonneg_of_valid (h₁ : P.single₁.Valid) (h₂ : P.single₂.Valid) : P.Nonneg :=
  ⟨h₁.irreducible.nonneg, h₂.irreducible.nonneg, h₁.γ_pos, h₂.γ_pos, h₁.δ_pos, h₂.δ_pos⟩

theorem isCompact_admissible : IsCompact (admissible ι) := by
  rw [← adm_eq]; exact (fractions ι).compact

/-! ### Presence in all cities -/

section Presence

variable (hP : P.Nonneg) {z : ℝ → State ι} (hz : Solves P.field z) (h0 : z 0 ∈ admissible ι)

include hP hz h0

theorem stays_fractions (t : ℝ) (ht : 0 ≤ t) : z t ∈ (fractions ι).adm := by
  rw [adm_eq]; exact stays_admissible hP hz h0 ht

/-- At every positive time there are susceptible people in every city. -/
theorem x_pos {t : ℝ} (ht : 0 < t) (i : ι) : 0 < (z t).x i := by
  have hadm := stays_fractions hP hz h0
  have hs := stays_admissible hP hz h0 ht.le
  refine (hs i).1.lt_of_ne' fun hi => ?_
  have h1 : -(P.du (z t) i + P.dv (z t) i + P.dp (z t) i + P.dq (z t) i) = 0 :=
    Fractions.dq_eq_zero (C := fractions ι) (k := (i, 0)) hz hadm ht hi
  rw [P.dx_eq, hi, zero_mul, zero_mul, sub_zero, sub_zero] at h1
  have h2 := mul_nonneg (hP.δ₁_pos i).le (hs i).2.2.2.1
  have h3 := mul_nonneg (hP.δ₂_pos i).le (hs i).2.2.2.2
  have hp : (z t).p i = 0 := (mul_eq_zero.1 (by linarith : P.δ₁ i * (z t).p i = 0)).resolve_left
    (hP.δ₁_pos i).ne'
  have hq : (z t).q i = 0 := (mul_eq_zero.1 (by linarith : P.δ₂ i * (z t).q i = 0)).resolve_left
    (hP.δ₂_pos i).ne'
  have h4 : P.γ₁ i * (z t).u i - P.δ₁ i * (z t).p i = 0 :=
    Fractions.dq_eq_zero (C := fractions ι) (k := (i, 3)) hz hadm ht hp
  have h5 : P.γ₂ i * (z t).v i - P.δ₂ i * (z t).q i = 0 :=
    Fractions.dq_eq_zero (C := fractions ι) (k := (i, 4)) hz hadm ht hq
  rw [hp, mul_zero, sub_zero] at h4
  rw [hq, mul_zero, sub_zero] at h5
  have hu := (mul_eq_zero.1 h4).resolve_left (hP.γ₁_pos i).ne'
  have hv := (mul_eq_zero.1 h5).resolve_left (hP.γ₂_pos i).ne'
  have h6 := (z t).sum_eq_one i
  rw [hi, hu, hv, hp, hq] at h6
  norm_num at h6

/-- If variant 1 is present at time `0`, it is present at all later times. -/
theorem u_ne_zero (hu : (z 0).u ≠ 0) {t : ℝ} (ht : 0 ≤ t) : (z t).u ≠ 0 :=
  v_ne_zero hP.swap (solves_swap hz) (State.swap_mem_admissible h0) hu ht

/-- **Variant 1 reaches every city at once.** -/
theorem u_pos (hW : P.W.IsIrreducible) (hu : (z 0).u ≠ 0) {t : ℝ} (ht : 0 < t) (i : ι) :
    0 < (z t).u i := by
  have hs := stays_admissible hP hz h0 ht.le
  refine (hs i).2.1.lt_of_ne' fun hi => u_ne_zero hP hz h0 hu ht.le (funext fun j => ?_)
  -- if `u i = 0`, then `u j = 0` for every `j` with `0 < W i j`; now follow paths
  have step : ∀ i j, 0 < P.W i j → (z t).u i = 0 → (z t).u j = 0 := fun i j hW hi => by
    have h1 : (z t).x i * ∑ j, P.W i j * (z t).u j - P.γ₁ i * (z t).u i = 0 :=
      Fractions.dq_eq_zero (C := fractions ι) (k := (i, 1)) hz (stays_fractions hP hz h0) ht hi
    rw [hi, mul_zero, sub_zero] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (x_pos hP hz h0 ht i).ne'
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hP.W_nonneg i k) (hs k).2.1).1 h2 j (Finset.mem_univ j)
    exact (mul_eq_zero.1 h3).resolve_left hW.ne'
  let _ := Matrix.toQuiver P.W
  obtain ⟨p, -⟩ := hW.connected i j
  induction p with
  | nil => exact hi
  | cons _ a ih => exact step _ _ a.down ih

/-- If variant 1 is present at time `0`, there are people immune after it in every city. -/
theorem p_pos (hW : P.W.IsIrreducible) (hu : (z 0).u ≠ 0) {t : ℝ} (ht : 0 < t) (i : ι) :
    0 < (z t).p i := by
  refine (stays_admissible hP hz h0 ht.le i).2.2.2.1.lt_of_ne' fun hi => ?_
  have h1 : P.γ₁ i * (z t).u i - P.δ₁ i * (z t).p i = 0 :=
    Fractions.dq_eq_zero (C := fractions ι) (k := (i, 3)) hz (stays_fractions hP hz h0) ht hi
  rw [hi, mul_zero, sub_zero] at h1
  exact (mul_pos (hP.γ₁_pos i) (u_pos hP hz h0 hW hu ht i)).ne' h1

end Presence

/-! ### Invasion numbers -/

/-- If `1 < R0`, there are positive weights with which the infection grows. They come from the
equilibrium with infection, balanced by `exists_balancing_weights`. -/
theorem exists_left_vector [DecidableEq ι] {P : SIRS.Params ι} (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ j, w j * P.γ j < ∑ i, w i * P.W i j := by
  obtain ⟨e, he⟩ := exists_isEndemic hP hR
  have hy := he.y_pos hP
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 he.y_ne_zero
  have : Nonempty ι := ⟨i₀⟩
  have hgrow : ∀ i, P.γ i * e.y i < ∑ j, P.W i j * e.y j := fun i => by
    have h1 := he.dy_eq_zero i
    simp only [SIRS.Params.dy] at h1
    have h2 := mul_pos (hP.γ_pos i) (hy i)
    have h3 := he.z_pos hP i
    have h4 : 0 < ∑ j, P.W i j * e.y j :=
      pos_of_mul_pos_right (by linarith : 0 < e.x i * ∑ j, P.W i j * e.y j) (he.x_pos hP i).le
    have h5 : e.x i < 1 := by linarith [e.x_add_y_add_z i, hy i]
    linarith [mul_lt_of_lt_one_left h4 h5]
  obtain ⟨c, hc, hbal⟩ := exists_balancing_weights (W := P.W)
    (A := Matrix.of fun i j => P.W i j * e.y j) hP.irreducible
    (fun i j => mul_nonneg (hP.irreducible.nonneg i j) (hy j).le) fun i j h => mul_pos h (hy j)
  refine ⟨c, hc, fun j => lt_of_mul_lt_mul_right (a := e.y j) ?_ (hy j).le⟩
  have h1 : (∑ i, c i * P.W i j) * e.y j = c j * ∑ k, P.W j k * e.y k := by
    have h2 := hbal j
    simp only [Matrix.of_apply] at h2
    rw [Finset.mul_sum, h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, mul_assoc]
  exact mul_lt_mul_of_pos_left (hgrow j) (hc j)

/-- **An invasion number larger than `1` implies invasion** of a state with susceptible people in
every city. -/
theorem invades₁_of_number [DecidableEq ι] (hP : P.Nonneg) (hW : P.W.IsIrreducible) {e : State ι}
    (hx : ∀ i, 0 < e.x i) (h : 1 < P.invasionNumber₁ e) : P.Invades₁ e := by
  have hV : SIRS.Params.Valid ⟨Matrix.of fun i j => e.x i * P.W i j, P.γ₁, P.δ₁⟩ :=
    ⟨TwoStage.isIrreducible_of_pos hW (fun i j => mul_nonneg (hx i).le (hP.W_nonneg i j))
      fun i j h => mul_pos (hx i) h, hP.γ₁_pos, hP.δ₁_pos⟩
  obtain ⟨w, hw, h1⟩ := exists_left_vector hV h
  exact invades₁ hP hw h1

/-- The same for variant 2. -/
theorem invades₂_of_number [DecidableEq ι] (hP : P.Nonneg) (hM : P.M.IsIrreducible) {e : State ι}
    (hx : ∀ i, 0 < e.x i) (h : 1 < P.invasionNumber₂ e) : P.Invades₂ e := by
  have h1 := invades₁_of_number (P := P.swap) (e := e.swap) hP.swap hM
    (fun i => by rw [State.swap_x]; exact hx i)
    (by simp only [Params.invasionNumber₁, State.swap_x]; exact h)
  obtain ⟨w, hw, k, hk, ε, hε, h2⟩ := h1
  exact ⟨w, hw, k, hk, ε, hε, fun z hz h0 T hT hclose =>
    h2 _ (solves_swap hz) (State.swap_mem_admissible h0) T hT fun t ht => by
      rw [State.dist_swap]
      exact hclose t ht⟩

/-- If variant 1 alone has `1 < R0`, it can invade the state without infected and immune people. -/
theorem invades₁_free [DecidableEq ι] (hP : P.Nonneg) (hV : P.single₁.Valid)
    (hR : 1 < P.single₁.R0) : P.Invades₁ 0 := by
  obtain ⟨w, hw, h1⟩ := exists_left_vector hV hR
  refine invades₁ hP hw fun j => (h1 j).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  have hx : (0 : State ι).x i = 1 := by
    change (1 : ℝ) - 0 - 0 - 0 - 0 = 1
    norm_num
  rw [hx, one_mul]
  rfl

/-! ### Persistence of one variant -/

/-- **Persistence from the behaviour without variant 1.** Let `K` be a compact invariant set of
admissible states such that every solution in `K` without variant 1 converges to a state that
variant 1 can invade. Then there is an `η > 0` such that the total number of infections by variant 1
is at least `η` from some time on, for every solution in `K` in which it is present at the start. -/
theorem persists_of_boundary (hP : P.Nonneg) {K : Set (State ι)} (hK : IsCompact K)
    (hKa : K ⊆ admissible ι) (Φ : Semiflow K) (hΦ : ∀ s ∈ K, Solves P.field fun t => Φ.φ t s)
    (hb : ∀ s ∈ K, s.u = 0 → ∃ e, P.Invades₁ e ∧ Tendsto (fun t => Φ.φ t s) atTop (𝓝 e)) :
    ∃ η > 0, ∀ s ∈ K, s.u ≠ 0 → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → η ≤ ∑ i, (Φ.φ t s).u i := by
  have hadm : ∀ s ∈ K, ∀ t, 0 ≤ t → ∀ i, 0 ≤ (Φ.φ t s).u i := fun s hs t ht i =>
    (hKa (Φ.mem s hs t ht) i).2.1
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ i, P.γ₁ i := ⟨_, rfl⟩
  have hgi : ∀ i, P.γ₁ i ≤ g := fun i => hg ▸
    Finset.single_le_sum (fun i _ => (hP.γ₁_pos i).le) (Finset.mem_univ i)
  have hg0 : 0 ≤ g := hg ▸ Finset.sum_nonneg fun i _ => (hP.γ₁_pos i).le
  have hcont : Continuous fun s : State ι => ∑ i, s.u i :=
    continuous_finsetSum _ fun i _ => State.continuous_u i
  -- the total number decreases at most at the rate `g`
  have hloss : ∀ s ∈ K, ∀ t, 0 ≤ t →
      Real.exp (-g * t) * ∑ i, s.u i ≤ ∑ i, (Φ.φ t s).u i := fun s hs t ht => by
    have h1 := exp_mul_le_of_le_deriv (f := fun t => ∑ i, (Φ.φ t s).u i)
      (f' := fun t => ∑ i, P.du (Φ.φ t s) i) (c := -g)
      (fun t ht => HasDerivWithinAt.fun_sum fun i _ => State.hasDerivWithinAt_u (hΦ s hs t ht) i)
      (fun t ht => by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h2 := hKa (Φ.mem s hs t ht)
        have h3 := mul_nonneg (h2 i).1 (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
          mul_nonneg (hP.W_nonneg i j) (h2 j).2.1)
        have h4 := mul_le_mul_of_nonneg_right (hgi i) (h2 i).2.1
        change -g * (Φ.φ t s).u i ≤ (Φ.φ t s).x i * _ - P.γ₁ i * (Φ.φ t s).u i
        linarith) ht
    simpa only [Φ.zero s hs] using h1
  have hsum : ∀ s ∈ K, ∑ i, s.u i = 0 → s.u = 0 := fun s hs h => funext fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hKa hs i).2.1).1 h i (Finset.mem_univ i)
  obtain ⟨η, hη, h1⟩ := Φ.persist hK (h := fun s => ∑ i, s.u i) hcont.continuousOn
    (fun s hs => Finset.sum_nonneg fun i _ => (hKa hs i).2.1) hg0 hloss fun s hs hs0 => by
      obtain ⟨e, ⟨w, hw, k, hk, ε, hε, hgrow⟩, hlim⟩ := hb s hs (hsum s hs hs0)
      -- bounds for the weights
      obtain ⟨A, hA0, hA⟩ : ∃ A > 0, ∀ i, w i ≤ A := ⟨1 + ∑ i, w i,
        add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hw i).le), fun i => by
          linarith [Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ i)]⟩
      obtain ⟨a, ha0, ha⟩ : ∃ a > 0, ∀ i, a ≤ w i := by
        rcases isEmpty_or_nonempty ι with h | h
        · exact ⟨1, one_pos, fun i => h.elim i⟩
        · obtain ⟨j, hj⟩ := Finite.exists_min w
          exact ⟨w j, hw j, hj⟩
      -- close to `e` from the time `T₀` on, then wait for the time `τ`
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
      obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = max T₁ 1 := ⟨_, rfl⟩
      have hT₀1 : 1 ≤ T₀ := hT₀ ▸ le_max_right _ _
      have hT₀0 : 0 ≤ T₀ := zero_le_one.trans hT₀1
      obtain ⟨b, hb⟩ : ∃ b, b = a * Real.exp (-g * T₀) / A := ⟨_, rfl⟩
      have hb0 : 0 < b := hb ▸ div_pos (mul_pos ha0 (Real.exp_pos _)) hA0
      obtain ⟨τ, hτ, hτ0⟩ : ∃ τ, 2 / b ≤ Real.exp (k * τ) ∧ 0 ≤ τ :=
        (((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)).eventually_ge_atTop
          (2 / b)).and (eventually_ge_atTop 0)).exists
      obtain ⟨r, hr, h2⟩ := Φ.exists_nhds hs (add_nonneg hT₀0 hτ0) (half_pos hε)
      refine ⟨T₀ + τ, by linarith, r, hr, fun s' hs' hd => ?_⟩
      have hs₀ := Φ.mem s' hs' T₀ hT₀0
      have h3 := hgrow (fun t => Φ.φ t (Φ.φ T₀ s')) (hΦ _ hs₀)
        (by rw [Φ.zero _ hs₀]; exact hKa hs₀) τ hτ0 fun t ht => by
          rw [← Φ.add s' hs' T₀ t hT₀0 ht.1]
          have h4 := h2 s' hs' hd (T₀ + t) (add_nonneg hT₀0 ht.1) (by linarith [ht.2])
          have h5 := hT₁ (T₀ + t) (by linarith [ht.1, hT₀ ▸ le_max_left T₁ 1])
          linarith [dist_triangle (Φ.φ (T₀ + t) s') (Φ.φ (T₀ + t) s) e]
      simp only [Φ.zero _ hs₀, ← Φ.add s' hs' T₀ τ hT₀0 hτ0] at h3
      have h4 : a * ∑ i, (Φ.φ T₀ s').u i ≤ ∑ i, w i * (Φ.φ T₀ s').u i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (ha i) (hadm s' hs' T₀ hT₀0 i)
      have h5 : ∑ i, w i * (Φ.φ (T₀ + τ) s').u i ≤ A * ∑ i, (Φ.φ (T₀ + τ) s').u i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hA i) (hadm s' hs' _ (add_nonneg hT₀0 hτ0) i)
      have h6 := mul_le_mul_of_nonneg_left (hloss s' hs' T₀ hT₀0) ha0.le
      have h7 : 0 ≤ ∑ i, s'.u i := Finset.sum_nonneg fun i _ => (hKa hs' i).2.1
      -- `2 * A ≤ exp (k * τ) * a * exp (-g * T₀)`
      have h8 : 2 * A ≤ Real.exp (k * τ) * (a * Real.exp (-g * T₀)) := by
        rw [div_le_iff₀ hb0, hb, mul_div_assoc', le_div_iff₀ hA0] at hτ
        exact hτ
      have h9 := mul_le_mul_of_nonneg_right h8 h7
      have h10 := mul_le_mul_of_nonneg_left (h6.trans h4) (Real.exp_pos (k * τ)).le
      have h11 : A * (2 * ∑ i, s'.u i) ≤ A * ∑ i, (Φ.φ (T₀ + τ) s').u i := by linarith
      exact le_of_mul_le_mul_left h11 hA0
  refine ⟨η, hη, fun s hs hu => h1 s hs ?_⟩
  exact (Finset.sum_nonneg fun i _ => (hKa hs i).2.1).lt_of_ne' fun h => hu (hsum s hs h)

end SIRS.TwoVariants
