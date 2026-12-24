module

public import SIRS.FatalNetwork.Net
public import SIRS.FatalNetwork.Linear

@[expose] public section

/-!
# The model near the state without infection

* `Valid.exists_excess`: a function that bounds `x i - x₀ i` and decays along all solutions, for cities without vaccination
  of the susceptible, or without additional deaths among the immune, or with lifelong immunity.
* `Valid.tendsto_free`: if the infection dies out, the solution converges to the state without infection.
* `Valid.close_free`: if all `a i` stay small, a solution that starts near this state stays near it.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork

/-- The positive part of a solution of `m' = -c * m + g`. -/
theorem LDini.pos_input {m : ℝ → ℝ} {c g g' t : ℝ} (h : HasDerivWithinAt m (-(c * m t) + g) (Iic t) t)
    (hg : g ≤ g') (hg' : 0 ≤ g') : LDini (fun s => max (m s) 0) t (-(c * max (m t) 0) + g') := by
  rcases le_or_gt (m t) 0 with h0 | h0
  · rw [max_eq_right h0, mul_zero, neg_zero, zero_add]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 : 0 < t - s := sub_pos.2 hs
    simp only [max_eq_right h0]
    have h2 := le_max_right (m s) 0
    have h3 : 0 ≤ (t - s) * (g' + ε) := by positivity
    linarith
  · have h1 : LDini m t (-(c * max (m t) 0) + g') := by
      refine (of_deriv h).mono ?_
      rw [max_eq_left h0.le]; linarith
    exact h1.of_touch (Eventually.of_forall fun s => le_max_left _ _) (max_eq_left h0.le)

/-- Two coupled linear equations, as for `x` and `z` in a city with births: the inputs tend to `0`. -/
theorem tendsto_pair {X Z g h : ℝ → ℝ} {μ ν δ d : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (dX : ∀ t, 0 ≤ t → HasDerivWithinAt X (-((μ + ν) * X t) + (δ * Z t + g t)) (Ici 0) t)
    (dZ : ∀ t, 0 ≤ t → HasDerivWithinAt Z (-((δ + μ + d) * Z t) + (ν * X t + h t)) (Ici 0) t)
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 0) ∧ Tendsto Z atTop (𝓝 0) := by
  have key : Tendsto (fun t => |X t| + |Z t|) atTop (𝓝 0) := by
    refine tendsto_of_filter (g := fun t => |g t| + |h t|) hμ
      (fun t ht => (dX t ht).continuousWithinAt.abs.add (dZ t ht).continuousWithinAt.abs)
      (fun _ _ => by positivity) (by simpa using hg.abs.add hh.abs) fun t ht => ?_
    refine ((LDini.abs_input (left_deriv (dX t ht.le) ht)).add
      (LDini.abs_input (left_deriv (dZ t ht.le) ht))).mono ?_
    have h1 := abs_add_le (δ * Z t) (g t)
    have h2 := abs_add_le (ν * X t) (h t)
    rw [abs_mul, abs_of_nonneg hδ] at h1
    rw [abs_mul, abs_of_nonneg hν] at h2
    have := mul_nonneg hd (abs_nonneg (Z t))
    linarith
  exact ⟨squeeze_zero_norm (fun t => by simp) key, squeeze_zero_norm (fun t => by simp) key⟩

/-- The same with a bound. -/
theorem bound_pair {X Z g h : ℝ → ℝ} {μ ν δ d b : ℝ} (hμ : 0 < μ) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (dX : ∀ t, 0 ≤ t → HasDerivWithinAt X (-((μ + ν) * X t) + (δ * Z t + g t)) (Ici 0) t)
    (dZ : ∀ t, 0 ≤ t → HasDerivWithinAt Z (-((δ + μ + d) * Z t) + (ν * X t + h t)) (Ici 0) t)
    (h0 : |X 0| + |Z 0| ≤ b) (hb : ∀ t, 0 ≤ t → |g t| + |h t| ≤ μ * b) {t : ℝ} (ht : 0 ≤ t) :
    |X t| + |Z t| ≤ b := by
  refine le_of_filter (f := fun t => |X t| + |Z t|) (g := fun t => |g t| + |h t|) hμ ht
    (fun s hs => ((dX s hs.1).continuousWithinAt.abs.add (dZ s hs.1).continuousWithinAt.abs).mono Icc_subset_Ici_self)
    h0 (fun s hs _ => hb s hs.le) fun s hs _ => ?_
  refine ((LDini.abs_input (left_deriv (dX s hs.le) hs)).add
    (LDini.abs_input (left_deriv (dZ s hs.le) hs))).mono ?_
  have h1 := abs_add_le (δ * Z s) (g s)
  have h2 := abs_add_le (ν * X s) (h s)
  rw [abs_mul, abs_of_nonneg hδ] at h1
  rw [abs_mul, abs_of_nonneg hν] at h2
  have := mul_nonneg hd (abs_nonneg (Z s))
  linarith

namespace Net.Valid

variable {ι : Type*} {N : Net ι} (hN : N.Valid)

include hN

/-! ### The state without infection -/

theorem x₀_pos (i : ι) : 0 < N.x₀ i := by
  have h1 := hN.μ_nonneg i
  have h2 := hN.ν_nonneg i
  have h3 := hN.δμ_pos i
  have h4 := hN.e_pos i
  have h5 := hN.dZ_nonneg i
  unfold x₀
  split_ifs with h
  · rw [h, add_zero] at h3
    positivity
  · have : 0 < N.μ i := h1.lt_of_ne' h
    positivity

/-- The balance of the susceptible without infection. -/
theorem x₀_eq (i : ι) : N.μ i * (1 - N.x₀ i) + N.δ i * N.free.z i - N.ν i * N.x₀ i = 0 := by
  have h2 := hN.ν_nonneg i
  have h3 := hN.δμ_pos i
  have h4 := hN.e_pos i
  have h5 := hN.dZ_nonneg i
  change N.μ i * (1 - N.x₀ i) + N.δ i * (N.ν i * N.x₀ i / N.e i) - N.ν i * N.x₀ i = 0
  unfold x₀
  split_ifs with h
  · rw [h, add_zero] at h3
    have : N.e i = N.δ i := by rw [e, h, (hN.closed i h).2.2]; ring
    have : N.δ i + N.ν i ≠ 0 := by positivity
    rw [‹N.e i = _›, h]; field_simp; ring
  · have hμ : 0 < N.μ i := (hN.μ_nonneg i).lt_of_ne' h
    have : N.μ i * N.e i + N.ν i * (N.μ i + N.dZ i) ≠ 0 := by positivity
    have h6 : N.e i = N.δ i + N.μ i + N.dZ i := rfl
    field_simp
    rw [h6]; ring

theorem free_z (i : ι) : N.ν i * N.x₀ i = N.e i * N.free.z i := by
  change _ = N.e i * (N.ν i * N.x₀ i / N.e i)
  rw [mul_div_cancel₀ _ (hN.e_pos i).ne']

theorem free_z_nonneg (i : ι) : 0 ≤ N.free.z i :=
  div_nonneg (mul_nonneg (hN.ν_nonneg i) (hN.x₀_pos i).le) (hN.e_pos i).le

/-- A closed city has the size `1` also without infection. -/
theorem free_closed {i : ι} (h : N.μ i = 0) : N.x₀ i + N.free.z i = 1 := by
  have h1 := hN.x₀_eq i
  have h2 := hN.free_z i
  have h3 := hN.δμ_pos i
  have h4 : N.e i = N.δ i := by rw [e, h, (hN.closed i h).2.2]; ring
  have h5 : N.x₀ i = N.δ i / (N.δ i + N.ν i) := by rw [x₀, ite_eq_left h]
  have h6 := hN.ν_nonneg i
  rw [h, add_zero] at h3
  have h7 : N.δ i + N.ν i ≠ 0 := by positivity
  change _ + N.ν i * N.x₀ i / N.e i = 1
  rw [h4, h5]; field_simp

theorem free_mem : N.free ∈ N.adm := fun i =>
  ⟨(hN.x₀_pos i).le, le_rfl, le_rfl, by linarith [hN.free_z_nonneg i, hN.ζ_nonneg i], fun h => by
    have := hN.free_closed h
    change N.x₀ i + 0 + 0 + N.free.z i = 1
    linarith⟩

variable [Fintype ι] {u : ℝ → State ι}

/-! ### An upper bound for the susceptible -/

/-- **A function that bounds `x i - x₀ i` and decays.** If it vanishes and immunity is lost, the city is not larger than
without infection. -/
theorem exists_excess {i : ι} (hc : N.ν i = 0 ∨ N.dZ i = 0 ∨ N.δ i = 0) :
    ∃ E : State ι → ℝ, ∃ c > 0, Continuous E ∧ (∀ s, 0 ≤ E s) ∧ E N.free = 0 ∧
      (∀ s ∈ N.adm, s.x i - N.x₀ i ≤ E s) ∧
      (∀ s ∈ N.adm, E s = 0 → N.δ i = 0 ∨ size s i ≤ N.x₀ i + N.free.z i) ∧
      ∀ u : ℝ → State ι, Solves N.field u → u 0 ∈ N.adm → ∀ t, 0 < t →
        LDini (fun τ => E (u τ)) t (-(c * E (u t))) := by
  have hν := hN.ν_nonneg i
  have hδ := hN.δ_nonneg i
  have hx₀ := hN.x₀_pos i
  have hbal := hN.x₀_eq i
  have hfz := hN.free_z i
  have he := hN.e_pos i
  have hJ : ∀ s ∈ N.adm, 0 ≤ s.x i * N.force s i := fun s hs =>
    mul_nonneg (hs i).1 (hN.force_nonneg (fun j => (hs j).2.1) (fun j => (hs j).2.2.1) i)
  have zero : max (N.free.x i - N.x₀ i) 0 = 0 := by
    change max (N.x₀ i - N.x₀ i) 0 = 0
    simp
  have ld : ∀ {f : ℝ → ℝ} {t c g g' : ℝ}, HasDerivWithinAt f (-(c * f t) + g) (Ici 0) t → 0 < t → g ≤ g' → 0 ≤ g' →
      LDini (fun s => max (f s) 0) t (-(c * max (f t) 0) + g') := fun h ht h1 h2 =>
    LDini.pos_input (left_deriv h ht) h1 h2
  rcases (hN.μ_nonneg i).eq_or_lt with hμ | hμ
  · -- a closed city
    have hδ0 : 0 < N.δ i := by linarith [hN.δμ_pos i]
    refine ⟨fun s => max (s.x i - N.x₀ i) 0, N.δ i + N.ν i, by positivity, by fun_prop,
      fun s => le_max_right _ _, zero, fun s _ => le_max_left _ _,
      fun s hs _ => Or.inr (((hs i).2.2.2.2 hμ.symm).trans (hN.free_closed hμ.symm).symm).le, fun u hu h0 t ht => ?_⟩
    have hs := hN.stays hu h0 ht.le
    have h1 := (hs i).2.2.2.2 hμ.symm
    have h2 := hN.free_closed hμ.symm
    have h3 := (State.deriv_x (hu t ht.le) i).sub_const (N.x₀ i)
    have h4 := ld (c := N.δ i + N.ν i) (g := -(N.δ i * ((u t).a i + (u t).y i)) - (u t).x i * N.force (u t) i)
      (h3.congr_deriv (by
        rw [field_x, ← hμ]
        unfold size at h1
        rw [← hμ] at hbal
        linear_combination N.δ i * h1 - N.δ i * h2 + hbal)) ht (g' := 0) (by
        have := mul_nonneg hδ (add_nonneg (hs i).2.1 (hs i).2.2.1)
        linarith [hJ _ hs]) le_rfl
    exact h4.mono (by rw [add_zero])
  have hsz : ∀ u : ℝ → State ι, Solves N.field u → u 0 ∈ N.adm → ∀ t, 0 < t →
      HasDerivWithinAt (fun τ => size (u τ) i - 1) (-(N.μ i * (size (u t) i - 1))
        + (-(N.dA i * (u t).a i) - N.dY i * (u t).y i - N.dZ i * (u t).z i)) (Ici 0) t := fun u hu h0 t ht =>
    ((((State.deriv_x (hu t ht.le) i).add (State.deriv_a (hu t ht.le) i)).add
      (State.deriv_y (hu t ht.le) i)).add (State.deriv_z (hu t ht.le) i)).sub_const 1 |>.congr_deriv (by
        simp only [field_x, field_a, field_y, field_z, size, r, g, e]; ring)
  have csz : Continuous fun s : State ι => size s i := by unfold size; fun_prop
  rcases hc with hc | hc | hc
  · -- no vaccination of the susceptible
    have hx1 : N.x₀ i = 1 := by
      have : N.e i * N.free.z i = 0 := by rw [← hfz, hc, zero_mul]
      rw [(mul_eq_zero.1 this).resolve_left he.ne', hc] at hbal
      have : N.μ i * (1 - N.x₀ i) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hμ.ne']
    have hz0 : N.free.z i = 0 := by
      have : N.e i * N.free.z i = 0 := by rw [← hfz, hc, zero_mul]
      exact (mul_eq_zero.1 this).resolve_left he.ne'
    have hd := hN.dZ_nonneg i
    obtain ⟨k, hk1, hk⟩ : ∃ k, 1 ≤ k ∧ N.dZ i + 1 ≤ k * N.e i :=
      ⟨(N.dZ i + 1) / N.e i + 1, by linarith [div_nonneg (by linarith : 0 ≤ N.dZ i + 1) he.le], by
        rw [add_mul, div_mul_cancel₀ _ he.ne']; linarith⟩
    refine ⟨fun s => max (size s i - 1) 0 + k * max (-s.z i) 0, min (N.μ i) (1 / k), by positivity,
      by fun_prop, fun s => ?_, ?_, fun s hs => ?_, fun s _ h => Or.inr ?_, fun u hu h0 t ht => ?_⟩
    · exact add_nonneg (le_max_right _ _) (mul_nonneg (by linarith) (le_max_right _ _))
    · have h1 : size N.free i - 1 = 0 := by
        change N.x₀ i + 0 + 0 + N.free.z i - 1 = 0
        rw [hx1, hz0]; ring
      change max (size N.free i - 1) 0 + k * max (-N.free.z i) 0 = 0
      rw [h1, hz0]; simp
    · have h1 := le_max_left (size s i - 1) 0
      have h2 := le_max_left (-s.z i) 0
      have h3 := mul_le_mul_of_nonneg_right hk1 (le_max_right (-s.z i) 0)
      have h4 := hs i
      unfold size at h1
      rw [hx1]
      change _ ≤ max (s.x i + s.a i + s.y i + s.z i - 1) 0 + _
      linarith
    · have h1 := le_max_left (size s i - 1) 0
      have h2 := mul_nonneg (by linarith : 0 ≤ k) (le_max_right (-s.z i) 0)
      rw [hx1, hz0]
      linarith
    · have hs := hN.stays hu h0 ht.le
      have h1 := ld (hsz u hu h0 t ht) ht (g' := N.dZ i * max (-(u t).z i) 0) (by
        have := mul_nonneg (hN.dA_nonneg i) (hs i).2.1
        have := mul_nonneg (hN.dY_nonneg i) (hs i).2.2.1
        have := mul_le_mul_of_nonneg_left (le_max_left (-(u t).z i) 0) hd
        linarith) (mul_nonneg hd (le_max_right _ _))
      have h2 := ld (f := fun τ => -(u τ).z i) (c := N.e i)
        (g := -(N.κ i * (u t).a i) - N.γ i * (u t).y i - N.ν i * (u t).x i) (t := t)
        ((State.deriv_z (hu t ht.le) i).neg.congr_deriv (by rw [field_z]; ring)) ht (g' := 0) (by
          have := mul_nonneg (hN.κ_nonneg i) (hs i).2.1
          have := mul_nonneg (hN.γ_nonneg i) (hs i).2.2.1
          have := mul_nonneg hν (hs i).1
          linarith) le_rfl
      have h3 := h1.add (h2.const_mul (c := k) (by linarith))
      refine h3.mono ?_
      have m0 := le_max_right (size (u t) i - 1) 0
      have m1 := le_max_right (-(u t).z i) 0
      have k1 := mul_le_mul_of_nonneg_right (min_le_left (N.μ i) (1 / k)) m0
      have k2 := mul_le_mul_of_nonneg_right (min_le_right (N.μ i) (1 / k)) (mul_nonneg (by linarith : 0 ≤ k) m1)
      have k3 : 1 / k * (k * max (-(u t).z i) 0) = max (-(u t).z i) 0 := by
        have : k ≠ 0 := by positivity
        field_simp
      have k4 := mul_le_mul_of_nonneg_right hk m1
      linarith
  · -- no additional deaths among the immune
    obtain ⟨k, hk0, hk⟩ : ∃ k, 0 < k ∧ k * N.μ i = N.δ i + 1 :=
      ⟨(N.δ i + 1) / N.μ i, by positivity, div_mul_cancel₀ _ hμ.ne'⟩
    have hz1 : N.x₀ i + N.free.z i = 1 := by
      have h1 : N.e i = N.δ i + N.μ i := by rw [e, hc, add_zero]
      rw [h1] at hfz
      have : N.μ i * (N.x₀ i + N.free.z i - 1) = 0 := by linear_combination -hbal - hfz
      linarith [(mul_eq_zero.1 this).resolve_left hμ.ne']
    refine ⟨fun s => max (s.x i - N.x₀ i) 0 + k * max (size s i - 1) 0, min (N.δ i + N.μ i + N.ν i) (1 / k),
      by positivity, by fun_prop, fun s => ?_, ?_, fun s hs => ?_, fun s _ h => Or.inr ?_, fun u hu h0 t ht => ?_⟩
    · exact add_nonneg (le_max_right _ _) (mul_nonneg hk0.le (le_max_right _ _))
    · have h1 : size N.free i - 1 = 0 := by
        change N.x₀ i + 0 + 0 + N.free.z i - 1 = 0
        linarith
      simp only [zero, h1]; simp
    · have := mul_nonneg hk0.le (le_max_right (size s i - 1) 0)
      linarith [le_max_left (s.x i - N.x₀ i) 0]
    · have h1 := le_max_right (s.x i - N.x₀ i) 0
      have h2 := le_max_right (size s i - 1) 0
      have h3 := (mul_eq_zero.1 (by linarith [mul_nonneg hk0.le h2] : k * max (size s i - 1) 0 = 0)).resolve_left hk0.ne'
      linarith [le_max_left (size s i - 1) 0]
    · have hs := hN.stays hu h0 ht.le
      have m0 := le_max_right (size (u t) i - 1) 0
      have h1 := ld (hsz u hu h0 t ht) ht (g' := 0) (by
        have := mul_nonneg (hN.dA_nonneg i) (hs i).2.1
        have := mul_nonneg (hN.dY_nonneg i) (hs i).2.2.1
        rw [hc]; linarith) le_rfl
      have h2 := ld (f := fun τ => (u τ).x i - N.x₀ i) (c := N.δ i + N.μ i + N.ν i)
        (g := N.δ i * (size (u t) i - 1) - N.δ i * ((u t).a i + (u t).y i) - (u t).x i * N.force (u t) i) (t := t)
        (((State.deriv_x (hu t ht.le) i).sub_const _).congr_deriv (by
          rw [field_x]; unfold size; linear_combination hbal - N.δ i * hz1)) ht
        (g' := N.δ i * max (size (u t) i - 1) 0) (by
          have := mul_nonneg hδ (add_nonneg (hs i).2.1 (hs i).2.2.1)
          have := mul_le_mul_of_nonneg_left (le_max_left (size (u t) i - 1) 0) hδ
          linarith [hJ _ hs]) (mul_nonneg hδ m0)
      refine (h2.add (h1.const_mul hk0.le)).mono ?_
      have m1 := le_max_right ((u t).x i - N.x₀ i) 0
      have k1 := mul_le_mul_of_nonneg_right (min_le_left (N.δ i + N.μ i + N.ν i) (1 / k)) m1
      have k2 := mul_le_mul_of_nonneg_right (min_le_right (N.δ i + N.μ i + N.ν i) (1 / k)) (mul_nonneg hk0.le m0)
      have k3 : 1 / k * (k * max (size (u t) i - 1) 0) = max (size (u t) i - 1) 0 := by field_simp
      have k4 : k * (N.μ i * max (size (u t) i - 1) 0) = (N.δ i + 1) * max (size (u t) i - 1) 0 := by
        rw [← hk]; ring
      linarith
  · -- lifelong immunity
    refine ⟨fun s => max (s.x i - N.x₀ i) 0, N.μ i + N.ν i, by positivity, by fun_prop,
      fun s => le_max_right _ _, zero, fun s _ => le_max_left _ _, fun _ _ _ => Or.inl hc, fun u hu h0 t ht => ?_⟩
    have hs := hN.stays hu h0 ht.le
    have h3 := (State.deriv_x (hu t ht.le) i).sub_const (N.x₀ i)
    have h4 := ld (c := N.μ i + N.ν i) (g := -((u t).x i * N.force (u t) i))
      (h3.congr_deriv (by rw [field_x, hc]; rw [hc] at hbal; linear_combination hbal)) ht (g' := 0) (by
        linarith [hJ _ hs]) le_rfl
    exact h4.mono (by rw [add_zero])

/-- So `x i` ends up below every number above `x₀ i`. -/
theorem eventually_x_lt {i : ι} (hc : N.ν i = 0 ∨ N.dZ i = 0 ∨ N.δ i = 0) (hu : Solves N.field u)
    (h0 : u 0 ∈ N.adm) {b : ℝ} (hb : N.x₀ i < b) : ∀ᶠ t in atTop, (u t).x i < b := by
  obtain ⟨E, c, hcp, hE, hE0, -, hle, -, hd⟩ := hN.exists_excess hc
  have h1 := tendsto_of_filter (f := fun t => E (u t)) (g := fun _ => 0) hcp
    (hE.comp_continuousOn hu.continuousOn) (fun t _ => hE0 _) tendsto_const_nhds
    fun t ht => (hd u hu h0 t ht).mono (by simp)
  filter_upwards [h1.eventually_lt_const (sub_pos.2 hb), eventually_ge_atTop 0] with t h2 h3
  linarith [hle _ (hN.stays hu h0 h3)]

/-! ### Convergence to the state without infection -/

/-- The equations for the distance from the state without infection. -/
theorem deriv_free (hu : Solves N.field u) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => (u τ).x i - N.x₀ i) (-((N.μ i + N.ν i) * ((u t).x i - N.x₀ i))
      + (N.δ i * ((u t).z i - N.free.z i) + -((u t).x i * N.force (u t) i))) (Ici 0) t ∧
    HasDerivWithinAt (fun τ => (u τ).z i - N.free.z i) (-((N.δ i + N.μ i + N.dZ i) * ((u t).z i - N.free.z i))
      + (N.ν i * ((u t).x i - N.x₀ i) + (N.κ i * (u t).a i + N.γ i * (u t).y i))) (Ici 0) t := by
  have h1 := hN.x₀_eq i
  have h2 := hN.free_z i
  refine ⟨((State.deriv_x (hu t ht) i).sub_const _).congr_deriv ?_,
    ((State.deriv_z (hu t ht) i).sub_const _).congr_deriv ?_⟩
  · rw [field_x]; linear_combination h1
  · rw [field_z]; unfold e at h2 ⊢; linear_combination h2

/-- In a closed city `z` is determined by the other numbers. -/
theorem deriv_free_closed (hu : Solves N.field u) (h0 : u 0 ∈ N.adm) {i : ι} (hμ : N.μ i = 0) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun τ => (u τ).x i - N.x₀ i) (-((N.δ i + N.ν i) * ((u t).x i - N.x₀ i))
      + -(N.δ i * ((u t).a i + (u t).y i) + (u t).x i * N.force (u t) i)) (Ici 0) t ∧
    (u t).z i - N.free.z i = -((u t).x i - N.x₀ i) - (u t).a i - (u t).y i := by
  have h1 := ((hN.stays hu h0 ht) i).2.2.2.2 hμ
  have h2 := hN.free_closed hμ
  unfold size at h1
  refine ⟨(hN.deriv_free hu i ht).1.congr_deriv ?_, by linarith⟩
  rw [hμ]; linear_combination N.δ i * h1 - N.δ i * h2

omit [Fintype ι] in
/-- A bound for the numbers of a state in a box. -/
theorem coord_le {M : ℝ} {s : State ι} (hs : s ∈ N.box M) (i : ι) :
    s.x i ≤ M + N.ζ i ∧ s.a i ≤ M + N.ζ i ∧ s.y i ≤ M + N.ζ i ∧ s.z i ≤ M := by
  have h1 := hs.1 i
  have h2 := hs.2 i
  unfold size at h2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **If the infection dies out, the solution converges to the state without infection.** -/
theorem tendsto_free (hu : Solves N.field u) (h0 : u 0 ∈ N.adm) (ha : ∀ i, Tendsto (fun t => (u t).a i) atTop (𝓝 0))
    (hy : ∀ i, Tendsto (fun t => (u t).y i) atTop (𝓝 0)) : Tendsto u atTop (𝓝 N.free) := by
  obtain ⟨M, hM, hsM, hM'⟩ := hN.exists_bound (u 0)
  have hbox := fun t (ht : 0 ≤ t) => hN.stays_box hu hM hM' ⟨h0, hsM⟩ ht
  have hF : ∀ i, Tendsto (fun t => N.force (u t) i) atTop (𝓝 0) := fun i => by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ =>
      ((ha j).const_mul (N.WA i j)).add ((hy j).const_mul (N.WI i j))
    simpa [force] using this
  have hJ : ∀ i, Tendsto (fun t => (u t).x i * N.force (u t) i) atTop (𝓝 0) := fun i => by
    have h1 := (hF i).const_mul (M + N.ζ i)
    rw [mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonneg ((hbox t ht).1 i).1
        (hN.force_nonneg (fun j => ((hbox t ht).1 j).2.1) (fun j => ((hbox t ht).1 j).2.2.1) i)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_le_mul_of_nonneg_right (hN.coord_le (hbox t ht) i).1
        (hN.force_nonneg (fun j => ((hbox t ht).1 j).2.1) (fun j => ((hbox t ht).1 j).2.2.1) i)
  have key : ∀ i, Tendsto (fun t => (u t).x i - N.x₀ i) atTop (𝓝 0) ∧
      Tendsto (fun t => (u t).z i - N.free.z i) atTop (𝓝 0) := fun i => by
    rcases (hN.μ_nonneg i).eq_or_lt with hμ | hμ
    · have hδ : 0 < N.δ i + N.ν i := by linarith [hN.δμ_pos i, hN.ν_nonneg i]
      have h1 : Tendsto (fun t => (u t).x i - N.x₀ i) atTop (𝓝 0) :=
        tendsto_zero_of_filter hδ (by simpa using ((((ha i).add (hy i)).const_mul (N.δ i)).add (hJ i)).neg)
          fun t ht => (hN.deriv_free_closed hu h0 hμ.symm ht).1
      refine ⟨h1, ?_⟩
      have h2 := (h1.neg.sub (ha i)).sub (hy i)
      simp only [neg_zero, sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hN.deriv_free_closed hu h0 hμ.symm ht).2.symm
    · exact tendsto_pair hμ (hN.ν_nonneg i) (hN.δ_nonneg i) (hN.dZ_nonneg i)
        (fun t ht => (hN.deriv_free hu i ht).1) (fun t ht => (hN.deriv_free hu i ht).2)
        (by simpa using (hJ i).neg) (by simpa using ((ha i).const_mul (N.κ i)).add ((hy i).const_mul (N.γ i)))
  refine State.tendsto_iff.2 fun i => ⟨?_, ha i, hy i, ?_⟩
  · have := (key i).1.add_const (N.x₀ i)
    simp only [sub_add_cancel, zero_add] at this
    exact this
  · have := (key i).2.add_const (N.free.z i)
    simpa using this

/-- **If all `a i` stay small, a solution that starts near the state without infection stays near it.** -/
theorem close_free {M : ℝ} (hM : 1 ≤ M) (hM' : ∀ i, N.μ i + N.dZ i * N.ζ i ≤ N.μ i * M) :
    ∃ C > 0, ∀ u : ℝ → State ι, Solves N.field u → u 0 ∈ N.box M → ∀ η > 0,
      (∀ i, |(u 0).x i - N.x₀ i| ≤ η ∧ (u 0).y i ≤ η ∧ |(u 0).z i - N.free.z i| ≤ η) →
      (∀ t, 0 ≤ t → ∀ i, (u t).a i ≤ η) → ∀ t, 0 ≤ t → ∀ i, |(u t).x i - N.x₀ i| ≤ C * η ∧ |(u t).a i| ≤ C * η ∧
        |(u t).y i| ≤ C * η ∧ |(u t).z i - N.free.z i| ≤ C * η := by
  let q : ι → ℝ := fun i => 1 + N.α i / N.g i
  have hq : ∀ i, 0 < q i := fun i => by have := div_pos (hN.α_pos i) (hN.g_pos i); simp only [q]; linarith
  let Φ : ι → ℝ := fun i => (M + N.ζ i) * ∑ j, (N.WA i j + N.WI i j * q j) + N.κ i + N.γ i * q i + N.δ i * (1 + q i)
  have key : ∀ i, ∃ C, 0 < C ∧ ∀ u : ℝ → State ι, Solves N.field u → u 0 ∈ N.box M → ∀ η > 0,
      (∀ i, |(u 0).x i - N.x₀ i| ≤ η ∧ (u 0).y i ≤ η ∧ |(u 0).z i - N.free.z i| ≤ η) →
      (∀ t, 0 ≤ t → ∀ i, (u t).a i ≤ η) → ∀ t, 0 ≤ t → |(u t).x i - N.x₀ i| ≤ C * η ∧ |(u t).a i| ≤ C * η ∧
        |(u t).y i| ≤ C * η ∧ |(u t).z i - N.free.z i| ≤ C * η := fun i => by
    -- bounds that hold in both cases
    have hs0 : 0 ≤ ∑ j, (N.WA i j + N.WI i j * q j) := Finset.sum_nonneg fun j _ =>
      add_nonneg (hN.WA_nonneg i j) (mul_nonneg (hN.WI_nonneg i j) (hq j).le)
    have k1 := mul_nonneg (by linarith [hN.ζ_nonneg i] : 0 ≤ M + N.ζ i) hs0
    have k2 := mul_nonneg (hN.γ_nonneg i) (hq i).le
    have k3 := mul_nonneg (hN.δ_nonneg i) (by linarith [hq i] : 0 ≤ 1 + q i)
    have hκ := hN.κ_nonneg i
    have hΦ : 0 ≤ Φ i := by simp only [Φ]; linarith
    have common : ∀ u : ℝ → State ι, Solves N.field u → u 0 ∈ N.box M → ∀ η > 0,
        (∀ i, |(u 0).x i - N.x₀ i| ≤ η ∧ (u 0).y i ≤ η ∧ |(u 0).z i - N.free.z i| ≤ η) →
        (∀ t, 0 ≤ t → ∀ i, (u t).a i ≤ η) → ∀ t, 0 ≤ t → |(u t).a i| ≤ η ∧ |(u t).y i| ≤ q i * η ∧
          |(u t).x i * N.force (u t) i| ≤ (M + N.ζ i) * ∑ j, (N.WA i j + N.WI i j * q j) * η := fun u hu h0 η hη hst ha t ht => by
      have hbox := hN.stays_box hu hM hM' h0 ht
      have hy : ∀ j, |(u t).y j| ≤ q j * η := fun j => by
        have hg := hN.g_pos j
        refine abs_le_of_filter (m := fun t => (u t).y j) (g := fun t => N.α j * (u t).a j) hg ht ?_ (fun s hs _ => ?_)
          fun s hs => (State.deriv_y (hu s hs) j).congr_deriv (by rw [field_y]; ring)
        · rw [abs_of_nonneg (h0.1 j).2.2.1]
          have := mul_pos (div_pos (hN.α_pos j) hg) hη
          simp only [q]; linarith [(hst j).2.1]
        · have h1 := (hN.stays_box hu hM hM' h0 hs.le).1 j
          rw [abs_of_nonneg (mul_nonneg (hN.α_pos j).le h1.2.1)]
          have h2 := mul_le_mul_of_nonneg_left (ha s hs.le j) (hN.α_pos j).le
          have h3 : N.g j * (q j * η) = N.g j * η + N.α j * η := by simp only [q]; field_simp
          have := mul_pos hg hη
          linarith
      refine ⟨by rw [abs_of_nonneg (hbox.1 i).2.1]; exact ha t ht i, hy i, ?_⟩
      have hF := hN.force_nonneg (fun j => (hbox.1 j).2.1) (fun j => (hbox.1 j).2.2.1) i
      rw [abs_of_nonneg (mul_nonneg (hbox.1 i).1 hF)]
      refine mul_le_mul (hN.coord_le hbox i).1 (Finset.sum_le_sum fun j _ => ?_) hF (by linarith [hN.ζ_nonneg i])
      have h1 := mul_le_mul_of_nonneg_left (ha t ht j) (hN.WA_nonneg i j)
      have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hy j)) (hN.WI_nonneg i j)
      linarith
    rcases (hN.μ_nonneg i).eq_or_lt with hμ | hμ
    · -- a closed city
      have hδ : 0 < N.δ i + N.ν i := by linarith [hN.δμ_pos i, hN.ν_nonneg i]
      have k4 := div_nonneg hΦ hδ.le
      refine ⟨Φ i / (N.δ i + N.ν i) + 2 + q i, by linarith [hq i], fun u hu h0 η hη hst ha t ht => ?_⟩
      obtain ⟨h1, h2, -⟩ := common u hu h0 η hη hst ha t ht
      have h4 : |(u t).x i - N.x₀ i| ≤ (Φ i / (N.δ i + N.ν i) + 1) * η := by
        refine abs_le_of_filter (m := fun t => (u t).x i - N.x₀ i) hδ ht ?_ (fun s hs _ => ?_)
          fun s hs => (hN.deriv_free_closed hu h0.1 hμ.symm hs).1
        · have := mul_nonneg k4 hη.le
          linarith [(hst i).1]
        · obtain ⟨c1, c2, c3⟩ := common u hu h0 η hη hst ha s hs.le
          rw [← Finset.sum_mul] at c3
          have e1 : (N.δ i + N.ν i) * ((Φ i / (N.δ i + N.ν i) + 1) * η) = Φ i * η + (N.δ i + N.ν i) * η := by field_simp
          have h5 := (abs_add_le ((u s).a i) ((u s).y i)).trans (add_le_add c1 c2)
          have h6 := mul_le_mul_of_nonneg_left h5 (hN.δ_nonneg i)
          rw [abs_neg, e1]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (hN.δ_nonneg i)]
          have := mul_pos hδ hη
          have := mul_nonneg hκ hη.le
          have := mul_nonneg k2 hη.le
          simp only [Φ]
          linarith
      have h5 := (hN.deriv_free_closed hu h0.1 hμ.symm ht).2
      have h6 : |(u t).z i - N.free.z i| ≤ |(u t).x i - N.x₀ i| + |(u t).a i| + |(u t).y i| := by
        rw [h5]
        have a1 := abs_sub (-((u t).x i - N.x₀ i) - (u t).a i) ((u t).y i)
        have a2 := abs_sub (-((u t).x i - N.x₀ i)) ((u t).a i)
        rw [abs_neg] at a2
        linarith
      have := mul_pos (hq i) hη
      have := mul_nonneg k4 hη.le
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · -- a city with births
      have k4 := div_nonneg hΦ hμ.le
      refine ⟨Φ i / N.μ i + 2 + q i, by linarith [hq i], fun u hu h0 η hη hst ha t ht => ?_⟩
      obtain ⟨h1, h2, -⟩ := common u hu h0 η hη hst ha t ht
      have h4 := bound_pair (b := (Φ i / N.μ i + 2) * η) hμ (hN.ν_nonneg i) (hN.δ_nonneg i) (hN.dZ_nonneg i)
        (fun t ht => (hN.deriv_free hu i ht).1) (fun t ht => (hN.deriv_free hu i ht).2) (by
          have := mul_nonneg k4 hη.le
          linarith [(hst i).1, (hst i).2.2]) (fun s hs => by
          obtain ⟨c1, c2, c3⟩ := common u hu h0 η hη hst ha s hs
          rw [← Finset.sum_mul] at c3
          have e1 : N.μ i * ((Φ i / N.μ i + 2) * η) = Φ i * η + 2 * (N.μ i * η) := by field_simp
          rw [abs_neg, e1]
          have h5 := abs_add_le (N.κ i * (u s).a i) (N.γ i * (u s).y i)
          rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (hN.γ_nonneg i)] at h5
          have h6 := mul_le_mul_of_nonneg_left c1 hκ
          have h7 := mul_le_mul_of_nonneg_left c2 (hN.γ_nonneg i)
          have := mul_pos hμ hη
          have := mul_nonneg k3 hη.le
          simp only [Φ]
          linarith) ht
      have := mul_pos (hq i) hη
      have := mul_nonneg k4 hη.le
      have := abs_nonneg ((u t).x i - N.x₀ i)
      have := abs_nonneg ((u t).z i - N.free.z i)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  choose C hC hCu using key
  refine ⟨1 + ∑ i, C i, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hC i).le],
    fun u hu h0 η hη hst ha t ht i => ?_⟩
  have h1 : C i ≤ 1 + ∑ i, C i := by
    linarith [Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ i)]
  have h2 := mul_le_mul_of_nonneg_right h1 hη.le
  obtain ⟨c1, c2, c3, c4⟩ := hCu i u hu h0 η hη hst ha t ht
  exact ⟨c1.trans h2, c2.trans h2, c3.trans h2, c4.trans h2⟩

end Net.Valid

end SIRS.FatalNetwork
