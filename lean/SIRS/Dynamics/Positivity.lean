module

public import SIRS.Dynamics.Existence

@[expose] public section

/-!
# The infection reaches every city at once and never disappears

For any number of cities and admissible starts:

* `Params.IsSolution.y_pos_of_le`: once `y i` is positive, it stays positive;
* `Params.IsSolution.y_pos`: if `W` is irreducible and `y ≠ 0` at time `0`, then all `y i` are
  positive at *every* time `t > 0`. The start may have a single infected city, and the other cities
  may even be completely immune.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι] {P : Params ι} {u : ℝ → State ι}

/-- The force of infection is nonnegative. -/
theorem force_nonneg (hP : P.Nonneg) {s : State ι} (hs : s.Admissible) (i : ι) :
    0 ≤ ∑ j, P.W i j * s.y j :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hP.W_nonneg i j) (hs.y_nonneg j)

namespace Params

/-- `y i` decreases at most at the rate `γ i`. -/
theorem IsSolution.y_mul_exp_le (hP : P.Nonneg) (hu : P.IsSolution u) (h0 : (u 0).Admissible)
    (i : ι) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    (u r).y i * Real.exp (P.γ i * r) ≤ (u t).y i * Real.exp (P.γ i * t) := by
  have hd : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => (u τ).y i * Real.exp (P.γ i * τ))
      (P.dy (u τ) i * Real.exp (P.γ i * τ)
        + (u τ).y i * (Real.exp (P.γ i * τ) * P.γ i)) (Ici 0) τ := fun τ hτ => by
    have he : HasDerivAt (fun τ => Real.exp (P.γ i * τ)) (Real.exp (P.γ i * τ) * P.γ i) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (P.γ i)).exp
    exact (State.hasDerivWithinAt_y (hu τ hτ) i).mul he.hasDerivWithinAt
  have hmono : MonotoneOn (fun τ => (u τ).y i * Real.exp (P.γ i * τ)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun τ hτ => (hd τ hτ).continuousWithinAt)
      (fun τ hτ => (hd τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
    have hadm := hu.admissible hP h0 (interior_subset hτ : (0 : ℝ) ≤ τ)
    have h1 := mul_nonneg (mul_nonneg (hadm.x_nonneg i) (force_nonneg hP hadm i))
      (Real.exp_pos (P.γ i * τ)).le
    simp only [dy]
    linarith
  exact hmono hr (hr.trans hrt) hrt

/-- **Once a city is infected, it stays infected.** -/
theorem IsSolution.y_pos_of_le (hP : P.Nonneg) (hu : P.IsSolution u) (h0 : (u 0).Admissible)
    {i : ι} {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (hy : 0 < (u r).y i) : 0 < (u t).y i :=
  pos_of_mul_pos_left ((mul_pos hy (Real.exp_pos _)).trans_le (hu.y_mul_exp_le hP h0 i hr hrt))
    (Real.exp_pos _).le

/-- If city `i` is free of infection up to time `t`, so is every city that infects it. -/
theorem IsSolution.y_eq_zero_of_edge (hP : P.Valid) (hu : P.IsSolution u) (h0 : (u 0).Admissible)
    {i j : ι} (hW : 0 < P.W i j) {t : ℝ} (hi : ∀ r ∈ Ioo 0 t, (u r).y i = 0) :
    ∀ r ∈ Ioo 0 t, (u r).y j = 0 := by
  intro r hr
  have hnhds : Ioo 0 t ∈ 𝓝 r := Ioo_mem_nhds hr.1 hr.2
  have hIci : Ici (0 : ℝ) ∈ 𝓝 r := Ici_mem_nhds hr.1
  have hadm := hu.admissible hP.nonneg h0 hr.1.le
  have hyi := hi r hr
  -- `y i` vanishes near `r`, hence so does its derivative
  have hdy : P.dy (u r) i = 0 := by
    have h1 : HasDerivAt (fun τ => (u τ).y i) (P.dy (u r) i) r :=
      (State.hasDerivWithinAt_y (hu r hr.1.le) i).hasDerivAt hIci
    have h2 : HasDerivAt (fun τ => (u τ).y i) 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset hnhds fun τ hτ => hi τ hτ)
    exact h1.unique h2
  -- `x i` cannot vanish at an inner time: there it would be minimal and yet grow at the rate `δ i`
  have hx : (u r).x i ≠ 0 := by
    intro hx
    have h1 : HasDerivAt (fun τ => (u τ).x i) (-(P.dy (u r) i + P.dz (u r) i)) r :=
      (State.hasDerivWithinAt_x (hu r hr.1.le) i).hasDerivAt hIci
    have h2 : IsLocalMin (fun τ => (u τ).x i) r := by
      filter_upwards [hIci] with τ hτ
      rw [hx]
      exact (hu.admissible hP.nonneg h0 hτ).x_nonneg i
    have h3 := h2.hasDerivAt_eq_zero h1
    have h4 := (u r).x_add_y_add_z i
    have h5 : (u r).z i = 1 := by linarith
    have h6 := hP.δ_pos i
    rw [hdy] at h3
    simp only [dz, hyi, h5] at h3
    linarith
  have hsum : ∑ k, P.W i k * (u r).y k = 0 := by
    simp only [dy, hyi, mul_zero, sub_zero] at hdy
    exact (mul_eq_zero.1 hdy).resolve_left hx
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (hP.nonneg.W_nonneg i k) (hadm.y_nonneg k)).1 hsum j (Finset.mem_univ j)
  exact (mul_eq_zero.1 h1).resolve_left hW.ne'

/-- **The infection reaches every city at once.** If `y ≠ 0` at time `0`, then every `y i` is
positive at every time `t > 0`. -/
theorem IsSolution.y_pos (hP : P.Valid) (hu : P.IsSolution u) (h0 : (u 0).Admissible)
    (hy : (u 0).y ≠ 0) {t : ℝ} (ht : 0 < t) (i : ι) : 0 < (u t).y i := by
  refine ((hu.admissible hP.nonneg h0 ht.le).y_nonneg i).lt_of_ne' fun hi => hy ?_
  -- a city that is free of infection at time `t` was so before
  have hback : ∀ j r, 0 ≤ r → r ≤ t → (u t).y j = 0 → (u r).y j = 0 := fun j r hr hrt hj => by
    by_contra hne
    have := hu.y_pos_of_le hP.nonneg h0 hr hrt
      (((hu.admissible hP.nonneg h0 hr).y_nonneg j).lt_of_ne' hne)
    exact this.ne' hj
  have hall : ∀ j, ∀ r ∈ Ioo 0 t, (u r).y j = 0 := by
    intro j
    let _ := Matrix.toQuiver P.W
    obtain ⟨p, -⟩ := hP.irreducible.connected i j
    induction p with
    | nil => exact fun r hr => hback i r hr.1.le hr.2.le hi
    | cons _ a ih => exact hu.y_eq_zero_of_edge hP h0 a.down ih
  funext j
  by_contra hne
  have h1 := hu.y_pos_of_le hP.nonneg h0 le_rfl (half_pos ht).le
    ((h0.y_nonneg j).lt_of_ne' hne)
  exact h1.ne' (hall j (t / 2) ⟨half_pos ht, half_lt_self ht⟩)

end Params

end SIRS
