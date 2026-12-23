module

public import SIRS.Unordered.Extinction
public import SIRS.Unordered.Threshold

@[expose] public section

/-!
# For `1 < R0` the infection of a city is not integrable over time

`FiniteTotal φ`: the function `φ` is bounded by the derivative of a bounded nondecreasing function on
`[0, ∞)`. This replaces `∫ φ < ∞`.

`not_finiteTotal`: if `1 < R0` and there is infection, then `y i` has no finite total, for any city `i`.
Otherwise the same would hold for the new infections in city `i`, hence for `y j` in every city `j` from
which infection reaches `i` directly, and so on for all cities. Then the solution would converge to the
disease-free state, which `exists_escape` excludes.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

/-- `φ` is at most the derivative of a bounded nondecreasing function. -/
def FiniteTotal (φ : ℝ → ℝ) : Prop :=
  ∃ (Φ Φ' : ℝ → ℝ) (B : ℝ), ∀ t, 0 ≤ t →
    HasDerivWithinAt Φ (Φ' t) (Ici 0) t ∧ φ t ≤ Φ' t ∧ 0 ≤ Φ' t ∧ Φ t ≤ B

theorem FiniteTotal.of_le {φ ψ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : FiniteTotal φ)
    (hψ : ∀ t, 0 ≤ t → ψ t ≤ C * φ t) : FiniteTotal ψ := by
  obtain ⟨Φ, Φ', B, hΦ⟩ := h
  refine ⟨fun t => C * Φ t, fun t => C * Φ' t, C * B, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΦ t ht
  exact ⟨h1.const_mul C, (hψ t ht).trans (mul_le_mul_of_nonneg_left h2 hC), mul_nonneg hC h3,
    mul_le_mul_of_nonneg_left h4 hC⟩

/-- A function that decays except for a term with finite total tends to zero. -/
theorem tendsto_zero_of_finiteTotal {Q Q' d φ : ℝ → ℝ} {b k L : ℝ} (hb : 0 < b) (hk : 0 < k)
    (hL : 0 < L) (hφ : FiniteTotal φ)
    (hQ : ∀ t, 0 ≤ t → HasDerivWithinAt Q (Q' t) (Ici 0) t)
    (hQ' : ∀ t, 0 ≤ t → Q' t ≤ -(k * d t) + φ t) (hd : ∀ t, 0 ≤ t → 0 ≤ d t)
    (hbd : ∀ t, 0 ≤ t → b * d t ≤ Q t) (hLd : ∀ t, 0 ≤ t → Q t ≤ L * d t) :
    Tendsto d atTop (𝓝 0) := by
  obtain ⟨Φ, Φ', B, hΦ⟩ := hφ
  have hmono : MonotoneOn Φ (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hΦ t ht).1.continuousWithinAt)
      (fun t ht => (hΦ t (interior_subset ht)).1.mono interior_subset)
      fun t ht => (hΦ t (interior_subset ht)).2.2.1
  -- `Q - Φ` does not increase
  have hanti : AntitoneOn (fun t => Q t - Φ t) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => ((hQ t ht).sub (hΦ t ht).1).continuousWithinAt)
      (fun t ht => ((hQ t (interior_subset ht)).sub (hΦ t (interior_subset ht)).1).mono
        interior_subset) fun t ht => ?_
    have ht := interior_subset ht
    linarith [hQ' t ht, (hΦ t ht).2.1, mul_nonneg hk.le (hd t ht)]
  have hbdd : BddAbove (Φ '' Ici 0) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact (hΦ t ht).2.2.2⟩
  have hne : (Φ '' Ici 0).Nonempty := ⟨_, 0, self_mem_Ici, rfl⟩
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨η, hη⟩ : ∃ η, η = b * ε / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨_, ⟨T, hT, rfl⟩, hT2⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup (Φ '' Ici 0)) hη0)
  have hT : 0 ≤ T := hT
  have hsup : ∀ t, 0 ≤ t → Φ t ≤ sSup (Φ '' Ici 0) := fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  -- there is a time after `T` with `Q < η`
  obtain ⟨S, hS, hQS⟩ : ∃ S, T ≤ S ∧ Q S < η := by
    by_contra! h
    obtain ⟨m, hm⟩ : ∃ m, m = k * (η / L) := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have h1 : AntitoneOn (fun t => Q t - Φ t + m * t) (Ici T) := by
      have hsub : Ici T ⊆ Ici 0 := Ici_subset_Ici.2 hT
      have hder : ∀ t ∈ Ici T, HasDerivWithinAt (fun t => Q t - Φ t + m * t)
          (Q' t - Φ' t + m) (Ici T) t := fun t ht => by
        refine ((((hQ t (hsub ht)).sub (hΦ t (hsub ht)).1).mono hsub).add
          (((hasDerivAt_id t).const_mul m).hasDerivWithinAt)).congr_deriv ?_
        rw [mul_one]
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
        (fun t ht => (hder t ht).continuousWithinAt)
        (fun t ht => (hder t (interior_subset ht)).mono interior_subset) fun t ht => ?_
      have ht : T ≤ t := interior_subset ht
      have ht0 : 0 ≤ t := hT.trans ht
      have h2 : η / L ≤ d t := by
        rw [div_le_iff₀ hL]; linarith [h t ht, hLd t ht0]
      have h3 := mul_le_mul_of_nonneg_left h2 hk.le
      rw [← hm] at h3
      linarith [hQ' t ht0, (hΦ t ht0).2.1]
    obtain ⟨a, ha⟩ : ∃ a, a = (Q T - Φ T + B) / m := ⟨_, rfl⟩
    have hΦT := (hΦ T hT).2.2.2
    have ha0 : 0 ≤ a := by
      rw [ha]; exact div_nonneg (by linarith [h T le_rfl]) hm0.le
    have h2 := h1 (mem_Ici.2 le_rfl) (mem_Ici.2 (le_add_of_nonneg_right ha0))
      (le_add_of_nonneg_right ha0)
    simp only at h2
    have h3 : m * (T + a) = m * T + (Q T - Φ T + B) := by rw [ha]; field_simp
    linarith [h (T + a) (by linarith), (hΦ (T + a) (by linarith)).2.2.2]
  refine ⟨S, fun t ht => ?_⟩
  have hS0 : 0 ≤ S := hT.trans hS
  have ht0 : 0 ≤ t := hS0.trans ht
  have h1 : Q t - Φ t ≤ Q S - Φ S := hanti hS0 ht0 ht
  have h2 := hmono hT hS0 hS
  have h3 := hsup t ht0
  rw [Real.dist_0_eq_abs, abs_of_nonneg (hd t ht0)]
  refine lt_of_mul_lt_mul_left ?_ hb.le
  linarith [hbd t ht0]

/-- A function with `f' ≥ σ - A * f` stays above a positive constant. -/
theorem exists_lower {f f' : ℝ → ℝ} {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h0 : 0 < f 0)
    (h : ∀ t, 0 ≤ t → σ - A * f t ≤ f' t) : ∃ c, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ f t := by
  refine ⟨min (f 0) (σ / A), lt_min h0 (div_pos hσ hA), fun t ht => ?_⟩
  have h1 := nonneg_of_deriv (f := fun t => f t - min (f 0) (σ / A))
    (fun t ht => (hf t ht).sub_const _) (sub_nonneg.2 (min_le_left _ _)) (fun t ht h1 => ?_) ht
  · linarith
  · have h2 : f t < σ / A := by linarith [min_le_right (f 0) (σ / A)]
    rw [lt_div_iff₀ hA] at h2
    linarith [h t ht]

variable {ι : Type*} [Fintype ι] {P : Params ι} {u : ℝ → State ι}

/-- Bounds for all times: every number is at most `M`, and the force of infection is at most `Fm`. -/
theorem exists_bounds (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible) :
    ∃ M Fm, 0 < M ∧ 0 < Fm ∧ ∀ t, 0 ≤ t → u t ∈ P.admissible ∧ ∀ i,
      (u t).x i + (u t).y i + (u t).z i ≤ M ∧
      0 ≤ ∑ j, P.W i j * P.g i j ((u t).y j) ∧ ∑ j, P.W i j * P.g i j ((u t).y j) ≤ Fm := by
  obtain ⟨M, hM, hsM⟩ := exists_bound hP (u 0)
  have hM0 : 0 < M := by linarith [hM.1]
  have hW := hP.irreducible.nonneg
  have hW0 : 0 ≤ ∑ i, ∑ j, P.W i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j
  refine ⟨M, (∑ i, ∑ j, P.W i j) * M + 1, hM0, by positivity, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := stays_bounded hP hu hM ⟨h0, hsM⟩ ht
  refine ⟨h1, fun i => ⟨h2 i, force_nonneg hP (fun j => (h1 j).2.1) i, ?_⟩⟩
  have h3 : ∑ j, P.W i j * (u t).y j ≤ (∑ j, P.W i j) * M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hW i j)
    linarith [h2 j, (h1 j).1, (h1 j).2.2.1]
  have h4 : ∑ j, P.W i j ≤ ∑ i, ∑ j, P.W i j := Finset.single_le_sum
    (f := fun i => ∑ j, P.W i j) (fun i _ => Finset.sum_nonneg fun j _ => hW i j) (Finset.mem_univ i)
  linarith [force_le hP (fun j => (h1 j).2.1) i, mul_le_mul_of_nonneg_right h4 hM0.le]

/-- The susceptible people of a city stay above a positive constant. -/
theorem exists_x_lower (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (hpos : u 0 ∈ Inner ι) (i : ι) : ∃ c, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ (u t).x i := by
  obtain ⟨M, Fm, hM, hFm, hb⟩ := exists_bounds hP hu h0
  have hν := hP.ν_nonneg i
  have hδ := hP.δ_pos i
  have hγ := hP.γ_pos i
  have dx := fun t (ht : 0 ≤ t) => State.hasDerivWithinAt_x (hu t ht) i
  rcases (hP.μS_nonneg i).eq_or_lt with h | h
  · -- in a closed city first a bound for `x + z`
    have hc := hP.closed i h.symm
    have dz := fun t (ht : 0 ≤ t) => State.hasDerivWithinAt_z (hu t ht) i
    obtain ⟨σ, hσ, h1⟩ := exists_lower (f := fun t => (u t).x i + (u t).z i) (σ := P.γ i)
      (A := P.γ i + Fm) hγ (by positivity) (fun t ht => (dx t ht).add (dz t ht))
      (add_pos (hpos i).1 (hpos i).2.2) fun t ht => by
        obtain ⟨h2, h3⟩ := hb t ht
        have h4 := (h2 i).2.2.2 h.symm
        have h5 := mul_le_mul_of_nonneg_left (h3 i).2.2 (h2 i).1
        have h6 := mul_nonneg (h2 i).2.2.1 hFm.le
        change _ ≤ P.μS i * (1 - (u t).x i) - P.ν i * (u t).x i + P.δ i * (u t).z i
          - (u t).x i * ∑ j, P.W i j * P.g i j ((u t).y j)
          + (P.γ i * (u t).y i + P.ν i * (u t).x i - (P.δ i + P.μR i) * (u t).z i)
        rw [← h, hc.2]
        have h7 : (u t).y i = 1 - (u t).x i - (u t).z i := by linarith
        rw [h7]
        linarith
    refine exists_lower (σ := P.δ i * σ) (A := P.δ i + P.ν i + Fm) (by positivity) (by positivity)
      dx (hpos i).1 fun t ht => ?_
    obtain ⟨h2, h3⟩ := hb t ht
    have h5 := mul_le_mul_of_nonneg_left (h3 i).2.2 (h2 i).1
    have h6 := mul_le_mul_of_nonneg_left (h1 t ht) hδ.le
    change _ ≤ P.μS i * (1 - (u t).x i) - P.ν i * (u t).x i + P.δ i * (u t).z i
      - (u t).x i * ∑ j, P.W i j * P.g i j ((u t).y j)
    rw [← h]
    linarith
  · refine exists_lower (σ := P.μS i) (A := P.μS i + P.ν i + Fm) h (by positivity)
      dx (hpos i).1 fun t ht => ?_
    obtain ⟨h2, h3⟩ := hb t ht
    have h5 := mul_le_mul_of_nonneg_left (h3 i).2.2 (h2 i).1
    have h6 := mul_nonneg hδ.le (h2 i).2.2.1
    change _ ≤ P.μS i * (1 - (u t).x i) - P.ν i * (u t).x i + P.δ i * (u t).z i
      - (u t).x i * ∑ j, P.W i j * P.g i j ((u t).y j)
    linarith

/-- From the infected people to the new infections of the same city. -/
theorem finiteTotal_newInfections (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    {i : ι} (h : FiniteTotal fun t => (u t).y i) :
    FiniteTotal fun t => P.newInfections (u t) i := by
  obtain ⟨M, Fm, hM, hFm, hb⟩ := exists_bounds hP hu h0
  obtain ⟨Φ, Φ', B, hΦ⟩ := h
  have hr := hP.removal_pos i
  refine ⟨fun t => (u t).y i + (P.γ i + P.μI i) * Φ t, fun t => P.newInfections (u t) i
    - (P.γ i + P.μI i) * (u t).y i + (P.γ i + P.μI i) * Φ' t, M + (P.γ i + P.μI i) * B,
    fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hΦ t ht
  obtain ⟨h5, h6⟩ := hb t ht
  have h7 := mul_le_mul_of_nonneg_left h2 hr.le
  have h8 : 0 ≤ P.newInfections (u t) i := mul_nonneg (h5 i).1 (h6 i).2.1
  refine ⟨(State.hasDerivWithinAt_y (hu t ht) i).add (h1.const_mul _), by linarith, by linarith,
    add_le_add ?_ (mul_le_mul_of_nonneg_left h4 hr.le)⟩
  linarith [(h6 i).1, (h5 i).1, (h5 i).2.2.1]

/-- From the new infections of city `i` to the infected people of city `j`, if `0 < W i j`. -/
theorem finiteTotal_neighbour (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible)
    (hpos : u 0 ∈ Inner ι) {i j : ι} (hW : 0 < P.W i j)
    (h : FiniteTotal fun t => P.newInfections (u t) i) : FiniteTotal fun t => (u t).y j := by
  obtain ⟨M, Fm, hM, hFm, hb⟩ := exists_bounds hP hu h0
  obtain ⟨c, hc, hx⟩ := exists_x_lower hP hu h0 hpos i
  have hg := hP.saturating i j
  have hgM := hg.pos hM
  refine h.of_le (C := M / (c * P.W i j * P.g i j M)) (by positivity) fun t ht => ?_
  obtain ⟨h5, h6⟩ := hb t ht
  have hy := (h5 j).2.1
  have hyM : (u t).y j ≤ M := by linarith [(h6 j).1, (h5 j).1, (h5 j).2.2.1]
  have h1 : (u t).y j * P.g i j M ≤ M * P.g i j ((u t).y j) := by
    rcases hy.eq_or_lt with h | h
    · rw [← h, hg.zero, zero_mul, mul_zero]
    · have := hg.ratio_decreasing h hM hyM
      simp only at this
      rw [div_le_div_iff₀ hM h] at this
      linarith
  have h2 : P.W i j * P.g i j ((u t).y j) ≤ ∑ j, P.W i j * P.g i j ((u t).y j) :=
    Finset.single_le_sum (f := fun j => P.W i j * P.g i j ((u t).y j)) (fun j _ =>
      mul_nonneg (hP.irreducible.nonneg i j) ((hP.saturating i j).nonneg (h5 j).2.1))
      (Finset.mem_univ j)
  have h3 : c * (P.W i j * P.g i j ((u t).y j)) ≤ P.newInfections (u t) i :=
    mul_le_mul (hx t ht) h2 (mul_nonneg hW.le (hg.nonneg hy)) (h5 i).1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h3 hM.le
  have h7 := mul_le_mul_of_nonneg_left h1 (mul_pos hc hW).le
  linarith

/-- If the new infections of a city have a finite total, the city approaches the disease-free state. -/
theorem tendsto_devSq (hP : Valid P) (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible) {i : ι}
    (h : FiniteTotal fun t => P.newInfections (u t) i) :
    Tendsto (fun t => devSq P (u t) i) atTop (𝓝 0) := by
  obtain ⟨M, Fm, hM, hFm, hb⟩ := exists_bounds hP hu h0
  obtain ⟨κ, hκ, hst⟩ := exists_dfe_storage (hP.γ_pos i) (hP.δ_pos i) (hP.ν_nonneg i)
    (hP.deaths i) one_pos
  obtain ⟨q, m, n, η, ⟨b, hb0, hbQ⟩, hQ⟩ := hst κ hκ le_rfl
  let X : ℝ → ℝ := fun t => (u t).x i - P.x₀ i
  let N : ℝ → ℝ := fun t => (u t).x i - P.x₀ i + (u t).y i
  let Z : ℝ → ℝ := fun t => (u t).z i - P.diseaseFree.z i
  have hx₀ := hP.x₀_pos i
  have hclosed : ∀ t, 0 ≤ t → P.μS i = 0 → Z t = -N t := fun t ht h => by
    have h1 := ((hb t ht).1 i).2.2.2 h
    have h2 := (hP.diseaseFree_spec i).2.2.2 h
    simp only [Z, N]; linarith
  -- the new infections are bounded
  obtain ⟨C, hC⟩ : ∃ C, C = κ * (M * Fm) + (M + P.x₀ i) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine tendsto_zero_of_finiteTotal
    (Q := fun t => X t ^ 2 / 2 + (q * N t ^ 2 + 2 * m * N t * Z t + n * Z t ^ 2) / 2 + η * X t * N t)
    (Q' := fun t => (X t + η * N t) * (P.field (u t)).x i
      + (q * N t + m * Z t + η * X t) * ((P.field (u t)).x i + (P.field (u t)).y i)
      + (m * N t + n * Z t) * (P.field (u t)).z i)
    (L := 1 + |q| + 2 * |m| + |n| + |η|) hb0 hκ (by positivity)
    (h.of_le hC0 fun t _ => le_rfl) (fun t ht => ?_) (fun t ht => ?_)
    (fun t _ => devSq_nonneg _ _) (fun t ht => hbQ _ _ _ (hclosed t ht)) fun t _ => ?_
  · have dX : HasDerivWithinAt X ((P.field (u t)).x i) (Ici 0) t :=
      (State.hasDerivWithinAt_x (hu t ht) i).sub_const _
    have dN : HasDerivWithinAt N ((P.field (u t)).x i + (P.field (u t)).y i) (Ici 0) t :=
      dX.add (State.hasDerivWithinAt_y (hu t ht) i)
    have dZ : HasDerivWithinAt Z ((P.field (u t)).z i) (Ici 0) t :=
      (State.hasDerivWithinAt_z (hu t ht) i).sub_const _
    refine ((((dX.pow 2).div_const 2).add ((((dN.pow 2).const_mul q).add
      ((dN.const_mul (2 * m)).mul dZ)).add ((dZ.pow 2).const_mul n) |>.div_const 2)).add
      ((dX.const_mul η).mul dN)).congr_deriv ?_
    push_cast
    ring
  · obtain ⟨h5, h6⟩ := hb t ht
    obtain ⟨J, hJ⟩ : ∃ J, J = P.newInfections (u t) i := ⟨_, rfl⟩
    have hJ0 : 0 ≤ J := hJ ▸ mul_nonneg (h5 i).1 (h6 i).2.1
    have hxM : (u t).x i ≤ M := by linarith [(h6 i).1, (h5 i).2.1, (h5 i).2.2.1]
    have hJM : J ≤ M * Fm := hJ ▸ mul_le_mul hxM (h6 i).2.2 (h6 i).2.1 hM.le
    have h2 := hQ (X t) (N t) (Z t) J (hclosed t ht)
    obtain ⟨d1, d2, -⟩ := hP.diseaseFree_spec i
    have e1 : (P.field (u t)).x i = -(P.μS i + P.ν i) * X t + P.δ i * Z t - J := by
      change P.μS i * (1 - (u t).x i) - P.ν i * (u t).x i + P.δ i * (u t).z i
        - P.newInfections (u t) i = _
      rw [← hJ]; simp only [X, Z]; linear_combination d1
    have e2 : (P.field (u t)).x i + (P.field (u t)).y i = -(P.γ i + P.μI i) * N t
        + (P.γ i + P.μI i - (P.μS i + P.ν i)) * X t + P.δ i * Z t := by
      rw [e1]
      change _ + (P.newInfections (u t) i - (P.γ i + P.μI i) * (u t).y i) = _
      rw [← hJ]; simp only [X, N, Z]; ring
    have e3 : (P.field (u t)).z i = P.γ i * N t + (P.ν i - P.γ i) * X t
        - (P.δ i + P.μR i) * Z t := by
      change P.γ i * (u t).y i + P.ν i * (u t).x i - (P.δ i + P.μR i) * (u t).z i = _
      simp only [X, N, Z]; linear_combination d2
    rw [← e1, ← e2, ← e3] at h2
    have h7 : -X t ≤ M + P.x₀ i := by simp only [X]; linarith [(h5 i).1]
    have h8 := mul_le_mul_of_nonneg_left h7 hJ0
    have h9 := mul_le_mul_of_nonneg_left hJM (mul_nonneg hκ.le hJ0)
    have h10 : devSq P (u t) i = X t ^ 2 + N t ^ 2 + Z t ^ 2 := rfl
    rw [h10, ← hJ, hC]
    linarith
  · have h10 : devSq P (u t) i = X t ^ 2 + N t ^ 2 + Z t ^ 2 := rfl
    rw [h10]
    have a1 := mul_le_mul_of_nonneg_right (le_abs_self q) (sq_nonneg (N t))
    have a2 := mul_le_mul_of_nonneg_right (le_abs_self n) (sq_nonneg (Z t))
    have a3 : m * N t * Z t ≤ |m| * ((N t ^ 2 + Z t ^ 2) / 2) := by
      rw [mul_assoc]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg m)
      rw [abs_le]; constructor <;> linarith [sq_nonneg (N t + Z t), sq_nonneg (N t - Z t)]
    have a4 : η * X t * N t ≤ |η| * ((X t ^ 2 + N t ^ 2) / 2) := by
      rw [mul_assoc]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg η)
      rw [abs_le]; constructor <;> linarith [sq_nonneg (X t + N t), sq_nonneg (X t - N t)]
    have b1 := abs_nonneg q
    have b2 := abs_nonneg m
    have b3 := abs_nonneg n
    have b4 := abs_nonneg η
    have x2 := sq_nonneg (X t)
    have n2 := sq_nonneg (N t)
    have z2 := sq_nonneg (Z t)
    linarith [mul_nonneg b1 x2, mul_nonneg b1 n2, mul_nonneg b1 z2, mul_nonneg b2 x2,
      mul_nonneg b2 n2, mul_nonneg b2 z2, mul_nonneg b3 x2, mul_nonneg b3 n2, mul_nonneg b3 z2,
      mul_nonneg b4 x2, mul_nonneg b4 n2, mul_nonneg b4 z2]

omit [Fintype ι] in
/-- If all cities approach the disease-free state, so does the solution. -/
theorem tendsto_of_devSq (h : ∀ i, Tendsto (fun t => devSq P (u t) i) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 P.diseaseFree) := by
  have key : ∀ (i : ι) (f : ℝ → ℝ), (∀ t, f t ^ 2 ≤ devSq P (u t) i) → Tendsto f atTop (𝓝 0) :=
    fun i f hf => by
      have h1 : Tendsto (fun t => f t ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun t => sq_nonneg _) hf (h i)
      have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
      rw [Real.sqrt_zero] at h2
      refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h2.congr fun t => ?_)
      simp only [Function.comp_apply, Real.sqrt_sq_eq_abs]
  have hx : ∀ i, Tendsto (fun t => (u t).x i - P.x₀ i) atTop (𝓝 0) := fun i =>
    key i _ fun t => by
      unfold devSq
      linarith [sq_nonneg ((u t).x i - P.x₀ i + (u t).y i),
        sq_nonneg ((u t).z i - P.diseaseFree.z i)]
  have hn : ∀ i, Tendsto (fun t => (u t).x i - P.x₀ i + (u t).y i) atTop (𝓝 0) := fun i =>
    key i _ fun t => by
      unfold devSq
      linarith [sq_nonneg ((u t).x i - P.x₀ i), sq_nonneg ((u t).z i - P.diseaseFree.z i)]
  have hz : ∀ i, Tendsto (fun t => (u t).z i - P.diseaseFree.z i) atTop (𝓝 0) := fun i =>
    key i _ fun t => by
      unfold devSq
      linarith [sq_nonneg ((u t).x i - P.x₀ i + (u t).y i), sq_nonneg ((u t).x i - P.x₀ i)]
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_)
    (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_) (tendsto_pi_nhds.2 fun i => ?_))
  · have h1 : Tendsto (fun t => (u t).x i) atTop (𝓝 (P.x₀ i)) := by
      simpa using (hx i).add_const (P.x₀ i)
    exact h1
  · have h1 : Tendsto (fun t => (u t).y i) atTop (𝓝 0) := by simpa using (hn i).sub (hx i)
    exact h1
  · have h1 : Tendsto (fun t => (u t).z i) atTop (𝓝 (P.diseaseFree.z i)) := by
      simpa using (hz i).add_const (P.diseaseFree.z i)
    exact h1

/-- **The infection of a city has no finite total** if `1 < R0`. -/
theorem not_finiteTotal [DecidableEq ι] (hP : Valid P) (hR : 1 < P.R0) (hu : Solves P.field u)
    (h0 : u 0 ∈ P.admissible) (hpos : u 0 ∈ Inner ι) (i : ι) :
    ¬ FiniteTotal fun t => (u t).y i := fun h => by
  have hall : ∀ j, FiniteTotal fun t => (u t).y j := fun j => by
    let _ := Matrix.toQuiver P.W
    obtain ⟨p, -⟩ := hP.irreducible.connected i j
    have h1 : ∀ {b : ι} (_ : Quiver.Path i b), FiniteTotal fun t => (u t).y b := by
      intro b p
      induction p with
      | nil => exact h
      | cons _ a ih =>
        exact finiteTotal_neighbour hP hu h0 hpos a.down (finiteTotal_newInfections hP hu h0 ih)
    exact h1 p
  have hlim := tendsto_of_devSq fun j =>
    tendsto_devSq hP hu h0 (finiteTotal_newInfections hP hu h0 (hall j))
  obtain ⟨ε, hε, hesc⟩ := exists_escape hP hR
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hlim ε hε
  have hT0 : 0 ≤ max T 0 := le_max_right _ _
  have h1 : u (max T 0 + 0) ∈ infected ι := by
    rw [add_zero]
    rcases hT0.eq_or_lt with h2 | h2
    · rw [← h2]; exact ⟨i, (hpos i).2.1.ne'⟩
    · exact ⟨i, (inner_of_infected hP hu h0 ⟨i, (hpos i).2.1.ne'⟩ h2 i).2.1.ne'⟩
  obtain ⟨t, ht, h2⟩ := hesc _ (solves_shift hu hT0)
    (by rw [add_zero]; exact stays_admissible hP hu h0 hT0) h1
  exact (hT (max T 0 + t) (by linarith [le_max_left T 0])).not_ge h2

end SIRS.Unified.Unordered
