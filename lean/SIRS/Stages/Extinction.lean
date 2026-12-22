module

public import SIRS.Stages.Cascade
public import SIRS.Stages.LyapunovV

@[expose] public section

/-!
# Any number of stages: `R0 ≤ 1`, and starts without infection

The linear function `L = ∑ j, ∑ q, value j q * I j q` is the expected number of infections that all
the infected will still cause, where an infection in city `i` counts `a i`. If `R0 ≤ 1`, there are
`a i > 0` such that `L' ≤ -∑ i, a i * (1 - x i) * force i`. This also covers `R0 = 1`.

By Barbalat's lemma `L'` tends to zero, hence `N i * force i` does (`N i ≤ 1 - x i` are all the
infected of city `i`), hence `N i` does, because `(N i ^ 2)' ≤ 2 * N i * force i - 2 (r i + μ i) N i ^ 2`.
-/

open Set Filter Topology

namespace SIRS.Stages

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [Fintype ι] {P : Params κ}
  {u : ℝ → State κ} {e s : State κ}

/-- A function whose derivative is not positive from `t₀` on decreases from there on. -/
theorem antitoneOn_of_deriv_le {f f' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t, t₀ ≤ t → HasDerivWithinAt f (f' t) (Ici t₀) t) (h : ∀ t, t₀ ≤ t → f' t ≤ 0) :
    AntitoneOn f (Ici t₀) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) (fun τ hτ => (hf τ hτ).continuousWithinAt)
    (fun τ hτ => (hf τ (interior_subset hτ)).mono interior_subset)
    fun τ hτ => h τ (interior_subset hτ)

/-- A nonnegative decreasing function converges. -/
theorem exists_tendsto_of_antitoneOn {f : ℝ → ℝ} {t₀ : ℝ} (hf : AntitoneOn f (Ici t₀))
    (h0 : ∀ t, t₀ ≤ t → 0 ≤ f t) : ∃ l, Tendsto f atTop (𝓝 l) := by
  have h1 : Antitone fun t => f (max t t₀) := fun a b hab =>
    hf (mem_Ici.2 (le_max_right a t₀)) (mem_Ici.2 (le_max_right b t₀)) (max_le_max_right t₀ hab)
  have h2 := tendsto_atTop_ciInf h1 ⟨0, by rintro _ ⟨t, rfl⟩; exact h0 _ (le_max_right _ _)⟩
  refine ⟨_, h2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [max_eq_left ht]

variable [∀ i, DecidableEq (κ i)]

/-- For stability it is enough to control the new infections. -/
theorem stableIn_of_newInf (hP : P.Valid) (hF : P.field e = 0)
    (h : ∀ η > 0, ∃ θ > 0, ∀ u, Solves P.field u → u 0 ∈ admissible κ → dist (u 0) e < θ →
      ∀ t, 0 ≤ t → ∀ i, |P.newInf (u t) i - P.newInf e i| < η) :
    StableIn P.field (admissible κ) e := by
  intro ε hε
  obtain ⟨η, hη, h1⟩ := close_of_newInf hP hF hε
  obtain ⟨θ, hθ, h2⟩ := h η hη
  exact ⟨min η θ, lt_min hη hθ, fun u hu h0 hd t ht => h1 u hu (hd.trans_le (min_le_left _ _))
    (h2 u hu h0 (hd.trans_le (min_le_right _ _))) t ht⟩

/-! ### The linear function `L` -/

/-- The expected number of infections that all the infected will still cause; an infection in city `i`
counts `a i`. -/
noncomputable def L (P : Params κ) (a : ι → ℝ) (s : State κ) : ℝ :=
  ∑ j, ∑ q, P.value a j q * s.I j q

theorem continuous_L (P : Params κ) (a : ι → ℝ) : Continuous (L P a) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun q _ =>
    continuous_const.mul (State.continuous_I j q)

theorem hasDerivWithinAt_L (hP : P.Valid) (a : ι → ℝ) (hu : Solves P.field u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => L P a (u τ))
      (∑ j, (∑ i, a i * P.nextGen i j) * P.newInf (u t) j - ∑ i, a i * P.force (u t) i)
      (Ici 0) t := by
  rw [← value_deriv hP]
  exact HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun q _ =>
    (State.hasDerivWithinAt_I (hu t ht) j q).const_mul _

theorem L_nonneg (hP : P.Valid) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (hs : s ∈ admissible κ) :
    0 ≤ L P a s :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (hP.value_nonneg (fun i => (ha i).le) j q) ((hs j).2.1 q)

/-- If `L = 0`, nobody infects anybody. -/
theorem force_eq_zero_of_L (hP : P.Valid) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (hs : s ∈ admissible κ)
    (h : L P a s = 0) (i : ι) : P.force s i = 0 := by
  have h0 : ∀ j, ∀ q ∈ Finset.univ, 0 ≤ P.value a j q * s.I j q := fun j q _ =>
    mul_nonneg (hP.value_nonneg (fun i => (ha i).le) j q) ((hs j).2.1 q)
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg (h0 j)).1 h j
    (Finset.mem_univ j)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (h0 j)).1 h1 q (Finset.mem_univ q)
  rcases (hP.W_nonneg i j q).eq_or_lt with h3 | h3
  · rw [← h3, zero_mul]
  · rw [(mul_eq_zero.1 h2).resolve_left (hP.value_pos ha h3).ne', mul_zero]

omit [∀ i, DecidableEq (κ i)] [Fintype ι] in
theorem diseaseFree_mem : diseaseFree κ ∈ admissible κ := fun i => by
  refine ⟨?_, fun q => le_rfl, le_rfl⟩
  have : (diseaseFree κ).x i = 1 := by simp [diseaseFree, State.x, State.N, State.I, State.z]
  rw [this]
  exact zero_le_one

omit [∀ i, DecidableEq (κ i)] in
theorem newInf_diseaseFree (P : Params κ) (i : ι) : P.newInf (diseaseFree κ) i = 0 := by
  simp [Params.newInf, diseaseFree, State.I]

omit [∀ i, DecidableEq (κ i)] in
theorem field_diseaseFree (P : Params κ) : P.field (diseaseFree κ) = 0 := by
  refine Prod.ext (funext fun i => funext fun q => ?_) (funext fun i => ?_)
  · change P.dI (diseaseFree κ) i q = 0
    rw [Params.dI, newInf_diseaseFree]
    simp [diseaseFree, State.I]
  · change P.dz (diseaseFree κ) i = 0
    simp [Params.dz, diseaseFree, State.N, State.I, State.z]

/-! ### `R0 ≤ 1` -/

/-- If `R0 ≤ 1`, there are weights `a i > 0` that no city's next generation increases. -/
theorem exists_subinvariant_weights [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ ∀ j, ∑ i, a i * P.nextGen i j ≤ a j := by
  let Q : SIRS.Params ι := ⟨P.nextGen.transpose, fun _ => 1, fun _ => 1⟩
  have hQ : Q.Valid := ⟨hP.irreducible.transpose, fun _ => one_pos, fun _ => one_pos⟩
  have h1 : Q.R0 = P.R0 := by
    have h2 : (Matrix.diagonal (fun i => (Q.γ i)⁻¹) * Q.W).map (algebraMap ℝ ℂ)
        = (P.nextGen.map (algebraMap ℝ ℂ)).transpose := by
      ext i j
      simp [Q]
    rw [SIRS.Params.R0, h2, Params.R0, Matrix.spectralRadius_transpose]
  obtain ⟨v, hv, h⟩ := exists_subinvariant_vector hQ (h1 ▸ hR)
  refine ⟨v, hv, fun j => ?_⟩
  have h2 := h j
  simp only [Q, Matrix.transpose_apply, one_mul] at h2
  simpa only [mul_comm] using h2

theorem L_deriv_le (hP : P.Valid) {a : ι → ℝ} (haK : ∀ j, ∑ i, a i * P.nextGen i j ≤ a j)
    (hs : s ∈ admissible κ) :
    ∑ j, (∑ i, a i * P.nextGen i j) * P.newInf s j - ∑ i, a i * P.force s i
      ≤ -∑ i, a i * ((1 - s.x i) * P.force s i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := mul_le_mul_of_nonneg_right (haK j) (hP.newInf_nonneg hs j)
  have h2 : P.newInf s j = s.x j * P.force s j := rfl
  rw [h2] at h1 ⊢
  linarith

/-- **Extinction if `R0 ≤ 1`**: the disease-free state is stable and attracts every admissible
solution. -/
theorem extinction_of_R0_le_one [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    StableIn P.field (admissible κ) (diseaseFree κ) ∧
      ∀ u : ℝ → State κ, Solves P.field u → u 0 ∈ admissible κ →
        Tendsto u atTop (𝓝 (diseaseFree κ)) := by
  obtain ⟨a, ha, haK⟩ := exists_subinvariant_weights hP hR
  have hterm : ∀ s ∈ admissible κ, ∀ i, 0 ≤ a i * ((1 - s.x i) * P.force s i) := fun s hs i =>
    mul_nonneg (ha i).le (mul_nonneg (sub_nonneg.2 (x_le_one hs i)) (hP.force_nonneg hs i))
  have hanti : ∀ u, Solves P.field u → u 0 ∈ admissible κ →
      AntitoneOn (fun t => L P a (u t)) (Ici 0) := fun u hu h0 =>
    antitoneOn_of_deriv_le (fun t ht => hasDerivWithinAt_L hP a hu ht) fun t ht =>
      (L_deriv_le hP haK (stays_admissible hP hu h0 ht)).trans
        (neg_nonpos.2 (Finset.sum_nonneg fun i _ => hterm _ (stays_admissible hP hu h0 ht) i))
  refine ⟨stableIn_of_newInf hP (field_diseaseFree P) fun η hη => ?_, fun u hu h0 => ?_⟩
  · have h1 : ∀ i, ∃ θ > 0, ∀ s ∈ admissible κ, |L P a s| < θ → |P.newInf s i - 0| < η := fun i =>
      tendsto_of_tendsto_zero isCompact_admissible (P.continuous_newInf i).continuousOn
        (continuous_L P a).continuousOn
        (fun s hs h => mul_eq_zero_of_right (s.x i) (force_eq_zero_of_L hP ha hs h i)) hη
    choose θ hθ h1 using h1
    have h2 : ∀ᶠ s in 𝓝 (diseaseFree κ), ∀ i, L P a s < θ i := eventually_all.2 fun i => by
      refine ((continuous_L P a).tendsto _).eventually_lt_const ?_
      simpa [L, diseaseFree, State.I] using hθ i
    obtain ⟨θ', hθ', h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨θ', hθ', fun u hu h0 hd t ht i => ?_⟩
    have hs := stays_admissible hP hu h0 ht
    rw [newInf_diseaseFree]
    refine h1 i _ hs ?_
    rw [abs_of_nonneg (L_nonneg hP ha hs)]
    exact (hanti u hu h0 self_mem_Ici ht ht).trans_lt (h3 hd i)
  · have hadm : ∀ t, 0 ≤ t → u t ∈ admissible κ := fun t ht => stays_admissible hP hu h0 ht
    obtain ⟨l, hl⟩ := exists_tendsto_of_antitoneOn (hanti u hu h0) fun t ht =>
      L_nonneg hP ha (hadm t ht)
    -- the derivative of `L` tends to zero
    have h1 := tendsto_deriv_zero P.contDiff_field.continuous hu isCompact_admissible le_rfl hadm
      (g := L P a)
      (d := fun s => ∑ j, (∑ i, a i * P.nextGen i j) * P.newInf s j - ∑ i, a i * P.force s i)
      (((continuous_finsetSum _ fun j _ => continuous_const.mul (P.continuous_newInf j)).sub
        (continuous_finsetSum _ fun i _ => continuous_const.mul
          (P.continuous_force i))).continuousOn)
      (fun t ht => hasDerivWithinAt_L hP a hu ht) hl
    -- so the infected and the infection pressure do not meet any more
    have h2 : ∀ i, Tendsto (fun t => (u t).N i * P.force (u t) i) atTop (𝓝 0) := fun i => by
      have h3 := (h1.neg.const_mul (a i)⁻¹)
      rw [neg_zero, mul_zero] at h3
      refine squeeze_zero' ?_ ?_ h3
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact mul_nonneg (N_nonneg (hadm t ht) i) (hP.force_nonneg (hadm t ht) i)
      · filter_upwards [eventually_ge_atTop 0] with t ht
        have hs := hadm t ht
        have h4 := L_deriv_le hP haK hs
        have h5 := Finset.single_le_sum (fun i _ => hterm _ hs i) (Finset.mem_univ i)
        have h6 : (u t).N i * P.force (u t) i ≤ (1 - (u t).x i) * P.force (u t) i :=
          mul_le_mul_of_nonneg_right (by linarith [(u t).x_add_N_add_z i, (hs i).2.2])
            (hP.force_nonneg hs i)
        refine h6.trans ?_
        rw [← div_eq_inv_mul, le_div_iff₀' (ha i)]
        linarith
    -- so the infected die out
    have h3 : ∀ i, Tendsto (fun t => (u t).N i) atTop (𝓝 0) := fun i => by
      refine tendsto_of_sq ?_
      simp only [sub_zero]
      refine tendsto_zero_of_deriv_le (c := 2 * (P.r i + P.μ i))
        (g := fun t => 2 * ((u t).N i * P.force (u t) i)) (mul_pos two_pos (hP.rμ_pos i))
        (f' := fun t => 2 * (u t).N i * ∑ q, P.dI (u t) i q)
        (fun t ht => ((State.hasDerivWithinAt_N (hu t ht) i).pow 2).congr_deriv ?_)
        (fun t _ => sq_nonneg _) (fun t ht => ?_) (by simpa using (h2 i).const_mul 2)
      · change _ = 2 * (u t).N i * ∑ q, (P.field (u t)).I i q
        push_cast
        ring
      · have hs := hadm t ht
        rw [P.sum_dI _ (hP.b_sum i), Params.newInf]
        change 2 * (u t).N i * ((u t).x i * P.force (u t) i - _) ≤ _
        have h4 := mul_nonneg (N_nonneg hs i) (hP.force_nonneg hs i)
        have h5 := mul_le_mul_of_nonneg_right (x_le_one hs i) h4
        linarith
    -- and nobody gets infected
    refine tendsto_of_newInf hP (field_diseaseFree P) hu fun i => ?_
    rw [newInf_diseaseFree]
    have h4 : Tendsto (fun t => ∑ j, ∑ q, P.W i j q * (u t).N j) atTop (𝓝 0) := by
      have : (0 : ℝ) = ∑ j, ∑ q : κ j, P.W i j q * 0 := by simp
      rw [this]
      exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun q _ => (h3 j).const_mul _
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact hP.newInf_nonneg (hadm t ht) i
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have hs := hadm t ht
      refine (mul_le_of_le_one_left (hP.force_nonneg hs i) (x_le_one hs i)).trans ?_
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_left (I_le_N hs j q) (hP.W_nonneg i j q)

/-- **Without infection at time `0`**, that is, if nobody can infect others now or later, every
solution converges to the disease-free state, also if `1 < R0`. -/
theorem tendsto_of_not_infected (hP : P.Valid) (hu : Solves P.field u) (h0 : u 0 ∈ admissible κ)
    (hI : u 0 ∉ P.infected) : Tendsto u atTop (𝓝 (diseaseFree κ)) := by
  let a : ι → ℝ := fun _ => 1
  have ha : ∀ i, 0 < a i := fun _ => one_pos
  have hL0 : L P a (u 0) = 0 := Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => by
    by_cases hq : (u 0).I j q = 0
    · rw [hq, mul_zero]
    · have h1 : ∀ i, P.offspring i j q = 0 := fun i => by
        by_contra h
        exact hI ⟨j, q, hq, i, h⟩
      simp [Params.value, h1]
  -- `L' ≤ C * L`
  let k : ι → ℝ := fun j => ∑ i, a i * P.nextGen i j
  have hk : ∀ j, 0 ≤ k j := fun j => Finset.sum_nonneg fun i _ =>
    mul_nonneg (ha i).le (hP.irreducible.nonneg i j)
  let R : ℝ := ∑ j, ∑ q, P.outRate j q
  have hR : ∀ j q, P.outRate j q ≤ R := fun j q =>
    (Finset.single_le_sum (f := P.outRate j) (fun q _ => (hP.outRate_pos j q).le)
      (Finset.mem_univ q)).trans (Finset.single_le_sum (f := fun j => ∑ q, P.outRate j q)
        (fun j _ => Finset.sum_nonneg fun q _ => (hP.outRate_pos j q).le) (Finset.mem_univ j))
  have hK0 : 0 ≤ ∑ j, k j := Finset.sum_nonneg fun j _ => hk j
  have hbound : ∀ s ∈ admissible κ,
      ∑ j, k j * P.newInf s j - ∑ i, a i * P.force s i ≤ (∑ j, k j) * R * L P a s := by
    intro s hs
    have hf := fun i => hP.force_nonneg hs i
    have h1 : ∑ i, a i * P.force s i ≤ R * L P a s := by
      rw [← sum_force, L, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ ((hs j).2.1 q)
      have h2 := hP.outRate_mul_value a j q
      have h3 : 0 ≤ ∑ p, P.T j q p * P.value a j p := Finset.sum_nonneg fun p _ =>
        mul_nonneg (hP.T_nonneg j q p) (hP.value_nonneg (fun i => (ha i).le) j p)
      have h4 := mul_le_mul_of_nonneg_right (hR j q) (hP.value_nonneg (fun i => (ha i).le) j q)
      linarith
    have h2 : ∑ j, k j * P.newInf s j ≤ (∑ j, k j) * ∑ i, a i * P.force s i := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hk j)
      refine (mul_le_of_le_one_left (hf j) (x_le_one hs j)).trans ?_
      have := Finset.single_le_sum (f := fun i => a i * P.force s i)
        (fun i _ => mul_nonneg (ha i).le (hf i)) (Finset.mem_univ j)
      simpa [a] using this
    have h3 : 0 ≤ ∑ i, a i * P.force s i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (hf i)
    have h4 := mul_le_mul_of_nonneg_left h1 hK0
    linarith
  have hL : ∀ t, 0 ≤ t → L P a (u t) = 0 := fun t ht => by
    have hs := stays_admissible hP hu h0 ht
    have h1 := le_exp_of_deriv_le (c := -((∑ j, k j) * R)) (a := 0)
      (fun t ht => hasDerivWithinAt_L hP a hu ht)
      (fun t ht => (hbound _ (stays_admissible hP hu h0 ht)).trans (by simp)) ht
    rw [hL0] at h1
    exact le_antisymm (by simpa using h1) (L_nonneg hP ha hs)
  refine tendsto_of_newInf hP (field_diseaseFree P) hu fun i => ?_
  rw [newInf_diseaseFree]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := force_eq_zero_of_L hP ha (stays_admissible hP hu h0 ht) (hL t ht) i
  exact (mul_eq_zero_of_right _ this).symm

end SIRS.Stages
