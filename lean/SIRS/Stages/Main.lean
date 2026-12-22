import SIRS.Global.Weights
import SIRS.Stages.Cascade
import SIRS.Stages.LyapunovV

/-!
# The threshold theorem for any number of stages

`Stages.thresholdTheorem`: a proof of `Stages.ThresholdTheorem` as stated in
`SIRS/Stages/Statement.lean`. `Stages.exists_lyapunov_function`: the function `V` written out.

*If `1 < R0`*: `V` decreases (`Vdot_le`), but `V' = 0` is possible away from the equilibrium, and `V`
does not see the stages from which nobody gets infected any more. So the proof has more steps than for
one stage. `V'` tends to zero (Barbalat's lemma), hence `x i` and `z i` converge to their values at the
equilibrium; then `x i'` tends to zero (again by Barbalat's lemma), hence the new infections converge;
and everything follows the new infections (`tendsto_of_newInf`).

*If `R0 ≤ 1`*: the same with the linear function `L = ∑ j, ∑ q, value j q * I j q`, the expected number
of infections that all the infected will still cause, weighted by city. It decreases at least at the
rate `∑ i, a i * (1 - x i) * force i`. This also covers `R0 = 1`.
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

/-! ### `1 < R0` -/

/-- The weights `c i` of `V`. -/
theorem exists_weights (hP : P.Valid) (hF : P.field e = 0) (hne : Nonempty ι)
    (hx : ∀ i, 0 < e.x i) (hJ : ∀ i, 0 < P.newInf e i) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ j, ∑ i, c i * e.x i * P.nextGen i j = c j := by
  obtain ⟨c, hc0, hc⟩ := exists_balancing_weights
    (A := fun i j => e.x i * P.nextGen i j * P.newInf e j) hP.irreducible
    (fun i j => mul_nonneg (mul_nonneg (hx i).le (hP.irreducible.nonneg i j)) (hJ j).le)
    fun i j h => mul_pos (mul_pos (hx i) h) (hJ j)
  refine ⟨c, hc0, fun j => ?_⟩
  have h1 : ∑ k, e.x j * P.nextGen j k * P.newInf e k = P.newInf e j := by
    change _ = e.x j * ∑ k, ∑ q, P.W j k q * e.I k q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Params.nextGen_eq, mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => by rw [hP.I_eq hF]; ring)
  have h2 := hc j
  rw [← Finset.mul_sum, h1] at h2
  refine mul_right_cancel₀ (hJ j).ne' (Eq.trans ?_ h2.symm)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The part of `good e` that `V` controls: a stage with weight zero does not occur in `V`. -/
def region (P : Params κ) (c : ι → ℝ) (e : State κ) : Set (State κ) :=
  {s | s ∈ admissible κ ∧ (∀ i, 0 < s.x i ∧ 0 < s.z i) ∧
    ∀ i q, 0 < e.I i q → 0 < P.value (fun i => c i * e.x i) i q → 0 < s.I i q}

theorem good_subset (P : Params κ) (c : ι → ℝ) (e : State κ) : good e ⊆ region P c e :=
  fun _ hs => ⟨hs.1, hs.2.1, fun i q h _ => hs.2.2 i q h⟩

theorem continuousOn_goh {S : Set (State κ)} {f : State κ → ℝ} (hf : Continuous f) {a : ℝ}
    (h : ∀ s ∈ S, 0 < a → 0 < f s) (ha : 0 ≤ a) : ContinuousOn (fun s => goh a (f s)) S := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa only [goh_zero] using hf.continuousOn
  · exact (hf.continuousOn.sub continuousOn_const).sub (continuousOn_const.mul
      ((hf.continuousOn.div_const _).log fun s hs => (div_pos (h s hs ha) ha).ne'))

theorem continuousOn_ratio {S : Set (State κ)} {f g : State κ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {a : ℝ} (h : ∀ s ∈ S, 0 < a → 0 < f s) (ha : 0 ≤ a) :
    ContinuousOn (fun s => (1 - a / f s) * g s) S := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hg.continuousOn
  · exact (continuousOn_const.sub (continuousOn_const.div hf.continuousOn fun s hs =>
      (h s hs ha).ne')).mul hg.continuousOn

section Endemic

variable {c : ι → ℝ}

theorem weightN_pos (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ good e) (i : ι) :
    0 < P.δ i * e.N i / (P.δ i + P.μ i) := by
  have h1 := (equilibrium_eqs hP hF i).2
  have h2 : 0 < e.N i := pos_of_mul_pos_right
    (h1 ▸ mul_pos (hP.δμ_pos i) (he.2.1 i).2) (hP.r_pos i).le
  exact div_pos (mul_pos (hP.δ_pos i) h2) (hP.δμ_pos i)

theorem continuousOn_V (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (he : e ∈ good e) :
    ContinuousOn (V P c e) (region P c e) := by
  refine (continuousOn_finsetSum _ fun i _ => ?_).add
    (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun q _ => ?_)
  · exact (continuousOn_const.mul (continuousOn_goh (State.continuous_x i)
      (fun s hs _ => (hs.2.1 i).1) (he.1 i).1)).add (continuousOn_const.mul
        (continuousOn_goh (State.continuous_z i) (fun s hs _ => (hs.2.1 i).2) (he.1 i).2.2))
  · rcases (hP.value_nonneg (fun i => (mul_pos (hc0 i) (he.2.1 i).1).le) j q).eq_or_lt with h | h
    · simp only [← h, zero_mul]
      exact continuousOn_const
    · exact continuousOn_const.mul (continuousOn_goh (State.continuous_I j q)
        (fun s hs h' => hs.2.2 j q h' h) ((he.1 j).2.1 q))

theorem continuousOn_Vdot (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (he : e ∈ good e) :
    ContinuousOn (Vdot P c e) (region P c e) := by
  have hI : ∀ i q, Continuous fun s => P.dI s i q := fun i q =>
    (State.continuous_I i q).comp P.contDiff_field.continuous
  have hz : ∀ i, Continuous fun s => P.dz s i := fun i =>
    (State.continuous_z i).comp P.contDiff_field.continuous
  refine (continuousOn_finsetSum _ fun i _ => ?_).add
    (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun q _ => ?_)
  · exact (continuousOn_const.mul (continuousOn_ratio (State.continuous_x i)
      ((continuous_finsetSum _ fun q _ => hI i q).add (hz i)).neg
      (fun s hs _ => (hs.2.1 i).1) (he.1 i).1)).add (continuousOn_const.mul
        (continuousOn_ratio (State.continuous_z i) (hz i) (fun s hs _ => (hs.2.1 i).2)
          (he.1 i).2.2))
  · rcases (hP.value_nonneg (fun i => (mul_pos (hc0 i) (he.2.1 i).1).le) j q).eq_or_lt with h | h
    · simp only [← h, zero_mul]
      exact continuousOn_const
    · exact continuousOn_const.mul (continuousOn_ratio (State.continuous_I j q) (hI j q)
        (fun s hs h' => hs.2.2 j q h' h) ((he.1 j).2.1 q))

/-- `V' ` is the derivative of `V` along solutions. -/
theorem hasDerivWithinAt_V (P : Params κ) (c : ι → ℝ) (he : e ∈ good e) (hu : Solves P.field u)
    {t : ℝ} (ht : 0 ≤ t) (hs : u t ∈ good e) :
    HasDerivWithinAt (fun τ => V P c e (u τ)) (Vdot P c e (u t)) (Ici 0) t := by
  refine (HasDerivWithinAt.fun_sum fun i _ => ?_).add
    (HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun q _ => ?_)
  · exact ((hasDerivWithinAt_goh (State.hasDerivWithinAt_x (hu t ht) i)
      fun _ => (hs.2.1 i).1.ne').const_mul _).add
      ((hasDerivWithinAt_goh (State.hasDerivWithinAt_z (hu t ht) i)
        fun _ => (hs.2.1 i).2.ne').const_mul _)
  · exact (hasDerivWithinAt_goh (State.hasDerivWithinAt_I (hu t ht) j q)
      fun h => (hs.2.2 j q (((he.1 j).2.1 q).lt_of_ne' h)).ne').const_mul _

/-- The single terms of `V`. -/
theorem V_terms (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (hF : P.field e = 0) (he : e ∈ good e)
    (hs : s ∈ region P c e) : 0 ≤ V P c e s ∧ (∀ i, c i * goh (e.x i) (s.x i) ≤ V P c e s) ∧
      (∀ i, c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i) ≤ V P c e s) ∧
      ∀ j q, 0 ≤ P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q) ∧
        P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q) ≤ V P c e s := by
  have h1 : ∀ i, 0 ≤ c i * goh (e.x i) (s.x i) := fun i => mul_nonneg (hc0 i).le
    (goh_nonneg' (he.1 i).1 (hs.1 i).1 fun _ => (hs.2.1 i).1)
  have h2 : ∀ i, 0 ≤ c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i) := fun i =>
    mul_nonneg (mul_pos (hc0 i) (weightN_pos hP hF he i)).le
      (goh_nonneg' (he.1 i).2.2 (hs.1 i).2.2 fun _ => (hs.2.1 i).2)
  have h3 : ∀ j q, 0 ≤ P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q) := fun j q => by
    rcases (hP.value_nonneg (fun i => (mul_pos (hc0 i) (he.2.1 i).1).le) j q).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonneg h.le
        (goh_nonneg' ((he.1 j).2.1 q) ((hs.1 j).2.1 q) fun h' => hs.2.2 j q h' h)
  have h4 : 0 ≤ ∑ i, (c i * goh (e.x i) (s.x i)
      + c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (h1 i) (h2 i)
  have h5 : 0 ≤ ∑ j, ∑ q, P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun q _ => h3 j q
  have h6 : ∀ i, c i * goh (e.x i) (s.x i)
      + c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i) ≤ V P c e s := fun i =>
    (Finset.single_le_sum (f := fun i => c i * goh (e.x i) (s.x i)
      + c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i))
      (fun i _ => add_nonneg (h1 i) (h2 i)) (Finset.mem_univ i)).trans (le_add_of_nonneg_right h5)
  refine ⟨add_nonneg h4 h5, fun i => by linarith [h2 i, h6 i], fun i => by linarith [h1 i, h6 i],
    fun j q => ⟨h3 j q, ?_⟩⟩
  exact ((Finset.single_le_sum (fun q _ => h3 j q) (Finset.mem_univ q)).trans
    (Finset.single_le_sum
      (f := fun j => ∑ q, P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q))
      (fun j _ => Finset.sum_nonneg fun q _ => h3 j q) (Finset.mem_univ j))).trans
    (le_add_of_nonneg_left h4)

/-- If `V = 0`, then the new infections are those of the equilibrium. -/
theorem newInf_eq_of_V (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (hF : P.field e = 0) (he : e ∈ good e)
    (hs : s ∈ region P c e) (h : V P c e s = 0) (i : ι) : P.newInf s i = P.newInf e i := by
  obtain ⟨-, h1, -, h3⟩ := V_terms hP hc0 hF he hs
  rw [h] at h1 h3
  have hx : s.x i = e.x i := goh_eq_zero (he.1 i).1 (fun _ => (hs.2.1 i).1)
    (le_antisymm (nonpos_of_mul_nonpos_right (h1 i) (hc0 i))
      (goh_nonneg' (he.1 i).1 (hs.1 i).1 fun _ => (hs.2.1 i).1))
  rw [Params.newInf, Params.newInf, hx]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_)
  rcases (hP.W_nonneg i j q).eq_or_lt with h4 | h4
  · rw [← h4, zero_mul, zero_mul]
  · have h5 := hP.value_pos (fun i => mul_pos (hc0 i) (he.2.1 i).1) h4
    have h6 := (mul_eq_zero.1 (le_antisymm (h3 j q).2 (h3 j q).1)).resolve_left h5.ne'
    rw [goh_eq_zero ((he.1 j).2.1 q) (fun h' => hs.2.2 j q h' h5) h6]

/-- The sets `V ≤ C` keep away from the boundary. -/
theorem exists_compact_sublevel (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (hF : P.field e = 0)
    (he : e ∈ good e) (C : ℝ) : ∃ K ⊆ region P c e, IsCompact K ∧
      ∀ s ∈ region P c e, V P c e s ≤ C → s ∈ K := by
  let low : ℝ → ℝ → ℝ := fun w a => a * Real.exp (-(C / w / a + 1))
  have hlow : ∀ {w a r : ℝ}, 0 < w → 0 < a → 0 < r → w * goh a r ≤ C → low w a ≤ r :=
    fun hw ha hr h => goh_lower ha hr ((le_div_iff₀' hw).2 h)
  have hlow0 : ∀ {w a : ℝ}, 0 < a → 0 < low w a := fun ha => mul_pos ha (Real.exp_pos _)
  let val := P.value fun i => c i * e.x i
  let K : Set (State κ) := admissible κ ∩
    ((⋂ i, {s | low (c i) (e.x i) ≤ s.x i})
      ∩ ((⋂ i, {s | low (c i * (P.δ i * e.N i / (P.δ i + P.μ i))) (e.z i) ≤ s.z i})
        ∩ ⋂ j, ⋂ q, {s | 0 < e.I j q → 0 < val j q → low (val j q) (e.I j q) ≤ s.I j q}))
  have hK : ∀ s, s ∈ K ↔ s ∈ admissible κ ∧ (∀ i, low (c i) (e.x i) ≤ s.x i) ∧
      (∀ i, low (c i * (P.δ i * e.N i / (P.δ i + P.μ i))) (e.z i) ≤ s.z i) ∧
      ∀ j q, 0 < e.I j q → 0 < val j q → low (val j q) (e.I j q) ≤ s.I j q := fun s => by
    simp only [K, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  refine ⟨K, fun s hs => ?_, ?_, fun s hs h => (hK s).2 ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := (hK s).1 hs
    exact ⟨h1, fun i => ⟨(hlow0 (he.2.1 i).1).trans_le (h2 i), (hlow0 (he.2.1 i).2).trans_le (h3 i)⟩,
      fun j q h h' => (hlow0 h).trans_le (h4 j q h h')⟩
  · refine isCompact_admissible.inter_right
      ((isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_x i)).inter
        ((isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_z i)).inter
          (isClosed_iInter fun j => isClosed_iInter fun q => ?_)))
    by_cases h1 : 0 < e.I j q
    · by_cases h2 : 0 < val j q
      · simpa only [h1, h2, true_imp_iff] using
          isClosed_le continuous_const (State.continuous_I j q)
      · simp [h2]
    · simp [h1]
  · obtain ⟨-, h1, h2, h3⟩ := V_terms hP hc0 hF he hs
    exact ⟨hs.1, fun i => hlow (hc0 i) (he.2.1 i).1 (hs.2.1 i).1 ((h1 i).trans h),
      fun i => hlow (mul_pos (hc0 i) (weightN_pos hP hF he i)) (he.2.1 i).2 (hs.2.1 i).2
        ((h2 i).trans h),
      fun j q h4 h5 => hlow h5 h4 (hs.2.2 j q h4 h5) ((h3 j q).2.trans h)⟩

end Endemic

/-- With infection at time `0`, all states for `t > 0` are in `good e`. -/
theorem good_of_infected (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ admissible κ)
    (hu : Solves P.field u) (h0 : u 0 ∈ admissible κ) (hI : u 0 ∈ P.infected) {t : ℝ}
    (ht : 0 < t) : u t ∈ good e := by
  refine ⟨stays_admissible hP hu h0 ht.le, fun i => ?_, fun i q hq => ?_⟩
  · obtain ⟨h1, h2, -⟩ := pos_of_infected hP hu h0 ht hI i
    exact ⟨h1, h2⟩
  · rw [hP.I_eq hF] at hq
    exact (pos_of_infected hP hu h0 ht hI i).2.2.2 q
      (pos_of_mul_pos_right hq (hP.newInf_nonneg he i))

/-- **The endemic equilibrium** is stable and attracts every admissible solution with infection. -/
theorem stable_and_tendsto (hP : P.Valid) (he : e ∈ admissible κ) (hI : e ∈ P.infected)
    (hF : P.field e = 0) : StableIn P.field (admissible κ) e ∧
      ∀ u : ℝ → State κ, Solves P.field u → u 0 ∈ admissible κ → u 0 ∈ P.infected →
        Tendsto u atTop (𝓝 e) := by
  have hpos := pos_of_equilibrium hP he hI hF
  have hg : e ∈ good e := good_of_infected hP hF he (solves_const hF) he hI one_pos
  obtain ⟨j₀, -⟩ := id hI
  obtain ⟨c, hc0, hc⟩ := exists_weights hP hF ⟨j₀⟩ (fun i => (hpos i).1) fun i => (hpos i).2.2.1
  have hloss := fun s (hs : s ∈ good e) i => loss_nonneg hP hg hs.1 hs.2.1 i
  have hsum : ∀ s ∈ good e, 0 ≤ ∑ i, c i * loss P e s i := fun s hs =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i).le (hloss s hs i).1
  have hle : ∀ s ∈ good e, Vdot P c e s ≤ -∑ i, c i * loss P e s i := fun s hs =>
    Vdot_le hP hc0 hc hF hg (fun i => (hpos i).2.2.2) hs
  have hanti : ∀ u, Solves P.field u → ∀ t₀, 0 ≤ t₀ → (∀ t, t₀ ≤ t → u t ∈ good e) →
      AntitoneOn (fun t => V P c e (u t)) (Ici t₀) := fun u hu t₀ ht₀ hin =>
    antitoneOn_of_deriv_le (fun t ht => (hasDerivWithinAt_V P c hg hu (ht₀.trans ht) (hin t ht)).mono
      (Ici_subset_Ici.2 ht₀)) fun t ht =>
        (hle _ (hin t ht)).trans (neg_nonpos.2 (hsum _ (hin t ht)))
  have hsub := good_subset P c e
  have hVe : V P c e e = 0 := by simp [V, goh_self]
  refine ⟨stableIn_of_newInf hP hF fun η hη => ?_, fun u hu h0 h1 => ?_⟩
  · -- where `V` is small, the new infections are close to those of `e`
    obtain ⟨K, hKs, hK, hKV⟩ := exists_compact_sublevel hP hc0 hF hg 1
    have h1 : ∀ i, ∃ θ > 0, ∀ s ∈ K, |V P c e s| < θ → |P.newInf s i - P.newInf e i| < η :=
      fun i => tendsto_of_tendsto_zero hK (P.continuous_newInf i).continuousOn
        ((continuousOn_V hP hc0 hg).mono hKs)
        (fun s hs h => newInf_eq_of_V hP hc0 hF hg (hKs hs) h i) hη
    choose θ hθ h1 using h1
    have h2 : ∀ᶠ s in 𝓝[region P c e] e, V P c e s < 1 ∧ ∀ i, V P c e s < θ i := by
      have h3 := (continuousOn_V hP hc0 hg) e (hsub hg)
      rw [ContinuousWithinAt, hVe] at h3
      exact (h3.eventually_lt_const one_pos).and
        (eventually_all.2 fun i => h3.eventually_lt_const (hθ i))
    -- close to `e`, all stages that are present at `e` are present
    have h4 : ∀ᶠ s in 𝓝 e, (∀ i, 0 < s.x i ∧ 0 < s.z i) ∧ ∀ i q, 0 < e.I i q → 0 < s.I i q := by
      refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => eventually_all.2 fun q => ?_)
      · exact (((State.continuous_x i).tendsto e).eventually_const_lt (hg.2.1 i).1).and
          (((State.continuous_z i).tendsto e).eventually_const_lt (hg.2.1 i).2)
      · by_cases h : 0 < e.I i q
        · filter_upwards [((State.continuous_I i q).tendsto e).eventually_const_lt h] with s hs _
          exact hs
        · exact Eventually.of_forall fun s h' => absurd h' h
    obtain ⟨θ', hθ', h5⟩ := Metric.eventually_nhds_iff.1 (h4.and (eventually_nhdsWithin_iff.1 h2))
    refine ⟨θ', hθ', fun u hu h0 hd t ht i => ?_⟩
    obtain ⟨h6, h7⟩ := h5 hd
    have h0g : u 0 ∈ good e := ⟨h0, h6⟩
    obtain ⟨h8, h9⟩ := h7 (hsub h0g)
    have hinf : u 0 ∈ P.infected := infected_of_stay hP (j := j₀) fun q hq =>
      (h6.2 j₀ q (by rw [hP.I_eq hF]; exact mul_pos (hpos j₀).2.2.1 hq)).ne'
    have hin : ∀ t, 0 ≤ t → u t ∈ good e := fun t ht => by
      rcases ht.eq_or_lt with rfl | ht
      · exact h0g
      · exact good_of_infected hP hF he hu h0 hinf ht
    have h10 := hanti u hu 0 le_rfl hin self_mem_Ici ht ht
    refine h1 i _ (hKV _ (hsub (hin t ht)) (h10.trans h8.le)) ?_
    rw [abs_of_nonneg (V_terms hP hc0 hF hg (hsub (hin t ht))).1]
    exact h10.trans_lt (h9 i)
  · have hin : ∀ t, 1 ≤ t → u t ∈ good e := fun t ht =>
      good_of_infected hP hF he hu h0 h1 (one_pos.trans_le ht)
    have h2 := hanti u hu 1 zero_le_one hin
    obtain ⟨K, hKs, hK, hKV⟩ := exists_compact_sublevel hP hc0 hF hg (V P c e (u 1))
    have huK : ∀ t, 1 ≤ t → u t ∈ K := fun t ht => hKV _ (hsub (hin t ht)) (h2 self_mem_Ici ht ht)
    obtain ⟨l, hl⟩ := exists_tendsto_of_antitoneOn h2 fun t ht =>
      (V_terms hP hc0 hF hg (hsub (hin t ht))).1
    -- the derivative of `V` tends to zero, hence the losses do
    have h3 := tendsto_deriv_zero P.contDiff_field.continuous hu hK zero_le_one huK
      (g := V P c e) ((continuousOn_Vdot hP hc0 hg).mono hKs)
      (fun t ht => (hasDerivWithinAt_V P c hg hu (zero_le_one.trans ht) (hin t ht)).mono
        (Ici_subset_Ici.2 zero_le_one)) hl
    have h4 : ∀ i, Tendsto (fun t => loss P e (u t) i) atTop (𝓝 0) := fun i => by
      have h5 := h3.neg.const_mul (c i)⁻¹
      rw [neg_zero, mul_zero] at h5
      refine squeeze_zero' ?_ ?_ h5
      · filter_upwards [eventually_ge_atTop 1] with t ht
        exact (hloss _ (hin t ht) i).1
      · filter_upwards [eventually_ge_atTop 1] with t ht
        have h6 := hle _ (hin t ht)
        have h7 := Finset.single_le_sum (f := fun i => c i * loss P e (u t) i)
          (fun i _ => mul_nonneg (hc0 i).le (hloss _ (hin t ht) i).1) (Finset.mem_univ i)
        rw [← div_eq_inv_mul, le_div_iff₀' (hc0 i)]
        linarith
    -- so `x i` and `z i` converge
    have hcont : ∀ i, ContinuousOn (fun s => loss P e s i) K := fun i => by
      have cx := (State.continuous_x (κ := κ) i).continuousOn (s := K)
      have cz := (State.continuous_z (κ := κ) i).continuousOn (s := K)
      have x0 : ∀ s ∈ K, s.x i ≠ 0 := fun s hs => ((hKs hs).2.1 i).1.ne'
      have z0 : ∀ s ∈ K, s.z i ≠ 0 := fun s hs => ((hKs hs).2.1 i).2.ne'
      have X0 := (hg.2.1 i).1.ne'
      have Z0 := (hg.2.1 i).2.ne'
      unfold loss hfun
      fun_prop (disch := intro s hs; simp [x0 s hs, z0 s hs, X0, Z0])
    have hxz : ∀ i, Tendsto (fun t => (u t).x i) atTop (𝓝 (e.x i)) ∧
        Tendsto (fun t => (u t).z i) atTop (𝓝 (e.z i)) := fun i => by
      have hzero : ∀ s ∈ K, loss P e s i = 0 → s.x i = e.x i ∧ s.z i = e.z i := fun s hs h =>
        (loss_nonneg hP hg (hKs hs).1 (hKs hs).2.1 i).2 h
      have key : ∀ f : State κ → ℝ, Continuous f → (∀ s ∈ K, loss P e s i = 0 → f s = f e) →
          Tendsto (fun t => f (u t)) atTop (𝓝 (f e)) := fun f hf h => by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨θ, hθ, h8⟩ := tendsto_of_tendsto_zero hK hf.continuousOn (hcont i) h hε
        filter_upwards [eventually_ge_atTop 1, (Metric.tendsto_nhds.1 (h4 i)) θ hθ] with t ht h9
        rw [Real.dist_eq, sub_zero] at h9
        exact h8 _ (huK t ht) h9
      exact ⟨key _ (State.continuous_x i) fun s hs h => (hzero s hs h).1,
        key _ (State.continuous_z i) fun s hs h => (hzero s hs h).2⟩
    -- so `x i'` tends to zero, and the new infections converge
    refine tendsto_of_newInf hP hF hu fun i => ?_
    have hcd : Continuous fun s => -(∑ q, P.dI s i q + P.dz s i) :=
      ((continuous_finsetSum _ fun q _ =>
        (State.continuous_I i q).comp P.contDiff_field.continuous).add
        ((State.continuous_z i).comp P.contDiff_field.continuous)).neg
    have h5 := tendsto_deriv_zero P.contDiff_field.continuous hu hK zero_le_one huK
      (g := fun s => s.x i) hcd.continuousOn
      (fun t ht => (State.hasDerivWithinAt_x (hu t (zero_le_one.trans ht)) i).mono
        (Ici_subset_Ici.2 zero_le_one)) (hxz i).1
    have h6 := (((hxz i).1.const_sub 1).const_mul (P.μ i)).add ((hxz i).2.const_mul (P.δ i))
    have h7 := h6.sub h5
    rw [sub_zero, ← (equilibrium_eqs hP hF i).1] at h7
    refine h7.congr fun t => ?_
    rw [P.dx_eq _ (hP.b_sum i)]
    ring

/-- If there is an equilibrium with infection, the disease-free state is not stable. -/
theorem not_stable_diseaseFree (hP : P.Valid) (he : e ∈ admissible κ) (hI : e ∈ P.infected)
    (hF : P.field e = 0) : ¬ StableIn P.field (admissible κ) (diseaseFree κ) := by
  have hne : e ≠ diseaseFree κ := fun h => by
    obtain ⟨j, q, hq, -⟩ := hI
    exact hq (by rw [h]; rfl)
  refine not_stableIn hne fun η hη => ?_
  -- a small multiple of `e`
  obtain ⟨a, ha0, ha⟩ := exists_between (lt_min one_pos (div_pos hη (norm_pos_iff.2 hne)))
  have ha1 : a ≤ 1 := ha.le.trans (min_le_left _ _)
  have hx : ∀ i, (a • e).x i = 1 - a + a * e.x i := fun i => by
    change 1 - ∑ q, a * e.I i q - a * e.z i = 1 - a + a * (1 - ∑ q, e.I i q - e.z i)
    rw [← Finset.mul_sum]
    ring
  have hs : a • e ∈ admissible κ := fun i => by
    refine ⟨?_, fun q => mul_nonneg ha0.le ((he i).2.1 q), mul_nonneg ha0.le (he i).2.2⟩
    rw [hx]
    exact add_nonneg (sub_nonneg.2 ha1) (mul_nonneg ha0.le (he i).1)
  have hsI : a • e ∈ P.infected := by
    obtain ⟨j, q, hq, hi⟩ := hI
    exact ⟨j, q, mul_ne_zero ha0.ne' hq, hi⟩
  obtain ⟨u, hu0, hu, -⟩ := exists_unique_solution hP hs
  refine ⟨u, hu, hu0 ▸ hs, ?_, (stable_and_tendsto hP he hI hF).2 u hu (hu0 ▸ hs) (hu0 ▸ hsI)⟩
  rw [hu0]
  change dist (a • e) 0 < η
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ha0.le]
  exact (lt_div_iff₀ (norm_pos_iff.2 hne)).1 (ha.trans_le (min_le_right _ _))

/-- **The full threshold behaviour**, for any finite set of cities, any finite sets of stages and all
valid rates. -/
theorem thresholdLaw [DecidableEq ι] (hP : P.Valid) :
    ThresholdLaw P.field (admissible κ) P.infected (diseaseFree κ) P.R0 := by
  refine ⟨fun s hs => exists_unique_solution hP hs, fun hR => ⟨fun e he hI hF => ?_,
    extinction_of_R0_le_one hP hR⟩, fun hR => ?_⟩
  · have h1 := tendsto_nhds_unique tendsto_const_nhds
      ((extinction_of_R0_le_one hP hR).2 _ (solves_const hF) he)
    obtain ⟨j, q, hq, -⟩ := hI
    exact hq (by rw [h1]; rfl)
  · obtain ⟨e, he, hI, hF⟩ := exists_equilibrium hP hR
    obtain ⟨hstab, hconv⟩ := stable_and_tendsto hP he hI hF
    exact ⟨not_stable_diseaseFree hP he hI hF,
      fun u hu h0 h1 => tendsto_of_not_infected hP hu h0 h1,
      e, he, hI, hF, fun e' he' hI' hF' => tendsto_nhds_unique tendsto_const_nhds
        (hconv _ (solves_const hF') he' hI'), hstab, hconv⟩

/-- **The threshold theorem for any number of stages of infection**, exactly as stated in
`SIRS/Stages/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ _ hP => thresholdLaw hP

end SIRS.Stages
