module

public import SIRS.ImmuneBirths.LyapunovV
public import SIRS.ImmuneBirths.WeakV
public import SIRS.FatalNetwork.Linear

@[expose] public section

/-!
# Two stages of immunity with births: the equilibrium with infection

* `stable_endemic`: the equilibrium with infection is stable. `V` keeps `y` close to `y*`, and then the
  linear equations for `z₁` and `z₂` keep these close, too.
* `tendsto_endemic`: it attracts every admissible solution with infection. Where `V' = 0` for all times,
  `x i = x* i` in every city. So `x i * ∑ j, W i j * y j` is constant, `y i` converges to `y* i`, and `z₁`
  and `z₂` follow.
* `exists_lyapunov_function`: the function `V` written out.
-/

open Set Filter Topology

namespace SIRS.ImmuneBirths

open ImmuneStages (admissible infected fractions adm_eq mem_inner)

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-- An admissible equilibrium with infection has positive fractions in every city. -/
theorem inner_of_equilibrium (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : e ∈ (fractions ι).inner :=
  inner_of_infected hP (solves_const hF) he hI one_pos

/-- The weights `c i` of `V`. -/
theorem exists_weights (hP : P.Valid) (hI : e ∈ infected ι) (he : e ∈ (fractions ι).inner) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i) := by
  have : Nonempty ι := ⟨hI.choose⟩
  have he' := mem_inner.1 he
  exact exists_balancing_weights (A := fun i j => e.x i * P.W i j * e.y j) hP.irreducible
    (fun i j => mul_nonneg (mul_nonneg (he' i).1.le (hP.W_nonneg i j)) (he' j).2.1.le)
    fun i j h => mul_pos (mul_pos (he' i).1 h) (he' j).2.1

/-- **The function `V`.** Let `e = (x*, y*, z₁*, z₂*)` be an admissible equilibrium with infection.
There are `c i > 0` such that the matrix `c i * x* i * W i j * y* j` has equal row and column sums,
and for all such `c` the function `V` written out below has the following properties on the states
with positive fractions in every city: `V ≥ 0`; the derivative `V'` of `V` along the model is `≤ 0`;
and `V' = 0` implies `x i = x* i` in every city and `y i = y* i` in every city with `δ₂ i > 0`. Every
admissible solution with infection at time `0` consists of such states for `t > 0`. An explicit formula
for `V'` is `ImmuneBirths.Vdot_eq`. -/
theorem exists_lyapunov_function (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i)) ∧
    ∀ c : ι → ℝ, (∀ i, 0 < c i) →
      (∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i)) →
      ∃ V V' : State ι → ℝ,
        (∀ s, V s = ∑ i, c i *
          ((P.γ i + P.μ i) * (e.z₁ i + e.z₂ i) / (P.γ i * (e.y i + e.z₁ i + e.z₂ i))
              * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
            + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
            + (P.γ i + P.μ i) * P.δ₂ i * e.z₁ i * e.z₂ i / (P.γ i ^ 2 * (e.z₁ i + e.z₂ i))
              * (s.z₁ i - e.z₁ i - e.z₁ i * Real.log (s.z₁ i / e.z₁ i))
            + (P.γ i + P.μ i) * P.δ₂ i * e.z₂ i / (P.γ i * P.δ₁ i)
              * (s.z₂ i - e.z₂ i - e.z₂ i * Real.log (s.z₂ i / e.z₂ i)))) ∧
        (∀ s : State ι, (∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z₁ i ∧ 0 < s.z₂ i) →
          0 ≤ V s ∧ V' s ≤ 0 ∧
            (V' s = 0 → ∀ i, s.x i = e.x i ∧ (0 < P.δ₂ i → s.y i = e.y i))) ∧
        ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ infected ι → ∀ t, 0 < t →
          (∀ i, 0 < (u t).x i ∧ 0 < (u t).y i ∧ 0 < (u t).z₁ i ∧ 0 < (u t).z₂ i) ∧
          HasDerivAt (fun τ => V (u τ)) (V' (u t)) t := by
  have hin := inner_of_equilibrium hP he hI hF
  refine ⟨exists_weights hP hI hin, fun c hc0 hc => ⟨(fractions ι).V (weight P c e) e,
    (fractions ι).Vdot P.field (weight P c e) e, V_eq P c e, fun s hs => ?_,
    fun u hu h0 hI t ht => ?_⟩⟩
  · have hs' := mem_inner.2 hs
    exact ⟨Finset.sum_nonneg fun k _ => Fractions.V_term_nonneg' (weight_nonneg hP hc0 hin) hin hs' k,
      Vdot_nonpos hP hc0 hF hc hin hs', eq_of_Vdot_eq_zero hP hc0 hF hc hin hs'⟩
  · have hut := inner_of_infected hP hu h0 hI ht
    exact ⟨mem_inner.1 hut, (Fractions.hasDerivWithinAt_V hu hin ht.le hut).hasDerivAt
      (Ici_mem_nhds ht)⟩

/-! ### Stability -/

/-- **The equilibrium with infection is stable.** -/
theorem stable_endemic (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : StableIn P.field (admissible ι) e := by
  intro ε hε
  have hin := inner_of_equilibrium hP he hI hF
  have hin' := mem_inner.1 hin
  obtain ⟨c, hc0, hc⟩ := exists_weights hP hI hin
  have hw := weight_nonneg hP hc0 hin
  have hγ := hP.γ_pos
  have hδ₁ := hP.δ₁_pos
  have hd₁ := hP.δ₁μ_pos
  have hd₂ := hP.δ₂μ_pos
  -- bounds for `z₁` and `y` that are small enough for the bound `ε / 2` for `z₂`
  let b₁ : ι → ℝ := fun i => min (ε / 2) ((P.δ₂ i + P.μ i) * (ε / 2) / P.δ₁ i)
  have hb₁ : ∀ i, 0 < b₁ i := fun i =>
    lt_min (half_pos hε) (div_pos (mul_pos (hd₂ i) (half_pos hε)) (hδ₁ i))
  let b₀ : ι → ℝ := fun i => min (ε / 2) ((P.δ₁ i + P.μ i) * b₁ i / P.γ i)
  have hb₀ : ∀ i, 0 < b₀ i := fun i =>
    lt_min (half_pos hε) (div_pos (mul_pos (hd₁ i) (hb₁ i)) (hγ i))
  have hG : (fractions ι).inner ∈ 𝓝 e := (Fractions.isOpen_inner _).mem_nhds hin
  have hV : ContinuousAt ((fractions ι).V (weight P c e) e) e :=
    (Fractions.continuousOn_V hin).continuousAt hG
  have hnear : ∀ᶠ s in 𝓝 e, s ∈ (fractions ι).inner ∧ ∀ i,
      (fractions ι).V (weight P c e) e s < c i * (b₀ i ^ 2 / 4) ∧
      |s.z₁ i - e.z₁ i| < b₁ i ∧ |s.z₂ i - e.z₂ i| < ε / 2 := by
    refine (show ∀ᶠ s in 𝓝 e, s ∈ (fractions ι).inner from hG).and
      (eventually_all.2 fun i => ?_)
    have h1 := hV.eventually_lt_const (u := c i * (b₀ i ^ 2 / 4)) (by
      rw [Fractions.V_self hin]
      exact mul_pos (hc0 i) (div_pos (pow_pos (hb₀ i) 2) four_pos))
    have h2 := ((ImmuneStages.State.continuous_z₁ i).sub (continuous_const (y := e.z₁ i))).abs.continuousAt
      (x := e) |>.eventually_lt_const (u := b₁ i) (by simpa using hb₁ i)
    have h3 := ((ImmuneStages.State.continuous_z₂ i).sub (continuous_const (y := e.z₂ i))).abs.continuousAt
      (x := e) |>.eventually_lt_const (u := ε / 2) (by simpa using hε)
    exact h1.and (h2.and h3)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨η, hη, fun u hu h0 hd t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hball hd
  obtain ⟨i₀, -⟩ := id hI
  have huin : ∀ t, 0 ≤ t → u t ∈ (fractions ι).inner := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact h1
    · exact inner_of_infected hP hu h0 ⟨i₀, (mem_inner.1 h1 i₀).2.1.ne'⟩ ht
  have hanti := Fractions.antitoneOn_V (w := weight P c e) hu hin huin
    fun s hs => Vdot_nonpos hP hc0 hF hc hin hs
  -- the infected fractions
  have hy : ∀ t, 0 ≤ t → ∀ i, |(u t).y i - e.y i| ≤ b₀ i := fun t ht i => by
    have g0 := mem_inner.1 (huin t ht) i
    have g1 := (Finset.single_le_sum (fun k _ => Fractions.V_term_nonneg' hw hin (huin t ht) k)
      (Finset.mem_univ (i, (1 : Fin 4)))).trans ((hanti self_mem_Ici ht ht).trans (h2 i).1.le)
    have g2 : (u t).y i - e.y i - e.y i * Real.log ((u t).y i / e.y i) ≤ b₀ i ^ 2 / 4 :=
      le_of_mul_le_mul_left g1 (hc0 i)
    have g3 := goh_dist (hin' i).2.1 (by linarith [e.sum_eq_one i, hin' i]) g0.2.1
      (by linarith [(u t).sum_eq_one i])
    exact abs_le_of_sq_le_sq (by linarith) (hb₀ i).le
  -- the immune fractions
  obtain ⟨-, hz⟩ := forall_and.1 (Params.field_eq_zero_iff.1 hF)
  have hz₁ : ∀ t, 0 ≤ t → ∀ i, |(u t).z₁ i - e.z₁ i| ≤ b₁ i := fun t ht i => by
    refine FatalNetwork.abs_sub_le_of_input (m := fun t => (u t).z₁ i)
      (g := fun t => P.γ i * (u t).y i) (hd₁ i) ht (h2 i).2.1.le (fun τ hτ _ => ?_)
      fun τ hτ => ImmuneStages.State.hasDerivWithinAt_z₁ (hu τ hτ) i
    rw [← (hz i).1, ← mul_sub, abs_mul, abs_of_pos (hγ i), ← le_div_iff₀' (hγ i)]
    exact (hy τ hτ.le i).trans (min_le_right _ _)
  have hz₂ : ∀ i, |(u t).z₂ i - e.z₂ i| ≤ ε / 2 := fun i => by
    refine FatalNetwork.abs_sub_le_of_input (m := fun t => (u t).z₂ i)
      (g := fun t => P.δ₁ i * (u t).z₁ i) (hd₂ i) ht (h2 i).2.2.le (fun τ hτ _ => ?_)
      fun τ hτ => ImmuneStages.State.hasDerivWithinAt_z₂ (hu τ hτ) i
    rw [← (hz i).2, ← mul_sub, abs_mul, abs_of_pos (hδ₁ i), ← le_div_iff₀' (hδ₁ i)]
    exact (hz₁ τ hτ.le i).trans (min_le_right _ _)
  have hlt : ε / 2 < ε := half_lt_self hε
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt
    ((dist_pi_lt_iff hε).2 fun i => ((hy t ht i).trans (min_le_left _ _)).trans_lt hlt)
    (max_lt ((dist_pi_lt_iff hε).2 fun i => ((hz₁ t ht i).trans (min_le_left _ _)).trans_lt hlt)
      ((dist_pi_lt_iff hε).2 fun i => (hz₂ i).trans_lt hlt))

/-! ### Convergence -/

/-- If the infected fractions converge to those of an equilibrium, so does the state. -/
theorem tendsto_of_y (hP : P.Valid) (hF : P.field e = 0) {u : ℝ → State ι} (hu : Solves P.field u)
    (hy : ∀ i, Tendsto (fun t => (u t).y i) atTop (𝓝 (e.y i))) : Tendsto u atTop (𝓝 e) := by
  obtain ⟨-, hz⟩ := forall_and.1 (Params.field_eq_zero_iff.1 hF)
  have hz₁ : ∀ i, Tendsto (fun t => (u t).z₁ i) atTop (𝓝 (e.z₁ i)) := fun i =>
    FatalNetwork.tendsto_of_input (g := fun t => P.γ i * (u t).y i) (hP.δ₁μ_pos i)
      ((hz i).1 ▸ (hy i).const_mul _)
      fun t ht => ImmuneStages.State.hasDerivWithinAt_z₁ (hu t ht) i
  have hz₂ : ∀ i, Tendsto (fun t => (u t).z₂ i) atTop (𝓝 (e.z₂ i)) := fun i =>
    FatalNetwork.tendsto_of_input (g := fun t => P.δ₁ i * (u t).z₁ i) (hP.δ₂μ_pos i)
      ((hz i).2 ▸ (hz₁ i).const_mul _)
      fun t ht => ImmuneStages.State.hasDerivWithinAt_z₂ (hu t ht) i
  exact (tendsto_pi_nhds.2 hy).prodMk_nhds
    ((tendsto_pi_nhds.2 hz₁).prodMk_nhds (tendsto_pi_nhds.2 hz₂))

/-- **The equilibrium with infection attracts** every admissible solution with infection. -/
theorem tendsto_endemic (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ infected ι)
    (hF : P.field e = 0) {u : ℝ → State ι} (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι)
    (hI' : u 0 ∈ infected ι) : Tendsto u atTop (𝓝 e) := by
  have hin := inner_of_equilibrium hP he hI hF
  obtain ⟨c, hc0, hc⟩ := exists_weights hP hI hin
  obtain ⟨i₀, -⟩ := id hI
  refine Fractions.tendsto_of_weakly_decreasing (C := fractions ι) (w := weight P c e)
    P.contDiff_field.locallyLipschitz (fun s hs => ?_) (weight_nonneg hP hc0 hin) hin
    (fun s hs => Vdot_nonpos hP hc0 hF hc hin hs) (adm_eq (ι := ι) ▸ stable_endemic hP he hI hF)
    (fun v hv hv0 hpos hzero => ?_) hu (adm_eq (ι := ι) ▸ h0)
    fun t ht => inner_of_infected hP hu h0 hI' ht
  · rw [adm_eq] at hs ⊢
    obtain ⟨z, hz0, hz, hadm, -⟩ := exists_unique_solution hP hs
    exact ⟨z, hz0, hz, hadm⟩
  -- a solution along which the derivative of `V` vanishes
  rw [adm_eq] at hv0
  have hvin : ∀ t, 0 < t → v t ∈ (fractions ι).inner := fun t ht =>
    inner_of_infected hP hv hv0 ⟨i₀, (hpos (i₀, 1) (hc0 i₀)).ne'⟩ ht
  have hxy : ∀ t, 0 < t → ∀ i, (v t).x i = e.x i ∧ (0 < P.δ₂ i → (v t).y i = e.y i) :=
    fun t ht => eq_of_Vdot_eq_zero hP hc0 hF hc hin (hvin t ht) (hzero t ht (hvin t ht))
  refine tendsto_of_y hP hF hv fun i => ?_
  rcases (hP.δ₂_nonneg i).eq_or_lt with hδ | hδ
  · -- lifelong immunity: `x i` is constant, so the number of new infections is constant
    have h1 : ∀ s : State ι, -(P.dy s i + P.dz₁ s i + P.dz₂ s i) = 0 → s.x i = e.x i →
        s.x i * ∑ j, P.W i j * s.y j = P.μ i * (1 - e.x i) := fun s hs hx => by
      rw [P.dx_eq, ← hδ, zero_mul, add_zero, sub_eq_zero] at hs
      rw [← hs, hx]
    have h2 : (P.γ i + P.μ i) * e.y i = P.μ i * (1 - e.x i) := by
      rw [← (Params.field_eq_zero_iff.1 hF i).1]
      refine h1 e ?_ rfl
      have g1 : P.dy e i = 0 := congrFun (congrArg Prod.fst hF) i
      have g2 : P.dz₁ e i = 0 := congrFun (congrArg (fun p => p.2.1) hF) i
      have g3 : P.dz₂ e i = 0 := congrFun (congrArg (fun p => p.2.2) hF) i
      rw [g1, g2, g3]; norm_num
    refine FatalNetwork.tendsto_of_input (g := fun t => (v t).x i * ∑ j, P.W i j * (v t).y j)
      (hP.γμ_pos i) ?_ fun t ht => ImmuneStages.State.hasDerivWithinAt_y (hv t ht) i
    rw [h2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    refine (h1 (v t) ?_ (hxy t ht i).1).symm
    have g1 : HasDerivAt (fun τ => (v τ).x i)
        (-(P.dy (v t) i + P.dz₁ (v t) i + P.dz₂ (v t) i)) t :=
      ((fractions ι).hasDeriv (i, 0) (hv t ht.le)).hasDerivAt (Ici_mem_nhds ht)
    refine g1.unique ((hasDerivAt_const t (e.x i)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact (hxy τ hτ i).1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact ((hxy t ht i).2 hδ).symm

end SIRS.ImmuneBirths
