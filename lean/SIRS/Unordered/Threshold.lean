module

public import SIRS.Unordered.Model

@[expose] public section

/-!
# Three facts for `1 < R0` that need no Lyapunov function

* `equilibrium_unique`: there is at most one equilibrium with infection. If `y` and `y'` are the infected
  people at two equilibria, compare them in the city where `y' i / y i` is smallest.
* `exists_escape`: a solution with infection does not stay close to the disease-free state. Near it the
  infected people grow at least as fast as a fixed multiple of `exp (κ t)`.
* `not_stable_diseaseFree`: hence the disease-free state is not stable.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

variable {ι : Type*} [Fintype ι] {P : Params ι} {e e' : State ι}

/-- The balance of one city determines the susceptible people from the infected people. -/
theorem x_of_equilibrium (hP : Valid P) (i : ι) : ∃ T, 0 < T ∧ ∀ e ∈ P.admissible, P.field e = 0 →
    e.x i = P.x₀ i - T * e.y i := by
  obtain ⟨T, hT0, hT⟩ := hP.exists_T i
  refine ⟨T, hT0, fun e he hF => ?_⟩
  obtain ⟨b1, b2⟩ := hT (e.y i) _ _ rfl rfl
  have hw := hP.waning_pos i
  have h1 : P.μS i * (1 - e.x i) - P.ν i * e.x i + P.δ i * e.z i - P.newInfections e i = 0 :=
    congrFun (congrArg Prod.fst hF) i
  have h2 : P.newInfections e i - (P.γ i + P.μI i) * e.y i = 0 :=
    congrFun (congrArg (fun s => s.2.1) hF) i
  have h3 : P.γ i * e.y i + P.ν i * e.x i - (P.δ i + P.μR i) * e.z i = 0 :=
    congrFun (congrArg (fun s => s.2.2) hF) i
  obtain ⟨x, hx⟩ : ∃ x, x = P.x₀ i - T * e.y i := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (P.γ i * e.y i + P.ν i * x) / (P.δ i + P.μR i) := ⟨_, rfl⟩
  rw [← hx] at b1 b2 ⊢
  rw [← hz] at b1 b2
  have h4 : (P.δ i + P.μR i) * z = P.γ i * e.y i + P.ν i * x := by rw [hz]; field_simp
  have hν := hP.ν_nonneg i
  have hδ := hP.δ_pos i
  by_cases h : P.μS i = 0
  · have h5 := (he i).2.2.2 h
    have h6 := b2 h
    have h7 : (e.x i - x) * (P.δ i + P.μR i + P.ν i) = 0 := by
      linear_combination h3 + h4 + (P.δ i + P.μR i) * h5 - (P.δ i + P.μR i) * h6
    have h8 : P.δ i + P.μR i + P.ν i ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 h7).resolve_right h8]
  · have hS := (hP.μS_nonneg i).lt_of_ne' h
    have hR := (hP.opened i hS).2
    have h7 : (e.x i - x) * (P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i) = 0 := by
      linear_combination -(P.δ i + P.μR i) * (h1 + h2 - b1) - P.δ i * h3 - P.δ i * h4
    have h8 : P.μS i * (P.δ i + P.μR i) + P.ν i * P.μR i ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 h7).resolve_right h8]

/-- One half of the uniqueness. -/
theorem equilibrium_le (hP : Valid P) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) (he' : e' ∈ P.admissible) (hI' : e' ∈ infected ι) (hF' : P.field e' = 0)
    (i : ι) : e.y i ≤ e'.y i := by
  have hin := inner_of_equilibrium hP he hI hF
  have hin' := inner_of_equilibrium hP he' hI' hF'
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_min fun j => e'.y j / e.y j
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = e'.y k / e.y k := ⟨_, rfl⟩
  have hy := fun j => (hin j).2.1
  have hy' := fun j => (hin' j).2.1
  have hθj : ∀ j, θ * e.y j ≤ e'.y j := fun j => (le_div_iff₀ (hy j)).1 (hθ ▸ hk j)
  have hθk : θ * e.y k = e'.y k := by rw [hθ, div_mul_cancel₀ _ (hy k).ne']
  have hθ0 : 0 < θ := hθ ▸ div_pos (hy' k) (hy k)
  rcases le_or_gt 1 θ with h1 | h1
  · exact (le_mul_of_one_le_left (hy i).le h1).trans (hθj i)
  exfalso
  obtain ⟨T, hT0, hT⟩ := x_of_equilibrium hP k
  have hx := hT e he hF
  have hx' := hT e' he' hF'
  obtain ⟨F, hFd⟩ : ∃ F, F = ∑ j, P.W k j * P.g k j (e.y j) := ⟨_, rfl⟩
  obtain ⟨F', hFd'⟩ : ∃ F', F' = ∑ j, P.W k j * P.g k j (e'.y j) := ⟨_, rfl⟩
  have h2 : e.x k * F - (P.γ k + P.μI k) * e.y k = 0 := by
    rw [hFd]; exact congrFun (congrArg (fun s => s.2.1) hF) k
  have h2' : e'.x k * F' - (P.γ k + P.μI k) * e'.y k = 0 := by
    rw [hFd']; exact congrFun (congrArg (fun s => s.2.1) hF') k
  have hFF : θ * F ≤ F' := by
    rw [hFd, hFd', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hg := hP.saturating k j
    have h3 : 0 < θ * e.y j := mul_pos hθ0 (hy j)
    have h4 : P.g k j (e.y j) / e.y j ≤ P.g k j (θ * e.y j) / (θ * e.y j) :=
      hg.ratio_decreasing h3 (hy j) (mul_le_of_le_one_left (hy j).le h1.le)
    rw [div_le_div_iff₀ (hy j) h3] at h4
    have h5 : θ * P.g k j (e.y j) ≤ P.g k j (θ * e.y j) :=
      le_of_mul_le_mul_right (by linarith) (hy j)
    have h6 := mul_le_mul_of_nonneg_left (h5.trans (hg.increasing h3.le (hy' j).le (hθj j)))
      (hP.irreducible.nonneg k j)
    linarith
  have hr := mul_pos (hP.removal_pos k) (hy k)
  have hF0 : 0 < F := pos_of_mul_pos_right (by linarith : 0 < e.x k * F) (hin k).1.le
  have h3 := mul_le_mul_of_nonneg_left hFF (hin' k).1.le
  have h4 : 0 < T * e.y k * (1 - θ) * (θ * F) := by
    have := hy k
    have := sub_pos.2 h1
    positivity
  rw [← hθk] at h2' hx'
  rw [hx'] at h3 h2'
  rw [hx] at h2
  nlinarith

/-- **There is at most one equilibrium with infection.** -/
theorem equilibrium_unique (hP : Valid P) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) (he' : e' ∈ P.admissible) (hI' : e' ∈ infected ι) (hF' : P.field e' = 0) :
    e' = e := by
  have hy : ∀ i, e'.y i = e.y i := fun i => le_antisymm (equilibrium_le hP he' hI' hF' he hI hF i)
    (equilibrium_le hP he hI hF he' hI' hF' i)
  refine State.ext fun i => ?_
  obtain ⟨T, -, hT⟩ := x_of_equilibrium hP i
  have hx : e'.x i = e.x i := by rw [hT e he hF, hT e' he' hF', hy i]
  have h3 : P.γ i * e.y i + P.ν i * e.x i - (P.δ i + P.μR i) * e.z i = 0 :=
    congrFun (congrArg (fun s => s.2.2) hF) i
  have h3' : P.γ i * e'.y i + P.ν i * e'.x i - (P.δ i + P.μR i) * e'.z i = 0 :=
    congrFun (congrArg (fun s => s.2.2) hF') i
  rw [hx, hy i] at h3'
  exact ⟨hx, hy i, mul_left_cancel₀ (hP.waning_pos i).ne' (by linarith)⟩

/-- A solution, started at a later time. -/
theorem solves_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {u : ℝ → E}
    (hu : Solves F u) {t₀ : ℝ} (h0 : 0 ≤ t₀) : Solves F fun t => u (t₀ + t) := fun t ht => by
  have h1 : HasDerivWithinAt (fun t => t₀ + t) 1 (Ici 0) t :=
    ((hasDerivAt_id t).const_add t₀).hasDerivWithinAt
  simpa [Function.comp_def] using
    (hu _ (add_nonneg h0 ht)).scomp t h1 fun x (hx : 0 ≤ x) => add_nonneg h0 hx

/-- **If `1 < R0`, every solution with infection leaves a neighbourhood of the disease-free state**, and
the neighbourhood is the same for all solutions. -/
theorem exists_escape [DecidableEq ι] (hP : Valid P) (hR : 1 < P.R0) :
    ∃ ε > 0, ∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∈ infected ι →
      ∃ t, 0 ≤ t ∧ ε ≤ dist (u t) P.diseaseFree := by
  obtain ⟨r, v, hr, hv, hv0, hrv⟩ := hP.exists_growing hR
  have hx := hP.x₀_pos
  have hrem := hP.removal_pos
  have hW := hP.irreducible.nonneg
  have hr0 : 0 < r := by linarith
  -- `θ < 1` with `1 < θ ^ 2 * r`
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 + 1 / r) / 2 := ⟨_, rfl⟩
  have hr1 : 1 / r < 1 := (div_lt_one hr0).2 hr
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by linarith
  have hθr : 1 < θ ^ 2 * r := by
    have h1 : θ ^ 2 * r = 1 + (r - 1) ^ 2 / (4 * r) := by rw [hθ]; field_simp; ring
    have h2 : 0 < (r - 1) ^ 2 / (4 * r) := div_pos (pow_pos (by linarith) 2) (by positivity)
    linarith
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ : ℝ, (∀ i, κ ≤ (θ ^ 2 * r - 1) * (P.γ i + P.μI i)) ∧ 0 < κ := by
    have h1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ i, κ ≤ (θ ^ 2 * r - 1) * (P.γ i + P.μI i) :=
      eventually_all.2 fun i => nhdsWithin_le_nhds
        (eventually_le_nhds (mul_pos (sub_pos.2 hθr) (hrem i)))
    exact (h1.and self_mem_nhdsWithin).exists
  -- near the disease-free state the infection is at least `θ ^ 2` times its linear part
  obtain ⟨ε, hε, hnear⟩ : ∃ ε > 0, ∀ s ∈ P.admissible, dist s P.diseaseFree < ε →
      ∀ i, θ ^ 2 * (P.x₀ i * ∑ j, P.W i j * s.y j) ≤ P.newInfections s i := by
    have h1 : ∀ᶠ s in 𝓝 P.diseaseFree, (∀ i, θ * P.x₀ i ≤ s.x i) ∧
        ∀ i j, 0 < s.y j → θ * s.y j ≤ P.g i j (s.y j) := by
      refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
      · refine (State.continuous_x i).continuousAt.eventually (eventually_ge_nhds ?_)
        exact mul_lt_of_lt_one_left (hx i) hθ1
      · have h2 := (hP.saturating i j).slope.eventually_const_lt hθ1
        rw [eventually_nhdsWithin_iff] at h2
        have h3 : ∀ᶠ y in 𝓝 (P.diseaseFree.y j), y ∈ Ioi (0 : ℝ) → θ < P.g i j y / y := h2
        refine ((State.continuous_y j).continuousAt.eventually h3).mono fun s hs h0 => ?_
        exact ((lt_div_iff₀ h0).1 (hs h0)).le
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε, hε, fun s hs hd i => ?_⟩
    obtain ⟨h3, h4⟩ := h2 hd
    have h5 : θ * ∑ j, P.W i j * s.y j ≤ ∑ j, P.W i j * P.g i j (s.y j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rcases (hs j).2.1.eq_or_lt with h0 | h0
      · rw [← h0, (hP.saturating i j).zero, mul_zero, mul_zero]
      · linarith [mul_le_mul_of_nonneg_left (h4 i j h0) (hW i j)]
    have h6 : 0 ≤ ∑ j, P.W i j * s.y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (hs j).2.1
    refine le_trans (le_of_eq ?_) (mul_le_mul (h3 i) h5 (mul_nonneg hθ0.le h6) (hs i).1)
    ring
  refine ⟨ε, hε, fun w hw hw0 hwI => ?_⟩
  by_contra! hclose
  -- at time `1` the infection is everywhere, so it is at least a small multiple `η` of `v`
  obtain ⟨u, hud⟩ : ∃ u : ℝ → State ι, u = fun t => w (1 + t) := ⟨_, rfl⟩
  have hu : Solves P.field u := hud ▸ solves_shift hw zero_le_one
  have hadm : ∀ t, 0 ≤ t → u t ∈ P.admissible := fun t ht => by
    rw [hud]; exact stays_admissible hP hw hw0 (by linarith)
  replace hclose : ∀ t, 0 ≤ t → dist (u t) P.diseaseFree < ε := fun t ht => by
    rw [hud]; exact hclose _ (by linarith)
  have hin : ∀ i, 0 < (u 0).y i := fun i => by
    rw [hud]; exact (inner_of_infected hP hw hw0 hwI (by norm_num : (0 : ℝ) < 1 + 0) i).2.1
  obtain ⟨η, hη1, hη⟩ : ∃ η, (∀ i, η * v i ≤ (u 0).y i) ∧ 0 < η := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, η * v i ≤ (u 0).y i := by
      refine eventually_all.2 fun i => nhdsWithin_le_nhds ?_
      have h3 : Tendsto (fun η : ℝ => η * v i) (𝓝 0) (𝓝 0) := by
        have : Continuous fun η : ℝ => η * v i := by fun_prop
        simpa using this.tendsto 0
      exact h3.eventually_le_const (hin i)
    exact (h1.and self_mem_nhdsWithin).exists
  -- the infected people stay above `η * exp (κ t) * v`
  have hgrow : ∀ i t, 0 ≤ t → 0 ≤ (u t).y i - η * Real.exp (κ * t) * v i := by
    intro i t ht
    obtain ⟨C, hC, hCb⟩ : ∃ C, 0 ≤ C ∧ ∀ i j, θ ^ 2 * (P.x₀ i * P.W i j) ≤ C := by
      have h1 : ∀ i j, 0 ≤ θ ^ 2 * (P.x₀ i * P.W i j) := fun i j =>
        mul_nonneg (sq_nonneg θ) (mul_nonneg (hx i).le (hW i j))
      refine ⟨∑ i, ∑ j, θ ^ 2 * (P.x₀ i * P.W i j),
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h1 i j, fun i j => ?_⟩
      exact (Finset.single_le_sum (f := fun j => θ ^ 2 * (P.x₀ i * P.W i j)) (fun j _ => h1 i j)
        (Finset.mem_univ j)).trans (Finset.single_le_sum
          (f := fun i => ∑ j, θ ^ 2 * (P.x₀ i * P.W i j))
          (fun i _ => Finset.sum_nonneg fun j _ => h1 i j) (Finset.mem_univ i))
    refine SIRS.nonneg_of_quasipositive (f := fun i t => (u t).y i - η * Real.exp (κ * t) * v i)
      (f' := fun i t => (P.field (u t)).y i - η * (Real.exp (κ * t) * κ) * v i) hC
      (fun i t ht => ?_) (fun i => ?_) (fun i t ht hneg => ?_) i ht
    · have h1 : HasDerivAt (fun t => Real.exp (κ * t)) (Real.exp (κ * t) * κ) t := by
        simpa using ((hasDerivAt_id t).const_mul κ).exp
      exact (State.hasDerivWithinAt_y (hu t ht) i).sub
        ((h1.const_mul η).mul_const (v i)).hasDerivWithinAt
    · rw [mul_zero, Real.exp_zero, mul_one]
      exact sub_nonneg.2 (hη1 i)
    · obtain ⟨m, hm⟩ : ∃ m, m = η * Real.exp (κ * t) := ⟨_, rfl⟩
      have hm0 : 0 < m := hm ▸ mul_pos hη (Real.exp_pos _)
      have h1 := hnear _ (hadm t ht) (hclose t ht) i
      change -(C * ∑ j, max (-((u t).y j - η * Real.exp (κ * t) * v j)) 0)
        ≤ P.newInfections (u t) i - (P.γ i + P.μI i) * (u t).y i - η * (Real.exp (κ * t) * κ) * v i
      change (u t).y i - η * Real.exp (κ * t) * v i < 0 at hneg
      rw [← mul_assoc η, ← hm]
      rw [← hm] at hneg
      have h2 : ∑ j, θ ^ 2 * (P.x₀ i * P.W i j) * ((u t).y j - m * v j)
          = θ ^ 2 * (P.x₀ i * ∑ j, P.W i j * (u t).y j)
            - m * θ ^ 2 * (P.x₀ i * ∑ j, P.W i j * v j) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h3 : -(C * ∑ j, max (-((u t).y j - m * v j)) 0)
          ≤ ∑ j, θ ^ 2 * (P.x₀ i * P.W i j) * ((u t).y j - m * v j) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have a1 := le_max_left (-((u t).y j - m * v j)) 0
        have a2 := le_max_right (-((u t).y j - m * v j)) 0
        have a3 := mul_le_mul_of_nonneg_right (hCb i j) a2
        have a4 : 0 ≤ θ ^ 2 * (P.x₀ i * P.W i j) :=
          mul_nonneg (sq_nonneg θ) (mul_nonneg (hx i).le (hW i j))
        have a5 := mul_le_mul_of_nonneg_left a1 a4
        linarith
      have h4 := mul_le_mul_of_nonneg_left (hrv i) (mul_pos hm0 (pow_pos hθ0 2)).le
      have h5 := mul_le_mul_of_nonneg_left (hκ i) (mul_nonneg hm0.le (hv i))
      have h6 := mul_neg_of_pos_of_neg (hrem i) hneg
      linarith
  -- but the solution stays bounded
  obtain ⟨k, hk⟩ : ∃ k, 0 < v k := by
    by_contra! h
    exact hv0 (funext fun i => le_antisymm (h i) (hv i))
  have hbd : ∀ t, 0 ≤ t → (u t).y k ≤ ε := fun t ht => by
    have h1 : dist ((u t).y k) (P.diseaseFree.y k) ≤ dist (u t) P.diseaseFree :=
      (dist_le_pi_dist (u t).y P.diseaseFree.y k).trans ((le_max_left _ _).trans (le_max_right _ _))
    have h2 : P.diseaseFree.y k = 0 := rfl
    rw [h2, Real.dist_0_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (hclose t ht).le)
  have hb : 0 < η * v k := mul_pos hη hk
  have ht : 0 ≤ ε / (η * v k) / κ := by positivity
  have h1 := hgrow k _ ht
  have h2 := hbd _ ht
  have h3 := Real.add_one_le_exp (κ * (ε / (η * v k) / κ))
  have h4 : κ * (ε / (η * v k) / κ) = ε / (η * v k) := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 hb.le
  rw [h4] at h5 h1
  have h6 : η * v k * (ε / (η * v k) + 1) = ε + η * v k := by field_simp
  linarith

/-- **If `1 < R0`, the disease-free state is not stable.** -/
theorem not_stable_diseaseFree [DecidableEq ι] (hP : Valid P) (hR : 1 < P.R0) :
    ¬ StableIn P.field P.admissible P.diseaseFree := by
  obtain ⟨-, v, -, hv, hv0, -⟩ := hP.exists_growing hR
  have hx := hP.x₀_pos
  obtain ⟨ε, hε, hesc⟩ := exists_escape hP hR
  intro hstab
  obtain ⟨d, hd, hstay⟩ := hstab ε hε
  -- the start: a small multiple `η` of `v` is infected
  let s : ℝ → State ι := fun η => (fun i => P.x₀ i - η * v i, fun i => η * v i, P.diseaseFree.z)
  have hs : Continuous s := by fun_prop
  have h0 : s 0 = P.diseaseFree := State.ext fun i =>
    ⟨by change P.x₀ i - 0 * v i = P.x₀ i; ring, by change 0 * v i = 0; ring, rfl⟩
  obtain ⟨η, ⟨hη1, hη2⟩, hη⟩ : ∃ η, (dist (s η) P.diseaseFree < d ∧ ∀ i, η * v i ≤ P.x₀ i) ∧ 0 < η := by
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), dist (s η) P.diseaseFree < d := by
      have h2 : Tendsto (fun η => dist (s η) P.diseaseFree) (𝓝 0) (𝓝 (dist (s 0) P.diseaseFree)) :=
        (hs.dist continuous_const).tendsto 0
      rw [h0, dist_self] at h2
      exact h2.eventually_lt_const hd
    have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, η * v i ≤ P.x₀ i := eventually_all.2 fun i => by
      have h3 : Tendsto (fun η : ℝ => η * v i) (𝓝 0) (𝓝 0) := by
        have : Continuous fun η : ℝ => η * v i := by fun_prop
        simpa using this.tendsto 0
      exact h3.eventually_le_const (hx i)
    have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), dist (s η) P.diseaseFree < d ∧ ∀ i, η * v i ≤ P.x₀ i :=
      nhdsWithin_le_nhds (h1.and h2)
    exact (h3.and self_mem_nhdsWithin).exists
  have hsa : s η ∈ P.admissible := fun i => by
    obtain ⟨b1, b2, b3, b4⟩ := hP.diseaseFree_mem i
    refine ⟨sub_nonneg.2 (hη2 i), mul_nonneg hη.le (hv i), b3, fun h => ?_⟩
    have b5 : P.x₀ i + 0 + P.diseaseFree.z i = 1 := b4 h
    change P.x₀ i - η * v i + η * v i + P.diseaseFree.z i = 1
    linarith
  obtain ⟨k, hk⟩ : ∃ k, 0 < v k := by
    by_contra! h
    exact hv0 (funext fun i => le_antisymm (h i) (hv i))
  have hsI : s η ∈ infected ι := ⟨k, (mul_pos hη hk).ne'⟩
  obtain ⟨u, hu0, hu, -, -⟩ := exists_unique_solution hP hsa
  obtain ⟨t, ht, h1⟩ := hesc u hu (hu0 ▸ hsa) (hu0 ▸ hsI)
  exact (hstay u hu (hu0 ▸ hsa) (hu0 ▸ hη1) t ht).not_ge h1

end SIRS.Unified.Unordered
