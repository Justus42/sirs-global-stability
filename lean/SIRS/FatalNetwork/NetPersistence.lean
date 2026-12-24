module

public import SIRS.FatalNetwork.NetEquilibrium

@[expose] public section

/-!
# The infection does not die out if there is an equilibrium with infection

* `Valid.exists_leaves`: every solution with infection leaves some fixed neighbourhood of the state without infection.
* `Valid.not_stable_free`: this state is not stable.
* `Valid.eventually_z_pos`: in a city with recovery from the second stage there are immune people from some time on, although
  `z i` may start below zero.
* `Valid.eventually_size_le`: in such a city with additional deaths the size is at most `1` from some time on.
-/

open Set Filter Topology

namespace SIRS.FatalNetwork.Net

variable {ι : Type*} [Fintype ι] {N : Net ι}

namespace Valid

variable (hN : N.Valid)

include hN

/-- **Solutions with infection leave a neighbourhood of the state without infection.** -/
theorem exists_leaves {s : State ι} (hs : N.IsEndemic s) :
    ∃ U ∈ 𝓝 N.free, ∀ u : ℝ → State ι, Solves N.field u → u 0 ∈ N.adm → u 0 ∈ N.infected →
      ∃ t, 0 ≤ t ∧ u t ∉ U := by
  have hd := hN.pos_of_isEndemic hs
  have hF := field_eq_zero_iff.1 hs.eq
  obtain ⟨i₀, -⟩ := id hs.infected
  -- a number `θ` and a neighbourhood in which `x i` exceeds `s.x i` by a factor
  obtain ⟨θ, ⟨hθ, hθ1⟩, hθ0⟩ : ∃ θ : ℝ, ((∀ i, (1 + θ) * s.x i < (1 - θ) * N.x₀ i) ∧ θ < 1) ∧ 0 < θ := by
    have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ i, (1 + θ) * s.x i < (1 - θ) * N.x₀ i := eventually_all.2 fun i => by
      have c1 : Continuous fun θ : ℝ => (1 - θ) * N.x₀ i - (1 + θ) * s.x i := by fun_prop
      have := (c1.tendsto 0).eventually_const_lt (u := 0) (by simpa using hN.x_lt_x₀ hs i)
      exact this.mono fun θ h => sub_pos.1 h
    have h2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (∀ i, (1 + θ) * s.x i < (1 - θ) * N.x₀ i) ∧ θ < 1 :=
      nhdsWithin_le_nhds (h1.and (eventually_lt_nhds one_pos))
    exact (h2.and self_mem_nhdsWithin).exists
  have hθ2 : 0 < 1 - θ := by linarith
  refine ⟨{s' | (∀ i, (1 + θ) * s.x i < (1 - θ) * s'.x i) ∧ s'.a i₀ < 1}, ?_, fun u hu h0 hI => ?_⟩
  · refine (eventually_all.2 fun i => ?_).and ?_
    · have c1 : Continuous fun s' : State ι => (1 - θ) * s'.x i := by fun_prop
      exact c1.continuousAt.eventually (lt_mem_nhds (hθ i))
    · exact (State.continuous_a i₀).continuousAt.eventually (gt_mem_nhds (show N.free.a i₀ < 1 from one_pos))
  by_contra! hin
  -- a growth rate
  obtain ⟨l, hl0, hl⟩ : ∃ l > 0, ∀ i, l ≤ θ * N.r i ∧ l ≤ θ * N.g i := by
    have h1 : ∀ i, 0 < min (θ * N.r i) (θ * N.g i) := fun i =>
      lt_min (mul_pos hθ0 (hN.r_pos i)) (mul_pos hθ0 (hN.g_pos i))
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨j, hj⟩ := Finite.exists_min fun i => min (θ * N.r i) (θ * N.g i)
    exact ⟨_, h1 j, fun i => ⟨(hj i).trans (min_le_left _ _), (hj i).trans (min_le_right _ _)⟩⟩
  -- start one time unit later
  let v : ℝ → State ι := fun t => u (1 + t)
  have hv : Solves N.field v := VaccinatedNetwork.solves_translate hu zero_le_one
  have hvpos : ∀ t, 0 ≤ t → ∀ i, 0 < (v t).a i ∧ 0 < (v t).y i := fun t ht =>
    hN.pos_of_infected hu h0 hI (by linarith)
  have hvU : ∀ t, 0 ≤ t → (∀ i, (1 + θ) * s.x i < (1 - θ) * (v t).x i) ∧ (v t).a i₀ < 1 := fun t ht =>
    hin (1 + t) (by linarith)
  obtain ⟨M, hM, hsM, hM'⟩ := hN.exists_bound (u 0)
  have hbox := fun t (ht : 0 ≤ t) => hN.stays_box hu hM hM' ⟨h0, hsM⟩ (show 0 ≤ 1 + t by linarith)
  obtain ⟨ε, hε, hεi⟩ : ∃ ε > 0, ∀ i, ε * s.a i ≤ (v 0).a i ∧ ε * ((1 - θ) * s.y i) ≤ (v 0).y i := by
    have h1 : ∀ i, 0 < min ((v 0).a i / s.a i) ((v 0).y i / ((1 - θ) * s.y i)) := fun i =>
      lt_min (div_pos (hvpos 0 le_rfl i).1 (hd i).2.1) (div_pos (hvpos 0 le_rfl i).2 (mul_pos hθ2 (hd i).2.2.1))
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨j, hj⟩ := Finite.exists_min fun i => min ((v 0).a i / s.a i) ((v 0).y i / ((1 - θ) * s.y i))
    exact ⟨_, h1 j, fun i => ⟨(le_div_iff₀ (hd i).2.1).1 ((hj i).trans (min_le_left _ _)),
      (le_div_iff₀ (mul_pos hθ2 (hd i).2.2.1)).1 ((hj i).trans (min_le_right _ _))⟩⟩
  -- the scaled numbers stay above a multiple of the equilibrium
  let E : ℝ → ℝ := fun t => Real.exp (-l * t)
  have hE : ∀ t, HasDerivWithinAt E (-l * E t) (Ici 0) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => -l * s) (-l) t := by simpa using (hasDerivAt_id t).const_mul (-l)
    exact (h1.exp.congr_deriv (by ring)).hasDerivWithinAt
  have hE0 : ∀ t, 0 < E t := fun t => Real.exp_pos _
  let f : ι ⊕ ι → ℝ → ℝ := Sum.elim (fun i t => (v t).a i * E t - ε * s.a i)
    (fun i t => (v t).y i * E t - ε * ((1 - θ) * s.y i))
  let f' : ι ⊕ ι → ℝ → ℝ := Sum.elim (fun i t => (N.field (v t)).a i * E t + (v t).a i * (-l * E t))
    (fun i t => (N.field (v t)).y i * E t + (v t).y i * (-l * E t))
  obtain ⟨Z, hZ0, hZ⟩ : ∃ Z, 0 ≤ Z ∧ ∀ i, N.ζ i ≤ Z := ⟨∑ i, N.ζ i, Finset.sum_nonneg fun i _ => hN.ζ_nonneg i,
    fun i => Finset.single_le_sum (fun i _ => hN.ζ_nonneg i) (Finset.mem_univ i)⟩
  let w : ι → ℝ := fun i => ∑ j, (N.WA i j + N.WI i j)
  have hw : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun j _ => add_nonneg (hN.WA_nonneg i j) (hN.WI_nonneg i j)
  let C : ℝ := (M + Z) * ∑ i, w i + ∑ i, N.α i
  have hMZ : 0 ≤ M + Z := by linarith
  have hC1 : 0 ≤ ∑ i, N.α i := Finset.sum_nonneg fun i _ => (hN.α_pos i).le
  have hC2 : 0 ≤ (M + Z) * ∑ i, w i := mul_nonneg hMZ (Finset.sum_nonneg fun i _ => hw i)
  have key : ∀ t, 0 ≤ t → 0 ≤ f (Sum.inl i₀) t := fun t ht => by
    refine nonneg_of_quasipositive (f := f) (f' := f') (C := C) (add_nonneg hC2 hC1) ?_ ?_ ?_ (Sum.inl i₀) ht
    · rintro (i | i) t ht
      · exact ((State.deriv_a (hv t ht) i).mul (hE t)).sub_const _
      · exact ((State.deriv_y (hv t ht) i).mul (hE t)).sub_const _
    · rintro (i | i)
      · change 0 ≤ (v 0).a i * Real.exp (-l * 0) - _
        simpa using (hεi i).1
      · change 0 ≤ (v 0).y i * Real.exp (-l * 0) - _
        simpa using (hεi i).2
    · intro k t ht hneg
      obtain ⟨p, hp⟩ : ∃ p, p = ∑ k, max (-f k t) 0 := ⟨_, rfl⟩
      have hpk : ∀ k, -p ≤ f k t := fun k => by
        have h1 := Finset.single_le_sum (f := fun k => max (-f k t) 0) (fun k _ => le_max_right _ _) (Finset.mem_univ k)
        have h2 := le_max_left (-f k t) 0
        simp only [← hp] at h1
        linarith
      have hp0 : 0 ≤ p := hp ▸ Finset.sum_nonneg fun k _ => le_max_right _ _
      have ha : ∀ j, ε * s.a j - p ≤ (v t).a j * E t := fun j => by
        have := hpk (Sum.inl j); simp only [f, Sum.elim_inl] at this; linarith
      have hy : ∀ j, ε * ((1 - θ) * s.y j) - p ≤ (v t).y j * E t := fun j => by
        have := hpk (Sum.inr j); simp only [f, Sum.elim_inr] at this; linarith
      rw [← hp]
      rcases k with i | i
      · replace hneg : (v t).a i * E t - ε * s.a i < 0 := hneg
        change -(C * p) ≤ (N.field (v t)).a i * E t + (v t).a i * (-l * E t)
        have hx := (hvU t ht).1 i
        have hxM := (hN.coord_le (hbox t ht) i).1
        have hx0 := ((hbox t ht).1 i).1
        change (v t).x i ≤ _ at hxM
        change 0 ≤ (v t).x i at hx0
        have h1 : ε * (1 - θ) * N.force s i - w i * p ≤ N.force (v t) i * E t := by
          simp only [w, force, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          have k1 := mul_le_mul_of_nonneg_left (ha j) (hN.WA_nonneg i j)
          have k2 := mul_le_mul_of_nonneg_left (hy j) (hN.WI_nonneg i j)
          have k3 : 0 ≤ N.WA i j * (θ * (ε * s.a j)) :=
            mul_nonneg (hN.WA_nonneg i j) (mul_nonneg hθ0.le (mul_pos hε (hd j).2.1).le)
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hx0
        have hf := hN.force_pos (fun j => (hd j).2.1) (fun j => (hd j).2.2.1) i
        have h3 := mul_le_mul_of_nonneg_right hx.le (mul_pos hε hf).le
        have h4 : s.x i * N.force s i = N.r i * s.a i := (hF i).2.1
        have h5 : (v t).x i * (w i * p) ≤ C * p := by
          have k1 := mul_le_mul_of_nonneg_right (hxM.trans (by linarith [hZ i] : M + N.ζ i ≤ M + Z)) (hw i)
          have k2 := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ i)) hMZ
          have k3 : (v t).x i * w i ≤ C := by simp only [C]; linarith
          linarith [mul_le_mul_of_nonneg_right k3 hp0]
        have h6 := mul_le_mul_of_nonneg_left hneg.le (add_pos (hN.r_pos i) hl0).le
        have h7 := mul_le_mul_of_nonneg_right (hl i).1 (mul_pos hε (hd i).2.1).le
        have h8 : (1 + θ) * s.x i * (ε * N.force s i) = (1 + θ) * N.r i * (ε * s.a i) := by
          linear_combination (1 + θ) * ε * h4
        rw [field_a]
        linarith
      · replace hneg : (v t).y i * E t - ε * ((1 - θ) * s.y i) < 0 := hneg
        change -(C * p) ≤ (N.field (v t)).y i * E t + (v t).y i * (-l * E t)
        have h1 := mul_le_mul_of_nonneg_left (ha i) (hN.α_pos i).le
        have h2 : N.α i * p ≤ C * p := mul_le_mul_of_nonneg_right (by
          have := Finset.single_le_sum (fun i _ => (hN.α_pos i).le) (Finset.mem_univ i)
          simp only [C]; linarith) hp0
        have h3 := mul_le_mul_of_nonneg_left hneg.le (add_pos (hN.g_pos i) hl0).le
        have h4 : N.α i * s.a i = N.g i * s.y i := (hF i).2.2.1
        have h5 := mul_pos hε (hd i).2.2.1
        have h6 := mul_le_mul_of_nonneg_right (hl i).2 h5.le
        have h7 := mul_nonneg (mul_nonneg hl0.le hθ0.le) h5.le
        have h8 : N.α i * (ε * s.a i) = N.g i * (ε * s.y i) := by linear_combination ε * h4
        rw [field_y]
        linarith
  -- so `a i₀` exceeds `1`
  have h1 : Tendsto (fun t => ε * s.a i₀ * Real.exp (l * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hl0)).const_mul_atTop (mul_pos hε (hd i₀).2.1)
  obtain ⟨t, h2, h3⟩ := ((h1.eventually_ge_atTop 1).and (eventually_ge_atTop 0)).exists
  have h4 : ε * s.a i₀ ≤ (v t).a i₀ * E t := sub_nonneg.1 (key t h3)
  have h5 : E t * Real.exp (l * t) = 1 := by simp only [E]; rw [← Real.exp_add]; simp
  have h6 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (l * t)).le
  rw [mul_assoc _ (E t), h5, mul_one] at h6
  linarith [(hvU t h3).2]

variable {u : ℝ → State ι}

/-- A solution with infection does not converge to the state without infection. -/
theorem not_tendsto_free {s : State ι} (hs : N.IsEndemic s) (hu : Solves N.field u) (h0 : u 0 ∈ N.adm)
    (hI : u 0 ∈ N.infected) : ¬ Tendsto u atTop (𝓝 N.free) := fun h => by
  obtain ⟨U, hU, hleave⟩ := hN.exists_leaves hs
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.eventually hU)
  have hT0 : 0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨t, ht, h1⟩ := hleave (fun t => u (max T 1 + t)) (VaccinatedNetwork.solves_translate hu hT0.le)
    (by simpa using hN.stays hu h0 hT0.le) (by
      obtain ⟨i, -⟩ := hs.infected
      refine ⟨i, Or.inl ?_⟩
      simpa using (hN.pos_of_infected hu h0 hI hT0 i).1.ne')
  exact h1 (hT _ (by linarith [le_max_left T 1]))

/-- **The state without infection is not stable.** -/
theorem not_stable_free {s : State ι} (hs : N.IsEndemic s) : ¬ StableIn N.field N.adm N.free := fun hst => by
  classical
  obtain ⟨U, hU, hleave⟩ := hN.exists_leaves hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, h1⟩ := hst ε hε
  obtain ⟨i, -⟩ := hs.infected
  obtain ⟨τ, hτ, hτη, hτx⟩ : ∃ τ > 0, τ < η ∧ τ ≤ N.x₀ i :=
    ⟨min (η / 2) (N.x₀ i), lt_min (half_pos hη) (hN.x₀_pos i), (min_le_left _ _).trans_lt (half_lt_self hη),
      min_le_right _ _⟩
  -- a start with a few infected people in one city
  let d : ι → ℝ := fun j => if j = i then τ else 0
  let s' : State ι := (fun j => N.x₀ j - d j, d, 0, N.free.z)
  have hdj : ∀ j, 0 ≤ d j ∧ d j ≤ N.x₀ j ∧ d j < η := fun j => by
    simp only [d]
    split_ifs with h
    · rw [h]; exact ⟨hτ.le, hτx, hτη⟩
    · exact ⟨le_rfl, (hN.x₀_pos j).le, hη⟩
  have hs' : s' ∈ N.adm := fun j => by
    refine ⟨sub_nonneg.2 (hdj j).2.1, (hdj j).1, le_rfl, ?_, fun h => ?_⟩
    · have : s'.z j = N.free.z j := rfl
      linarith [hN.free_z_nonneg j, hN.ζ_nonneg j]
    · have := hN.free_closed h
      change N.x₀ j - d j + d j + 0 + N.free.z j = 1
      linarith
  obtain ⟨u, hu0, hu, -⟩ := hN.exists_unique_solution hs'
  obtain ⟨t, ht, h2⟩ := hleave u hu (by rw [hu0]; exact hs') (by
    rw [hu0]
    refine ⟨i, Or.inl ?_⟩
    change d i ≠ 0
    simp only [d, ite_true]
    exact hτ.ne')
  refine h2 (hball (h1 u hu (by rw [hu0]; exact hs') ?_ t ht))
  rw [hu0]
  refine (State.dist_lt_iff hη).2 fun j => ⟨?_, ?_, ?_, ?_⟩
  · change |N.x₀ j - d j - N.x₀ j| < η
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (hdj j).1]; exact (hdj j).2.2
  · change |d j - 0| < η
    rw [sub_zero, abs_of_nonneg (hdj j).1]; exact (hdj j).2.2
  · change |(0 : ℝ) - 0| < η
    simpa using hη
  · change |N.free.z j - N.free.z j| < η
    simpa using hη

/-! ### Bounds from some time on -/

section

variable (hu : Solves N.field u) (h0 : u 0 ∈ N.adm)

include hu h0

/-- `z i` ends up above every negative number. -/
theorem eventually_z_gt (i : ι) {b : ℝ} (hb : 0 < b) : ∀ᶠ t in atTop, -b < (u t).z i := by
  have h1 := eventually_le_of_filter (f := fun t => -(u t).z i) (b := 0) (b' := b)
    (g := fun t => -(N.κ i * (u t).a i + N.γ i * (u t).y i + N.ν i * (u t).x i)) (hN.e_pos i)
    ((State.continuous_z i).comp_continuousOn hu.continuousOn).neg (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      have hs := hN.stays hu h0 ht i
      have := mul_nonneg (hN.κ_nonneg i) hs.2.1
      have := mul_nonneg (hN.γ_nonneg i) hs.2.2.1
      have := mul_nonneg (hN.ν_nonneg i) hs.1
      linarith) hb fun t ht => LDini.of_deriv (left_deriv ((State.deriv_z (hu t ht.le) i).neg.congr_deriv (by
        rw [field_z]; ring)) ht)
  filter_upwards [h1] with t ht
  linarith

omit h0 in
theorem deriv_size (i : ι) {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun τ => size (u τ) i)
    (N.μ i * (1 - size (u t) i) - N.dA i * (u t).a i - N.dY i * (u t).y i - N.dZ i * (u t).z i) (Ici 0) t :=
  ((((State.deriv_x (hu t ht) i).add (State.deriv_a (hu t ht) i)).add
    (State.deriv_y (hu t ht) i)).add (State.deriv_z (hu t ht) i)).congr_deriv (by
      simp only [field_x, field_a, field_y, field_z, size, r, g, e]; ring)

/-- The size of a city ends up below every number above `1`. -/
theorem eventually_size_lt (i : ι) {b : ℝ} (hb : 1 < b) : ∀ᶠ t in atTop, size (u t) i < b := by
  rcases (hN.μ_nonneg i).eq_or_lt with hμ | hμ
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [((hN.stays hu h0 ht) i).2.2.2.2 hμ.symm]; exact hb
  have hd := hN.dZ_nonneg i
  obtain ⟨b', hb1, hb2⟩ := exists_between hb
  obtain ⟨c, hc, hcb⟩ : ∃ c > 0, N.dZ i * c ≤ N.μ i * (b' - 1) := by
    have h1 := mul_pos hμ (sub_pos.2 hb1)
    refine ⟨N.μ i * (b' - 1) / (N.dZ i + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith [mul_comm (N.dZ i) (N.μ i * (b' - 1))]
  refine eventually_le_of_filter (b := b') (c := N.μ i) (f := fun t => size (u t) i)
    (g := fun t => N.μ i - N.dA i * (u t).a i - N.dY i * (u t).y i - N.dZ i * (u t).z i) hμ
    (fun t ht => (hN.deriv_size hu i ht).continuousWithinAt) ?_ hb2 fun t ht =>
      LDini.of_deriv (left_deriv ((hN.deriv_size hu i ht.le).congr_deriv (by ring)) ht)
  filter_upwards [hN.eventually_z_gt hu h0 i hc, eventually_ge_atTop 0] with t h1 ht
  have hs := hN.stays hu h0 ht i
  have := mul_nonneg (hN.dA_nonneg i) hs.2.1
  have := mul_nonneg (hN.dY_nonneg i) hs.2.2.1
  have := mul_le_mul_of_nonneg_left h1.le hd
  linarith

variable {s : State ι} (hs : N.IsEndemic s) (hI : u 0 ∈ N.infected)

include hs hI

/-- The second stage does not die out in any city. -/
theorem not_tendsto_y (i : ι) : ¬ Tendsto (fun t => (u t).y i) atTop (𝓝 0) := fun h =>
  hN.not_tendsto_free hs hu h0 hI (hN.tendsto_free_of_a hu h0 (hN.tendsto_a_of_y hu h0 h))

/-- **There are immune people from some time on**, if people recover from the second stage. -/
theorem eventually_z_pos {i : ι} (hγ : 0 < N.γ i) : ∀ᶠ t in atTop, 0 < (u t).z i := by
  have hsrc : ∀ t, 0 ≤ t → N.γ i * (u t).y i - N.e i * (u t).z i ≤ (N.field (u t)).z i := fun t ht => by
    have hs := hN.stays hu h0 ht i
    have := mul_nonneg (hN.κ_nonneg i) hs.2.1
    have := mul_nonneg (hN.ν_nonneg i) hs.1
    rw [field_z]; linarith
  by_cases hT : ∃ T, 0 ≤ T ∧ 0 < (u T).z i
  · obtain ⟨T, hT0, hT⟩ := hT
    filter_upwards [eventually_ge_atTop T] with t ht
    have h1 := Unified.pos_of_deriv (f := fun τ => (u (T + τ)).z i) (c := N.e i)
      (fun τ hτ => State.deriv_z (VaccinatedNetwork.solves_translate hu hT0 τ hτ) i) (fun τ hτ => by
        have := hsrc (T + τ) (by linarith)
        have := mul_nonneg hγ.le (hN.stays hu h0 (show 0 ≤ T + τ by linarith) i).2.2.1
        linarith) (by simpa using hT) (sub_nonneg.2 ht)
    simpa using h1
  · push Not at hT
    refine absurd ?_ (hN.not_tendsto_y hu h0 hs hI i)
    have hz : Tendsto (fun t => (u t).z i) atTop (𝓝 0) := tendsto_order.2 ⟨fun b hb => by
      have := hN.eventually_z_gt hu h0 i (neg_pos.2 hb)
      simpa using this, fun b hb => by
      filter_upwards [eventually_ge_atTop 0] with t ht using (hT t ht).trans_lt hb⟩
    exact tendsto_zero_of_sink hγ (hN.g_pos i).le (hN.e_pos i).le (fun t ht => (hN.stays hu h0 ht i).2.2.1)
      (fun t ht => State.deriv_y (hu t ht) i) (fun t ht => by
        have := mul_nonneg (hN.α_pos i).le (hN.stays hu h0 ht i).2.1
        rw [field_y]; linarith) (fun t ht => State.deriv_z (hu t ht) i) hsrc hz

/-- **The size of a city with additional deaths is at most `1` from some time on.** -/
theorem eventually_size_le {i : ι} (hγ : 0 < N.γ i) (hd : ¬(N.dA i = 0 ∧ N.dY i = 0 ∧ N.dZ i = 0)) :
    ∀ᶠ t in atTop, size (u t) i ≤ 1 := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 ((hN.eventually_z_pos hu h0 hs hI hγ).and (eventually_gt_atTop 0))
  have hT01 : 0 < T₀ := (hT₀ T₀ le_rfl).2
  have hT00 := hT01.le
  -- start at the time `T₀`
  let v : ℝ → State ι := fun t => u (T₀ + t)
  have hv : Solves N.field v := VaccinatedNetwork.solves_translate hu hT00
  have hvadm : ∀ t, 0 ≤ t → v t ∈ N.adm := fun t ht => hN.stays hu h0 (by linarith)
  have hvz : ∀ t, 0 ≤ t → 0 < (v t).z i := fun t ht => (hT₀ _ (by linarith)).1
  have hA := hN.dA_nonneg i
  have hY := hN.dY_nonneg i
  have hZ := hN.dZ_nonneg i
  have dS := fun t (ht : 0 ≤ t) => (hN.deriv_size hv i ht).const_sub 1
  have back : ∀ {p : ℝ → Prop}, (∀ᶠ t in atTop, p (T₀ + t)) → ∀ᶠ t in atTop, p t := fun {p} h => by
    have := (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id).eventually h
    simpa using this
  refine back (p := fun t => size (u t) i ≤ 1) ?_
  by_cases hT : ∃ T, 0 ≤ T ∧ size (v T) i ≤ 1
  · obtain ⟨T, hT0, hT⟩ := hT
    filter_upwards [eventually_ge_atTop T] with t ht
    have h1 := Unified.nonneg_of_deriv (f := fun τ => 1 - size (v (T + τ)) i)
      (fun τ hτ => (hN.deriv_size (VaccinatedNetwork.solves_translate hv hT0) i hτ).const_sub 1)
      (by simpa using hT) (fun τ hτ hneg => by
        have hs := hvadm (T + τ) (by linarith) i
        have := mul_nonneg hA hs.2.1
        have := mul_nonneg hY hs.2.2.1
        have := mul_nonneg hZ (hvz (T + τ) (by linarith)).le
        have := mul_nonpos_of_nonneg_of_nonpos (hN.μ_nonneg i) hneg.le
        linarith) (sub_nonneg.2 ht)
    simpa using h1
  · push Not at hT
    exfalso
    have hlim : Tendsto (fun t => 1 - size (v t) i) atTop (𝓝 0) := tendsto_order.2 ⟨fun b hb => by
      filter_upwards [hN.eventually_size_lt hv (hvadm 0 le_rfl) i (show 1 < 1 - b by linarith)] with t ht
      linarith, fun b hb => by
      filter_upwards [eventually_ge_atTop 0] with t ht
      linarith [hT t ht]⟩
    have hvy : ¬ Tendsto (fun t => (v t).y i) atTop (𝓝 0) := hN.not_tendsto_y hv (hvadm 0 le_rfl) hs (by
      exact ⟨i, Or.inl (hN.pos_of_infected hu h0 hI (show 0 < T₀ + 0 by linarith) i).1.ne'⟩) i
    have hμ := hN.μ_nonneg i
    -- one of the three additional rates is positive
    rcases hA.eq_or_lt with h1 | h1
    · rcases hY.eq_or_lt with h2 | h2
      · have h3 : 0 < N.dZ i := hZ.lt_of_ne' fun h3 => hd ⟨h1.symm, h2.symm, h3⟩
        have hz := tendsto_zero_of_sink (f := fun t => (v t).z i) h3 (hN.e_pos i).le hμ (fun t ht => (hvz t ht).le)
          (fun t ht => State.deriv_z (hv t ht) i) (fun t ht => by
            have hs := hvadm t ht i
            have := mul_nonneg (hN.κ_nonneg i) hs.2.1
            have := mul_nonneg (hN.γ_nonneg i) hs.2.2.1
            have := mul_nonneg (hN.ν_nonneg i) hs.1
            rw [field_z]; linarith) dS (fun t ht => by rw [← h1, ← h2]; linarith) hlim
        refine hvy (tendsto_zero_of_sink hγ (hN.g_pos i).le (hN.e_pos i).le (fun t ht => (hvadm t ht i).2.2.1)
          (fun t ht => State.deriv_y (hv t ht) i) (fun t ht => ?_) (fun t ht => State.deriv_z (hv t ht) i)
          (fun t ht => ?_) hz)
        · have := mul_nonneg (hN.α_pos i).le (hvadm t ht i).2.1
          rw [field_y]; linarith
        · have := mul_nonneg (hN.κ_nonneg i) (hvadm t ht i).2.1
          have := mul_nonneg (hN.ν_nonneg i) (hvadm t ht i).1
          rw [field_z]; linarith
      · refine hvy (tendsto_zero_of_sink h2 (hN.g_pos i).le hμ (fun t ht => (hvadm t ht i).2.2.1)
          (fun t ht => State.deriv_y (hv t ht) i) (fun t ht => ?_) dS (fun t ht => ?_) hlim)
        · have := mul_nonneg (hN.α_pos i).le (hvadm t ht i).2.1
          rw [field_y]; linarith
        · have := mul_nonneg hA (hvadm t ht i).2.1
          have := mul_nonneg hZ (hvz t ht).le
          linarith
    · refine hvy (hN.tendsto_y_of_a hv (tendsto_zero_of_sink h1 (hN.r_pos i).le hμ (fun t ht => (hvadm t ht i).2.1)
        (fun t ht => State.deriv_a (hv t ht) i) (fun t ht => ?_) dS (fun t ht => ?_) hlim))
      · have := mul_nonneg (hvadm t ht i).1 (hN.force_nonneg (fun j => (hvadm t ht j).2.1)
          (fun j => (hvadm t ht j).2.2.1) i)
        rw [field_a]; linarith
      · have := mul_nonneg hY (hvadm t ht i).2.2.1
        have := mul_nonneg hZ (hvz t ht).le
        linarith

end

end Valid

end SIRS.FatalNetwork.Net
