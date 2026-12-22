import SIRS.Threshold.Example

/-!
Review of pull request 34, written by the reviewer. Not part of the build; needs the head `deb0507`.
Run in `lean/`: `lake env lean ../pruefungen/code/pr034_eigene_fassung.lean`

* `threshold_plain`, `V_plain`: the theorem and the statement about `V` without any definition of the
  repository; both are derived from the declarations of the pull request.
* `own_critical`, `own_super`: own examples with two cities, `R0 = 1` and `R0 = 2`.
* `zero_cities`, `one_city`, `V_boundary`: edge cases.
-/

open Filter Topology

/-- Irreducible, spelled out: nonnegative, and a walk of positive length with positive entries
between any two cities. -/
theorem irr_iff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    W.IsIrreducible ↔ (∀ i j, 0 ≤ W i j) ∧ ∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j := by
  constructor
  · intro h
    refine ⟨h.nonneg, fun i j => ?_⟩
    let _ := Matrix.toQuiver W
    obtain ⟨p, hp⟩ := h.connected i j
    have key : ∀ {b} (p : Quiver.Path i b), p.length = 0 ∧ i = b ∨
        Relation.TransGen (fun a b => 0 < W a b) i b := by
      intro b p
      induction p with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | cons q a ih =>
        right
        rcases ih with ⟨-, rfl⟩ | h
        · exact .single a.down
        · exact h.tail a.down
    rcases key p with ⟨h, -⟩ | h
    · omega
    · exact h
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    let _ := Matrix.toQuiver W
    intro i j
    have key : ∀ {b}, Relation.TransGen (fun a b => 0 < W a b) i b →
        ∃ p : Quiver.Path i b, 0 < p.length := by
      intro b hb
      induction hb with
      | single h => exact ⟨(show i ⟶ _ from ⟨h⟩).toPath, by simp⟩
      | tail _ h ih =>
        obtain ⟨p, hp⟩ := ih
        exact ⟨p.cons ⟨h⟩, by simp⟩
    exact key (h i j)

/-- The solution notion, coordinatewise, with `x` as an independent unknown. -/
theorem sol_iff {n : ℕ} (P : SIRS.Params (Fin n)) (u : ℝ → SIRS.State (Fin n)) :
    P.IsSolution u ↔ ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun τ => (u τ).1 i)
        ((1 - (u t).1 i - (u t).2 i) * ∑ j, P.W i j * (u t).1 j - P.γ i * (u t).1 i) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun τ => (u τ).2 i)
        (P.γ i * (u t).1 i - P.δ i * (u t).2 i) (Set.Ici 0) t := by
  constructor
  · intro h t ht i
    exact ⟨(hasDerivWithinAt_pi.1 (h t ht).fst) i, (hasDerivWithinAt_pi.1 (h t ht).snd) i⟩
  · intro h t ht
    exact (hasDerivWithinAt_pi.2 fun i => (h t ht i).1).prodMk
      (hasDerivWithinAt_pi.2 fun i => (h t ht i).2)

/-- **The full threshold theorem without any definition of the repository.**
`Sol`, `Adm`, `Stab` are local abbreviations that the reader sees in the statement. `x`, `y`, `z`
are three separate families of functions, `R0` is the supremum of the moduli of the complex
eigenvalues (roots of the characteristic polynomial). -/
theorem threshold_plain (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (γ δ : Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hirr : ∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j)
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (Eig : ℂ → Prop) (hEig : ∀ k, Eig k ↔ ∃ w : Fin n → ℂ, w ≠ 0 ∧
      ∀ i, ∑ j, ((W i j / γ i : ℝ) : ℂ) * w j = k * w i)
    (Adm : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (hAdm : ∀ x y z, Adm x y z ↔ ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + y i + z i = 1)
    -- a solution for `t ≥ 0` with admissible start
    (Sol : (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → Prop)
    (hSol : ∀ x y z, Sol x y z ↔ Adm (x 0) (y 0) (z 0) ∧
      (∀ t, 0 ≤ t → ∀ i, x t i + y t i + z t i = 1) ∧ ∀ t, 0 ≤ t → ∀ i,
        HasDerivWithinAt (fun τ => y τ i) (x t i * ∑ j, W i j * y t j - γ i * y t i) (Set.Ici 0) t ∧
        HasDerivWithinAt (fun τ => z τ i) (γ i * y t i - δ i * z t i) (Set.Ici 0) t)
    (End : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (hEnd : ∀ x y z, End x y z ↔ Adm x y z ∧ (∃ i, y i ≠ 0) ∧
      ∀ i, x i * ∑ j, W i j * y j - γ i * y i = 0 ∧ γ i * y i - δ i * z i = 0)
    -- all of `x, y, z` stay close
    (Stab : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (hStab : ∀ a b c, Stab a b c ↔ ∀ ε > 0, ∃ η > 0, ∀ x y z, Sol x y z →
      (∀ i, |x 0 i - a i| < η ∧ |y 0 i - b i| < η ∧ |z 0 i - c i| < η) →
      ∀ t, 0 ≤ t → ∀ i, |x t i - a i| < ε ∧ |y t i - b i| < ε ∧ |z t i - c i| < ε)
    (Conv : (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) →
      (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (hConv : ∀ x y z a b c, Conv x y z a b c ↔ ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (a i)) ∧
      Tendsto (fun t => y t i) atTop (𝓝 (b i)) ∧ Tendsto (fun t => z t i) atTop (𝓝 (c i))) :
    -- existence, uniqueness, admissibility
    (∀ x₀ y₀ z₀, Adm x₀ y₀ z₀ → ∃ x y z, Sol x y z ∧ x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ ∧
      (∀ t, 0 ≤ t → Adm (x t) (y t) (z t)) ∧
      ∀ x' y' z', Sol x' y' z' → x' 0 = x₀ → y' 0 = y₀ → z' 0 = z₀ →
        ∀ t, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t) ∧
    -- `R0 ≤ 1`
    ((∀ k, Eig k → ‖k‖ ≤ 1) →
      (∀ x y z, ¬ End x y z) ∧ Stab (fun _ => 1) (fun _ => 0) (fun _ => 0) ∧
      ∀ x y z, Sol x y z → Conv x y z (fun _ => 1) (fun _ => 0) (fun _ => 0)) ∧
    -- `R0 > 1`
    ((∃ k, Eig k ∧ 1 < ‖k‖) →
      ¬ Stab (fun _ => 1) (fun _ => 0) (fun _ => 0) ∧
      (∀ x y z, Sol x y z →
        (Conv x y z (fun _ => 1) (fun _ => 0) (fun _ => 0) ↔ ∀ i, y 0 i = 0)) ∧
      ∃ a b c, End a b c ∧ (∀ a' b' c', End a' b' c' → a' = a ∧ b' = b ∧ c' = c) ∧
        (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i) ∧ Stab a b c ∧
        ∀ x y z, Sol x y z → (∃ i, y 0 i ≠ 0) → Conv x y z a b c) := by
  classical
  let P : SIRS.Params (Fin n) := ⟨W, γ, δ⟩
  have hP : P.Valid := ⟨(irr_iff W).2 ⟨hW, hirr⟩, hγ, hδ⟩
  obtain ⟨h1, h2, h3⟩ := SIRS.thresholdTheorem n P hP
  have specmem : ∀ k, k ∈ spectrum ℂ ((Matrix.diagonal (fun i => (P.γ i)⁻¹) * P.W).map
      (algebraMap ℝ ℂ)) ↔ Eig k := fun k => by
    rw [hEig, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, eq_comm]
    have : ∀ j, ((W i j / γ i : ℝ) : ℂ) = ((γ i)⁻¹ : ℂ) * (W i j : ℂ) := fun j => by
      push_cast; rw [div_eq_inv_mul]
    simp only [this]
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, P]
  have hRgt : (∃ k, Eig k ∧ 1 < ‖k‖) ↔ 1 < P.R0 := by
    rw [SIRS.Params.R0, spectralRadius_eq_of_unital]
    simp only [lt_iSup_iff, specmem]
    refine exists_congr fun k => ?_
    rw [exists_prop]
    refine and_congr_right fun _ => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun h => ⟨h, one_pos.trans h⟩, fun h => h.1⟩
  have hRle : (∀ k, Eig k → ‖k‖ ≤ 1) → P.R0 ≤ 1 := fun h => by
    by_contra! hc
    obtain ⟨k, hk, hk1⟩ := hRgt.2 hc
    exact (h k hk).not_gt hk1
  -- translation of solutions
  have toSol : ∀ x y z, Sol x y z → P.IsSolution (fun t => (y t, z t)) ∧
      SIRS.State.Admissible ((y 0, z 0) : SIRS.State (Fin n)) ∧
      ∀ t, 0 ≤ t → ∀ i, x t i = 1 - y t i - z t i := by
    intro x y z h
    obtain ⟨h0, hs, hd⟩ := (hSol _ _ _).1 h
    have hx : ∀ t, 0 ≤ t → ∀ i, x t i = 1 - y t i - z t i := fun t ht i => by
      linarith [hs t ht i]
    rw [hAdm] at h0
    refine ⟨(sol_iff P _).2 fun t ht i => ?_, ⟨fun i => ?_, fun i => (h0 i).2.1,
      fun i => (h0 i).2.2.1⟩, hx⟩
    · have := hd t ht i
      rw [hx t ht i] at this
      exact this
    · change 0 ≤ 1 - y 0 i - z 0 i
      rw [← hx 0 le_rfl i]; exact (h0 i).1
  have ofSol : ∀ u : ℝ → SIRS.State (Fin n), P.IsSolution u → (u 0).Admissible →
      Sol (fun t i => 1 - (u t).1 i - (u t).2 i) (fun t => (u t).1) (fun t => (u t).2) := by
    intro u hu h0
    refine (hSol _ _ _).2 ⟨(hAdm _ _ _).2 fun i => ⟨h0.x_nonneg i, h0.y_nonneg i, h0.z_nonneg i,
      by ring⟩, fun t _ i => by ring, fun t ht i => (sol_iff P u).1 hu t ht i⟩
  have toEnd : ∀ x y z, End x y z ↔ (P.IsEndemic ((y, z) : SIRS.State (Fin n)) ∧
      ∀ i, x i = 1 - y i - z i) := by
    intro x y z
    rw [hEnd, hAdm]
    constructor
    · rintro ⟨h, ⟨i, hi⟩, hs⟩
      have hx : ∀ i, x i = 1 - y i - z i := fun i => by linarith [(h i).2.2.2]
      refine ⟨⟨⟨fun i => ?_, fun i => (h i).2.1, fun i => (h i).2.2.1⟩,
        fun h' => hi (congrFun h' i), Prod.ext (funext fun i => ?_) (funext fun i => (hs i).2)⟩, hx⟩
      · change 0 ≤ 1 - y i - z i
        rw [← hx i]; exact (h i).1
      · have := (hs i).1
        rw [hx i] at this
        exact this
    · rintro ⟨he, hx⟩
      refine ⟨fun i => ⟨?_, he.admissible.y_nonneg i, he.admissible.z_nonneg i, ?_⟩,
        Function.ne_iff.1 he.y_ne_zero, fun i => ⟨?_, he.dz_eq_zero i⟩⟩
      · rw [hx i]; exact he.admissible.x_nonneg i
      · rw [hx i]; ring
      · rw [hx i]; exact he.dy_eq_zero i
  have toConv : ∀ x y z a b c, Sol x y z → (∀ i, a i = 1 - b i - c i) →
      (Conv x y z a b c ↔ Tendsto (fun t => ((y t, z t) : SIRS.State (Fin n))) atTop
        (𝓝 (b, c))) := by
    intro x y z a b c h ha
    have hx := (toSol x y z h).2.2
    rw [hConv]
    constructor
    · intro h
      exact (tendsto_pi_nhds.2 fun i => (h i).2.1).prodMk_nhds (tendsto_pi_nhds.2 fun i => (h i).2.2)
    · intro h i
      have hy := tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp h) i
      have hz := tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp h) i
      refine ⟨?_, hy, hz⟩
      rw [ha i]
      refine ((tendsto_const_nhds.sub hy).sub hz).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hx t ht i).symm
  have distlt : ∀ (y z b c : Fin n → ℝ) (ε : ℝ), 0 < ε →
      (dist ((y, z) : SIRS.State (Fin n)) (b, c) < ε ↔ ∀ i, |y i - b i| < ε ∧ |z i - c i| < ε) := by
    intro y z b c ε hε
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε, ← forall_and]
    rfl
  have toStab : ∀ a b c, (∀ i, a i = 1 - b i - c i) →
      (Stab a b c ↔ SIRS.LyapunovStable P ((b, c) : SIRS.State (Fin n))) := by
    intro a b c ha
    rw [hStab]
    constructor
    · intro h ε hε
      obtain ⟨η, hη, H⟩ := h ε hε
      refine ⟨η / 2, half_pos hη, fun u hu h0 hd t ht => ?_⟩
      have hd' := (distlt (u 0).1 (u 0).2 b c _ (half_pos hη)).1 hd
      refine (distlt (u t).1 (u t).2 b c _ hε).2 fun i =>
        (H _ _ _ (ofSol u hu h0) (fun i => ⟨?_, ?_, ?_⟩) t ht i).2
      · have h1 := abs_lt.1 (hd' i).1
        have h2 := abs_lt.1 (hd' i).2
        rw [ha i, abs_lt]
        constructor <;> linarith
      · exact (hd' i).1.trans (half_lt_self hη)
      · exact (hd' i).2.trans (half_lt_self hη)
    · intro h ε hε
      obtain ⟨η, hη, H⟩ := h (ε / 2) (half_pos hε)
      refine ⟨η, hη, fun x y z hs hd t ht i => ?_⟩
      obtain ⟨hu, h0, hx⟩ := toSol x y z hs
      have h3 := (distlt (y t) (z t) b c _ (half_pos hε)).1 (H _ hu h0
        ((distlt (y 0) (z 0) b c _ hη).2 fun i => (hd i).2) t ht) i
      have h1 := abs_lt.1 h3.1
      have h2 := abs_lt.1 h3.2
      refine ⟨?_, h3.1.trans (half_lt_self hε), h3.2.trans (half_lt_self hε)⟩
      rw [ha i, hx t ht i, abs_lt]
      constructor <;> linarith
  have df : ∀ i : Fin n, (1 : ℝ) = 1 - 0 - 0 := fun _ => by norm_num
  refine ⟨fun x₀ y₀ z₀ h => ?_, fun hR => ?_, fun hR => ?_⟩
  · rw [hAdm] at h
    have hx0 : ∀ i, x₀ i = 1 - y₀ i - z₀ i := fun i => by linarith [(h i).2.2.2]
    have hadm : SIRS.State.Admissible ((y₀, z₀) : SIRS.State (Fin n)) :=
      ⟨fun i => by change 0 ≤ 1 - y₀ i - z₀ i; rw [← hx0 i]; exact (h i).1,
        fun i => (h i).2.1, fun i => (h i).2.2.1⟩
    obtain ⟨u, hu0, hu, hua, huu⟩ := h1 (y₀, z₀) hadm
    refine ⟨_, _, _, ofSol u hu (hu0 ▸ hadm), ?_, by rw [hu0], by rw [hu0], fun t ht => ?_,
      fun x' y' z' hs hx' hy' hz' t ht => ?_⟩
    · funext i
      simp only [hu0]; exact (hx0 i).symm
    · exact (hAdm _ _ _).2 fun i => ⟨(hua t ht).x_nonneg i, (hua t ht).y_nonneg i,
        (hua t ht).z_nonneg i, by ring⟩
    · obtain ⟨hv, -, hx⟩ := toSol x' y' z' hs
      have h4 := huu _ (by rw [hy', hz']) hv t ht
      have h5 : y' t = (u t).1 := congrArg Prod.fst h4
      have h6 : z' t = (u t).2 := congrArg Prod.snd h4
      refine ⟨funext fun i => ?_, h5, h6⟩
      rw [hx t ht i, h5, h6]
  · obtain ⟨g1, g2, g3⟩ := h2 (hRle hR)
    refine ⟨fun x y z h => g1 _ ((toEnd x y z).1 h).1, (toStab _ _ _ df).2 g2, fun x y z h => ?_⟩
    obtain ⟨hu, h0, -⟩ := toSol x y z h
    exact (toConv _ _ _ _ _ _ h df).2 (g3 _ hu h0)
  · obtain ⟨g1, g2, ⟨b, c⟩, he, huniq, hst, hconv⟩ := h3 (hRgt.1 hR)
    refine ⟨fun h => g1 ((toStab _ _ _ df).1 h), fun x y z h => ?_,
      fun i => 1 - b i - c i, b, c, (toEnd _ _ _).2 ⟨he, fun _ => rfl⟩, fun a' b' c' h => ?_,
      fun i => ⟨he.x_pos hP i, he.y_pos hP i, he.z_pos hP i⟩,
      (toStab _ _ _ fun _ => rfl).2 hst, fun x y z h hy => ?_⟩
    · obtain ⟨hu, h0, -⟩ := toSol x y z h
      rw [toConv _ _ _ _ _ _ h df]
      constructor
      · intro hl
        by_contra! hy
        have h7 := tendsto_nhds_unique hl (hconv _ hu h0 (Function.ne_iff.2 hy))
        exact he.y_ne_zero (congrArg Prod.fst h7).symm
      · intro hy
        exact g2 _ hu h0 (funext hy)
    · obtain ⟨he', hx⟩ := (toEnd _ _ _).1 h
      have h8 := huniq _ he'
      have h9 : b' = b := congrArg Prod.fst h8
      have h10 : c' = c := congrArg Prod.snd h8
      exact ⟨funext fun i => by rw [hx i, h9, h10], h9, h10⟩
    · obtain ⟨hu, h0, -⟩ := toSol x y z h
      exact (toConv _ _ _ _ _ _ h fun _ => rfl).2 (hconv _ hu h0 (Function.ne_iff.2 hy))

/-- The abbreviations in `threshold_plain` are satisfiable: take the right-hand sides themselves. -/
theorem abbreviations_ok {α : Sort*} (p : α → Prop) : ∃ q : α → Prop, ∀ a, q a ↔ p a :=
  ⟨p, fun _ => Iff.rfl⟩

/-- `V` without definitions of the repository, with `V'` written out. -/
theorem V_plain (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (γ δ : Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hirr : ∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j)
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (a b c : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ c i ∧ a i + b i + c i = 1) (hne : ∃ i, b i ≠ 0)
    (heq : ∀ i, a i * ∑ j, W i j * b j - γ i * b i = 0 ∧ γ i * b i - δ i * c i = 0) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧
      ∀ V V' : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
      (∀ x y z, V x y z = ∑ i, w i * ((x i - a i - a i * Real.log (x i / a i))
        + (y i - b i - b i * Real.log (y i / b i))
        + b i * (z i * Real.log (z i / c i) - z i + c i))) →
      (∀ x y z, V' x y z = ∑ i, w i * (
          (1 - a i / x i) * (-(x i * ∑ j, W i j * y j) + δ i * z i)
        + (1 - b i / y i) * (x i * ∑ j, W i j * y j - γ i * y i)
        + b i * Real.log (z i / c i) * (γ i * y i - δ i * z i))) →
      (∀ x y z, (∀ i, 0 < x i ∧ 0 < y i ∧ 0 < z i ∧ x i + y i + z i = 1) →
        0 ≤ V x y z ∧ (V x y z = 0 ↔ x = a ∧ y = b ∧ z = c) ∧
        V' x y z ≤ 0 ∧ (V' x y z = 0 ↔ x = a ∧ y = b ∧ z = c)) ∧
      ∀ x y z : ℝ → Fin n → ℝ, (∀ i, 0 ≤ x 0 i ∧ 0 ≤ y 0 i ∧ 0 ≤ z 0 i) → (∃ i, y 0 i ≠ 0) →
        (∀ t, 0 ≤ t → ∀ i, x t i + y t i + z t i = 1) →
        (∀ t, 0 ≤ t → ∀ i,
          HasDerivWithinAt (fun τ => y τ i) (x t i * ∑ j, W i j * y t j - γ i * y t i) (Set.Ici 0) t ∧
          HasDerivWithinAt (fun τ => z τ i) (γ i * y t i - δ i * z t i) (Set.Ici 0) t) →
        ∀ t, 0 < t → (∀ i, 0 < x t i ∧ 0 < y t i ∧ 0 < z t i) ∧
          HasDerivAt (fun τ => V (x τ) (y τ) (z τ)) (V' (x t) (y t) (z t)) t := by
  let P : SIRS.Params (Fin n) := ⟨W, γ, δ⟩
  have hP : P.Valid := ⟨(irr_iff W).2 ⟨hW, hirr⟩, hγ, hδ⟩
  let e : SIRS.State (Fin n) := (b, c)
  have hea : ∀ i, e.x i = a i := fun i => by
    change 1 - b i - c i = a i; linarith [(h0 i).2.2.2]
  have he : P.IsEndemic e := ⟨⟨fun i => by rw [hea i]; exact (h0 i).1, fun i => (h0 i).2.1,
    fun i => (h0 i).2.2.1⟩, Function.ne_iff.2 hne, Prod.ext (funext fun i => by
      change e.x i * _ - _ = 0
      rw [hea i]; exact (heq i).1) (funext fun i => (heq i).2)⟩
  have heI := he.inner hP
  obtain ⟨w, hw, hbal⟩ := he.exists_weights hP
  refine ⟨w, hw, fun V V' hV hV' => ?_⟩
  have kV : ∀ x y z, (∀ i, x i + y i + z i = 1) → V x y z = SIRS.entropyV w e (y, z) := by
    intro x y z h
    rw [hV]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : SIRS.State.x ((y, z) : SIRS.State (Fin n)) i = x i := by
      change 1 - y i - z i = x i; linarith [h i]
    rw [this, hea i]; rfl
  have kV' : ∀ x y z, (∀ i, x i + y i + z i = 1) → V' x y z = SIRS.entropyVdot P w e (y, z) := by
    intro x y z h
    rw [hV']
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx : SIRS.State.x ((y, z) : SIRS.State (Fin n)) i = x i := by
      change 1 - y i - z i = x i; linarith [h i]
    simp only [SIRS.Params.dy, SIRS.Params.dz]
    rw [hx, hea i]
    simp only [SIRS.State.y, SIRS.State.z, P, e]
    ring
  constructor
  · intro x y z h
    have hs := fun i => (h i).2.2.2
    have hx : ∀ i, SIRS.State.x ((y, z) : SIRS.State (Fin n)) i = x i := fun i => by
      change 1 - y i - z i = x i; linarith [hs i]
    have hI : ((y, z) : SIRS.State (Fin n)) ∈ SIRS.Inner (Fin n) :=
      ⟨fun i => by rw [hx i]; exact (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1⟩
    have hiff : ((y, z) : SIRS.State (Fin n)) = e ↔ x = a ∧ y = b ∧ z = c := by
      constructor
      · intro h
        have h1 : y = b := congrArg Prod.fst h
        have h2 : z = c := congrArg Prod.snd h
        refine ⟨funext fun i => ?_, h1, h2⟩
        rw [← hx i, ← hea i, h]
      · rintro ⟨-, rfl, rfl⟩; rfl
    rw [kV x y z hs, kV' x y z hs, ← hiff]
    by_cases hc : ((y, z) : SIRS.State (Fin n)) = e
    · rw [hc]; simp [SIRS.entropyV_self w heI, he.entropyVdot_self w]
    · have h1 := SIRS.entropyV_pos hw heI hI hc
      have h2 := SIRS.entropyVdot_neg hP he.stationary hw hbal heI.1 heI.2.1 heI.2.2 hI.1 hI.2.1
        hI.2.2 hc
      exact ⟨h1.le, iff_of_false h1.ne' hc, h2.le, iff_of_false h2.ne hc⟩
  · intro x y z hz0 hy0 hs hd t ht
    have hxt : ∀ t, 0 ≤ t → ∀ i, SIRS.State.x ((y t, z t) : SIRS.State (Fin n)) i = x t i :=
      fun t ht i => by change 1 - y t i - z t i = x t i; linarith [hs t ht i]
    have hu : P.IsSolution (fun t => (y t, z t)) := (sol_iff P _).2 fun t ht i => by
      have := hd t ht i
      rw [← hxt t ht i] at this
      exact this
    have ha : SIRS.State.Admissible ((y 0, z 0) : SIRS.State (Fin n)) :=
      ⟨fun i => by rw [hxt 0 le_rfl i]; exact (hz0 i).1, fun i => (hz0 i).2.1, fun i => (hz0 i).2.2⟩
    have hy : SIRS.State.y ((y 0, z 0) : SIRS.State (Fin n)) ≠ 0 := Function.ne_iff.2 hy0
    have p1 := hu.x_pos hP ha hy ht
    have p2 := hu.y_pos hP ha hy ht
    have p3 := hu.z_pos hP ha hy ht
    refine ⟨fun i => ⟨by rw [← hxt t ht.le i]; exact p1 i, p2 i, p3 i⟩, ?_⟩
    have hder := (SIRS.hasDerivWithinAt_entropyV (c := w) hu heI.1 heI.2.1 heI.2.2 ht.le
      p1 p2 p3).hasDerivAt (Ici_mem_nhds ht)
    rw [kV' _ _ _ (hs t ht.le)]
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds ht] with τ hτ
    exact kV _ _ _ (hs τ hτ)

/-! ### Own examples: two cities, `W = 1` everywhere, `δ = 1`; `γ = 2` (`R0 = 1`), `γ = 1` (`R0 = 2`) -/

def W2 : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1

theorem W2_irr : ∀ i j, Relation.TransGen (fun a b => 0 < W2 a b) i j :=
  fun _ _ => .single one_pos

/-- All hypotheses of `threshold_plain` hold and the case `R0 ≤ 1` is entered, with `R0 = 1`. -/
theorem own_critical :
    (∀ k : ℂ, (∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ i, ∑ j, ((W2 i j / 2 : ℝ) : ℂ) * w j = k * w i) → ‖k‖ ≤ 1)
    ∧ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ i, ∑ j, ((W2 i j / 2 : ℝ) : ℂ) * w j = 1 * w i := by
  constructor
  · rintro k ⟨w, hw, h⟩
    have h0 := h 0
    have h1 := h 1
    simp only [W2, Fin.sum_univ_two] at h0 h1
    by_cases hk : k = 0
    · simp [hk]
    have h01 : w 0 = w 1 := mul_left_cancel₀ hk (h0.symm.trans h1)
    have hw0 : w 0 ≠ 0 := fun hz => hw (funext fun i => by fin_cases i <;> simp [hz, ← h01])
    have : k = 1 := by
      apply mul_right_cancel₀ hw0
      rw [← h0, ← h01]; push_cast; ring
    simp [this]
  · exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), fun i => by
      simp [W2]⟩

theorem own_critical_applies (x y z : ℝ → Fin 2 → ℝ)
    (h0 : ∀ i, 0 ≤ x 0 i ∧ 0 ≤ y 0 i ∧ 0 ≤ z 0 i ∧ x 0 i + y 0 i + z 0 i = 1)
    (hs : ∀ t, 0 ≤ t → ∀ i, x t i + y t i + z t i = 1)
    (hd : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun τ => y τ i) (x t i * ∑ j, W2 i j * y t j - 2 * y t i) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun τ => z τ i) (2 * y t i - 1 * z t i) (Set.Ici 0) t) (i : Fin 2) :
    Tendsto (fun t => y t i) atTop (𝓝 0) :=
  ((((threshold_plain 2 W2 (fun _ => 2) (fun _ => 1) (fun _ _ => zero_le_one) W2_irr
    (fun _ => two_pos) (fun _ => one_pos) _ (fun _ => Iff.rfl) _ (fun _ _ _ => Iff.rfl)
    _ (fun _ _ _ => Iff.rfl) _ (fun _ _ _ => Iff.rfl) _ (fun _ _ _ => Iff.rfl)
    _ (fun _ _ _ _ _ _ => Iff.rfl)).2.1 own_critical.1).2.2 x y z ⟨h0, hs, hd⟩) i).2.1

/-- `R0 = 2`: every solution with infection converges to `(1/2, 1/4, 1/4)`, computed by hand. -/
theorem own_super (x y z : ℝ → Fin 2 → ℝ)
    (h0 : ∀ i, 0 ≤ x 0 i ∧ 0 ≤ y 0 i ∧ 0 ≤ z 0 i ∧ x 0 i + y 0 i + z 0 i = 1)
    (hs : ∀ t, 0 ≤ t → ∀ i, x t i + y t i + z t i = 1)
    (hd : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun τ => y τ i) (x t i * ∑ j, W2 i j * y t j - 1 * y t i) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun τ => z τ i) (1 * y t i - 1 * z t i) (Set.Ici 0) t)
    (hy : ∃ i, y 0 i ≠ 0) (i : Fin 2) :
    Tendsto (fun t => x t i) atTop (𝓝 (1 / 2)) ∧ Tendsto (fun t => y t i) atTop (𝓝 (1 / 4)) := by
  obtain ⟨-, -, a, b, c, -, huniq, -, -, hconv⟩ :=
    (threshold_plain 2 W2 (fun _ => 1) (fun _ => 1) (fun _ _ => zero_le_one) W2_irr
    (fun _ => one_pos) (fun _ => one_pos) _ (fun _ => Iff.rfl) _ (fun _ _ _ => Iff.rfl)
    _ (fun _ _ _ => Iff.rfl) _ (fun _ _ _ => Iff.rfl) _ (fun _ _ _ => Iff.rfl)
    _ (fun _ _ _ _ _ _ => Iff.rfl)).2.2 ⟨2, ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0),
      fun i => by simp [W2]⟩, by norm_num⟩
  obtain ⟨rfl, rfl, rfl⟩ := huniq (fun _ => 1 / 2) (fun _ => 1 / 4) (fun _ => 1 / 4)
    ⟨fun _ => by norm_num, ⟨0, by norm_num⟩, fun _ => by simp [W2]⟩
  exact ⟨(hconv x y z ⟨h0, hs, hd⟩ hy i).1, (hconv x y z ⟨h0, hs, hd⟩ hy i).2.1⟩

/-! ### Edge cases -/

/-- No city: valid, `R0 = 0`, one state. -/
theorem zero_cities (P : SIRS.Params (Fin 0)) :
    P.Valid ∧ P.R0 = 0 ∧ (∀ s t : SIRS.State (Fin 0), s = t) ∧ ∀ e, ¬ P.IsEndemic e := by
  refine ⟨⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩, ?_,
    fun s t => Subsingleton.elim _ _, fun e he => he.y_ne_zero (Subsingleton.elim _ _)⟩
  unfold SIRS.Params.R0
  exact spectralRadius_of_subsingleton _

/-- One city: valid means `0 < W`, `0 < γ`, `0 < δ`. -/
theorem one_city (P : SIRS.Params (Fin 1)) :
    P.Valid ↔ 0 < P.W 0 0 ∧ 0 < P.γ 0 ∧ 0 < P.δ 0 := by
  constructor
  · intro h
    refine ⟨?_, h.γ_pos 0, h.δ_pos 0⟩
    obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 (((irr_iff P.W).1 h.irreducible).2 0 0)
    rwa [Subsingleton.elim b 0] at hb
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(irr_iff _).2 ⟨fun i j => ?_, fun i j => .single ?_⟩, fun i => ?_, fun i => ?_⟩
    all_goals first | rw [Subsingleton.elim i 0, Subsingleton.elim j 0] | rw [Subsingleton.elim i 0]
    all_goals first | exact h1.le | assumption

/-- In Lean the function `V` with `log 0 = 0` is finite on the boundary: this value is not the true one. -/
theorem V_boundary : (0 : ℝ) - 1/2 - 1/2 * Real.log (0 / (1/2)) = -1/2 := by simp; norm_num

#print axioms irr_iff
#print axioms sol_iff
#print axioms threshold_plain
#print axioms SIRS.thresholdTheorem
#print axioms SIRS.exists_lyapunov_function
#print axioms SIRS.R0_le_one_iff
#print axioms SIRS.Examples.ringCritical_R0
#print axioms SIRS.Examples.ringCritical_extinction
#print axioms SIRS.Examples.ringSlow_stable
#print axioms V_plain
#print axioms own_critical_applies
#print axioms own_super
#print axioms zero_cities
#print axioms one_city
