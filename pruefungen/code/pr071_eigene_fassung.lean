import SIRS.Unified.SpecialCases

/-!
Review of pull request 71: the claimed theorem once more, written from the plain text with nothing but
Mathlib notions, coordinate by coordinate, and derived from `SIRS.Unified.thresholdTheorem`.

Differences on purpose, each a check of a definition of the reviewed files:
* no Lipschitz condition on `g`, and nothing is assumed about `g y` for `y < 0`;
* the disease-free state is not a formula but any admissible equilibrium without infection;
* `R0` is spoken of through the complex eigenvalues of the matrix `x0 i * W i j / (γ j + μI j)`;
* irreducibility is a chain of positive entries of `W` between any two cities;
* a solution is, by definition, one that stays admissible.

Run on commit 6f201be from `lean/`, after a build: `lake env lean ../pruefungen/code/pr071_eigene_fassung.lean`
-/

open Filter Topology Set

namespace Review

structure Rates (n : ℕ) where
  W : Fin n → Fin n → ℝ
  g : Fin n → Fin n → ℝ → ℝ
  (γ δ ν μS μI μR : Fin n → ℝ)

variable {n : ℕ}

structure Assumptions (R : Rates n) : Prop where
  W_nonneg : ∀ i j, 0 ≤ R.W i j
  W_chain : ∀ i j, Relation.TransGen (fun a b => 0 < R.W a b) i j
  γ_pos : ∀ i, 0 < R.γ i
  δ_pos : ∀ i, 0 < R.δ i
  ν_nonneg : ∀ i, 0 ≤ R.ν i
  μS_nonneg : ∀ i, 0 ≤ R.μS i
  μS_le_μI : ∀ i, R.μS i ≤ R.μI i
  μS_le_μR : ∀ i, R.μS i ≤ R.μR i
  fast : ∀ i, R.ν i > R.γ i → R.μR i ≤ R.μI i
  closed : ∀ i, R.μS i = 0 → R.μI i = 0 ∧ R.μR i = 0
  g_zero : ∀ i j, R.g i j 0 = 0
  g_increasing : ∀ i j a b, 0 ≤ a → a ≤ b → R.g i j a ≤ R.g i j b
  g_ratio : ∀ i j a b, 0 < a → a ≤ b → R.g i j b / b ≤ R.g i j a / a
  g_slope : ∀ i j, Tendsto (fun y => R.g i j y / y) (𝓝[>] 0) (𝓝 1)

/-- Nonnegative numbers; a city without births has size `1`. -/
def Adm (R : Rates n) (x y z : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ (R.μS i = 0 → x i + y i + z i = 1)

def rhsX (R : Rates n) (x y z : Fin n → ℝ) (i : Fin n) : ℝ :=
  R.μS i * (1 - x i) - R.ν i * x i + R.δ i * z i - x i * ∑ j, R.W i j * R.g i j (y j)
def rhsY (R : Rates n) (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i * ∑ j, R.W i j * R.g i j (y j) - (R.γ i + R.μI i) * y i
def rhsZ (R : Rates n) (x y z : Fin n → ℝ) (i : Fin n) : ℝ :=
  R.γ i * y i + R.ν i * x i - (R.δ i + R.μR i) * z i

def Equilibrium (R : Rates n) (x y z : Fin n → ℝ) : Prop :=
  Adm R x y z ∧ ∀ i, rhsX R x y z i = 0 ∧ rhsY R x y i = 0 ∧ rhsZ R x y z i = 0

def Solution (R : Rates n) (x y z : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → Adm R (x t) (y t) (z t) ∧ ∀ i,
    HasDerivWithinAt (fun τ => x τ i) (rhsX R (x t) (y t) (z t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun τ => y τ i) (rhsY R (x t) (y t) i) (Ici 0) t ∧
    HasDerivWithinAt (fun τ => z τ i) (rhsZ R (x t) (y t) (z t) i) (Ici 0) t

def Near (r : ℝ) (x y z X Y Z : Fin n → ℝ) : Prop :=
  ∀ i, |x i - X i| < r ∧ |y i - Y i| < r ∧ |z i - Z i| < r

def Stable (R : Rates n) (X Y Z : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ x y z, Solution R x y z → Near η (x 0) (y 0) (z 0) X Y Z →
    ∀ t, 0 ≤ t → Near ε (x t) (y t) (z t) X Y Z

def GoesTo (x y z : ℝ → Fin n → ℝ) (X Y Z : Fin n → ℝ) : Prop :=
  ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (X i)) ∧ Tendsto (fun t => y t i) atTop (𝓝 (Y i)) ∧
    Tendsto (fun t => z t i) atTop (𝓝 (Z i))

/-- `k` is an eigenvalue of the matrix `x0 i * W i j / (γ j + μI j)`. -/
def Eigen (R : Rates n) (X0 : Fin n → ℝ) (k : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i, ∑ j, ((X0 i * R.W i j / (R.γ j + R.μI j) : ℝ) : ℂ) * v j = k * v i

/-- The claimed theorem. -/
def Claim (R : Rates n) (X0 Z0 : Fin n → ℝ) : Prop :=
  (∀ a b c, Adm R a b c → ∃ x y z, x 0 = a ∧ y 0 = b ∧ z 0 = c ∧ Solution R x y z ∧
    ∀ x' y' z', x' 0 = a → y' 0 = b → z' 0 = c → Solution R x' y' z' →
      ∀ t, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t) ∧
  ((∀ k, Eigen R X0 k → ‖k‖ ≤ 1) →
    (∀ x y z, Equilibrium R x y z → y = 0) ∧ Stable R X0 0 Z0 ∧
    ∀ x y z, Solution R x y z → GoesTo x y z X0 0 Z0) ∧
  ((∃ k, Eigen R X0 k ∧ 1 < ‖k‖) →
    ¬ Stable R X0 0 Z0 ∧
    ∃ X Y Z, Equilibrium R X Y Z ∧ Y ≠ 0 ∧
      (∀ x y z, Equilibrium R x y z → y ≠ 0 → x = X ∧ y = Y ∧ z = Z) ∧ Stable R X Y Z ∧
      ∀ x y z, Solution R x y z → y 0 ≠ 0 → GoesTo x y z X Y Z)

/-! ### Derivation -/

/-- `IsSaturating.lipschitz` costs nothing: freezing `g` for `y < 0` makes it Lipschitz. -/
theorem saturating_max {g : ℝ → ℝ} (h0 : g 0 = 0) (hi : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b)
    (hr : ∀ a b, 0 < a → a ≤ b → g b / b ≤ g a / a)
    (hs : Tendsto (fun y => g y / y) (𝓝[>] 0) (𝓝 1)) :
    SIRS.Unified.IsSaturating fun y => g (max y 0) := by
  have hle : ∀ y, 0 < y → g y / y ≤ 1 := fun y hy => by
    refine ge_of_tendsto hs ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with a ha using hr a y ha.1 ha.2.le
  -- on `[0, ∞)`: `0 ≤ g b - g a ≤ b - a`
  have hL : ∀ a b, 0 ≤ a → a ≤ b → g b - g a ≤ b - a := fun a b ha hab => by
    rcases ha.eq_or_lt with rfl | ha
    · rcases hab.eq_or_lt with rfl | hb
      · simp
      · have := hle b hb
        rw [div_le_one hb] at this
        rw [h0]; linarith
    · have hb := ha.trans_le hab
      have h1 := hr a b ha hab
      have h2 := hle a ha
      have e1 : g b = g b / b * b := by field_simp
      have e2 : g a = g a / a * a := by field_simp
      have h3 := mul_le_mul_of_nonneg_right h1 hb.le
      have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hab)
      rw [e1]
      nlinarith
  refine ⟨by simp [h0], fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, hs.congr' ?_, ?_⟩
  · have ha : 0 ≤ a := ha
    simpa [max_eq_left ha, max_eq_left (ha.trans hab)] using hi a b ha hab
  · have ha : 0 < a := ha
    have hb : 0 < b := hb
    simpa [max_eq_left ha.le, max_eq_left hb.le] using hr a b ha hab
  · filter_upwards [self_mem_nhdsWithin] with a ha
    rw [max_eq_left (le_of_lt ha)]
  · have h1 : LipschitzWith 1 fun y => g (max y 0) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have key : ∀ a b : ℝ, a ≤ b → |g (max a 0) - g (max b 0)| ≤ |a - b| := fun a b hab => by
        have h1 := hi _ _ (le_max_right a 0) (max_le_max_right 0 hab)
        have h2 := hL _ _ (le_max_right a 0) (max_le_max_right 0 hab)
        have h3 : max b 0 - max a 0 ≤ b - a := by
          rcases le_total a 0 with h | h <;> rcases le_total b 0 with h' | h' <;>
            simp [h, h'] <;> linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total a b with h | h
      · exact key a b h
      · rw [abs_sub_comm, abs_sub_comm a b]; exact key b a h
    exact h1.locallyLipschitz

/-- The rates as the reviewed files want them. -/
def toP (R : Rates n) : SIRS.Unified.Params (Fin n) where
  W := Matrix.of R.W
  g i j y := R.g i j (max y 0)
  γ := R.γ
  δ := R.δ
  ν := R.ν
  μS := R.μS
  μI := R.μI
  μR := R.μR

theorem toP_valid {R : Rates n} (h : Assumptions R) : (toP R).Valid where
  irreducible := by
    refine ⟨h.W_nonneg, fun i j => ?_⟩
    let _ : Quiver (Fin n) := Matrix.toQuiver (Matrix.of R.W)
    induction h.W_chain i j with
    | single hab => exact ⟨Quiver.Hom.toPath (PLift.up hab), Nat.one_pos⟩
    | tail _ hbc ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p.cons (PLift.up hbc), Nat.succ_pos _⟩
  saturating i j := saturating_max (h.g_zero i j) (h.g_increasing i j) (h.g_ratio i j) (h.g_slope i j)
  γ_pos := h.γ_pos
  δ_pos := h.δ_pos
  ν_nonneg := h.ν_nonneg
  μS_nonneg := h.μS_nonneg
  μS_le_μI := h.μS_le_μI
  μS_le_μR := h.μS_le_μR
  μR_le_μI := h.fast
  closed := h.closed

theorem field_eq (R : Rates n) {x y z : Fin n → ℝ} (h : Adm R x y z) :
    (toP R).field (x, y, z) = (rhsX R x y z, rhsY R x y, rhsZ R x y z) := by
  have h1 : ∀ i j, R.g i j (max (y j) 0) = R.g i j (y j) := fun i j => by
    rw [max_eq_left (h j).2.1]
  have h2 : ∀ i, (toP R).newInfections (x, y, z) i = x i * ∑ j, R.W i j * R.g i j (y j) := fun i => by
    change x i * ∑ j, R.W i j * R.g i j (max (y j) 0) = _
    simp only [h1]
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · change R.μS i * (1 - x i) - R.ν i * x i + R.δ i * z i - _ = _
    rw [h2]; rfl
  · change _ - (R.γ i + R.μI i) * y i = _
    rw [h2]; rfl

theorem equilibrium_iff (R : Rates n) (x y z : Fin n → ℝ) :
    Equilibrium R x y z ↔ (x, y, z) ∈ (toP R).admissible ∧ (toP R).field (x, y, z) = 0 := by
  refine and_congr_right fun h => ?_
  rw [field_eq R h]
  constructor
  · exact fun h => Prod.ext (funext fun i => (h i).1)
      (Prod.ext (funext fun i => (h i).2.1) (funext fun i => (h i).2.2))
  · exact fun h i => ⟨congrFun (congrArg Prod.fst h) i, congrFun (congrArg (fun s => s.2.1) h) i,
      congrFun (congrArg (fun s => s.2.2) h) i⟩

theorem solution_iff {R : Rates n} (hR : Assumptions R) (u : ℝ → SIRS.Unified.State (Fin n)) :
    Solution R (fun t => (u t).1) (fun t => (u t).2.1) (fun t => (u t).2.2) ↔
      SIRS.Solves (toP R).field u ∧ u 0 ∈ (toP R).admissible := by
  constructor
  · refine fun h => ⟨fun t ht => ?_, (h 0 le_rfl).1⟩
    obtain ⟨h1, h2⟩ := h t ht
    have h3 := field_eq R h1
    change (toP R).field (u t) = _ at h3
    rw [h3]
    exact (hasDerivWithinAt_pi.2 fun i => (h2 i).1).prodMk
      ((hasDerivWithinAt_pi.2 fun i => (h2 i).2.1).prodMk (hasDerivWithinAt_pi.2 fun i => (h2 i).2.2))
  · rintro ⟨h, h0⟩ t ht
    -- admissibility for all times is part of the theorem itself
    obtain ⟨v, hv0, -, hv, huniq⟩ := (SIRS.Unified.thresholdTheorem n _ (toP_valid hR)).1 _ h0
    have h1 : u t ∈ (toP R).admissible := huniq u rfl h t ht ▸ hv t ht
    have h2 := h t ht
    have h3 := field_eq R (x := (u t).1) (y := (u t).2.1) (z := (u t).2.2) h1
    change (toP R).field (u t) = _ at h3
    rw [h3] at h2
    exact ⟨h1, fun i => ⟨hasDerivWithinAt_pi.1 h2.fst i, hasDerivWithinAt_pi.1 h2.snd.fst i,
      hasDerivWithinAt_pi.1 h2.snd.snd i⟩⟩

theorem near_iff {r : ℝ} (hr : 0 < r) (s e : SIRS.Unified.State (Fin n)) :
    dist s e < r ↔ Near r s.1 s.2.1 s.2.2 e.1 e.2.1 e.2.2 := by
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_pi_lt_iff hr, dist_pi_lt_iff hr,
    dist_pi_lt_iff hr]
  simp only [Real.dist_eq, Near]
  exact ⟨fun h i => ⟨h.1 i, h.2.1 i, h.2.2 i⟩,
    fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩⟩

theorem stable_iff {R : Rates n} (hR : Assumptions R) (e : SIRS.Unified.State (Fin n)) :
    Stable R e.1 e.2.1 e.2.2 ↔ SIRS.StableIn (toP R).field (toP R).admissible e := by
  constructor
  · intro h ε hε
    obtain ⟨η, hη, h1⟩ := h ε hε
    exact ⟨η, hη, fun u hu h0 hd t ht => (near_iff hε _ _).2
      (h1 _ _ _ ((solution_iff hR u).2 ⟨hu, h0⟩) ((near_iff hη _ _).1 hd) t ht)⟩
  · intro h ε hε
    obtain ⟨η, hη, h1⟩ := h ε hε
    refine ⟨η, hη, fun x y z hs hd t ht => ?_⟩
    obtain ⟨h2, h3⟩ := (solution_iff hR fun t => (x t, y t, z t)).1 hs
    exact (near_iff hε _ _).1 (h1 _ h2 h3 ((near_iff hη _ _).2 hd) t ht)

theorem goesTo_iff (u : ℝ → SIRS.Unified.State (Fin n)) (e : SIRS.Unified.State (Fin n)) :
    GoesTo (fun t => (u t).1) (fun t => (u t).2.1) (fun t => (u t).2.2) e.1 e.2.1 e.2.2 ↔
      Tendsto u atTop (𝓝 e) := by
  rw [Prod.tendsto_iff, Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds, tendsto_pi_nhds]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩,
    fun h i => ⟨h.1 i, h.2.1 i, h.2.2 i⟩⟩

/-- The formula `x₀` is right, and it is the only possible disease-free state. -/
theorem diseaseFree_unique {R : Rates n} (hR : Assumptions R) {X0 Z0 : Fin n → ℝ}
    (h : Equilibrium R X0 0 Z0) : (toP R).diseaseFree = (X0, 0, Z0) := by
  have hP := toP_valid hR
  obtain ⟨h1, h2⟩ := (equilibrium_iff R X0 0 Z0).1 h
  have h3 := SIRS.Unified.tendsto_of_not_infected hP (SIRS.solves_const h2) h1
    (fun ⟨i, hi⟩ => hi rfl)
  exact tendsto_nhds_unique h3 tendsto_const_nhds

/-- There always is one, so the hypothesis of `claim` below is never empty. -/
theorem exists_diseaseFree {R : Rates n} (hR : Assumptions R) : ∃ X0 Z0, Equilibrium R X0 0 Z0 :=
  ⟨_, _, (equilibrium_iff R _ 0 _).2 ⟨(toP_valid hR).diseaseFree_mem, (toP_valid hR).field_diseaseFree⟩⟩

theorem eigen_iff {R : Rates n} {X0 : Fin n → ℝ} (hx : (toP R).x₀ = X0) (k : ℂ) :
    Eigen R X0 k ↔ k ∈ spectrum ℂ ((toP R).nextGen.map (algebraMap ℝ ℂ)) := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · rintro ⟨v, hv, h⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (funext fun i => ?_), hv⟩)
    rw [Matrix.mulVecLin_apply]
    subst hx
    exact h i
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨h1, h2⟩ := Module.End.hasEigenvector_iff.1 hv
    refine ⟨v, h2, fun i => ?_⟩
    have h3 := congrFun (Module.End.mem_eigenspace_iff.1 h1) i
    rw [Matrix.mulVecLin_apply] at h3
    subst hx
    exact h3

/-- **The claimed theorem follows from the Lean theorem of the pull request.** -/
theorem claim {R : Rates n} (hR : Assumptions R) {X0 Z0 : Fin n → ℝ}
    (h0 : Equilibrium R X0 0 Z0) : Claim R X0 Z0 := by
  have hP := toP_valid hR
  have hfree := diseaseFree_unique hR h0
  have hx : (toP R).x₀ = X0 := congrArg Prod.fst hfree
  obtain ⟨h1, h2, h3⟩ := SIRS.Unified.thresholdTheorem n _ hP
  rw [hfree] at h2 h3
  have sol : ∀ x y z, Solution R x y z → SIRS.Solves (toP R).field (fun t => (x t, y t, z t)) ∧
      (x 0, y 0, z 0) ∈ (toP R).admissible := fun x y z h =>
    (solution_iff hR fun t => (x t, y t, z t)).1 h
  have inf : ∀ x y z : Fin n → ℝ, y ≠ 0 ↔ (x, y, z) ∈ SIRS.Unified.infected (Fin n) :=
    fun x y z => Function.ne_iff
  refine ⟨fun a b c h => ?_, fun hk => ?_, fun ⟨k, hk, hk1⟩ => ?_⟩
  · obtain ⟨u, hu0, hu, -, huniq⟩ := h1 (a, b, c) h
    refine ⟨_, _, _, congrArg Prod.fst hu0, congrArg (fun s => s.2.1) hu0,
      congrArg (fun s => s.2.2) hu0, (solution_iff hR u).2 ⟨hu, hu0 ▸ h⟩, fun x y z ha hb hc hs t ht => ?_⟩
    have := huniq (fun t => (x t, y t, z t)) (by simp only [ha, hb, hc]) (sol x y z hs).1 t ht
    exact ⟨congrArg Prod.fst this, congrArg (fun s => s.2.1) this, congrArg (fun s => s.2.2) this⟩
  · have hR0 : (toP R).R0 ≤ 1 := iSup₂_le fun k hk' => by
      rw [quasispectrum_eq_spectrum_union_zero] at hk'
      rcases hk' with hk' | rfl
      · have := hk k ((eigen_iff hx k).2 hk')
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 this
      · simp
    obtain ⟨c1, c2, c3⟩ := h2 hR0
    refine ⟨fun x y z h => ?_, (stable_iff hR _).2 c2, fun x y z h => ?_⟩
    · obtain ⟨h4, h5⟩ := (equilibrium_iff R x y z).1 h
      by_contra hy
      exact c1 _ h4 ((inf x y z).1 hy) h5
    · exact (goesTo_iff (fun t => (x t, y t, z t)) _).2 (c3 _ (sol x y z h).1 (sol x y z h).2)
  · have hR0 : 1 < (toP R).R0 := by
      refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun k _ => ‖k‖ₑ) k
        (spectrum_subset_quasispectrum ℂ _ ((eigen_iff hx k).1 hk)))
      rw [← ofReal_norm]
      exact ENNReal.one_lt_ofReal.2 hk1
    obtain ⟨c1, -, e, he, heI, heF, c3, c4, c5⟩ := h3 hR0
    refine ⟨fun h => c1 ((stable_iff hR _).1 h), e.1, e.2.1, e.2.2,
      (equilibrium_iff R _ _ _).2 ⟨he, heF⟩, (inf _ _ _).2 heI, fun x y z h hy => ?_,
      (stable_iff hR e).2 c4, fun x y z h hy => ?_⟩
    · obtain ⟨h4, h5⟩ := (equilibrium_iff R x y z).1 h
      have := c3 _ h4 ((inf x y z).1 hy) h5
      exact ⟨congrArg Prod.fst this, congrArg (fun s => s.2.1) this, congrArg (fun s => s.2.2) this⟩
    · exact (goesTo_iff (fun t => (x t, y t, z t)) e).2
        (c5 _ (sol x y z h).1 (sol x y z h).2 ((inf _ _ _).1 hy))

end Review

#print axioms Review.claim
#print axioms SIRS.Unified.thresholdTheorem
#print axioms SIRS.Unified.gattiComo_thresholdTheorem
#print axioms SIRS.Unified.demography_thresholdTheorem
#print axioms SIRS.Unified.thresholdLaw_vaccination
#print axioms SIRS.Unified.thresholdLaw_deaths
#print axioms SIRS.Unified.thresholdLaw_saturation
