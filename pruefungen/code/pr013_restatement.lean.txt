import SIRS.TwoCity.ClassicalConvergence

/-!
Reviewer's restatement for pull request 13. Not part of the library and not built by GitHub Actions.

The statements below use only real and complex numbers, sums, `HasDerivAt`, `ContinuousWithinAt` and
`ε`-`T` convergence, none of the definitions of `SIRS/`. The proofs derive them from the theorems of the
pull request. Run from `lean/`:  `lake env lean ../pruefungen/code/pr013_restatement.lean`
-/

namespace Pr013

/-- Weakest notion of a solution: `x + y + z = 1`, continuous at `t = 0` from the right, and the
two differential equations at every `t > 0`. No derivative at `0`, no sign, nothing for `t < 0`. -/
def WeakSol {n : ℕ} (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ) (x y z : Fin n → ℝ → ℝ) : Prop :=
  (∀ i t, 0 ≤ t → x i t + y i t + z i t = 1) ∧
  (∀ i, ContinuousWithinAt (y i) (Set.Ici 0) 0 ∧ ContinuousWithinAt (z i) (Set.Ici 0) 0) ∧
  ∀ i t, 0 < t →
    HasDerivAt (y i) (x i t * (∑ j, W i j * y j t) - γ i * y i t) t ∧
    HasDerivAt (z i) (γ i * y i t - δ i * z i t) t

/-- All fractions nonnegative at time `t`. -/
def Adm {n : ℕ} (x y z : Fin n → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i, 0 ≤ x i t ∧ 0 ≤ y i t ∧ 0 ≤ z i t

/-- Endemic equilibrium, written out. -/
def Equil {n : ℕ} (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ) (x y z : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + y i + z i = 1) ∧ (∃ i, y i ≠ 0) ∧
  ∀ i, x i * (∑ j, W i j * y j) - γ i * y i = 0 ∧ γ i * y i - δ i * z i = 0

/-- `diag(γ)⁻¹ W` has a complex eigenvalue of modulus greater than one. -/
def BigEigenvalue {n : ℕ} (W : Fin n → Fin n → ℝ) (γ : Fin n → ℝ) : Prop :=
  ∃ (k : ℂ) (w : Fin n → ℂ), (∃ i, w i ≠ 0) ∧ 1 < ‖k‖ ∧
    ∀ i, ((γ i : ℂ))⁻¹ * (∑ j, (W i j : ℂ) * w j) = k * w i

/-- `ε`-`T` convergence of all fractions. -/
def Conv {n : ℕ} (x y z : Fin n → ℝ → ℝ) (xs ys zs : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ T, ∀ t, T ≤ t → ∀ i, |x i t - xs i| < ε ∧ |y i t - ys i| < ε ∧ |z i t - zs i| < ε

section Bridge

variable {n : ℕ} {W : Fin n → Fin n → ℝ} {γ δ : Fin n → ℝ} {x y z : Fin n → ℝ → ℝ}

abbrev P (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ) : SIRS.Params (Fin n) := ⟨Matrix.of W, γ, δ⟩
abbrev U (y z : Fin n → ℝ → ℝ) : ℝ → SIRS.State (Fin n) := fun t => (fun i => y i t, fun i => z i t)

/-- "Spectral radius greater than one" says what it should. -/
theorem one_lt_R0_iff : 1 < (P W γ δ).R0 ↔ BigEigenvalue W γ := by
  rw [SIRS.Params.R0, spectralRadius_eq_of_unital]
  simp only [lt_iSup_iff, exists_prop]
  refine exists_congr fun k => ?_
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  have hk : (1 < ‖k‖ₑ) ↔ 1 < ‖k‖ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun h => h.1, fun h => ⟨h, one_pos.trans h⟩⟩
  rw [hk]
  have key : ∀ w : Fin n → ℂ,
      (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) k -
        (Matrix.diagonal (fun i => (γ i)⁻¹) * Matrix.of W).map (algebraMap ℝ ℂ)).mulVec w = 0 ↔
      ∀ i, ((γ i : ℂ))⁻¹ * (∑ j, (W i j : ℂ) * w j) = k * w i := by
    intro w
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, eq_comm,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]
  constructor
  · rintro ⟨⟨w, hw, h⟩, h1⟩
    exact ⟨w, Function.ne_iff.1 hw, h1, (key w).1 h⟩
  · rintro ⟨w, hw, h1, h⟩
    exact ⟨⟨w, Function.ne_iff.2 hw, (key w).2 h⟩, h1⟩

/-- A weak solution is a solution in the sense of the pull request: the one-sided derivative at
`t = 0` comes for free. -/
theorem isSolution (h : WeakSol W γ δ x y z) : (P W γ δ).IsSolution (U y z) := by
  obtain ⟨hs, hc, hd⟩ := h
  have hx : ∀ t, 0 ≤ t → ∀ i, SIRS.State.x (U y z t) i = x i t := fun t ht i => by
    have := hs i t ht
    change 1 - y i t - z i t = x i t
    linarith
  have hpos : ∀ t, 0 < t → HasDerivAt (U y z) ((P W γ δ).field (U y z t)) t := fun t ht => by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_pi.2 fun i => ?_)
    · refine (hd i t ht).1.congr_deriv ?_
      change _ = SIRS.State.x (U y z t) i * (∑ j, W i j * y j t) - γ i * y i t
      rw [hx t ht.le i]
    · exact (hd i t ht).2
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · have hcont : ContinuousWithinAt (U y z) (Set.Ici 0) 0 :=
      (continuousWithinAt_pi.2 fun i => (hc i).1).prodMk (continuousWithinAt_pi.2 fun i => (hc i).2)
    have hcont' := hcont.mono Set.Ioi_subset_Ici_self
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
      (fun t ht => (hpos t ht).differentiableAt.differentiableWithinAt) hcont' self_mem_nhdsWithin ?_
    have h1 : Filter.Tendsto (fun t => (P W γ δ).field (U y z t)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((P W γ δ).field (U y z 0))) :=
      ((P W γ δ).contDiff_field.continuous.tendsto _).comp hcont'
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hpos t ht).deriv.symm
  · exact (hpos t ht).hasDerivWithinAt

theorem admissible (h : WeakSol W γ δ x y z) {t : ℝ} (ht : 0 ≤ t) :
    (U y z t).Admissible ↔ Adm x y z t := by
  have hx : ∀ i, SIRS.State.x (U y z t) i = x i t := fun i => by
    have := h.1 i t ht
    change 1 - y i t - z i t = x i t
    linarith
  exact ⟨fun a i => ⟨hx i ▸ a.x_nonneg i, a.y_nonneg i, a.z_nonneg i⟩,
    fun a => ⟨fun i => (hx i).symm ▸ (a i).1, fun i => (a i).2.1, fun i => (a i).2.2⟩⟩

theorem equil_iff {xs ys zs : Fin n → ℝ} : Equil W γ δ xs ys zs ↔
    (P W γ δ).IsEndemic (ys, zs) ∧ xs = fun i => 1 - ys i - zs i := by
  constructor
  · rintro ⟨h1, ⟨k, hk⟩, h2⟩
    have hx : xs = fun i => 1 - ys i - zs i := funext fun i => by linarith [(h1 i).2.2.2]
    subst hx
    exact ⟨⟨⟨fun i => (h1 i).1, fun i => (h1 i).2.1, fun i => (h1 i).2.2.1⟩,
      fun h => hk (congrFun h k),
      Prod.ext (funext fun i => (h2 i).1) (funext fun i => (h2 i).2)⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨fun i => ⟨h.admissible.x_nonneg i, h.admissible.y_nonneg i, h.admissible.z_nonneg i,
      by ring⟩, Function.ne_iff.1 h.y_ne_zero, fun i => ⟨h.dy_eq_zero i, h.dz_eq_zero i⟩⟩

theorem conv (h : WeakSol W γ δ x y z) {ys zs : Fin n → ℝ}
    (ht : Filter.Tendsto (U y z) Filter.atTop (nhds (ys, zs))) :
    Conv x y z (fun i => 1 - ys i - zs i) ys zs := by
  intro ε hε
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 ht (ε / 2) (by linarith))
  refine ⟨max T 0, fun t ht i => ?_⟩
  have h1 := hT t ((le_max_left _ _).trans ht)
  rw [Prod.dist_eq, max_lt_iff] at h1
  have h2 := (dist_le_pi_dist _ _ i).trans_lt h1.1
  have h3 := (dist_le_pi_dist _ _ i).trans_lt h1.2
  simp only [Real.dist_eq] at h2 h3
  have h4 := h.1 i t ((le_max_right _ _).trans ht)
  rw [abs_lt] at h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Existence, with the strong notion: one-sided derivative at `t = 0` as well. -/
theorem existence (hW : ∀ i j, 0 ≤ W i j) (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (x0 y0 z0 : Fin n → ℝ) (h0 : ∀ i, 0 ≤ x0 i ∧ 0 ≤ y0 i ∧ 0 ≤ z0 i ∧ x0 i + y0 i + z0 i = 1) :
    ∃ x y z : Fin n → ℝ → ℝ, (∀ i, x i 0 = x0 i ∧ y i 0 = y0 i ∧ z i 0 = z0 i) ∧
      WeakSol W γ δ x y z ∧ (∀ t, 0 ≤ t → Adm x y z t) ∧
      ∀ i, HasDerivWithinAt (y i) (x i 0 * (∑ j, W i j * y j 0) - γ i * y i 0) (Set.Ici 0) 0 ∧
        HasDerivWithinAt (z i) (γ i * y i 0 - δ i * z i 0) (Set.Ici 0) 0 := by
  have hx0 : ∀ i, 1 - y0 i - z0 i = x0 i := fun i => by linarith [(h0 i).2.2.2]
  obtain ⟨u, hu0, hu, ha⟩ := SIRS.Params.globalExistence (P := P W γ δ)
    ⟨hW, fun i => (hγ i).le, fun i => (hδ i).le⟩ (y0, z0)
    ⟨fun i => (h0 i).1.trans_eq (hx0 i).symm, fun i => (h0 i).2.1, fun i => (h0 i).2.2.1⟩
  have hy : ∀ t : ℝ, 0 ≤ t → ∀ i, _ := fun t ht i => SIRS.State.hasDerivWithinAt_y (hu t ht) i
  have hz : ∀ t : ℝ, 0 ≤ t → ∀ i, _ := fun t ht i => SIRS.State.hasDerivWithinAt_z (hu t ht) i
  refine ⟨fun i t => (u t).x i, fun i t => (u t).y i, fun i t => (u t).z i, fun i => ?_,
    ⟨fun i t _ => (u t).x_add_y_add_z i, fun i => ⟨(hy 0 le_rfl i).continuousWithinAt,
      (hz 0 le_rfl i).continuousWithinAt⟩, fun i t ht => ⟨(hy t ht.le i).hasDerivAt
        (Ici_mem_nhds ht), (hz t ht.le i).hasDerivAt (Ici_mem_nhds ht)⟩⟩,
    fun t ht i => ⟨(ha t ht).x_nonneg i, (ha t ht).y_nonneg i, (ha t ht).z_nonneg i⟩,
    fun i => ⟨hy 0 le_rfl i, hz 0 le_rfl i⟩⟩
  simp only [hu0]
  exact ⟨hx0 i, rfl, rfl⟩

/-- Irreducible in the textbook sense (no proper set of cities is closed), at least two cities. -/
theorem irreducible_of_sets [Nontrivial (Fin n)] (hW : ∀ i j, 0 ≤ W i j)
    (h : ∀ S : Set (Fin n), S.Nonempty → Sᶜ.Nonempty → ∃ i ∈ S, ∃ j ∉ S, 0 < W i j) :
    (Matrix.of W).IsIrreducible := by
  refine ⟨hW, fun i j => ?_⟩
  let _ := Matrix.toQuiver (Matrix.of W)
  let S : Set (Fin n) := {k | ∃ p : Quiver.Path i k, 0 < p.length}
  have hne : S.Nonempty := by
    obtain ⟨a, ha⟩ := exists_ne i
    obtain ⟨b, hb, c, -, hc⟩ := h {i} ⟨i, rfl⟩ ⟨a, ha⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨c, Quiver.Path.nil.cons ⟨hc⟩, Nat.succ_pos _⟩
  by_contra hj
  obtain ⟨a, ⟨p, hp⟩, b, hb, hab⟩ := h S hne ⟨j, hj⟩
  exact hb ⟨p.cons ⟨hab⟩, Nat.succ_pos _⟩

end Bridge

/-- For two cities irreducible means: both off-diagonal entries are positive. -/
theorem irreducible_two_iff {W : Fin 2 → Fin 2 → ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    (Matrix.of W).IsIrreducible ↔ 0 < W 0 1 ∧ 0 < W 1 0 := by
  constructor
  · intro h
    have hV : (P W 1 1).Valid := ⟨h, fun _ => one_pos, fun _ => one_pos⟩
    exact ⟨SIRS.W_other_pos hV 0, SIRS.W_other_pos hV 1⟩
  · rintro ⟨h01, h10⟩
    refine irreducible_of_sets hW fun S ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a, ha, b, hb, ?_⟩
    have : a ≠ b := fun h => hb (h ▸ ha)
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl this | assumption

/-- **Statement (A)**. -/
theorem A (W : Fin 2 → Fin 2 → ℝ) (γ δ : Fin 2 → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (h01 : 0 < W 0 1) (h10 : 0 < W 1 0) (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR : BigEigenvalue W γ) (h34 : ∀ i, 3 / 4 * γ i ≤ δ i) :
    ∃ xs ys zs : Fin 2 → ℝ, Equil W γ δ xs ys zs ∧
      (∀ x' y' z', Equil W γ δ x' y' z' → x' = xs ∧ y' = ys ∧ z' = zs) ∧
      (∀ x0 y0 z0 : Fin 2 → ℝ,
        (∀ i, 0 ≤ x0 i ∧ 0 ≤ y0 i ∧ 0 ≤ z0 i ∧ x0 i + y0 i + z0 i = 1) →
        ∃ x y z : Fin 2 → ℝ → ℝ, (∀ i, x i 0 = x0 i ∧ y i 0 = y0 i ∧ z i 0 = z0 i) ∧
          WeakSol W γ δ x y z ∧ ∀ t, 0 ≤ t → Adm x y z t) ∧
      ∀ x y z : Fin 2 → ℝ → ℝ, WeakSol W γ δ x y z → Adm x y z 0 → (∃ i, y i 0 ≠ 0) →
        Conv x y z xs ys zs := by
  have hV : (P W γ δ).Valid := ⟨(irreducible_two_iff hW).2 ⟨h01, h10⟩, hγ, hδ⟩
  obtain ⟨⟨⟨ys, zs⟩, he, huniq, hconv⟩, -⟩ :=
    SIRS.twoCity_globallyStable_of_rates hV (one_lt_R0_iff.2 hR) h34
  refine ⟨_, ys, zs, equil_iff.2 ⟨he, rfl⟩, fun x' y' z' h => ?_, fun x0 y0 z0 h0 => ?_,
    fun x y z h h0 hy => conv h (hconv _ (isSolution h) ((admissible h le_rfl).2 h0)
      (Function.ne_iff.2 hy))⟩
  · obtain ⟨h1, rfl⟩ := equil_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq _ h1)
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨x, y, z, h1, h2, h3, -⟩ := existence hW hγ hδ x0 y0 z0 h0
    exact ⟨x, y, z, h1, h2, h3⟩

/-- **Statement (B)**, with the two numbers `Q` written out. -/
theorem B (W : Fin 2 → Fin 2 → ℝ) (γ δ : Fin 2 → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (h01 : 0 < W 0 1) (h10 : 0 < W 1 0) (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (xs ys zs : Fin 2 → ℝ) (he : Equil W γ δ xs ys zs) (Q1 Q2 : ℝ)
    (hQ1 : Q1 = xs 0 * zs 0 * W 0 1 * ys 1 / ((γ 0 + δ 0) * (1 - zs 0) * ys 0))
    (hQ2 : Q2 = xs 1 * zs 1 * W 1 0 * ys 0 / ((γ 1 + δ 1) * (1 - zs 1) * ys 1))
    (h1 : Q1 + Q2 / 4 ≤ 1) (h2 : Q2 + Q1 / 4 ≤ 1)
    (x y z : Fin 2 → ℝ → ℝ) (h : WeakSol W γ δ x y z) (h0 : Adm x y z 0) (hy : ∃ i, y i 0 ≠ 0) :
    Conv x y z xs ys zs := by
  have hV : (P W γ δ).Valid := ⟨(irreducible_two_iff hW).2 ⟨h01, h10⟩, hγ, hδ⟩
  obtain ⟨he', rfl⟩ := equil_iff.1 he
  subst hQ1 hQ2
  refine conv h (SIRS.twoCity_tendsto hV he' (fun i => ?_) (isSolution h)
    ((admissible h le_rfl).2 h0) (Function.ne_iff.2 hy))
  fin_cases i
  · exact h1
  · exact h2

/-- **Statement (C)** for at least two cities, `W` irreducible in the textbook sense. Beyond (C) it
says that *every* weak solution stays admissible. -/
theorem C {n : ℕ} (hn : 2 ≤ n) (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hirr : ∀ S : Set (Fin n), S.Nonempty → Sᶜ.Nonempty → ∃ i ∈ S, ∃ j ∉ S, 0 < W i j)
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) :
    (∀ x0 y0 z0 : Fin n → ℝ,
      (∀ i, 0 ≤ x0 i ∧ 0 ≤ y0 i ∧ 0 ≤ z0 i ∧ x0 i + y0 i + z0 i = 1) →
      ∃ x y z : Fin n → ℝ → ℝ, (∀ i, x i 0 = x0 i ∧ y i 0 = y0 i ∧ z i 0 = z0 i) ∧
        WeakSol W γ δ x y z ∧ ∀ t, 0 ≤ t → Adm x y z t) ∧
    (∀ x y z : Fin n → ℝ → ℝ, WeakSol W γ δ x y z → Adm x y z 0 →
      (∀ t, 0 ≤ t → Adm x y z t) ∧ ((∃ i, y i 0 ≠ 0) → ∀ i t, 0 < t → 0 < y i t)) ∧
    (BigEigenvalue W γ → ∃ xs ys zs : Fin n → ℝ, Equil W γ δ xs ys zs) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hV : (P W γ δ).Valid := ⟨irreducible_of_sets hW hirr, hγ, hδ⟩
  refine ⟨fun x0 y0 z0 h0 => ?_, fun x y z h h0 => ⟨fun t ht => ?_, fun hy i t ht => ?_⟩,
    fun hR => ?_⟩
  · obtain ⟨x, y, z, h1, h2, h3, -⟩ := existence hW hγ hδ x0 y0 z0 h0
    exact ⟨x, y, z, h1, h2, h3⟩
  · exact (admissible h ht).1
      ((isSolution h).admissible hV.nonneg ((admissible h le_rfl).2 h0) ht)
  · exact (isSolution h).y_pos hV ((admissible h le_rfl).2 h0) (Function.ne_iff.2 hy) ht i
  · obtain ⟨⟨ys, zs⟩, he⟩ := SIRS.exists_isEndemic hV (one_lt_R0_iff.2 hR)
    exact ⟨_, ys, zs, equil_iff.2 ⟨he, rfl⟩⟩

/-- The hypotheses of `A` can be met, with explicit numbers (`k = 2`). -/
example : ∃ (W : Fin 2 → Fin 2 → ℝ) (γ δ : Fin 2 → ℝ), (∀ i j, 0 ≤ W i j) ∧ 0 < W 0 1 ∧
    0 < W 1 0 ∧ (∀ i, 0 < γ i) ∧ (∀ i, 0 < δ i) ∧ BigEigenvalue W γ ∧ ∀ i, 3 / 4 * γ i ≤ δ i := by
  refine ⟨![![1, 2], ![3, 1]], ![3 / 2, 2], ![3 / 2, 2], ?_, by norm_num, by norm_num, ?_, ?_,
    ⟨2, ![1, 1], ⟨0, by simp⟩, by norm_num, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  all_goals intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- One city with `W = 0` is *not* `IsIrreducible` in Mathlib's sense. -/
example : ¬(0 : Matrix (Fin 1) (Fin 1) ℝ).IsIrreducible := fun h => by
  have hV : SIRS.Params.Valid (⟨0, 1, 1⟩ : SIRS.Params (Fin 1)) :=
    ⟨h, fun _ => one_pos, fun _ => one_pos⟩
  let _ := Matrix.toQuiver (0 : Matrix (Fin 1) (Fin 1) ℝ)
  obtain ⟨p, hp⟩ := h.connected 0 0
  cases p with
  | nil => exact absurd hp (lt_irrefl 0)
  | cons _ a => exact lt_irrefl _ a.down

end Pr013

#print axioms Pr013.A
#print axioms Pr013.B
#print axioms Pr013.C
#print axioms Pr013.one_lt_R0_iff
#print axioms Pr013.irreducible_two_iff
