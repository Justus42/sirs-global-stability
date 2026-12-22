import SIRS.Demography.Example

/-! Reviewer's file for pull request 37 at a1486cc, part A (births and deaths). Not part of the library.

`Frei.Satz` and `Frei.SatzV` use Mathlib and the few definitions right below, nothing of this
repository. `Frei.satz` and `Frei.satzV` derive them from the theorems under review.
Run in `lean/` after a build: `lake env lean ../pruefungen/code/pr037_frei.lean` -/

open Set Filter Topology

namespace Frei

variable {n : ℕ}

/-- `(x, y, z)` solves the three equations for `t ≥ 0`. Nothing is said about `x + y + z`. -/
def Loest (W : Fin n → Fin n → ℝ) (γ δ μ : Fin n → ℝ) (x y z : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun s => x s i)
      (μ i * (1 - x t i) + δ i * z t i - x t i * ∑ j, W i j * y t j) (Ici 0) t ∧
    HasDerivWithinAt (fun s => y s i)
      (x t i * ∑ j, W i j * y t j - (γ i + μ i) * y t i) (Ici 0) t ∧
    HasDerivWithinAt (fun s => z s i) (γ i * y t i - (δ i + μ i) * z t i) (Ici 0) t

/-- Fractions: nonnegative with sum one. -/
def Zul (x y z : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + y i + z i = 1

/-- All right-hand sides vanish. -/
def Ruhe (W : Fin n → Fin n → ℝ) (γ δ μ : Fin n → ℝ) (x y z : Fin n → ℝ) : Prop :=
  ∀ i, μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j = 0 ∧
    x i * ∑ j, W i j * y j - (γ i + μ i) * y i = 0 ∧ γ i * y i - (δ i + μ i) * z i = 0

/-- Every one of the `3 n` fractions is closer than `ε`. -/
def Nah (ε : ℝ) (x y z a b c : Fin n → ℝ) : Prop :=
  ∀ i, |x i - a i| < ε ∧ |y i - b i| < ε ∧ |z i - c i| < ε

def Stabil (W : Fin n → Fin n → ℝ) (γ δ μ : Fin n → ℝ) (a b c : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ x y z : ℝ → Fin n → ℝ, Loest W γ δ μ x y z → Zul (x 0) (y 0) (z 0) →
    Nah η (x 0) (y 0) (z 0) a b c → ∀ t, 0 ≤ t → Nah ε (x t) (y t) (z t) a b c

def Laeuft (x y z : ℝ → Fin n → ℝ) (a b c : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ T, ∀ t, T ≤ t → Nah ε (x t) (y t) (z t) a b c

/-- `l` is an eigenvalue of the matrix `W i j / (γ j + μ j)`. -/
def Eigenwert (W : Fin n → Fin n → ℝ) (γ μ : Fin n → ℝ) (l : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i, ∑ j, ((W i j / (γ j + μ j) : ℝ) : ℂ) * v j = l * v i

/-- The threshold theorem in elementary terms. -/
def Satz : Prop :=
  ∀ (n : ℕ) (W : Fin n → Fin n → ℝ) (γ δ μ : Fin n → ℝ),
    (∀ i j, 0 ≤ W i j) → (∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j) →
    (∀ i, 0 < γ i) → (∀ i, 0 < δ i) → (∀ i, 0 ≤ μ i) →
    -- exactly one solution, it stays admissible
    (∀ x₀ y₀ z₀ : Fin n → ℝ, Zul x₀ y₀ z₀ → ∃ x y z : ℝ → Fin n → ℝ,
      x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ ∧ Loest W γ δ μ x y z ∧
      (∀ t, 0 ≤ t → Zul (x t) (y t) (z t)) ∧
      ∀ x' y' z' : ℝ → Fin n → ℝ, x' 0 = x₀ → y' 0 = y₀ → z' 0 = z₀ → Loest W γ δ μ x' y' z' →
        ∀ t, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t) ∧
    -- all eigenvalues in the closed unit disc
    ((∀ l, Eigenwert W γ μ l → ‖l‖ ≤ 1) →
      (∀ a b c : Fin n → ℝ, Zul a b c → Ruhe W γ δ μ a b c → b = 0) ∧
      Stabil W γ δ μ (fun _ => 1) 0 0 ∧
      ∀ x y z : ℝ → Fin n → ℝ, Loest W γ δ μ x y z → Zul (x 0) (y 0) (z 0) →
        Laeuft x y z (fun _ => 1) 0 0) ∧
    -- some eigenvalue outside
    ((∃ l, Eigenwert W γ μ l ∧ 1 < ‖l‖) →
      ¬ Stabil W γ δ μ (fun _ => 1) 0 0 ∧
      (∀ x y z : ℝ → Fin n → ℝ, Loest W γ δ μ x y z → Zul (x 0) (y 0) (z 0) → y 0 = 0 →
        Laeuft x y z (fun _ => 1) 0 0) ∧
      ∃ a b c : Fin n → ℝ, Zul a b c ∧ b ≠ 0 ∧ Ruhe W γ δ μ a b c ∧
        (∀ a' b' c' : Fin n → ℝ, Zul a' b' c' → b' ≠ 0 → Ruhe W γ δ μ a' b' c' →
          a' = a ∧ b' = b ∧ c' = c) ∧
        Stabil W γ δ μ a b c ∧
        ∀ x y z : ℝ → Fin n → ℝ, Loest W γ δ μ x y z → Zul (x 0) (y 0) (z 0) → y 0 ≠ 0 →
          Laeuft x y z a b c)

/-! ### Derivation -/

open SIRS SIRS.Demography

/-- The reviewed parameters. -/
def par (W : Fin n → Fin n → ℝ) (γ δ μ : Fin n → ℝ) : Demography.Params (Fin n) :=
  { W := W, γ := γ, δ := δ, μ := μ }

theorem irred {W : Fin n → Fin n → ℝ} (h0 : ∀ i j, 0 ≤ W i j)
    (h : ∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j) :
    Matrix.IsIrreducible (W : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨h0, ?_⟩
  let _ := Matrix.toQuiver (W : Matrix (Fin n) (Fin n) ℝ)
  intro i j
  have := h i j
  induction this with
  | single h => exact ⟨Quiver.Path.nil.cons ⟨h⟩, by simp⟩
  | tail _ h ih => obtain ⟨p, hp⟩ := ih; exact ⟨p.cons ⟨h⟩, by simp⟩

theorem valid {W : Fin n → Fin n → ℝ} {γ δ μ : Fin n → ℝ} (h0 : ∀ i j, 0 ≤ W i j)
    (h : ∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j)
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (hμ : ∀ i, 0 ≤ μ i) : (par W γ δ μ).Valid :=
  ⟨⟨irred h0 h, hγ, hδ⟩, hμ⟩

theorem ew_iff (W : Fin n → Fin n → ℝ) (γ δ μ : Fin n → ℝ) (l : ℂ) :
    l ∈ spectrum ℂ ((par W γ δ μ).nextGen.map (algebraMap ℝ ℂ)) ↔ Eigenwert W γ μ l := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero, funext_iff]
  refine forall_congr' fun i => ?_
  rw [eq_comm]
  rfl

theorem R0_le (W : Fin n → Fin n → ℝ) (γ δ μ : Fin n → ℝ) :
    (par W γ δ μ).R0 ≤ 1 ↔ ∀ l, Eigenwert W γ μ l → ‖l‖ ≤ 1 := by
  rw [Demography.Params.R0, spectralRadius_eq_of_unital]
  simp only [iSup_le_iff, ew_iff]
  refine forall₂_congr fun l _ => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff one_pos.le]

theorem lt_R0 (W : Fin n → Fin n → ℝ) (γ δ μ : Fin n → ℝ) :
    1 < (par W γ δ μ).R0 ↔ ∃ l, Eigenwert W γ μ l ∧ 1 < ‖l‖ := by
  rw [← not_le, R0_le]; push Not; rfl

/-- The sum of the fractions stays one. -/
theorem summe {W : Fin n → Fin n → ℝ} {γ δ μ : Fin n → ℝ} {x y z : ℝ → Fin n → ℝ}
    (h : Loest W γ δ μ x y z) (i : Fin n) (h0 : x 0 i + y 0 i + z 0 i = 1) {t : ℝ} (ht : 0 ≤ t) :
    x t i + y t i + z t i = 1 := by
  let g : ℝ → ℝ := fun s => (x s i + y s i + z s i - 1) * Real.exp (μ i * s)
  have hg : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) s := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := h s hs i
    have he : HasDerivAt (fun τ => Real.exp (μ i * τ)) (Real.exp (μ i * s) * μ i) s := by
      simpa using ((hasDerivAt_id s).const_mul (μ i)).exp
    exact ((((h1.add h2).add h3).sub_const 1).mul he.hasDerivWithinAt).congr_deriv (by
      simp only [Pi.add_apply]; ring)
  have hc : g t = g 0 := by
    refine (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs => (hg s hs).differentiableWithinAt) (fun s hs => ?_) ht self_mem_Ici
    have := (hg s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici (0 : ℝ) s hs)
    rw [this]; ext; simp
  have h0' : g 0 = 0 := by simp [g, h0]
  rw [h0'] at hc
  have := (mul_eq_zero.1 hc).resolve_right (Real.exp_pos _).ne'
  linarith

/-- From three functions to a state of the reviewed model. -/
theorem zu_solves {W : Fin n → Fin n → ℝ} {γ δ μ : Fin n → ℝ} {x y z : ℝ → Fin n → ℝ}
    (h : Loest W γ δ μ x y z) (h0 : Zul (x 0) (y 0) (z 0)) :
    Solves (par W γ δ μ).field fun t => (y t, z t) := fun t ht => by
  have hx : ∀ i, State.x (y t, z t) i = x t i := fun i => by
    have := summe h i (h0 i).2.2.2 ht
    simp only [State.x, State.y, State.z]; linarith
  refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_)
    (hasDerivWithinAt_pi.2 fun i => (h t ht i).2.2)
  refine (h t ht i).2.1.congr_deriv ?_
  simp only [Demography.Params.dy, hx]; rfl

theorem von_solves {W : Fin n → Fin n → ℝ} {γ δ μ : Fin n → ℝ} {u : ℝ → State (Fin n)}
    (h : Solves (par W γ δ μ).field u) :
    Loest W γ δ μ (fun t => (u t).x) (fun t => (u t).y) fun t => (u t).z := fun t ht i =>
  ⟨(State.hasDerivWithinAt_x (h t ht) i).congr_deriv ((par W γ δ μ).dx_eq (u t) i),
    State.hasDerivWithinAt_y (h t ht) i, State.hasDerivWithinAt_z (h t ht) i⟩

theorem zul_iff {x y z : Fin n → ℝ} : Zul x y z ↔
    State.x ((y, z) : State (Fin n)) = x ∧ ((y, z) : State (Fin n)) ∈ admissible (Fin n) := by
  constructor
  · intro h
    have hx : State.x ((y, z) : State (Fin n)) = x := funext fun i => by
      simp only [State.x, State.y, State.z]; linarith [(h i).2.2.2]
    exact ⟨hx, fun i => ⟨by rw [hx]; exact (h i).1, (h i).2.1, (h i).2.2.1⟩⟩
  · rintro ⟨rfl, h⟩ i
    exact ⟨(h i).1, (h i).2.1, (h i).2.2, State.x_add_y_add_z (y, z) i⟩

theorem ruhe_iff {W : Fin n → Fin n → ℝ} {γ δ μ : Fin n → ℝ} (s : State (Fin n)) :
    Ruhe W γ δ μ s.x s.y s.z ↔ (par W γ δ μ).field s = 0 := by
  have hdx := (par W γ δ μ).dx_eq s
  constructor
  · intro h
    exact Prod.ext (funext fun i => (h i).2.1) (funext fun i => (h i).2.2)
  · intro h i
    have h1 : (par W γ δ μ).dy s i = 0 := congrFun (congrArg Prod.fst h) i
    have h2 : (par W γ δ μ).dz s i = 0 := congrFun (congrArg Prod.snd h) i
    refine ⟨?_, h1, h2⟩
    have := hdx i
    rw [h1, h2, add_zero, neg_zero] at this
    exact this.symm

theorem nah_of_dist {s e : State (Fin n)} {ε : ℝ} (h : dist s e < ε / 2) :
    Nah ε s.x s.y s.z e.x e.y e.z := fun i => by
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 : |s.y i - e.y i| < ε / 2 := (dist_le_pi_dist s.1 e.1 i).trans_lt h.1
  have h2 : |s.z i - e.z i| < ε / 2 := (dist_le_pi_dist s.2 e.2 i).trans_lt h.2
  have hε : 0 < ε := by linarith [abs_nonneg (s.y i - e.y i)]
  refine ⟨?_, by linarith, by linarith⟩
  have : s.x i - e.x i = -(s.y i - e.y i) - (s.z i - e.z i) := by simp only [State.x]; ring
  rw [this]
  rw [abs_lt] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem dist_of_nah {s e : State (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (h : Nah ε s.x s.y s.z e.x e.y e.z) : dist s e < ε := by
  rw [Prod.dist_eq]
  exact max_lt ((dist_pi_lt_iff hε).2 fun i => (h i).2.1) ((dist_pi_lt_iff hε).2 fun i => (h i).2.2)

theorem stabil_iff {W : Fin n → Fin n → ℝ} {γ δ μ : Fin n → ℝ} (e : State (Fin n)) :
    Stabil W γ δ μ e.x e.y e.z ↔ StableIn (par W γ δ μ).field (admissible (Fin n)) e := by
  constructor
  · intro h ε hε
    obtain ⟨η, hη, h1⟩ := h ε hε
    refine ⟨η / 2, half_pos hη, fun u hu h0 hd t ht => ?_⟩
    exact dist_of_nah hε (h1 _ _ _ (von_solves hu) (zul_iff.2 ⟨rfl, h0⟩) (nah_of_dist hd) t ht)
  · intro h ε hε
    obtain ⟨η, hη, h1⟩ := h (ε / 2) (half_pos hε)
    refine ⟨η, hη, fun x y z hu h0 hd t ht => ?_⟩
    have hx : ∀ t, 0 ≤ t → State.x ((y t, z t) : State (Fin n)) = x t := fun t ht =>
      funext fun i => by
        have := summe hu i (h0 i).2.2.2 ht
        simp only [State.x, State.y, State.z]; linarith
    have h2 := nah_of_dist (h1 _ (zu_solves hu h0) (zul_iff.1 h0).2
      (dist_of_nah hη (by rw [hx 0 le_rfl]; exact hd)) t ht)
    rw [hx t ht] at h2
    exact h2

theorem laeuft {W : Fin n → Fin n → ℝ} {γ δ μ : Fin n → ℝ} {x y z : ℝ → Fin n → ℝ}
    {e : State (Fin n)} (hu : Loest W γ δ μ x y z) (h0 : Zul (x 0) (y 0) (z 0))
    (h : Tendsto (fun t => ((y t, z t) : State (Fin n))) atTop (𝓝 e)) :
    Laeuft x y z e.x e.y e.z := fun ε hε => by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 h (ε / 2) (half_pos hε)
  refine ⟨max T 0, fun t ht => ?_⟩
  have h2 := nah_of_dist (hT t ((le_max_left _ _).trans ht))
  have hx : State.x ((y t, z t) : State (Fin n)) = x t := funext fun i => by
    have := summe hu i (h0 i).2.2.2 ((le_max_right _ _).trans ht)
    simp only [State.x, State.y, State.z]; linarith
  rw [hx] at h2
  exact h2

theorem free_x : (Demography.diseaseFree (Fin n)).x = fun _ => 1 := funext fun i => by
  simp [Demography.diseaseFree, State.x, State.y, State.z]

theorem inf_iff (s : State (Fin n)) : s ∈ infected (Fin n) ↔ s.y ≠ 0 := Function.ne_iff.symm

/-- The elementary statement follows from the reviewed theorem. -/
theorem satz : Satz := by
  intro n W γ δ μ hW hirr hγ hδ hμ
  have hP := valid hW hirr hγ hδ hμ
  obtain ⟨A, B, C⟩ := Demography.thresholdTheorem n (par W γ δ μ) hP
  refine ⟨fun x₀ y₀ z₀ h0 => ?_, fun hR => ?_, fun hR => ?_⟩
  · obtain ⟨hx0, hadm⟩ := zul_iff.1 h0
    obtain ⟨u, hu0, hu, hstay, huniq⟩ := A (y₀, z₀) hadm
    refine ⟨fun t => (u t).x, fun t => (u t).y, fun t => (u t).z, by simp only [hu0, hx0],
      by simp only [hu0]; rfl, by simp only [hu0]; rfl, von_solves hu,
      fun t ht => zul_iff.2 ⟨rfl, hstay t ht⟩, ?_⟩
    rintro x' y' z' rfl rfl rfl h' t ht
    have h1 := huniq _ rfl (zu_solves h' h0) t ht
    have h2 : State.x ((y' t, z' t) : State (Fin n)) = x' t := funext fun i => by
      have := summe h' i (h0 i).2.2.2 ht
      simp only [State.x, State.y, State.z]; linarith
    change x' t = (u t).x ∧ y' t = (u t).y ∧ z' t = (u t).z
    rw [← h1, h2]
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := B ((R0_le W γ δ μ).2 hR)
    refine ⟨fun a b c hz hr => ?_, ?_, fun x y z hu h0 => ?_⟩
    · obtain ⟨rfl, hadm⟩ := zul_iff.1 hz
      by_contra hb
      exact h1 (b, c) hadm ((inf_iff _).2 hb) ((ruhe_iff (b, c)).1 hr)
    · have := (stabil_iff _).2 h2
      rw [free_x] at this
      exact this
    · have := laeuft hu h0 (h3 _ (zu_solves hu h0) (zul_iff.1 h0).2)
      rw [free_x] at this
      exact this
  · obtain ⟨h1, h1', e, he, hI, hF, huniq, hs, hc⟩ := C ((lt_R0 W γ δ μ).2 hR)
    refine ⟨fun h => h1 ((stabil_iff _).1 (by rw [free_x]; exact h)), fun x y z hu h0 hy => by
      have := laeuft hu h0 (h1' _ (zu_solves hu h0) (zul_iff.1 h0).2
        fun h => (inf_iff _).1 h hy)
      rw [free_x] at this
      exact this, e.x, e.y, e.z,
      zul_iff.2 ⟨rfl, he⟩, (inf_iff e).1 hI, (ruhe_iff e).2 hF, fun a b c hz hb hr => ?_,
      (stabil_iff e).2 hs, fun x y z hu h0 hy => ?_⟩
    · obtain ⟨rfl, hadm⟩ := zul_iff.1 hz
      have := huniq (b, c) hadm ((inf_iff _).2 hb) ((ruhe_iff (b, c)).1 hr)
      subst this
      exact ⟨rfl, rfl, rfl⟩
    · exact laeuft hu h0 (hc _ (zu_solves hu h0) (zul_iff.1 h0).2 ((inf_iff _).2 hy))

/-! ### The function `V` -/

noncomputable def G (r q : ℝ) : ℝ := q - r - r * Real.log (q / r)

/-- `V` in elementary terms. `V'` is written out as gradient times right-hand side. -/
def SatzV : Prop :=
  ∀ (n : ℕ) (W : Fin n → Fin n → ℝ) (γ δ μ : Fin n → ℝ),
    (∀ i j, 0 ≤ W i j) → (∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j) →
    (∀ i, 0 < γ i) → (∀ i, 0 < δ i) → (∀ i, 0 ≤ μ i) →
    ∀ a b c : Fin n → ℝ, Zul a b c → b ≠ 0 → Ruhe W γ δ μ a b c →
    (∃ k : Fin n → ℝ, (∀ i, 0 < k i) ∧
      ∀ i, ∑ j, k i * a i * W i j * b j = ∑ j, k j * a j * W j i * b i) ∧
    ∀ k : Fin n → ℝ, (∀ i, 0 < k i) →
      (∀ i, ∑ j, k i * a i * W i j * b j = ∑ j, k j * a j * W j i * b i) →
      ∀ x y z : Fin n → ℝ, (∀ i, 0 < x i ∧ 0 < y i ∧ 0 < z i ∧ x i + y i + z i = 1) →
        let V := ∑ i, (k i * (G (a i) (x i) + G (b i) (y i))
          + k i * δ i * b i / (δ i + μ i) * G (c i) (z i))
        let V' := ∑ i, (k i * ((1 - a i / x i)
              * (μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j)
            + (1 - b i / y i) * (x i * ∑ j, W i j * y j - (γ i + μ i) * y i))
          + k i * δ i * b i / (δ i + μ i) * ((1 - c i / z i) * (γ i * y i - (δ i + μ i) * z i)))
        0 ≤ V ∧ (V = 0 ↔ x = a ∧ y = b ∧ z = c) ∧ V' ≤ 0 ∧ (V' = 0 ↔ x = a ∧ y = b ∧ z = c)

theorem satzV : SatzV := by
  intro n W γ δ μ hW hirr hγ hδ hμ a b c hz hb hr
  have hP := valid hW hirr hγ hδ hμ
  obtain ⟨rfl, hadm⟩ := zul_iff.1 hz
  have hI := (inf_iff (b, c)).2 hb
  have hF := (ruhe_iff (b, c)).1 hr
  have hin := inner_of_equilibrium hP hadm hI hF
  obtain ⟨⟨k, hk0, hk⟩, H⟩ := Demography.exists_lyapunov_function hP hadm hI hF
  refine ⟨⟨k, hk0, fun i => ?_⟩, fun k hk0 hk x y z hs => ?_⟩
  · have := hk i
    simp only [← mul_assoc] at this
    exact this
  · have hk' : ∀ i, ∑ j, k i * (State.x (b, c) i * (par W γ δ μ).W i j * State.y (b, c) j)
        = ∑ j, k j * (State.x (b, c) j * (par W γ δ μ).W j i * State.y (b, c) i) := fun i => by
      simp only [← mul_assoc]
      exact hk i
    have hx : State.x ((y, z) : State (Fin n)) = x := funext fun i => by
      simp only [State.x, State.y, State.z]; linarith [(hs i).2.2.2]
    have hs' : ((y, z) : State (Fin n)) ∈ (fractions (Fin n)).inner :=
      mem_inner.2 fun i => ⟨by rw [hx]; exact (hs i).1, (hs i).2.1, (hs i).2.2.1⟩
    have hiff : ((y, z) : State (Fin n)) = (b, c) ↔ x = State.x (b, c) ∧ y = b ∧ z = c := by
      constructor
      · intro h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨hx.symm, rfl, rfl⟩
      · rintro ⟨-, rfl, rfl⟩; rfl
    obtain ⟨V, V', hV, hsgn, -⟩ := H k hk0 hk'
    have e1 := hV (y, z)
    rw [hx] at e1
    obtain ⟨p1, p2, -, -⟩ := hsgn (y, z) (mem_inner.1 hs')
    rw [hiff, e1] at p2
    rw [e1] at p1
    have e2 : (fractions (Fin n)).Vdot (par W γ δ μ).field (weight (par W γ δ μ) k (b, c)) (b, c)
        (y, z) = ∑ i, (k i * ((1 - State.x (b, c) i / x i)
              * (μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j)
            + (1 - b i / y i) * (x i * ∑ j, W i j * y j - (γ i + μ i) * y i))
          + k i * δ i * b i / (δ i + μ i) * ((1 - c i / z i) * (γ i * y i - (δ i + μ i) * z i))) := by
      rw [Fractions.Vdot, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdx := (par W γ δ μ).dx_eq (y, z) i
      rw [hx] at hdx
      rw [Fin.sum_univ_three]
      change k i * ((1 - State.x (b, c) i / State.x (y, z) i)
          * -((par W γ δ μ).dy (y, z) i + (par W γ δ μ).dz (y, z) i))
        + k i * ((1 - b i / y i) * (State.x (y, z) i * ∑ j, W i j * y j - (γ i + μ i) * y i))
        + k i * δ i * b i / (δ i + μ i) * ((1 - c i / z i) * (γ i * y i - (δ i + μ i) * z i)) = _
      rw [hdx, hx]
      change k i * ((1 - State.x (b, c) i / x i)
          * (μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j)) + _ + _ = _
      ring
    have q : (fractions (Fin n)).Vdot (par W γ δ μ).field (weight (par W γ δ μ) k (b, c)) (b, c)
        (y, z) ≤ 0 ∧ ((fractions (Fin n)).Vdot (par W γ δ μ).field
          (weight (par W γ δ μ) k (b, c)) (b, c) (y, z) = 0 ↔ ((y, z) : State (Fin n)) = (b, c)) := by
      rcases eq_or_ne ((y, z) : State (Fin n)) (b, c) with h | h
      · rw [h, Fractions.Vdot_self hin]; simp
      · have := Vdot_neg hP hk0 hF hk' hin hs' h
        exact ⟨this.le, iff_of_false this.ne h⟩
    rw [hiff, e2] at q
    exact ⟨p1, p2, q.1, q.2⟩

/-! ### `μ = 0` gives the basic model of `SIRS/Model.lean` -/

theorem grundmodell (P : SIRS.Params (Fin n)) (hP : P.Valid) : ThresholdBehaviour P := by
  let Q : Demography.Params (Fin n) := { toParams := P, μ := 0 }
  have hQ : Q.Valid := ⟨hP, fun _ => le_rfl⟩
  have h := Demography.thresholdTheorem n Q hQ
  rw [Demography.Params.field_of_μ_eq_zero (P := Q) rfl,
    Demography.Params.R0_of_μ_eq_zero hQ rfl] at h
  exact (thresholdBehaviour_iff P).2 h

/-- The conjecture as stated in `SIRS/Model.lean`, from the theorem with births. -/
theorem vermutung : GlobalStabilityConjecture := fun n P hP hR => by
  obtain ⟨-, -, e, he, hu, -, hc⟩ := (grundmodell P hP).2.2 hR
  exact ⟨e, he, hu, hc⟩

/-- `μ = 0` in the elementary system is the system of ZIEL.md. -/
example (W : Fin n → Fin n → ℝ) (γ δ : Fin n → ℝ) (x y z : ℝ → Fin n → ℝ) :
    Loest W γ δ 0 x y z ↔ ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s => x s i) (δ i * z t i - x t i * ∑ j, W i j * y t j) (Ici 0) t ∧
      HasDerivWithinAt (fun s => y s i) (x t i * ∑ j, W i j * y t j - γ i * y t i) (Ici 0) t ∧
      HasDerivWithinAt (fun s => z s i) (γ i * y t i - δ i * z t i) (Ici 0) t := by
  simp [Loest]

/-! ### Edge cases and examples -/

/-- `n = 0`: `R0 = 0`, so only the branch `R0 ≤ 1` is used. -/
example (W : Fin 0 → Fin 0 → ℝ) (γ δ μ : Fin 0 → ℝ) : (par W γ δ μ).R0 ≤ 1 := by
  rw [R0_le]
  rintro l ⟨v, hv, -⟩
  exact (hv (Subsingleton.elim _ _)).elim

/-- `n = 0`: the hypotheses hold. -/
example : (par (n := 0) (fun _ _ => 0) 0 0 0).Valid :=
  valid (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0

/-- `n = 1`: irreducible means `0 < W`. -/
example (w : ℝ) : Matrix.IsIrreducible (fun _ _ => w : Matrix (Fin 1) (Fin 1) ℝ) ↔ 0 < w := by
  constructor
  · intro h
    let _ := Matrix.toQuiver (fun _ _ => w : Matrix (Fin 1) (Fin 1) ℝ)
    obtain ⟨p, hp⟩ := h.connected 0 0
    cases p with
    | nil => simp at hp
    | cons _ a => exact a.down
  · intro h
    exact irred (fun _ _ => h.le) fun i j => .single h

/-- One city: the number is `w / (γ + μ)`, as in the textbooks. -/
theorem eine_stadt (w g d m : ℝ) (hg : 0 < g) (hm : 0 ≤ m) (hw : 0 < w) :
    (par (n := 1) (fun _ _ => w) (fun _ => g) (fun _ => d) fun _ => m).R0 ≤ 1 ↔ w ≤ g + m := by
  rw [R0_le]
  have h0 : 0 < g + m := by linarith
  have hv : ∀ l : ℂ, Eigenwert (n := 1) (fun _ _ => w) (fun _ => g) (fun _ => m) l ↔
      l = ((w / (g + m) : ℝ) : ℂ) := fun l => by
    constructor
    · rintro ⟨v, hv, h⟩
      have h1 := h 0
      rw [Fin.sum_univ_one] at h1
      have h2 : v 0 ≠ 0 := fun h => hv (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
      exact (mul_right_cancel₀ h2 h1).symm
    · rintro rfl
      exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), fun i => by simp⟩
  simp only [hv, forall_eq, Complex.norm_real, Real.norm_of_nonneg (div_pos hw h0).le,
    div_le_one h0]

/-- Two cities, `μ = 0` in one and extreme rates in the other: the hypotheses hold, `1 < R0`. -/
example : ∃ (W : Fin 2 → Fin 2 → ℝ) (γ δ μ : Fin 2 → ℝ), (par W γ δ μ).Valid ∧
    1 < (par W γ δ μ).R0 := by
  refine ⟨fun _ _ => 5000, ![1 / 1000, 1], ![1 / 1000, 1000], ![0, 1000],
    valid (by simp) (fun i j => .single (by norm_num)) (by simp [Fin.forall_fin_two])
      (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two]), ?_⟩
  rw [lt_R0]
  refine ⟨((5000 * 1000 + 5000 / 1001 : ℝ) : ℂ), ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0),
    fun i => ?_⟩, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · rw [Complex.norm_real]; norm_num

/-- Why the boundary is excluded: with `log 0 = 0` in Lean the term `G` is not large at `q = 0`. -/
example (r : ℝ) : G r 0 = -r := by simp [G]

end Frei

#print axioms Frei.satz
#print axioms Frei.satzV
#print axioms Frei.vermutung
#print axioms Frei.grundmodell
#print axioms Frei.eine_stadt
#print axioms SIRS.Demography.thresholdTheorem
#print axioms SIRS.Demography.exists_lyapunov_function
#print axioms SIRS.Demography.Vdot_eq
#print axioms SIRS.thresholdBehaviour_iff
#print axioms SIRS.Demography.Examples.ringBirths_stable
#print axioms SIRS.Demography.Examples.ringBirthsCritical_extinction
#print axioms SIRS.Demography.Examples.ringBirthsCritical_R0
