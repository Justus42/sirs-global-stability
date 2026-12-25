module

public import SIRS.LateWaning.Main

public section
open Set Filter Topology
namespace PrueferPR249

/-! The theorem of pull request 249 without any definition of the project. Only the definitions of
this file and of Mathlib occur in the statement of `plain`; project terms occur in proofs only.
`x`, `y`, `z`, `w`: susceptible, infected, first and second state of protection. -/

variable {n : ℕ}

/-- The four equations, for all `t ≥ 0`, and the sum `1`. -/
structure Sol (W : Matrix (Fin n) (Fin n) ℝ) (γ ε δ₁ δ₂ : Fin n → ℝ) (x y z w : ℝ → Fin n → ℝ) :
    Prop where
  sum : ∀ t : ℝ, 0 ≤ t → ∀ i, x t i + y t i + z t i + w t i = 1
  dx : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun τ => x τ i)
    (ε i * z t i + δ₂ i * w t i - x t i * ∑ j, W i j * y t j) (Ici 0) t
  dy : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun τ => y τ i)
    (x t i * ∑ j, W i j * y t j - γ i * y t i) (Ici 0) t
  dz : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun τ => z τ i)
    (γ i * y t i - (δ₁ i + ε i) * z t i) (Ici 0) t
  dw : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun τ => w τ i)
    (δ₁ i * z t i - δ₂ i * w t i) (Ici 0) t

/-- Four nonnegative fractions in every city. -/
def NonNeg (x y z w : Fin n → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ 0 ≤ w i

/-- An equilibrium with nonnegative fractions, sum `1`, and infection somewhere. -/
def Endemic (W : Matrix (Fin n) (Fin n) ℝ) (γ ε δ₁ δ₂ X Y Z U : Fin n → ℝ) : Prop :=
  NonNeg X Y Z U ∧ (∃ i, 0 < Y i) ∧ ∀ i, X i + Y i + Z i + U i = 1 ∧
    X i * ∑ j, W i j * Y j = γ i * Y i ∧ γ i * Y i = (δ₁ i + ε i) * Z i ∧ δ₁ i * Z i = δ₂ i * U i

/-- All four fractions of all cities are closer than `r` to the given values. -/
def Near (r : ℝ) (x y z w X Y Z U : Fin n → ℝ) : Prop :=
  ∀ i, |x i - X i| < r ∧ |y i - Y i| < r ∧ |z i - Z i| < r ∧ |w i - U i| < r

/-- Lyapunov stability of `(X, Y, Z, U)`. -/
def Stable (W : Matrix (Fin n) (Fin n) ℝ) (γ ε δ₁ δ₂ X Y Z U : Fin n → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ ∀ x y z w, Sol W γ ε δ₁ δ₂ x y z w →
    NonNeg (x 0) (y 0) (z 0) (w 0) → Near η (x 0) (y 0) (z 0) (w 0) X Y Z U →
    ∀ t : ℝ, 0 ≤ t → Near r (x t) (y t) (z t) (w t) X Y Z U

/-- Convergence of all fractions of all cities. -/
def Conv (x y z w : ℝ → Fin n → ℝ) (X Y Z U : Fin n → ℝ) : Prop :=
  ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (X i)) ∧ Tendsto (fun t => y t i) atTop (𝓝 (Y i)) ∧
    Tendsto (fun t => z t i) atTop (𝓝 (Z i)) ∧ Tendsto (fun t => w t i) atTop (𝓝 (U i))

/-! ### Translation -/

open SIRS SIRS.LateWaning

theorem irreducible {W : Matrix (Fin n) (Fin n) ℝ} (h0 : ∀ i j, 0 ≤ W i j)
    (h : ∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j) : W.IsIrreducible := by
  refine ⟨h0, ?_⟩
  let _ := Matrix.toQuiver W
  intro i j
  induction h i j with
  | single h => exact ⟨Quiver.Path.nil.cons ⟨h⟩, by simp⟩
  | tail _ h ih => exact ⟨ih.choose.cons ⟨h⟩, by simp⟩

section
variable {W : Matrix (Fin n) (Fin n) ℝ} {γ ε δ₁ δ₂ : Fin n → ℝ} {x y z w : ℝ → Fin n → ℝ}

theorem x_eq (h : Sol W γ ε δ₁ δ₂ x y z w) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    ImmuneStages.State.x (y t, z t, w t) i = x t i := by
  change 1 - y t i - z t i - w t i = _
  linarith [h.sum t ht i]

theorem solves (h : Sol W γ ε δ₁ δ₂ x y z w) :
    Solves (Params.field ⟨W, γ, ε, δ₁, δ₂⟩) fun t => (y t, z t, w t) := fun t ht => by
  refine (HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => h.dy t ht i)
    (HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => h.dz t ht i)
      (hasDerivWithinAt_pi.2 fun i => h.dw t ht i))).congr_deriv ?_
  refine Prod.ext (funext fun i => ?_) rfl
  change _ = ImmuneStages.State.x (y t, z t, w t) i * ∑ j, W i j * y t j - γ i * y t i
  rw [x_eq h ht]

theorem sol {u : ℝ → LateWaning.State (Fin n)} (hu : Solves (Params.field ⟨W, γ, ε, δ₁, δ₂⟩) u) :
    Sol W γ ε δ₁ δ₂ (fun t => (u t).x) (fun t => (u t).y) (fun t => (u t).z₁)
      fun t => (u t).z₂ where
  sum _ _ i := (u _).sum_eq_one i
  dx t ht i := by
    have h := hasDerivWithinAt_x hu ht i
    have e : dx ⟨W, γ, ε, δ₁, δ₂⟩ (u t) i = _ := Params.dx_eq ⟨W, γ, ε, δ₁, δ₂⟩ (u t) i
    rw [e] at h
    exact h
  dy t ht i := ImmuneStages.State.hasDerivWithinAt_y (hu t ht) i
  dz t ht i := ImmuneStages.State.hasDerivWithinAt_z₁ (hu t ht) i
  dw t ht i := ImmuneStages.State.hasDerivWithinAt_z₂ (hu t ht) i

theorem dist_lt {r : ℝ} (hr : 0 < r) (s e : LateWaning.State (Fin n)) : dist s e < r ↔
    ∀ i, |s.y i - e.y i| < r ∧ |s.z₁ i - e.z₁ i| < r ∧ |s.z₂ i - e.z₂ i| < r := by
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_pi_lt_iff hr, dist_pi_lt_iff hr,
    dist_pi_lt_iff hr]
  simp only [← forall_and]
  rfl

theorem stable {e : LateWaning.State (Fin n)}
    (h : StableIn (Params.field ⟨W, γ, ε, δ₁, δ₂⟩) (ImmuneStages.admissible (Fin n)) e) :
    Stable W γ ε δ₁ δ₂ e.x e.y e.z₁ e.z₂ := by
  intro r hr
  obtain ⟨η, hη, h1⟩ := h (r / 3) (by linarith)
  refine ⟨η, hη, fun x y z w hs h0 hn t ht => ?_⟩
  have h2 := (dist_lt (by linarith) _ _).1 (h1 _ (solves hs) (fun i => by
    rw [x_eq hs le_rfl]; exact h0 i) ((dist_lt hη _ _).2 fun i => (hn i).2) t ht)
  intro i
  obtain ⟨a, b, c⟩ := h2 i
  change |y t i - e.y i| < _ at a
  change |z t i - e.z₁ i| < _ at b
  change |w t i - e.z₂ i| < _ at c
  have hx : x t i - e.x i = -((y t i - e.y i) + (z t i - e.z₁ i) + (w t i - e.z₂ i)) := by
    linarith [hs.sum t ht i, e.sum_eq_one i]
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  rw [hx, abs_neg]
  linarith [abs_add_three (y t i - e.y i) (z t i - e.z₁ i) (w t i - e.z₂ i)]

/-- The converse, needed for "not stable". -/
theorem stableIn {e : LateWaning.State (Fin n)} (h : Stable W γ ε δ₁ δ₂ e.x e.y e.z₁ e.z₂) :
    StableIn (Params.field ⟨W, γ, ε, δ₁, δ₂⟩) (ImmuneStages.admissible (Fin n)) e := by
  intro r hr
  obtain ⟨η, hη, h1⟩ := h r hr
  refine ⟨η / 3, by linarith, fun u hu h0 hd t ht => ?_⟩
  refine (dist_lt hr _ _).2 fun i => (h1 _ _ _ _ (sol hu) h0 (fun i => ?_) t ht i).2
  obtain ⟨a, b, c⟩ := (dist_lt (by linarith) _ _).1 hd i
  have hx : (u 0).x i - e.x i
      = -(((u 0).y i - e.y i) + ((u 0).z₁ i - e.z₁ i) + ((u 0).z₂ i - e.z₂ i)) := by
    linarith [(u 0).sum_eq_one i, e.sum_eq_one i]
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  rw [hx, abs_neg]
  linarith [abs_add_three ((u 0).y i - e.y i) ((u 0).z₁ i - e.z₁ i) ((u 0).z₂ i - e.z₂ i)]

theorem conv {e : LateWaning.State (Fin n)} (hs : Sol W γ ε δ₁ δ₂ x y z w)
    (h : Tendsto (fun t => ((y t, z t, w t) : LateWaning.State (Fin n))) atTop (𝓝 e)) :
    Conv x y z w e.x e.y e.z₁ e.z₂ := fun i =>
  ⟨(((continuous_x i).tendsto e).comp h).congr'
      ((eventually_ge_atTop 0).mono fun _ ht => x_eq hs ht i),
    ((ImmuneStages.State.continuous_y i).tendsto e).comp h,
    ((ImmuneStages.State.continuous_z₁ i).tendsto e).comp h,
    ((ImmuneStages.State.continuous_z₂ i).tendsto e).comp h⟩

theorem free_x : (ImmuneStages.diseaseFree (Fin n)).x = 1 := by
  funext i
  simp [ImmuneStages.State.x, ImmuneStages.diseaseFree, ImmuneStages.State.y,
    ImmuneStages.State.z₁, ImmuneStages.State.z₂]

theorem endemic {e : LateWaning.State (Fin n)} (he : e ∈ ImmuneStages.admissible (Fin n))
    (hI : e ∈ ImmuneStages.infected (Fin n)) (hF : Params.field ⟨W, γ, ε, δ₁, δ₂⟩ e = 0) :
    Endemic W γ ε δ₁ δ₂ e.x e.y e.z₁ e.z₂ :=
  ⟨he, hI.imp fun i hi => (he i).2.1.lt_of_ne' hi,
    fun i => ⟨e.sum_eq_one i, Params.field_eq_zero_iff.1 hF i⟩⟩

theorem of_endemic {X Y Z U : Fin n → ℝ} (h : Endemic W γ ε δ₁ δ₂ X Y Z U) :
    ImmuneStages.State.x (Y, Z, U) = X ∧
    ((Y, Z, U) : LateWaning.State (Fin n)) ∈ ImmuneStages.admissible (Fin n) ∧
    ((Y, Z, U) : LateWaning.State (Fin n)) ∈ ImmuneStages.infected (Fin n) ∧
    Params.field ⟨W, γ, ε, δ₁, δ₂⟩ (Y, Z, U) = 0 := by
  obtain ⟨h0, h1, h2⟩ := h
  have hx : ImmuneStages.State.x (Y, Z, U) = X := funext fun i => by
    change 1 - Y i - Z i - U i = _
    linarith [(h2 i).1]
  refine ⟨hx, fun i => by rw [hx]; exact h0 i, h1.imp fun i hi => hi.ne',
    Params.field_eq_zero_iff.2 fun i => ?_⟩
  rw [hx]
  exact (h2 i).2

end

/-! ### The statement -/

/-- **The whole theorem in plain terms.** -/
theorem plain (W : Matrix (Fin n) (Fin n) ℝ) (γ ε δ₁ δ₂ : Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hconn : ∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j)
    (hγ : ∀ i, 0 < γ i) (hε : ∀ i, 0 ≤ ε i) (h₁ : ∀ i, 0 < δ₁ i) (h₂ : ∀ i, 0 < δ₂ i) :
    -- every start has a solution, it stays nonnegative, and there is only one
    (∀ a b c d : Fin n → ℝ, NonNeg a b c d → (∀ i, a i + b i + c i + d i = 1) →
      ∃ x y z w, Sol W γ ε δ₁ δ₂ x y z w ∧ (x 0 = a ∧ y 0 = b ∧ z 0 = c ∧ w 0 = d) ∧
        (∀ t : ℝ, 0 ≤ t → NonNeg (x t) (y t) (z t) (w t)) ∧
        ∀ x' y' z' w', Sol W γ ε δ₁ δ₂ x' y' z' w' →
          (x' 0 = a ∧ y' 0 = b ∧ z' 0 = c ∧ w' 0 = d) →
          ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ w' t = w t) ∧
    -- `R0 ≤ 1`
    (spectralRadius ℂ ((Matrix.of fun i j => W i j / γ j).map (algebraMap ℝ ℂ)) ≤ 1 →
      (¬ ∃ X Y Z U, Endemic W γ ε δ₁ δ₂ X Y Z U) ∧ Stable W γ ε δ₁ δ₂ 1 0 0 0 ∧
      ∀ x y z w, Sol W γ ε δ₁ δ₂ x y z w → NonNeg (x 0) (y 0) (z 0) (w 0) →
        Conv x y z w 1 0 0 0) ∧
    -- `1 < R0`
    (1 < spectralRadius ℂ ((Matrix.of fun i j => W i j / γ j).map (algebraMap ℝ ℂ)) →
      ¬ Stable W γ ε δ₁ δ₂ 1 0 0 0 ∧
      (∀ x y z w, Sol W γ ε δ₁ δ₂ x y z w → NonNeg (x 0) (y 0) (z 0) (w 0) → (∀ i, y 0 i = 0) →
        Conv x y z w 1 0 0 0) ∧
      ∃ X Y Z U, Endemic W γ ε δ₁ δ₂ X Y Z U ∧
        (∀ X' Y' Z' U', Endemic W γ ε δ₁ δ₂ X' Y' Z' U' → X' = X ∧ Y' = Y ∧ Z' = Z ∧ U' = U) ∧
        Stable W γ ε δ₁ δ₂ X Y Z U ∧
        ∀ x y z w, Sol W γ ε δ₁ δ₂ x y z w → NonNeg (x 0) (y 0) (z 0) (w 0) → (∃ i, 0 < y 0 i) →
          Conv x y z w X Y Z U) := by
  obtain ⟨A, B, C⟩ := thresholdTheorem n ⟨W, γ, ε, δ₁, δ₂⟩ ⟨irreducible hW hconn, hγ, hε, h₁, h₂⟩
  have adm : ∀ {x y z w}, Sol W γ ε δ₁ δ₂ x y z w → NonNeg (x 0) (y 0) (z 0) (w 0) →
      ((y 0, z 0, w 0) : LateWaning.State (Fin n)) ∈ ImmuneStages.admissible (Fin n) :=
    fun hs h0 i => by rw [x_eq hs le_rfl]; exact h0 i
  have cf : ∀ {x y z w}, Sol W γ ε δ₁ δ₂ x y z w →
      Tendsto (fun t => ((y t, z t, w t) : LateWaning.State (Fin n))) atTop
        (𝓝 (ImmuneStages.diseaseFree (Fin n))) → Conv x y z w 1 0 0 0 := fun hs h => by
    have := conv hs h
    rw [free_x] at this
    exact this
  refine ⟨fun a b c d h0 hsum => ?_, fun hR => ?_, fun hR => ?_⟩
  · have hx : ImmuneStages.State.x (b, c, d) = a := funext fun i => by
      change 1 - b i - c i - d i = _
      linarith [hsum i]
    obtain ⟨u, hu0, hu, hadm, huniq⟩ := A (b, c, d) fun i => by rw [hx]; exact h0 i
    refine ⟨_, _, _, _, sol hu, ⟨by rw [hu0, hx], by rw [hu0]; rfl, by rw [hu0]; rfl,
      by rw [hu0]; rfl⟩, hadm, fun x' y' z' w' hs h t ht => ?_⟩
    have h3 := huniq _ (by simp only [h.2.1, h.2.2.1, h.2.2.2]) (solves hs) t ht
    refine ⟨funext fun i => ?_, by rw [← h3]; rfl, by rw [← h3]; rfl, by rw [← h3]; rfl⟩
    rw [← h3, x_eq hs ht]
  · obtain ⟨a, b, c⟩ := B hR
    refine ⟨?_, ?_, fun x y z w hs h0 => cf hs (c _ (solves hs) (adm hs h0))⟩
    · rintro ⟨X, Y, Z, U, h⟩
      obtain ⟨-, h1, h2, h3⟩ := of_endemic h
      exact a _ h1 h2 h3
    · have := stable b
      rw [free_x] at this
      exact this
  · obtain ⟨a, b, e, he, hI, hF, hu, hst, hc⟩ := C hR
    refine ⟨fun h => a (stableIn (by rw [free_x]; exact h)), fun x y z w hs h0 hy =>
      cf hs (b _ (solves hs) (adm hs h0) fun ⟨i, hi⟩ => hi (hy i)),
      e.x, e.y, e.z₁, e.z₂, endemic he hI hF, fun X Y Z U h => ?_, stable hst,
      fun x y z w hs h0 ⟨i, hi⟩ => conv hs (hc _ (solves hs) (adm hs h0) ⟨i, hi.ne'⟩)⟩
    obtain ⟨h0, h1, h2, h3⟩ := of_endemic h
    have h4 := hu _ h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← h0, h4]
    all_goals rw [← h4]; rfl

/-- **`0 < δ₂` is needed**: without it (one city, all rates `1`, `δ₂ = 0`, infection rate `4`) there is
no equilibrium with infection. -/
theorem lifelong : ¬ ∃ X Y Z U : Fin 1 → ℝ,
    Endemic (Matrix.of fun _ _ => 4) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) X Y Z U := by
  rintro ⟨X, Y, Z, U, -, ⟨i, hi⟩, h⟩
  obtain ⟨-, -, h1, h2⟩ := h i
  linarith

/-- **Connected cities are needed**: two cities without contact, each as in `falling`, have two different
equilibria with infection (only the first or only the second city is infected). -/
theorem unconnected : ∃ X Y Z U X' Y' Z' U' : Fin 2 → ℝ, Y ≠ Y' ∧
    Endemic !![4, 0; 0, 4] (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2) X Y Z U ∧
    Endemic !![4, 0; 0, 4] (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2) X' Y' Z' U' := by
  refine ⟨![1 / 4, 1], ![3 / 10, 0], ![3 / 20, 0], ![3 / 10, 0], ![1, 1 / 4], ![0, 3 / 10], ![0, 3 / 20],
    ![0, 3 / 10], fun h => ?_, ⟨fun i => ?_, ⟨0, ?_⟩, fun i => ?_⟩, ⟨fun i => ?_, ⟨1, ?_⟩, fun i => ?_⟩⟩
  · have := congrFun h 0
    norm_num at this
  · fin_cases i <;> norm_num
  · norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_two]
  · fin_cases i <;> norm_num
  · norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- The assumptions hold and the case `1 < R0` occurs with `δ₂ < ε`: one city, `W = 4`, `γ = ε = δ₁ = 1`,
`δ₂ = 1 / 2`, equilibrium `1/4, 3/10, 3/20, 3/10`. -/
theorem falling : Endemic (n := 1) (Matrix.of fun _ _ => 4) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 1 / 2) (fun _ => 1 / 4) (fun _ => 3 / 10) (fun _ => 3 / 20) (fun _ => 3 / 10) := by
  refine ⟨fun i => by norm_num, ⟨0, by norm_num⟩, fun i => ?_⟩
  norm_num

/-- So here every solution with infection converges to `1/4, 3/10, 3/20, 3/10`. -/
theorem falling_conv {x y z w : ℝ → Fin 1 → ℝ}
    (hs : Sol (Matrix.of fun _ _ => 4) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2) x y z w)
    (h0 : NonNeg (x 0) (y 0) (z 0) (w 0)) (hy : ∃ i, 0 < y 0 i) :
    Conv x y z w (fun _ => 1 / 4) (fun _ => 3 / 10) (fun _ => 3 / 20) (fun _ => 3 / 10) := by
  obtain ⟨-, a, b⟩ := plain (n := 1) (Matrix.of fun _ _ => 4) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 1 / 2) (fun _ _ => by norm_num)
    (fun i j => .single (by norm_num)) (fun _ => one_pos) (fun _ => zero_le_one) (fun _ => one_pos)
    (fun _ => by norm_num)
  rcases le_or_gt (spectralRadius ℂ
    ((Matrix.of fun i j : Fin 1 => (Matrix.of fun _ _ => (4 : ℝ)) i j / (1 : ℝ)).map
      (algebraMap ℝ ℂ))) 1 with h | h
  · exact absurd ⟨_, _, _, _, falling⟩ (a h).1
  · obtain ⟨-, -, X, Y, Z, U, -, hu, -, hc⟩ := b h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hu _ _ _ _ falling
    exact hc x y z w hs h0 hy

end PrueferPR249
#print axioms PrueferPR249.plain
#print axioms PrueferPR249.lifelong
#print axioms PrueferPR249.unconnected
#print axioms PrueferPR249.falling_conv
