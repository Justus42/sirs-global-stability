module

public import SIRS.ImmuneBirths.Example

public section

/-!
Counter-reading for pull request 248: the theorem for `n` cities with single functions `x, y, z₁, z₂`,
written-out equations (also the one for `x`), "every city reaches every city" as a chain of positive
rates, stability as inequalities for the single fractions. No definition of the author occurs in the
statements. The proofs use `thresholdTheorem`; only that the equilibrium has positive fractions comes from
`inner_of_equilibrium`.
-/

open Set Filter Topology

namespace Plain

variable {n : ℕ}

/-- `x, y, z₁, z₂` solve the four equations for `t ≥ 0`; at time `0` all fractions are `≥ 0` with sum `1`. -/
structure Sol (W : Fin n → Fin n → ℝ) (γ δ₁ δ₂ μ : Fin n → ℝ) (x y z₁ z₂ : Fin n → ℝ → ℝ) : Prop where
  x' : ∀ i t, 0 ≤ t → HasDerivWithinAt (x i)
    (μ i * (1 - x i t) + δ₂ i * z₂ i t - x i t * ∑ j, W i j * y j t) (Ici 0) t
  y' : ∀ i t, 0 ≤ t → HasDerivWithinAt (y i)
    (x i t * ∑ j, W i j * y j t - (γ i + μ i) * y i t) (Ici 0) t
  z₁' : ∀ i t, 0 ≤ t → HasDerivWithinAt (z₁ i) (γ i * y i t - (δ₁ i + μ i) * z₁ i t) (Ici 0) t
  z₂' : ∀ i t, 0 ≤ t → HasDerivWithinAt (z₂ i) (δ₁ i * z₁ i t - (δ₂ i + μ i) * z₂ i t) (Ici 0) t
  start : ∀ i, 0 ≤ x i 0 ∧ 0 ≤ y i 0 ∧ 0 ≤ z₁ i 0 ∧ 0 ≤ z₂ i 0 ∧ x i 0 + y i 0 + z₁ i 0 + z₂ i 0 = 1

/-- The spectral radius of `W i j / (γ j + μ j)`. -/
noncomputable def R0 (W : Fin n → Fin n → ℝ) (γ μ : Fin n → ℝ) : ENNReal :=
  spectralRadius ℂ (Matrix.of fun i j => ((W i j / (γ j + μ j) : ℝ) : ℂ))

/-- The assumptions. -/
structure Ok (W : Fin n → Fin n → ℝ) (γ δ₁ δ₂ μ : Fin n → ℝ) : Prop where
  W0 : ∀ i j, 0 ≤ W i j
  chain : ∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j
  γ0 : ∀ i, 0 < γ i
  δ₁0 : ∀ i, 0 < δ₁ i
  δ₂0 : ∀ i, 0 ≤ δ₂ i
  μ0 : ∀ i, 0 ≤ μ i
  loss : ∀ i, 0 < δ₂ i + μ i

variable {W : Fin n → Fin n → ℝ} {γ δ₁ δ₂ μ : Fin n → ℝ} {x y z₁ z₂ : Fin n → ℝ → ℝ}

theorem irreducible (h0 : ∀ i j, 0 ≤ W i j)
    (h : ∀ i j, Relation.TransGen (fun a b => 0 < W a b) i j) : Matrix.IsIrreducible (Matrix.of W) := by
  refine ⟨h0, fun i j => ?_⟩
  let _ := Matrix.toQuiver (Matrix.of W)
  induction h i j with
  | single a => exact ⟨Quiver.Path.nil.cons ⟨a⟩, Nat.succ_pos _⟩
  | tail _ a ih => obtain ⟨p, -⟩ := ih; exact ⟨p.cons ⟨a⟩, Nat.succ_pos _⟩

def P (W : Fin n → Fin n → ℝ) (γ δ₁ δ₂ μ : Fin n → ℝ) : SIRS.ImmuneBirths.Params (Fin n) :=
  ⟨Matrix.of W, γ, δ₁, δ₂, μ⟩

theorem valid (h : Ok W γ δ₁ δ₂ μ) : (P W γ δ₁ δ₂ μ).Valid :=
  ⟨irreducible h.W0 h.chain, h.γ0, h.δ₁0, h.δ₂0, h.μ0, h.loss⟩

/-- The sum stays `1`. This is not assumed. -/
theorem sum_one (h : Sol W γ δ₁ δ₂ μ x y z₁ z₂) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    x i t + y i t + z₁ i t + z₂ i t = 1 := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun s => (x i s + y i s + z₁ i s + z₂ i s - 1) * Real.exp (μ i * s)) 0 (Ici 0) s := fun s hs => by
    have h1 := ((((h.x' i s hs).add (h.y' i s hs)).add (h.z₁' i s hs)).add (h.z₂' i s hs)).sub_const 1
    have h2 : HasDerivWithinAt (fun s => Real.exp (μ i * s)) (Real.exp (μ i * s) * (μ i * 1)) (Ici 0) s :=
      ((hasDerivAt_id s).const_mul (μ i)).exp.hasDerivWithinAt
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have h3 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun s _ => by simp) (mem_Ici.2 le_rfl) (mem_Ici.2 ht)
  have h4 := norm_le_zero_iff.1 (h3.trans_eq (zero_mul _))
  have h5 := (h.start i).2.2.2.2
  simp only [h5, sub_self, zero_mul, sub_zero] at h4
  linarith [(mul_eq_zero.1 h4).resolve_right (Real.exp_pos _).ne']

/-- The state in the form of the author. -/
def st (y z₁ z₂ : Fin n → ℝ → ℝ) (t : ℝ) : SIRS.ImmuneBirths.State (Fin n) :=
  (fun i => y i t, fun i => z₁ i t, fun i => z₂ i t)

theorem st_x (h : Sol W γ δ₁ δ₂ μ x y z₁ z₂) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    (st y z₁ z₂ t).x i = x i t := by
  have := sum_one h i ht
  change 1 - y i t - z₁ i t - z₂ i t = x i t
  linarith

theorem solves (h : Sol W γ δ₁ δ₂ μ x y z₁ z₂) :
    SIRS.Solves (P W γ δ₁ δ₂ μ).field (st y z₁ z₂) := fun t ht =>
  (hasDerivWithinAt_pi.2 fun i => (h.y' i t ht).congr_deriv (by rw [← st_x h ht i]; rfl)).prodMk
    ((hasDerivWithinAt_pi.2 fun i => h.z₁' i t ht).prodMk (hasDerivWithinAt_pi.2 fun i => h.z₂' i t ht))

theorem adm (h : Sol W γ δ₁ δ₂ μ x y z₁ z₂) :
    st y z₁ z₂ 0 ∈ SIRS.ImmuneStages.admissible (Fin n) := fun i =>
  ⟨(st_x h le_rfl i).symm ▸ (h.start i).1, (h.start i).2.1, (h.start i).2.2.1, (h.start i).2.2.2.1⟩

/-- Convergence of the state is convergence of all fractions. -/
theorem unpack (h : Sol W γ δ₁ δ₂ μ x y z₁ z₂) {e : SIRS.ImmuneBirths.State (Fin n)}
    (hl : Tendsto (st y z₁ z₂) atTop (𝓝 e)) (i : Fin n) :
    Tendsto (x i) atTop (𝓝 (e.x i)) ∧ Tendsto (y i) atTop (𝓝 (e.y i)) ∧
      Tendsto (z₁ i) atTop (𝓝 (e.z₁ i)) ∧ Tendsto (z₂ i) atTop (𝓝 (e.z₂ i)) := by
  have a : Tendsto (y i) atTop (𝓝 (e.y i)) :=
    ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hl
  have b : Tendsto (z₁ i) atTop (𝓝 (e.z₁ i)) :=
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hl
  have c : Tendsto (z₂ i) atTop (𝓝 (e.z₂ i)) :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hl
  refine ⟨?_, a, b, c⟩
  have d : Tendsto (fun t => 1 - y i t - z₁ i t - z₂ i t) atTop (𝓝 (e.x i)) :=
    ((tendsto_const_nhds.sub a).sub b).sub c
  refine d.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  linarith [sum_one h i ht]

/-- Stability in single fractions. -/
theorem unpack_stable {e : SIRS.ImmuneBirths.State (Fin n)}
    (hs : SIRS.StableIn (P W γ δ₁ δ₂ μ).field (SIRS.ImmuneStages.admissible (Fin n)) e) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x y z₁ z₂ : Fin n → ℝ → ℝ, Sol W γ δ₁ δ₂ μ x y z₁ z₂ →
      (∀ i, |y i 0 - e.y i| < η ∧ |z₁ i 0 - e.z₁ i| < η ∧ |z₂ i 0 - e.z₂ i| < η) → ∀ t, 0 ≤ t → ∀ i,
        |x i t - e.x i| < ε ∧ |y i t - e.y i| < ε ∧ |z₁ i t - e.z₁ i| < ε ∧ |z₂ i t - e.z₂ i| < ε := by
  obtain ⟨η, hη, h1⟩ := hs (ε / 3) (by linarith)
  refine ⟨η, hη, fun x y z₁ z₂ h h0 t ht i => ?_⟩
  have hd : dist (st y z₁ z₂ 0) e < η := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt ((dist_pi_lt_iff hη).2 fun i => (h0 i).1)
      (max_lt ((dist_pi_lt_iff hη).2 fun i => (h0 i).2.1) ((dist_pi_lt_iff hη).2 fun i => (h0 i).2.2))
  have h2 := h1 _ (solves h) (adm h) hd t ht
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at h2
  have a : |y i t - e.y i| < ε / 3 := (dist_pi_lt_iff (by linarith)).1 h2.1 i
  have b : |z₁ i t - e.z₁ i| < ε / 3 := (dist_pi_lt_iff (by linarith)).1 h2.2.1 i
  have c : |z₂ i t - e.z₂ i| < ε / 3 := (dist_pi_lt_iff (by linarith)).1 h2.2.2 i
  have d := sum_one h i ht
  have f : e.x i = 1 - e.y i - e.z₁ i - e.z₂ i := rfl
  rw [abs_lt] at a b c
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- **`R0 ≤ 1`, in plain terms.** -/
theorem plain_below (h : Ok W γ δ₁ δ₂ μ) (hR : R0 W γ μ ≤ 1) :
    (∀ x y z₁ z₂ : Fin n → ℝ → ℝ, Sol W γ δ₁ δ₂ μ x y z₁ z₂ → ∀ i, Tendsto (x i) atTop (𝓝 1) ∧
      Tendsto (y i) atTop (𝓝 0) ∧ Tendsto (z₁ i) atTop (𝓝 0) ∧ Tendsto (z₂ i) atTop (𝓝 0)) ∧
    ∀ ε > 0, ∃ η > 0, ∀ x y z₁ z₂ : Fin n → ℝ → ℝ, Sol W γ δ₁ δ₂ μ x y z₁ z₂ →
      (∀ i, |y i 0| < η ∧ |z₁ i 0| < η ∧ |z₂ i 0| < η) → ∀ t, 0 ≤ t → ∀ i,
        |x i t - 1| < ε ∧ |y i t| < ε ∧ |z₁ i t| < ε ∧ |z₂ i t| < ε := by
  obtain ⟨-, hs, hl⟩ := (SIRS.ImmuneBirths.thresholdTheorem n _ (valid h)).2.1 hR
  have hx : ∀ i, (SIRS.ImmuneStages.diseaseFree (Fin n)).x i = 1 := fun i => by
    change (1 : ℝ) - 0 - 0 - 0 = 1; norm_num
  refine ⟨fun x y z₁ z₂ hS i => ?_, fun ε hε => ?_⟩
  · have := unpack hS (hl _ (solves hS) (adm hS)) i
    rwa [hx] at this
  · obtain ⟨η, hη, h1⟩ := unpack_stable hs hε
    refine ⟨η, hη, fun x y z₁ z₂ hS h0 t ht i => ?_⟩
    have h3 := h1 x y z₁ z₂ hS (fun i => by
      change |y i 0 - 0| < η ∧ |z₁ i 0 - 0| < η ∧ |z₂ i 0 - 0| < η; simpa using h0 i) t ht i
    rw [hx] at h3
    change |x i t - 1| < ε ∧ |y i t - 0| < ε ∧ |z₁ i t - 0| < ε ∧ |z₂ i t - 0| < ε at h3
    simpa using h3

/-- **`R0 > 1`, in plain terms**: one state with sum `1`, all fractions positive, solves the equilibrium
equations, is the only such state with infection, attracts every solution with infection, is stable. -/
theorem plain_above (h : Ok W γ δ₁ δ₂ μ) (hR : 1 < R0 W γ μ) :
    ∃ X Y Z₁ Z₂ : Fin n → ℝ,
      (∀ i, 0 < X i ∧ 0 < Y i ∧ 0 < Z₁ i ∧ 0 < Z₂ i ∧ X i + Y i + Z₁ i + Z₂ i = 1) ∧
      (∀ i, X i * ∑ j, W i j * Y j = (γ i + μ i) * Y i ∧ γ i * Y i = (δ₁ i + μ i) * Z₁ i ∧
        δ₁ i * Z₁ i = (δ₂ i + μ i) * Z₂ i) ∧
      (∀ X' Y' Z₁' Z₂' : Fin n → ℝ,
        (∀ i, 0 ≤ X' i ∧ 0 ≤ Y' i ∧ 0 ≤ Z₁' i ∧ 0 ≤ Z₂' i ∧ X' i + Y' i + Z₁' i + Z₂' i = 1) →
        (∃ i, Y' i ≠ 0) →
        (∀ i, X' i * ∑ j, W i j * Y' j = (γ i + μ i) * Y' i ∧ γ i * Y' i = (δ₁ i + μ i) * Z₁' i ∧
          δ₁ i * Z₁' i = (δ₂ i + μ i) * Z₂' i) → X' = X ∧ Y' = Y ∧ Z₁' = Z₁ ∧ Z₂' = Z₂) ∧
      (∀ x y z₁ z₂ : Fin n → ℝ → ℝ, Sol W γ δ₁ δ₂ μ x y z₁ z₂ → (∃ i, 0 < y i 0) → ∀ i,
        Tendsto (x i) atTop (𝓝 (X i)) ∧ Tendsto (y i) atTop (𝓝 (Y i)) ∧
          Tendsto (z₁ i) atTop (𝓝 (Z₁ i)) ∧ Tendsto (z₂ i) atTop (𝓝 (Z₂ i))) ∧
      ∀ ε > 0, ∃ η > 0, ∀ x y z₁ z₂ : Fin n → ℝ → ℝ, Sol W γ δ₁ δ₂ μ x y z₁ z₂ →
        (∀ i, |y i 0 - Y i| < η ∧ |z₁ i 0 - Z₁ i| < η ∧ |z₂ i 0 - Z₂ i| < η) → ∀ t, 0 ≤ t → ∀ i,
          |x i t - X i| < ε ∧ |y i t - Y i| < ε ∧ |z₁ i t - Z₁ i| < ε ∧ |z₂ i t - Z₂ i| < ε := by
  obtain ⟨-, -, e, he, hI, hF, huniq, hs, hl⟩ := (SIRS.ImmuneBirths.thresholdTheorem n _ (valid h)).2.2 hR
  have hpos := SIRS.ImmuneStages.mem_inner.1 (SIRS.ImmuneBirths.inner_of_equilibrium (valid h) he hI hF)
  refine ⟨e.x, e.y, e.z₁, e.z₂, fun i => ⟨(hpos i).1, (hpos i).2.1, (hpos i).2.2.1, (hpos i).2.2.2,
    e.sum_eq_one i⟩, SIRS.ImmuneBirths.Params.field_eq_zero_iff.1 hF, ?_,
    fun x y z₁ z₂ hS ⟨i, hi⟩ => unpack hS (hl _ (solves hS) (adm hS) ⟨i, hi.ne'⟩),
    fun ε hε => unpack_stable hs hε⟩
  intro X' Y' Z₁' Z₂' h1 h2 h3
  have hx : ∀ i, SIRS.ImmuneStages.State.x (Y', Z₁', Z₂') i = X' i := fun i => by
    have := (h1 i).2.2.2.2
    change 1 - Y' i - Z₁' i - Z₂' i = X' i
    linarith
  have h4 := huniq (Y', Z₁', Z₂')
    (fun i => ⟨(hx i).symm ▸ (h1 i).1, (h1 i).2.1, (h1 i).2.2.1, (h1 i).2.2.2.1⟩) h2
    (SIRS.ImmuneBirths.Params.field_eq_zero_iff.2 fun i => ⟨(hx i).symm ▸ (h3 i).1, (h3 i).2⟩)
  refine ⟨?_, by rw [← h4]; rfl, by rw [← h4]; rfl, by rw [← h4]; rfl⟩
  rw [← h4]
  exact (funext hx).symm

/-- **One city with numbers**, second stage for life: `W = 3`, `γ = δ₁ = μ = 1`, `δ₂ = 0`. Every solution
with infection converges to `(2/3, 1/6, 1/12, 1/12)`. -/
theorem one_city (x y z₁ z₂ : Fin 1 → ℝ → ℝ)
    (hS : Sol (fun _ _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) x y z₁ z₂)
    (hI : 0 < y 0 0) : Tendsto (x 0) atTop (𝓝 (2 / 3)) ∧ Tendsto (y 0) atTop (𝓝 (1 / 6)) ∧
      Tendsto (z₁ 0) atTop (𝓝 (1 / 12)) ∧ Tendsto (z₂ 0) atTop (𝓝 (1 / 12)) := by
  have hok : Ok (n := 1) (fun _ _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) := by
    refine ⟨fun _ _ => by norm_num, fun _ _ => Relation.TransGen.single (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
      <;> exact fun _ => by norm_num
  have hR : 1 < R0 (n := 1) (fun _ _ => 3) (fun _ => 1) (fun _ => 1) := by
    by_contra! hR
    -- otherwise the equilibrium itself, a constant solution, would tend to `y = 0`
    have h1 : Sol (n := 1) (fun _ _ => 3) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1)
        (fun _ _ => 2 / 3) (fun _ _ => 1 / 6) (fun _ _ => 1 / 12) (fun _ _ => 1 / 12) := by
      constructor
      · exact fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv (by norm_num)
      · exact fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv (by norm_num)
      · exact fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv (by norm_num)
      · exact fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv (by norm_num)
      · intro i; norm_num
    have h2 := tendsto_nhds_unique ((plain_below hok hR).1 _ _ _ _ h1 0).2.1 tendsto_const_nhds
    norm_num at h2
  obtain ⟨X, Y, Z₁, Z₂, -, -, huniq, hl, -⟩ := plain_above hok hR
  obtain ⟨a, b, c, d⟩ := huniq (fun _ => 2 / 3) (fun _ => 1 / 6) (fun _ => 1 / 12) (fun _ => 1 / 12)
    (fun i => by norm_num) ⟨0, by norm_num⟩ (fun i => by norm_num)
  have := hl x y z₁ z₂ hS ⟨0, hI⟩ 0
  rw [← a, ← b, ← c, ← d] at this
  exact this

/-- **Why `δ₂ + μ > 0` is needed**: with `δ₂ = μ = 0` "everybody in the second stage" is a constant
solution, and it does not tend to `x = 1`. -/
theorem without_loss : Sol (n := 1) (fun _ _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) := by
  constructor
  · exact fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv (by norm_num)
  · exact fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv (by norm_num)
  · exact fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv (by norm_num)
  · exact fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv (by norm_num)
  · intro i; norm_num

/-- **Why every city must reach every city**: two copies of the city above without contact. For `a = 0`
and `a = 1` this is a constant solution with infection in the first city; the second city is free of
infection for `a = 0`, but not for `a = 1`. So there is no common limit. -/
theorem without_chain (a : ℝ) (ha : a = 0 ∨ a = 1) :
    Sol (n := 2) (fun i j => if i = j then 3 else 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1)
      (fun i _ => ![2 / 3, 1 - a / 3] i) (fun i _ => ![1 / 6, a / 6] i)
      (fun i _ => ![1 / 12, a / 12] i) (fun i _ => ![1 / 12, a / 12] i) := by
  constructor
  · refine fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv ?_
    rcases ha with rfl | rfl <;> fin_cases i <;> norm_num [Fin.sum_univ_two]
  · refine fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv ?_
    rcases ha with rfl | rfl <;> fin_cases i <;> norm_num [Fin.sum_univ_two]
  · refine fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv ?_
    rcases ha with rfl | rfl <;> fin_cases i <;> norm_num
  · refine fun i t _ => (hasDerivWithinAt_const t _ _).congr_deriv ?_
    rcases ha with rfl | rfl <;> fin_cases i <;> norm_num
  · intro i
    rcases ha with rfl | rfl <;> fin_cases i <;> norm_num

end Plain

#print axioms Plain.plain_above
#print axioms Plain.plain_below
#print axioms Plain.one_city
#print axioms Plain.without_loss
#print axioms Plain.without_chain
