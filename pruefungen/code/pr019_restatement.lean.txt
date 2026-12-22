import SIRS.TwoCity.CoupledConvergence

/-!
# Review of pull request 19: the theorem in elementary terms

Written by the reviewer, not by the author of the pull request. Nothing below mentions a definition
of the repository until the section "Derivation": only real numbers, `HasDerivWithinAt` and
`Tendsto`. Cities are 1 and 2 as in `stufe1/gekoppelt/SATZ.md`.

Not part of `lean/`. Check: `cd lean && lake env lean ../pruefungen/code/pr019_restatement.lean`
-/

open Set Filter Topology

namespace Pr019

/-! ## Statement -/

/-- The twelve functions of time solve the model on `[0, ∞)` (one-sided derivative at `0`). -/
def Solves (W11 W12 W21 W22 g1 g2 d1 d2 : ℝ) (x1 y1 z1 x2 y2 z2 : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → x1 t + y1 t + z1 t = 1) ∧ (∀ t, 0 ≤ t → x2 t + y2 t + z2 t = 1) ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt y1 (x1 t * (W11 * y1 t + W12 * y2 t) - g1 * y1 t) (Ici 0) t) ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt y2 (x2 t * (W21 * y1 t + W22 * y2 t) - g2 * y2 t) (Ici 0) t) ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt z1 (g1 * y1 t - d1 * z1 t) (Ici 0) t) ∧
  (∀ t, 0 ≤ t → HasDerivWithinAt z2 (g2 * y2 t - d2 * z2 t) (Ici 0) t)

/-- Endemic equilibrium: fractions `≥ 0` with sum one, stationary, infection somewhere. -/
def Endemic (W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 z1 x2 y2 z2 : ℝ) : Prop :=
  (0 ≤ x1 ∧ 0 ≤ y1 ∧ 0 ≤ z1 ∧ x1 + y1 + z1 = 1) ∧
  (0 ≤ x2 ∧ 0 ≤ y2 ∧ 0 ≤ z2 ∧ x2 + y2 + z2 = 1) ∧
  (0 < y1 ∨ 0 < y2) ∧
  x1 * (W11 * y1 + W12 * y2) - g1 * y1 = 0 ∧ x2 * (W21 * y1 + W22 * y2) - g2 * y2 = 0 ∧
  g1 * y1 - d1 * z1 = 0 ∧ g2 * y2 - d2 * z2 = 0

/-- Condition B0, typed from section 1 and 2 of `SATZ.md`. -/
def B0 (W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 x2 y2 : ℝ) : Prop :=
  ∃ N p1 p2 I1 I2 b11 b12 b21 b22 m1 m2 P1 P2 k1 k2 κ : ℝ,
    N = x2 * W21 * y1 ^ 2 + x1 * W12 * y2 ^ 2 ∧
    p1 = x2 * W21 * y1 / N ∧ p2 = x1 * W12 * y2 / N ∧
    I1 = W11 * y1 + W12 * y2 ∧ I2 = W21 * y1 + W22 * y2 ∧
    b11 = W11 / p1 ∧ b12 = W12 / p2 ∧ b21 = W21 / p1 ∧ b22 = W22 / p2 ∧
    m1 = b11 - b12 ∧ m2 = b21 - b22 ∧ P1 = p1 * x1 ∧ P2 = p2 * x2 ∧
    k1 = d1 * (g1 + d1) / g1 ∧ k2 = d2 * (g2 + d2) / g2 ∧
    κ = min (min (I1 / 2) (I2 / 2)) (min (k1 / (4 * P1)) (k2 / (4 * P2))) ∧
    (18 * |m1| < κ ∧ 18 * |m2| < κ) ∧
    (24 * |m1| * P1 < b11 ∧ 24 * |m1| * P1 < b12 ∧ 24 * |m2| * P1 < b11 ∧ 24 * |m2| * P1 < b12) ∧
    (24 * |m1| * P2 < b21 ∧ 24 * |m1| * P2 < b22 ∧ 24 * |m2| * P2 < b21 ∧ 24 * |m2| * P2 < b22)

/-- The form `F_j` of (B1); `β1 = b_1j`, `β2 = b_2j`. -/
def Form (η θ A1 A2 K1 K2 l1 l2 I1 I2 m1 m2 β1 β2 a1 a2 c1 c2 : ℝ) : ℝ :=
  let G := a1 + a2 + c1 + c2
  let v := θ * G - a1 - c1
  (η * A1 * β1 * a1 ^ 2 + K1 * c1 ^ 2 + G * (β1 - l1 * I1) * a1 + v * l1 * m1 * a1)
    + (η * A2 * β2 * a2 ^ 2 + K2 * c2 ^ 2 + G * (β2 - l2 * I2) * a2 + v * l2 * m2 * a2)

/-- The inequality (B2) for one pair `(j, l)`; `β_i = b_ij`, `β'_i = b_il`, `w = w_l`. -/
def Corner (σ c θ K1 K2 l1 l2 I1 I2 β1 β2 β1' β2' w : ℝ) : Prop :=
  let L1 := β1 - l1 * I1 + σ * l1 * (β1' - I1)
  let L2 := β2 - l2 * I2 + σ * l2 * (β2' - I2)
  c * σ ^ 2 * w ^ 2 <
    (L1 * (θ - σ * w) - L1 ^ 2 / (4 * K1)) + (L2 * (1 - θ + σ * w) - L2 ^ 2 / (4 * K2))

/-- Condition B for given `μ1, μ2, η`, typed from section 1 and 3 of `SATZ.md`. -/
def B (μ1 μ2 η W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 x2 y2 : ℝ) : Prop :=
  μ1 < 1 ∧ μ2 < 1 ∧ 0 < η ∧ η < 1 ∧
  ∃ N p1 p2 I1 I2 b11 b12 b21 b22 m1 m2 P1 P2 k1 k2 θ l1 l2 A1 A2 K1 K2 σ c : ℝ,
    N = x2 * W21 * y1 ^ 2 + x1 * W12 * y2 ^ 2 ∧
    p1 = x2 * W21 * y1 / N ∧ p2 = x1 * W12 * y2 / N ∧
    I1 = W11 * y1 + W12 * y2 ∧ I2 = W21 * y1 + W22 * y2 ∧
    b11 = W11 / p1 ∧ b12 = W12 / p2 ∧ b21 = W21 / p1 ∧ b22 = W22 / p2 ∧
    m1 = b11 - b12 ∧ m2 = b21 - b22 ∧ P1 = p1 * x1 ∧ P2 = p2 * x2 ∧
    k1 = d1 * (g1 + d1) / g1 ∧ k2 = d2 * (g2 + d2) / g2 ∧ θ = p1 * y1 ∧
    l1 = 1 - μ1 ∧ l2 = 1 - μ2 ∧ A1 = l1 / P1 ∧ A2 = l2 / P2 ∧ K1 = A1 * k1 ∧ K2 = A2 * k2 ∧
    σ = η / (1 - η) ∧ c = max 0 (l2 * m2 - l1 * m1) ∧
    (∀ a1 a2 c1 c2 : ℝ, ¬(a1 = 0 ∧ a2 = 0 ∧ c1 = 0 ∧ c2 = 0) →
      0 < Form η θ A1 A2 K1 K2 l1 l2 I1 I2 m1 m2 b11 b21 a1 a2 c1 c2 ∧
      0 < Form η θ A1 A2 K1 K2 l1 l2 I1 I2 m1 m2 b12 b22 a1 a2 c1 c2) ∧
    Corner σ c θ K1 K2 l1 l2 I1 I2 b11 b21 b11 b21 (1 - θ) ∧
    Corner σ c θ K1 K2 l1 l2 I1 I2 b11 b21 b12 b22 (-θ) ∧
    Corner σ c θ K1 K2 l1 l2 I1 I2 b12 b22 b11 b21 (1 - θ) ∧
    Corner σ c θ K1 K2 l1 l2 I1 I2 b12 b22 b12 b22 (-θ)

/-- Satz 3 of `SATZ.md` for one choice of rates and one equilibrium, as a plain statement. -/
def Satz3 (W11 W12 W21 W22 g1 g2 d1 d2 : ℝ) (ex1 ey1 ez1 ex2 ey2 ez2 : ℝ) : Prop :=
  (∀ x1 y1 z1 x2 y2 z2 : ℝ, Endemic W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 z1 x2 y2 z2 →
    x1 = ex1 ∧ y1 = ey1 ∧ z1 = ez1 ∧ x2 = ex2 ∧ y2 = ey2 ∧ z2 = ez2) ∧
  ∀ x1 y1 z1 x2 y2 z2 : ℝ → ℝ, Solves W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 z1 x2 y2 z2 →
    0 ≤ x1 0 → 0 ≤ y1 0 → 0 ≤ z1 0 → 0 ≤ x2 0 → 0 ≤ y2 0 → 0 ≤ z2 0 →
    ¬(y1 0 = 0 ∧ y2 0 = 0) →
    Tendsto x1 atTop (𝓝 ex1) ∧ Tendsto y1 atTop (𝓝 ey1) ∧ Tendsto z1 atTop (𝓝 ez1) ∧
    Tendsto x2 atTop (𝓝 ex2) ∧ Tendsto y2 atTop (𝓝 ey2) ∧ Tendsto z2 atTop (𝓝 ez2)

/-! ## Derivation -/

open SIRS SIRS.TwoCity

variable {W11 W12 W21 W22 g1 g2 d1 d2 : ℝ}

/-- The rates as an object of the repository. -/
def par (W11 W12 W21 W22 g1 g2 d1 d2 : ℝ) : Params (Fin 2) :=
  ⟨!![W11, W12; W21, W22], ![g1, g2], ![d1, d2]⟩

/-- Nonnegative rates with `W12, W21 > 0` are what the repository calls irreducible. The diagonal
may vanish. -/
theorem par_valid (h11 : 0 ≤ W11) (h12 : 0 < W12) (h21 : 0 < W21) (h22 : 0 ≤ W22) (hg1 : 0 < g1)
    (hg2 : 0 < g2) (hd1 : 0 < d1) (hd2 : 0 < d2) : (par W11 W12 W21 W22 g1 g2 d1 d2).Valid where
  irreducible := by
    refine ⟨fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [par, h11, h12.le, h21.le, h22]
    · let _ := Matrix.toQuiver (par W11 W12 W21 W22 g1 g2 d1 d2).W
      have e01 : (0 : Fin 2) ⟶ 1 := ⟨by simpa [par] using h12⟩
      have e10 : (1 : Fin 2) ⟶ 0 := ⟨by simpa [par] using h21⟩
      intro i j
      fin_cases i <;> fin_cases j
      · exact ⟨e01.toPath.comp e10.toPath, by simp⟩
      · exact ⟨e01.toPath, by simp⟩
      · exact ⟨e10.toPath, by simp⟩
      · exact ⟨e10.toPath.comp e01.toPath, by simp⟩
  γ_pos i := by fin_cases i <;> simp [par, hg1, hg2]
  δ_pos i := by fin_cases i <;> simp [par, hd1, hd2]

/-- Conversely, `Valid` for two cities contains exactly these signs. -/
theorem valid_iff : (par W11 W12 W21 W22 g1 g2 d1 d2).Valid ↔
    (0 ≤ W11 ∧ 0 < W12 ∧ 0 < W21 ∧ 0 ≤ W22) ∧ (0 < g1 ∧ 0 < g2) ∧ 0 < d1 ∧ 0 < d2 := by
  constructor
  · intro h
    have h1 := W_pos_of_ne h (show (0 : Fin 2) ≠ 1 by decide)
    have h2 := W_pos_of_ne h (show (1 : Fin 2) ≠ 0 by decide)
    have h3 := h.irreducible.nonneg 0 0
    have h4 := h.irreducible.nonneg 1 1
    have h5 := h.γ_pos 0
    have h6 := h.γ_pos 1
    have h7 := h.δ_pos 0
    have h8 := h.δ_pos 1
    simp only [par, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨⟨h3, h1, h2, h4⟩, ⟨h5, h6⟩, h7, h8⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
    exact par_valid h1 h2 h3 h4 h5 h6 h7 h8

/-- A state from its four free coordinates. -/
def st (y1 y2 z1 z2 : ℝ) : State (Fin 2) := (![y1, y2], ![z1, z2])

theorem endemic_iff {x1 y1 z1 x2 y2 z2 : ℝ} (h1 : x1 + y1 + z1 = 1) (h2 : x2 + y2 + z2 = 1) :
    Endemic W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 z1 x2 y2 z2 ↔
      (par W11 W12 W21 W22 g1 g2 d1 d2).IsEndemic (st y1 y2 z1 z2) := by
  have e1 : 1 - y1 - z1 = x1 := by linarith
  have e2 : 1 - y2 - z2 = x2 := by linarith
  constructor
  · rintro ⟨⟨a1, a2, a3, -⟩, ⟨a4, a5, a6, -⟩, hy, b1, b2, b3, b4⟩
    refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, fun h => ?_, ?_⟩
    · fin_cases i <;> simp [st, State.x, State.y, State.z, e1, e2, a1, a4]
    · fin_cases i <;> simp [st, State.y, a2, a5]
    · fin_cases i <;> simp [st, State.z, a3, a6]
    · have c1 : y1 = 0 := congrFun h 0
      have c2 : y2 = 0 := congrFun h 1
      rcases hy with hy | hy
      · exact hy.ne' c1
      · exact hy.ne' c2
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
        simp [Params.field, Params.dy, Params.dz, par, st, State.x, State.y, State.z, e1, e2,
          Fin.sum_univ_two, b1, b2, b3, b4]
  · intro h
    have a1 := h.admissible.x_nonneg 0
    have a2 := h.admissible.x_nonneg 1
    have a3 := h.admissible.y_nonneg 0
    have a4 := h.admissible.y_nonneg 1
    have a5 := h.admissible.z_nonneg 0
    have a6 := h.admissible.z_nonneg 1
    have b1 := h.dy_eq_zero 0
    have b2 := h.dy_eq_zero 1
    have b3 := h.dz_eq_zero 0
    have b4 := h.dz_eq_zero 1
    simp only [Params.dy, Params.dz, par, st, State.x, State.y, State.z, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, e1, e2] at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4
    refine ⟨⟨a1, a3, a5, h1⟩, ⟨a2, a4, a6, h2⟩, ?_, b1, b2, b3, b4⟩
    by_contra! hc
    refine h.y_ne_zero (funext fun i => ?_)
    fin_cases i
    · exact le_antisymm hc.1 a3
    · exact le_antisymm hc.2 a4

/-- A solution in elementary terms is a solution in the sense of the repository. -/
theorem isSolution_of_solves {x1 y1 z1 x2 y2 z2 : ℝ → ℝ}
    (h : Solves W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 z1 x2 y2 z2) :
    (par W11 W12 W21 W22 g1 g2 d1 d2).IsSolution fun t => st (y1 t) (y2 t) (z1 t) (z2 t) := by
  obtain ⟨s1, s2, h1, h2, h3, h4⟩ := h
  intro t ht
  have e1 : 1 - y1 t - z1 t = x1 t := by linarith [s1 t ht]
  have e2 : 1 - y2 t - z2 t = x2 t := by linarith [s2 t ht]
  refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_)
    (hasDerivWithinAt_pi.2 fun i => ?_)
  · fin_cases i
    · simpa [Params.dy, par, st, State.x, State.y, State.z, Fin.sum_univ_two, e1] using h1 t ht
    · simpa [Params.dy, par, st, State.x, State.y, State.z, Fin.sum_univ_two, e2] using h2 t ht
  · fin_cases i
    · simpa [Params.dz, par, st, State.y, State.z] using h3 t ht
    · simpa [Params.dz, par, st, State.y, State.z] using h4 t ht

/-- From `GloballyStable` to the plain statement. -/
theorem satz3_of_globallyStable {ex1 ey1 ez1 ex2 ey2 ez2 : ℝ}
    (he : Endemic W11 W12 W21 W22 g1 g2 d1 d2 ex1 ey1 ez1 ex2 ey2 ez2)
    (hS : GloballyStable (par W11 W12 W21 W22 g1 g2 d1 d2)) :
    Satz3 W11 W12 W21 W22 g1 g2 d1 d2 ex1 ey1 ez1 ex2 ey2 ez2 := by
  obtain ⟨e, -, huniq, hconv⟩ := hS
  have s1 := he.1.2.2.2
  have s2 := he.2.1.2.2.2
  have hE := huniq _ ((endemic_iff s1 s2).1 he)
  subst hE
  refine ⟨fun x1 y1 z1 x2 y2 z2 h => ?_, fun x1 y1 z1 x2 y2 z2 h a1 a2 a3 a4 a5 a6 hne => ?_⟩
  · have t1 := h.1.2.2.2
    have t2 := h.2.1.2.2.2
    have h' := huniq _ ((endemic_iff t1 t2).1 h)
    have c1 : y1 = ey1 := congrFun (congrArg Prod.fst h') 0
    have c2 : y2 = ey2 := congrFun (congrArg Prod.fst h') 1
    have c3 : z1 = ez1 := congrFun (congrArg Prod.snd h') 0
    have c4 : z2 = ez2 := congrFun (congrArg Prod.snd h') 1
    exact ⟨by linarith, c1, c3, by linarith, c2, c4⟩
  · have t1 := h.1 0 le_rfl
    have t2 := h.2.1 0 le_rfl
    have e1 : 1 - y1 0 - z1 0 = x1 0 := by linarith
    have e2 : 1 - y2 0 - z2 0 = x2 0 := by linarith
    have hT := hconv _ (isSolution_of_solves h)
      ⟨fun i => by fin_cases i <;> simp [st, State.x, State.y, State.z, e1, e2, a1, a4],
        fun i => by fin_cases i <;> simp [st, State.y, a2, a5],
        fun i => by fin_cases i <;> simp [st, State.z, a3, a6]⟩
      fun h0 => hne ⟨congrFun h0 0, congrFun h0 1⟩
    have c1 : Tendsto y1 atTop (𝓝 ey1) := ((State.continuous_y 0).tendsto _).comp hT
    have c2 : Tendsto y2 atTop (𝓝 ey2) := ((State.continuous_y 1).tendsto _).comp hT
    have c3 : Tendsto z1 atTop (𝓝 ez1) := ((State.continuous_z 0).tendsto _).comp hT
    have c4 : Tendsto z2 atTop (𝓝 ez2) := ((State.continuous_z 1).tendsto _).comp hT
    have d1 : Tendsto x1 atTop (𝓝 ex1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ)).sub c1).sub c3
      rw [show 1 - ey1 - ez1 = ex1 by linarith] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      linarith [h.1 t ht]
    have d2 : Tendsto x2 atTop (𝓝 ex2) := by
      have := (tendsto_const_nhds (x := (1 : ℝ)).sub c2).sub c4
      rw [show 1 - ey2 - ez2 = ex2 by linarith] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      linarith [h.2.1 t ht]
    exact ⟨d1, c1, c3, d2, c2, c4⟩

section conditions

variable {x1 y1 z1 x2 y2 z2 : ℝ}

/-- B0 as typed above is `CondB0`. -/
theorem condB0_iff (h1 : x1 + y1 + z1 = 1) (h2 : x2 + y2 + z2 = 1) :
    B0 W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 x2 y2 ↔
      CondB0 (par W11 W12 W21 W22 g1 g2 d1 d2) (st y1 y2 z1 z2) := by
  have e1 : 1 - y1 - z1 = x1 := by linarith
  have e2 : 1 - y2 - z2 = x2 := by linarith
  constructor
  · rintro ⟨N, p1, p2, I1, I2, b11, b12, b21, b22, m1, m2, P1, P2, k1, k2, κ', rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, h', h''⟩
    constructor
    · intro l
      fin_cases l <;> simp [SIRS.TwoCity.κ, m, b, p, SIRS.TwoCity.N, Px, k, I, par, st, State.x, State.y, State.z, e1, e2]
      · simpa using h.1
      · simpa using h.2
    · intro i j l
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [m, b, p, SIRS.TwoCity.N, Px, par, st, State.x, State.y, State.z, e1, e2]
      exacts [h'.1, h'.2.2.1, h'.2.1, h'.2.2.2, h''.1, h''.2.2.1, h''.2.1, h''.2.2.2]
  · intro h
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simpa [SIRS.TwoCity.κ, m, b, p, SIRS.TwoCity.N, Px, k, I, par, st, State.x, State.y, State.z, e1, e2] using h.small 0
    · simpa [SIRS.TwoCity.κ, m, b, p, SIRS.TwoCity.N, Px, k, I, par, st, State.x, State.y, State.z, e1, e2] using h.small 1
    · simpa [m, b, p, SIRS.TwoCity.N, Px, par, st, State.x, State.y, State.z, e1, e2] using h.small' 0 0 0
    · simpa [m, b, p, SIRS.TwoCity.N, Px, par, st, State.x, State.y, State.z, e1, e2] using h.small' 0 1 0
    · simpa [m, b, p, SIRS.TwoCity.N, Px, par, st, State.x, State.y, State.z, e1, e2] using h.small' 0 0 1
    · simpa [m, b, p, SIRS.TwoCity.N, Px, par, st, State.x, State.y, State.z, e1, e2] using h.small' 0 1 1
    · simpa [m, b, p, SIRS.TwoCity.N, Px, par, st, State.x, State.y, State.z, e1, e2] using h.small' 1 0 0
    · simpa [m, b, p, SIRS.TwoCity.N, Px, par, st, State.x, State.y, State.z, e1, e2] using h.small' 1 1 0
    · simpa [m, b, p, SIRS.TwoCity.N, Px, par, st, State.x, State.y, State.z, e1, e2] using h.small' 1 0 1
    · simpa [m, b, p, SIRS.TwoCity.N, Px, par, st, State.x, State.y, State.z, e1, e2] using h.small' 1 1 1

end conditions


/-- The conditions B with the same `μ1, μ2, η` agree. -/
theorem condB_iff {x1 y1 z1 x2 y2 z2 μ1 μ2 η : ℝ} (h1 : x1 + y1 + z1 = 1) (h2 : x2 + y2 + z2 = 1) :
    B μ1 μ2 η W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 x2 y2 ↔
      CondB (par W11 W12 W21 W22 g1 g2 d1 d2) (st y1 y2 z1 z2) ![μ1, μ2] η := by
  have e1 : 1 - y1 - z1 = x1 := by linarith
  have e2 : 1 - y2 - z2 = x2 := by linarith
  have hx1 : (st y1 y2 z1 z2).x 0 = x1 := e1
  have hx2 : (st y1 y2 z1 z2).x 1 = x2 := e2
  have hy1 : (st y1 y2 z1 z2).y 0 = y1 := rfl
  have hy2 : (st y1 y2 z1 z2).y 1 = y2 := rfl
  constructor
  · rintro ⟨hm1, hm2, hη0, hη1, N, p1, p2, I1, I2, b11, b12, b21, b22, m1, m2, P1, P2, k1, k2, θ',
      l1, l2, A1, A2, K1, K2, σ, c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hF, c1, c2, c3, c4⟩
    refine ⟨fun i => by fin_cases i <;> simpa, hη0, hη1, fun j a c hne => ?_, fun j l => ?_⟩
    · have hne' : ¬(a 0 = 0 ∧ a 1 = 0 ∧ c 0 = 0 ∧ c 1 = 0) := fun ⟨q1, q2, q3, q4⟩ =>
        hne ⟨funext fun i => by fin_cases i <;> assumption,
          funext fun i => by fin_cases i <;> assumption⟩
      have h := hF _ _ _ _ hne'
      fin_cases j
      · refine h.1.trans_eq ?_
        simp [Form, F, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par]
      · refine h.2.trans_eq ?_
        simp [Form, F, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par]
    · fin_cases j <;> fin_cases l
      · simpa [Corner, L, r, w, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par,
          mul_pow, mul_assoc, Fin.sum_univ_two, -Finset.sum_sub_distrib] using c1
      · simpa [Corner, L, r, w, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par,
          mul_pow, mul_assoc, Fin.sum_univ_two, -Finset.sum_sub_distrib] using c2
      · simpa [Corner, L, r, w, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par,
          mul_pow, mul_assoc, Fin.sum_univ_two, -Finset.sum_sub_distrib] using c3
      · simpa [Corner, L, r, w, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par,
          mul_pow, mul_assoc, Fin.sum_univ_two, -Finset.sum_sub_distrib] using c4
  · intro h
    refine ⟨h.μ_lt 0, h.μ_lt 1, h.η_pos, h.η_lt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a1 a2 c1 c2 hne => ?_, ?_, ?_, ?_, ?_⟩
    · have hne' : ¬(![a1, a2] = 0 ∧ ![c1, c2] = 0) := fun ⟨q1, q2⟩ =>
        hne ⟨congrFun q1 0, congrFun q1 1, congrFun q2 0, congrFun q2 1⟩
      constructor
      · refine (h.form_pos 0 _ _ hne').trans_eq ?_
        simp [Form, F, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par]
      · refine (h.form_pos 1 _ _ hne').trans_eq ?_
        simp [Form, F, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par]
    · simpa [Corner, L, r, w, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par,
        mul_pow, mul_assoc, Fin.sum_univ_two, -Finset.sum_sub_distrib] using h.corner 0 0
    · simpa [Corner, L, r, w, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par,
        mul_pow, mul_assoc, Fin.sum_univ_two, -Finset.sum_sub_distrib] using h.corner 0 1
    · simpa [Corner, L, r, w, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par,
        mul_pow, mul_assoc, Fin.sum_univ_two, -Finset.sum_sub_distrib] using h.corner 1 0
    · simpa [Corner, L, r, w, A, K, k, Px, I, m, b, θ, p, SIRS.TwoCity.N, hx1, hx2, hy1, hy2, par,
        mul_pow, mul_assoc, Fin.sum_univ_two, -Finset.sum_sub_distrib] using h.corner 1 1

/-- **Satz 3 in elementary terms.** All hypotheses are visible here. -/
theorem satz3 (h11 : 0 ≤ W11) (h12 : 0 < W12) (h21 : 0 < W21) (h22 : 0 ≤ W22) (hg1 : 0 < g1)
    (hg2 : 0 < g2) (hd1 : 0 < d1) (hd2 : 0 < d2) {x1 y1 z1 x2 y2 z2 : ℝ}
    (he : Endemic W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 z1 x2 y2 z2)
    (hB : B0 W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 x2 y2 ∨
      ∃ μ1 μ2 η, B μ1 μ2 η W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 x2 y2) :
    Satz3 W11 W12 W21 W22 g1 g2 d1 d2 x1 y1 z1 x2 y2 z2 := by
  have hP := par_valid h11 h12 h21 h22 hg1 hg2 hd1 hd2
  have s1 := he.1.2.2.2
  have s2 := he.2.1.2.2.2
  have hE := (endemic_iff s1 s2).1 he
  refine satz3_of_globallyStable he ?_
  rcases hB with hB | ⟨μ1, μ2, η, hB⟩
  · exact globallyStable_of_condB0 hP hE ((condB0_iff s1 s2).1 hB)
  · exact globallyStable_of_condB hP hE ((condB_iff s1 s2).1 hB)

/-- The addendum (known case, Gatti and Como, Prop. 2) in elementary terms. For `W i j = u i * v j`
and equal recovery rates `g`, `R0 > 1` reads `g < u1 * v1 + u2 * v2`. The equilibrium is not given. -/
theorem addendum {u1 u2 v1 v2 g : ℝ} (hu1 : 0 < u1) (hu2 : 0 < u2) (hv1 : 0 < v1) (hv2 : 0 < v2)
    (hg : 0 < g) (hd1 : 0 < d1) (hd2 : 0 < d2) (hR : g < u1 * v1 + u2 * v2) :
    ∃ x1 y1 z1 x2 y2 z2 : ℝ,
      Endemic (u1 * v1) (u1 * v2) (u2 * v1) (u2 * v2) g g d1 d2 x1 y1 z1 x2 y2 z2 ∧
      Satz3 (u1 * v1) (u1 * v2) (u2 * v1) (u2 * v2) g g d1 d2 x1 y1 z1 x2 y2 z2 := by
  have hP := par_valid (mul_pos hu1 hv1).le (mul_pos hu1 hv2) (mul_pos hu2 hv1) (mul_pos hu2 hv2).le
    hg hg hd1 hd2
  have hR0 : 1 < (par (u1 * v1) (u1 * v2) (u2 * v1) (u2 * v2) g g d1 d2).R0 := by
    refine one_lt_R0_of_det (r := (u1 * v1 + u2 * v2) / g) ((one_lt_div hg).2 hR) ?_
    simp only [par, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp
    ring
  have hS := (globallyStable_of_rankOne hP hR0 (u := ![u1, u2]) (v := ![v1, v2])
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [par]) rfl).1
  obtain ⟨e, he, -⟩ := id hS
  have hst : st (e.y 0) (e.y 1) (e.z 0) (e.z 1) = e := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  have hE := (endemic_iff (e.x_add_y_add_z 0) (e.x_add_y_add_z 1)).2 (hst.symm ▸ he)
  exact ⟨_, _, _, _, _, _, hE, satz3_of_globallyStable hE hS⟩

/-- Solutions exist for every admissible start, so `satz3` does not speak about nothing. -/
theorem exists_solves (h11 : 0 ≤ W11) (h12 : 0 < W12) (h21 : 0 < W21) (h22 : 0 ≤ W22) (hg1 : 0 < g1)
    (hg2 : 0 < g2) (hd1 : 0 < d1) (hd2 : 0 < d2) {x1 y1 z1 x2 y2 z2 : ℝ}
    (h1 : 0 ≤ x1 ∧ 0 ≤ y1 ∧ 0 ≤ z1 ∧ x1 + y1 + z1 = 1)
    (h2 : 0 ≤ x2 ∧ 0 ≤ y2 ∧ 0 ≤ z2 ∧ x2 + y2 + z2 = 1) :
    ∃ X1 Y1 Z1 X2 Y2 Z2 : ℝ → ℝ, Solves W11 W12 W21 W22 g1 g2 d1 d2 X1 Y1 Z1 X2 Y2 Z2 ∧
      X1 0 = x1 ∧ Y1 0 = y1 ∧ Z1 0 = z1 ∧ X2 0 = x2 ∧ Y2 0 = y2 ∧ Z2 0 = z2 := by
  have hP := par_valid h11 h12 h21 h22 hg1 hg2 hd1 hd2
  have e1 : 1 - y1 - z1 = x1 := by linarith
  have e2 : 1 - y2 - z2 = x2 := by linarith
  obtain ⟨u, hu0, hu, -⟩ := Params.globalExistence hP.nonneg (st y1 y2 z1 z2)
    ⟨fun i => by fin_cases i <;> simp [st, State.x, State.y, State.z, e1, e2, h1.1, h2.1],
      fun i => by fin_cases i <;> simp [st, State.y, h1.2.1, h2.2.1],
      fun i => by fin_cases i <;> simp [st, State.z, h1.2.2.1, h2.2.2.1]⟩
  have hy := fun (i : Fin 2) t ht => State.hasDerivWithinAt_y (hu t ht) i
  have hz := fun (i : Fin 2) t ht => State.hasDerivWithinAt_z (hu t ht) i
  refine ⟨fun t => (u t).x 0, fun t => (u t).y 0, fun t => (u t).z 0, fun t => (u t).x 1,
    fun t => (u t).y 1, fun t => (u t).z 1, ⟨fun t _ => (u t).x_add_y_add_z 0,
    fun t _ => (u t).x_add_y_add_z 1, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩, ?_⟩
  · refine (hy 0 t ht).congr_deriv ?_
    change (par W11 W12 W21 W22 g1 g2 d1 d2).dy (u t) 0 = _
    simp [Params.dy, par, Fin.sum_univ_two]
  · refine (hy 1 t ht).congr_deriv ?_
    change (par W11 W12 W21 W22 g1 g2 d1 d2).dy (u t) 1 = _
    simp [Params.dy, par, Fin.sum_univ_two]
  · refine (hz 0 t ht).congr_deriv ?_
    change (par W11 W12 W21 W22 g1 g2 d1 d2).dz (u t) 0 = _
    simp [Params.dz, par]
  · refine (hz 1 t ht).congr_deriv ?_
    change (par W11 W12 W21 W22 g1 g2 d1 d2).dz (u t) 1 = _
    simp [Params.dz, par]
  · simp only [hu0]
    exact ⟨e1, rfl, rfl, e2, rfl, rfl⟩

/-! ## Examples and controls -/

/-- E1 satisfies every hypothesis of `satz3`, with B. -/
theorem e1_satz3 : Satz3 1 2 3 1 (3 / 2) 2 (3 / 2) 2 (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 4) (1 / 4) := by
  refine satz3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [Endemic]) (Or.inr ⟨1 / 4, 1 / 4, 1 / 4, ?_⟩)
  refine (condB_iff (z1 := 1 / 4) (z2 := 1 / 4) (by norm_num) (by norm_num)).2 ?_
  have h := ex1_condB
  have a1 : ex1 = par 1 2 3 1 (3 / 2) 2 (3 / 2) 2 := rfl
  have a2 : ex1Eq = st (1 / 4) (1 / 4) (1 / 4) (1 / 4) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  have a3 : (fun _ => 1 / 4 : Fin 2 → ℝ) = ![1 / 4, 1 / 4] := by
    funext i; fin_cases i <;> rfl
  rwa [a1, a2, a3] at h

/-- E3 satisfies every hypothesis of `satz3`, with B0. -/
theorem e3_satz3 : Satz3 1 (101 / 100) (51 / 50) 1 (201 / 200) (101 / 100) (201 / 200) (101 / 100)
    (1 / 2) (1 / 4) (1 / 4) (1 / 2) (1 / 4) (1 / 4) := by
  refine satz3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [Endemic]) (Or.inl ?_)
  refine (condB0_iff (z1 := 1 / 4) (z2 := 1 / 4) (by norm_num) (by norm_num)).2 ?_
  have h := ex3_condB0
  have a1 : ex3 = par 1 (101 / 100) (51 / 50) 1 (201 / 200) (101 / 100) (201 / 200) (101 / 100) := rfl
  have a2 : ex3Eq = st (1 / 4) (1 / 4) (1 / 4) (1 / 4) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  rwa [a1, a2] at h

/-- Boundary case: city 1 starts without infection and completely immune, city 2 with a share `ε`
of infected. The solution exists and still tends to the equilibrium of E1. -/
theorem e1_one_city_infected {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ x1 y1 z1 x2 y2 z2 : ℝ → ℝ, Solves 1 2 3 1 (3 / 2) 2 (3 / 2) 2 x1 y1 z1 x2 y2 z2 ∧
      y1 0 = 0 ∧ z1 0 = 1 ∧ y2 0 = ε ∧ Tendsto y1 atTop (𝓝 (1 / 4)) ∧
      Tendsto y2 atTop (𝓝 (1 / 4)) := by
  obtain ⟨x1, y1, z1, x2, y2, z2, h, a1, a2, a3, a4, a5, a6⟩ :=
    exists_solves (W11 := 1) (W12 := 2) (W21 := 3) (W22 := 1) (g1 := 3 / 2) (g2 := 2)
      (d1 := 3 / 2) (d2 := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (x1 := 0) (y1 := 0) (z1 := 1) (x2 := 1 - ε)
      (y2 := ε) (z2 := 0) (by norm_num) ⟨by linarith, h0.le, le_rfl, by ring⟩
  have hT := e1_satz3.2 _ _ _ _ _ _ h a1.ge a2.ge (by rw [a3]; norm_num) (by rw [a4]; linarith)
    (by rw [a5]; exact h0.le) a6.ge fun hc => h0.ne' (a5.symm.trans hc.2)
  exact ⟨x1, y1, z1, x2, y2, z2, h, a2, a3, a5, hT.2.1, hT.2.2.2.2.1⟩

/-- Control: `y(0) ≠ 0` cannot be dropped. Without infection the constant state solves the model. -/
theorem y_ne_zero_needed : ∃ x1 y1 z1 x2 y2 z2 : ℝ → ℝ,
    Solves 1 2 3 1 (3 / 2) 2 (3 / 2) 2 x1 y1 z1 x2 y2 z2 ∧ ¬Tendsto y1 atTop (𝓝 (1 / 4)) := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, ?_, fun h => ?_⟩
  · refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩ <;> intro t _ <;>
      simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)
  · have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this

/-- The value that Lean gives to `V` at `y = 0` is finite: the logarithm contributes nothing. -/
theorem coupledV_at_zero {ι : Type*} [Fintype ι] (w : CoupledWeights ι) (e s : State ι)
    (hs : s.y = 0) : coupledV w e s =
      ∑ i, (w.α i / 2 * (s.x i - e.x i) ^ 2 + w.β i / 2 * (s.z i - e.z i) ^ 2) - w.h e := by
  have h : w.h s = 0 := Finset.sum_eq_zero fun i _ => by rw [hs, Pi.zero_apply, mul_zero]
  simp [coupledV, h, sub_eq_add_neg]

/-- This value plays no role: `y = 0` is excluded from the set used in the proof, and on that set
`V` exceeds every bound as soon as the weighted infection is small enough. -/
theorem true_blow_up {ι : Type*} [Fintype ι] {w : CoupledWeights ι} (hw : w.Pos) {e : State ι}
    (he : 0 < w.h e) (c : ℝ) :
    ∃ ε > 0, ∀ s ∈ SomeInfected ι, w.h s < ε → c < coupledV w e s := by
  obtain ⟨ε, h0, h⟩ := exists_lower_bound_h hw he c
  exact ⟨ε, h0, fun s hs hlt => lt_of_not_ge fun hc =>
    (h s (CoupledWeights.h_pos_of_mem hw hs) hc).not_gt hlt⟩

/-- `SATZ.md`, section 1: B0 cannot hold if a diagonal entry of `W` vanishes. -/
theorem condB0_diag {P : Params (Fin 2)} {e : State (Fin 2)} (hP : P.Valid) (he : P.IsEndemic e)
    (h : CondB0 P e) (i j : Fin 2) : 0 < P.W i j := by
  have h1 := h.small' i j 0
  have h2 : 0 ≤ 24 * |m P e 0| * Px P e i := mul_nonneg (by positivity) (Px_pos hP he i).le
  have h3 := mul_pos (h2.trans_lt h1) (p_pos hP he j)
  rwa [b_mul_p hP he] at h3

/-- `SATZ.md`, section 1: in `F_i` the square `a_i²` has the factor `b_ii (η A_i + μ_i)`. -/
theorem F_diag_coeff {P : Params (Fin 2)} {e : State (Fin 2)} (hP : P.Valid) (he : P.IsEndemic e)
    (μ : Fin 2 → ℝ) (η : ℝ) (i : Fin 2) :
    F P e μ η i (Pi.single i 1) 0 = b P e i i * (η * A P e μ i + μ i) := by
  have hI := I_eq hP he i
  fin_cases i <;> simp [F, Fin.sum_univ_two] at hI ⊢ <;> rw [hI] <;> unfold m <;> ring

/-- `SATZ.md`, section 1: B cannot hold either if a diagonal entry of `W` vanishes. -/
theorem condB_diag {P : Params (Fin 2)} {e : State (Fin 2)} (hP : P.Valid) (he : P.IsEndemic e)
    {μ : Fin 2 → ℝ} {η : ℝ} (h : CondB P e μ η) (i : Fin 2) : P.W i i ≠ 0 := by
  intro h0
  have h1 := h.form_pos i (Pi.single i 1) 0 fun hc => by
    have := congrFun hc.1 i
    simp at this
  rw [F_diag_coeff hP he, b, h0, zero_div, zero_mul] at h1
  exact lt_irrefl _ h1

/-- `SATZ.md`, section 1: `m = 0` exactly for rank one and equal recovery rates. -/
theorem m_zero_iff {P : Params (Fin 2)} {e : State (Fin 2)} (hP : P.Valid) (he : P.IsEndemic e)
    (hW : ∀ i j, 0 < P.W i j) : (∀ i, m P e i = 0) ↔ P.W.det = 0 ∧ P.γ 0 = P.γ 1 := by
  have q0 := p_pos hP he 0
  have q1 := p_pos hP he 1
  have hs := m_eq_γ hP he
  have hdet : P.W.det = p P e 0 * p P e 1 * (b P e 0 0 * b P e 1 1 - b P e 0 1 * b P e 1 0) := by
    rw [Matrix.det_fin_two, ← b_mul_p hP he 0 0, ← b_mul_p hP he 0 1, ← b_mul_p hP he 1 0,
      ← b_mul_p hP he 1 1]
    ring
  constructor
  · intro h
    refine ⟨?_, by rw [h 0, h 1] at hs; linarith⟩
    have h0 := h 0
    have h1 := h 1
    unfold m at h0 h1
    rw [hdet, sub_eq_zero.1 h0, sub_eq_zero.1 h1]
    ring
  · rintro ⟨hd, hγ⟩
    rw [hdet] at hd
    have hd' := (mul_eq_zero.1 hd).resolve_left (mul_pos q0 q1).ne'
    have b01 : 0 < b P e 0 1 := div_pos (hW 0 1) q1
    have b11 : 0 < b P e 1 1 := div_pos (hW 1 1) q1
    have P0 := Px_pos hP he 0
    have P1 := Px_pos hP he 1
    rw [hγ, sub_self] at hs
    have h1 : m P e 0 * b P e 1 1 = m P e 1 * b P e 0 1 := by unfold m; linarith
    have h2 : m P e 0 * (Px P e 0 * b P e 0 1 + Px P e 1 * b P e 1 1) = 0 := by
      linear_combination b P e 0 1 * hs + Px P e 1 * h1
    have h3 : m P e 0 = 0 := (mul_eq_zero.1 h2).resolve_right (by positivity)
    have h4 : m P e 1 = 0 := by
      rw [h3, mul_zero, zero_add] at hs
      exact (mul_eq_zero.1 hs).resolve_left P1.ne'
    intro i
    fin_cases i
    exacts [h3, h4]

end Pr019

#print axioms Pr019.satz3
#print axioms Pr019.addendum
#print axioms Pr019.exists_solves
#print axioms Pr019.e1_satz3
#print axioms Pr019.e3_satz3
#print axioms Pr019.e1_one_city_infected
#print axioms Pr019.y_ne_zero_needed
#print axioms Pr019.coupledV_at_zero
#print axioms Pr019.true_blow_up
#print axioms Pr019.condB0_diag
#print axioms Pr019.condB_diag
#print axioms Pr019.m_zero_iff
#print axioms SIRS.TwoCity.globallyStable_of_condB0
#print axioms SIRS.TwoCity.globallyStable_of_condB
#print axioms SIRS.TwoCity.globallyStable_of_rankOne
#print axioms SIRS.TwoCity.tendsto_of_condB0
#print axioms SIRS.TwoCity.tendsto_of_condB
