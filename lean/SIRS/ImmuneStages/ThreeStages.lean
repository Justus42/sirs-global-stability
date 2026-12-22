module

public import SIRS.Demography.Fractions

@[expose] public section

/-!
# With three stages of immunity the equilibrium can be unstable

One city, no births and deaths. After recovery a person passes through three stages of immunity, one
after the other, and is then susceptible again:

  `x'  = δ₃ z₃ - β x y`,  `y' = β x y - γ y`,
  `z₁' = γ y - δ₁ z₁`,  `z₂' = δ₁ z₁ - δ₂ z₂`,  `z₃' = δ₂ z₂ - δ₃ z₃`,   `x + y + z₁ + z₂ + z₃ = 1`.

With `β = 152`, `γ = 133` and `δ₁ = δ₂ = δ₃ = 1` the basic reproduction number is
`152 / 133 = 8 / 7`, there is exactly one equilibrium with infection, and it is **not stable**
(`not_stable`): arbitrarily close to it there are solutions that move away to a fixed distance.
Hence `ThresholdLaw` is false for these rates (`not_thresholdLaw`), and the theorem of
`SIRS/ImmuneStages/Main.lean` has no analogue for three arbitrary stages of immunity.

Nothing is claimed here about what these solutions do later, or about how many solutions converge to
the equilibrium. That several stages of immunity can cause oscillations is known in the literature.
-/

open Set Filter Topology

namespace SIRS.ImmuneStages

/-- **Instability.** If a continuous function `L` grows along solutions near `e` at least like
`exp (k * t)`, and arbitrarily close to `e` there are starts with `L > 0`, then `e` is not
stable. -/
theorem not_stableIn_of_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → E} {Adm : Set E} {e : E} {L D : E → ℝ} {r k : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hL : Continuous L)
    (hder : ∀ u, Solves F u → ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun τ => L (u τ)) (D (u t)) (Ici 0) t)
    (hgrow : ∀ s, dist s e < r → k * L s ≤ D s)
    (hstart : ∀ η > 0, ∃ u, Solves F u ∧ u 0 ∈ Adm ∧ dist (u 0) e < η ∧ 0 < L (u 0)) :
    ¬ StableIn F Adm e := by
  intro hstab
  obtain ⟨η, hη, h1⟩ := hstab r hr
  obtain ⟨u, hu, h0, hclose, hpos⟩ := hstart η hη
  have hnear := h1 u hu h0 hclose
  obtain ⟨C, hC⟩ := (isCompact_closedBall e r).exists_bound_of_continuousOn hL.continuousOn
  -- `L (u t) * exp (-k t)` does not decrease
  have hd : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => L (u τ) * Real.exp (-k * τ))
      (D (u τ) * Real.exp (-k * τ) + L (u τ) * (Real.exp (-k * τ) * -k)) (Ici 0) τ :=
    fun τ hτ => by
      have he : HasDerivAt (fun τ => Real.exp (-k * τ)) (Real.exp (-k * τ) * -k) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-k)).exp
      exact (hder u hu τ hτ).mul he.hasDerivWithinAt
  have hmono : MonotoneOn (fun τ => L (u τ) * Real.exp (-k * τ)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun τ hτ => (hd τ hτ).continuousWithinAt)
      (fun τ hτ => (hd τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
    have h2 := mul_le_mul_of_nonneg_right (hgrow _ (hnear τ (interior_subset hτ)))
      (Real.exp_pos (-k * τ)).le
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = |C| / (k * L (u 0)) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg (abs_nonneg _) (mul_pos hk hpos).le
  have h2 := hmono self_mem_Ici ht0 ht0
  simp only [mul_zero, Real.exp_zero, mul_one] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (k * t)).le
  rw [mul_assoc, ← Real.exp_add, show -k * t + k * t = 0 by ring, Real.exp_zero, mul_one] at h3
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k * t)) hpos.le
  have h5 : L (u 0) * (k * t + 1) = |C| + L (u 0) := by
    have := hpos.ne'
    rw [ht]
    field_simp
  have h6 := (le_abs_self _).trans (hC (u t) (Metric.mem_closedBall.2 (hnear t ht0).le))
  linarith [le_abs_self C]

namespace ThreeStages

/-! ### The model -/

/-- The rates. -/
structure Params where
  /-- Infection rate. -/
  β : ℝ
  /-- Recovery rate. -/
  γ : ℝ
  /-- Rate of the transition from the first to the second stage of immunity. -/
  δ₁ : ℝ
  /-- Rate of the transition from the second to the third stage of immunity. -/
  δ₂ : ℝ
  /-- Rate at which people in the third stage become susceptible again. -/
  δ₃ : ℝ

/-- A state `(y, z₁, z₂, z₃)`: the infected fraction and the three immune fractions. -/
abbrev State := ℝ × ℝ × ℝ × ℝ

/-- The susceptible fraction. -/
def State.x (s : State) : ℝ := 1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2

/-- All fractions are nonnegative (their sum is `1`). -/
def admissible : Set State := {s | 0 ≤ s.x ∧ 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2.1 ∧ 0 ≤ s.2.2.2}

/-- States with infection. -/
def infected : Set State := {s | s.1 ≠ 0}

/-- Everybody is susceptible. -/
def diseaseFree : State := (0, 0, 0, 0)

/-- The vector field of the model. -/
def Params.field (P : Params) (s : State) : State :=
  (P.β * s.x * s.1 - P.γ * s.1, P.γ * s.1 - P.δ₁ * s.2.1, P.δ₁ * s.2.1 - P.δ₂ * s.2.2.1,
    P.δ₂ * s.2.2.1 - P.δ₃ * s.2.2.2)

/-- The basic reproduction number: infection rate times mean duration of an infection. -/
noncomputable def Params.R0 (P : Params) : ENNReal := ENNReal.ofReal (P.β / P.γ)

/-- Check of the definitions: the equation for `x = 1 - y - z₁ - z₂ - z₃` is the intended one. -/
theorem Params.dx_eq (P : Params) (s : State) :
    -((P.field s).1 + (P.field s).2.1 + (P.field s).2.2.1 + (P.field s).2.2.2)
      = P.δ₃ * s.2.2.2 - P.β * s.x * s.1 := by
  simp only [Params.field]; ring

/-! ### Solutions -/

/-- The five fractions of a state. -/
def fractions : Fractions State (Fin 5) where
  q k s := ![s.x, s.1, s.2.1, s.2.2.1, s.2.2.2] k
  dq k s := ![-(s.1 + s.2.1 + s.2.2.1 + s.2.2.2), s.1, s.2.1, s.2.2.1, s.2.2.2] k
  hasDeriv := by
    intro k u u' S t h
    have h1 : HasDerivWithinAt (fun τ => (u τ).1) u'.1 S t := h.fst
    have h2 : HasDerivWithinAt (fun τ => (u τ).2.1) u'.2.1 S t := h.snd.fst
    have h3 : HasDerivWithinAt (fun τ => (u τ).2.2.1) u'.2.2.1 S t := h.snd.snd.fst
    have h4 : HasDerivWithinAt (fun τ => (u τ).2.2.2) u'.2.2.2 S t := h.snd.snd.snd
    fin_cases k
    · exact ((((h1.const_sub 1).sub h2).sub h3).sub h4).congr_deriv (by
        change -u'.1 - u'.2.1 - u'.2.2.1 - u'.2.2.2 = -(u'.1 + u'.2.1 + u'.2.2.1 + u'.2.2.2)
        ring)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  smooth := by
    intro k
    fin_cases k
    · change ContDiff ℝ 1 fun s : State => 1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2
      fun_prop
    · change ContDiff ℝ 1 fun s : State => s.1
      fun_prop
    · change ContDiff ℝ 1 fun s : State => s.2.1
      fun_prop
    · change ContDiff ℝ 1 fun s : State => s.2.2.1
      fun_prop
    · change ContDiff ℝ 1 fun s : State => s.2.2.2
      fun_prop
  continuous_dq := by
    intro k
    fin_cases k
    · change Continuous fun s : State => -(s.1 + s.2.1 + s.2.2.1 + s.2.2.2)
      fun_prop
    · change Continuous fun s : State => s.1
      fun_prop
    · change Continuous fun s : State => s.2.1
      fun_prop
    · change Continuous fun s : State => s.2.2.1
      fun_prop
    · change Continuous fun s : State => s.2.2.2
      fun_prop
  inj s s' h := Prod.ext (h 1) (Prod.ext (h 2) (Prod.ext (h 3) (h 4)))
  compact := by
    refine (isCompact_Icc (a := (0 : State)) (b := 1)).of_isClosed_subset ?_ fun s hs => ?_
    · have h : {s : State | ∀ k, 0 ≤ ![s.x, s.1, s.2.1, s.2.2.1, s.2.2.2] k}
          = {s | 0 ≤ 1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2} ∩ ({s | 0 ≤ s.1} ∩ ({s | 0 ≤ s.2.1} ∩
            ({s | 0 ≤ s.2.2.1} ∩ {s | 0 ≤ s.2.2.2}))) := by
        ext s
        simp [Fin.forall_fin_succ, State.x]
      rw [h]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          ((isClosed_le (by fun_prop) (by fun_prop)).inter
            ((isClosed_le (by fun_prop) (by fun_prop)).inter
              (isClosed_le (by fun_prop) (by fun_prop)))))
    · have h0 : 0 ≤ 1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2 := hs 0
      have h1 : 0 ≤ s.1 := hs 1
      have h2 : 0 ≤ s.2.1 := hs 2
      have h3 : 0 ≤ s.2.2.1 := hs 3
      have h4 : 0 ≤ s.2.2.2 := hs 4
      refine ⟨⟨h1, h2, h3, h4⟩, ?_, ?_, ?_, ?_⟩
      · change s.1 ≤ 1
        linarith
      · change s.2.1 ≤ 1
        linarith
      · change s.2.2.1 ≤ 1
        linarith
      · change s.2.2.2 ≤ 1
        linarith
  le_one s hs := by
    have h0 : 0 ≤ 1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2 := hs 0
    have h1 : 0 ≤ s.1 := hs 1
    have h2 : 0 ≤ s.2.1 := hs 2
    have h3 : 0 ≤ s.2.2.1 := hs 3
    have h4 : 0 ≤ s.2.2.2 := hs 4
    intro k
    fin_cases k
    · change 1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2 ≤ 1
      linarith
    · change s.1 ≤ 1
      linarith
    · change s.2.1 ≤ 1
      linarith
    · change s.2.2.1 ≤ 1
      linarith
    · change s.2.2.2 ≤ 1
      linarith

theorem adm_eq : fractions.adm = admissible := by
  ext s
  simp [Fractions.adm, admissible, fractions, Fin.forall_fin_succ]

/-- The rates of the example. -/
def example₃ : Params := { β := 152, γ := 133, δ₁ := 1, δ₂ := 1, δ₃ := 1 }

theorem exists_solution {s : State} (hs : s ∈ admissible) :
    ∃ u : ℝ → State, u 0 = s ∧ Solves example₃.field u ∧ ∀ t, 0 ≤ t → u t ∈ admissible := by
  rw [← adm_eq] at hs ⊢
  refine fractions.exists_solution (F := example₃.field)
    (G := fun p => (152 * p 0 * p 1 - 133 * p 1, 133 * p 1 - 1 * p 2, 1 * p 2 - 1 * p 3,
      1 * p 3 - 1 * p 4)) (by fun_prop) (fun s => rfl) (fun p hp k hk => ?_) hs
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  fin_cases k
  · replace hk : p 0 = 0 := hk
    change 0 ≤ -(152 * p 0 * p 1 - 133 * p 1 + (133 * p 1 - 1 * p 2) + (1 * p 2 - 1 * p 3)
      + (1 * p 3 - 1 * p 4))
    rw [hk]
    linarith
  · replace hk : p 1 = 0 := hk
    change 0 ≤ 152 * p 0 * p 1 - 133 * p 1
    simp [hk]
  · replace hk : p 2 = 0 := hk
    change 0 ≤ 133 * p 1 - 1 * p 2
    rw [hk]
    linarith
  · replace hk : p 3 = 0 := hk
    change 0 ≤ 1 * p 2 - 1 * p 3
    rw [hk]
    linarith
  · replace hk : p 4 = 0 := hk
    change 0 ≤ 1 * p 3 - 1 * p 4
    rw [hk]
    linarith

/-! ### The equilibrium -/

/-- The equilibrium with infection. -/
noncomputable def endemic : State := (1 / 3200, 133 / 3200, 133 / 3200, 133 / 3200)

theorem one_lt_R0 : 1 < example₃.R0 := by
  rw [Params.R0, ENNReal.one_lt_ofReal]
  norm_num [example₃]

theorem endemic_admissible : endemic ∈ admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [endemic, State.x]

theorem endemic_infected : endemic ∈ infected := by
  change (1 / 3200 : ℝ) ≠ 0
  norm_num

theorem endemic_equilibrium : example₃.field endemic = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    norm_num [endemic, example₃, Params.field, State.x]

/-- It is the only equilibrium with infection. -/
theorem eq_endemic {s : State} (hI : s ∈ infected) (hF : example₃.field s = 0) : s = endemic := by
  have h1 : 152 * s.x * s.1 - 133 * s.1 = 0 := congrArg Prod.fst hF
  have h2 : 133 * s.1 - 1 * s.2.1 = 0 := congrArg (fun p => p.2.1) hF
  have h3 : 1 * s.2.1 - 1 * s.2.2.1 = 0 := congrArg (fun p => p.2.2.1) hF
  have h4 : 1 * s.2.2.1 - 1 * s.2.2.2 = 0 := congrArg (fun p => p.2.2.2) hF
  have h5 : 152 * s.x - 133 = 0 := by
    have h6 : (152 * s.x - 133) * s.1 = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_right hI
  rw [State.x] at h5
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change s.1 = 1 / 3200
    linarith
  · change s.2.1 = 133 / 3200
    linarith
  · change s.2.2.1 = 133 / 3200
    linarith
  · change s.2.2.2 = 133 / 3200
    linarith

/-! ### Instability -/

/-- A quadratic form in the deviations `a` (of `133 * y`), `b`, `c`, `d` (of `z₁`, `z₂`, `z₃`) from
the equilibrium. -/
def quad (a b c d : ℝ) : ℝ :=
  157 * a ^ 2 + 1035 * b ^ 2 + 1150 * c ^ 2 + 826 * d ^ 2
    + 2 * (8 * a * b - 35 * a * c - 131 * a * d + 1087 * b * c + 855 * b * d + 935 * c * d)

/-- `quad` as a function of the state. -/
noncomputable def growing (s : State) : ℝ :=
  quad (133 * s.1 - 133 / 3200) (s.2.1 - 133 / 3200) (s.2.2.1 - 133 / 3200)
    (s.2.2.2 - 133 / 3200)

/-- The derivative of `quad` if `a, b, c, d` have the derivatives `a', b', c', d'`. -/
def quadDot (a b c d a' b' c' d' : ℝ) : ℝ :=
  2 * ((157 * a + 8 * b - 35 * c - 131 * d) * a' + (8 * a + 1035 * b + 1087 * c + 855 * d) * b'
    + (-35 * a + 1087 * b + 1150 * c + 935 * d) * c'
    + (-131 * a + 855 * b + 935 * c + 826 * d) * d')

/-- The derivative of `growing` along the model. -/
noncomputable def growingDot (s : State) : ℝ :=
  quadDot (133 * s.1 - 133 / 3200) (s.2.1 - 133 / 3200) (s.2.2.1 - 133 / 3200)
    (s.2.2.2 - 133 / 3200) (133 * (example₃.field s).1) (example₃.field s).2.1
    (example₃.field s).2.2.1 (example₃.field s).2.2.2

/-- The linear part: a positive quadratic form remains. -/
theorem linear_part (a b c d : ℝ) :
    1 / 1000 * quad a b c d
      + 1 / 1000000 * ((157 * a + 8 * b - 35 * c - 131 * d) ^ 2 + (a / 133 + b + c + d) ^ 2)
      ≤ quadDot a b c d (-(2527 / 400) * (a / 133 + b + c + d)) (a - b) (b - c) (c - d) := by
  unfold quad quadDot
  linarith [sq_nonneg (a - 302 / 1000 * b + 1092 / 1000 * c + 672 / 1000 * d),
    sq_nonneg (b + 440 / 1000 * c + 802 / 1000 * d), sq_nonneg (c + 268 / 1000 * d), sq_nonneg d,
    sq_nonneg (a + b), sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a - c), sq_nonneg (a + d),
    sq_nonneg (a - d), sq_nonneg (b + c), sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (b - d),
    sq_nonneg (c + d), sq_nonneg (c - d)]

/-- Near the equilibrium the function `growing` grows exponentially. -/
theorem growing_le {s : State} (hs : dist s endemic < 1 / 10 ^ 11) :
    1 / 1000 * growing s ≤ growingDot s := by
  have h1 : |s.1 - 1 / 3200| < 1 / 10 ^ 11 := (le_max_left _ _).trans_lt hs
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  obtain ⟨a, ha⟩ : ∃ a, a = 133 * s.1 - 133 / 3200 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = s.2.1 - 133 / 3200 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = s.2.2.1 - 133 / 3200 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = s.2.2.2 - 133 / 3200 := ⟨_, rfl⟩
  have e1 : s.1 = a / 133 + 1 / 3200 := by rw [ha]; ring
  have e2 : s.2.1 = b + 133 / 3200 := by rw [hb]; ring
  have e3 : s.2.2.1 = c + 133 / 3200 := by rw [hc]; ring
  have e4 : s.2.2.2 = d + 133 / 3200 := by rw [hd]; ring
  have f1 : 133 * (example₃.field s).1
      = -(2527 / 400) * (a / 133 + b + c + d) - 152 * a * (a / 133 + b + c + d) := by
    change 133 * (152 * (1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2) * s.1 - 133 * s.1) = _
    rw [e1, e2, e3, e4]
    ring
  have f2 : (example₃.field s).2.1 = a - b := by
    change 133 * s.1 - 1 * s.2.1 = _
    rw [e1, e2]
    ring
  have f3 : (example₃.field s).2.2.1 = b - c := by
    change 1 * s.2.1 - 1 * s.2.2.1 = _
    rw [e2, e3]
    ring
  have f4 : (example₃.field s).2.2.2 = c - d := by
    change 1 * s.2.2.1 - 1 * s.2.2.2 = _
    rw [e3, e4]
    ring
  rw [growing, growingDot, f1, f2, f3, f4, ← ha, ← hb, ← hc, ← hd]
  have h4 := linear_part a b c d
  -- the quadratic part of the model is small
  have h5 : 0 ≤ 1 / 1000000 - 152 * a := by
    rw [ha]
    norm_num at h3 ⊢
    linarith
  have h6 : 0 ≤ 1 / 1000000 + 152 * a := by
    rw [ha]
    norm_num at h2 ⊢
    linarith
  have h7 := mul_nonneg h5
    (sq_nonneg ((157 * a + 8 * b - 35 * c - 131 * d) + (a / 133 + b + c + d)))
  have h8 := mul_nonneg h6
    (sq_nonneg ((157 * a + 8 * b - 35 * c - 131 * d) - (a / 133 + b + c + d)))
  unfold quadDot at h4 ⊢
  linarith

theorem hasDerivWithinAt_growing {u : ℝ → State} (hu : Solves example₃.field u) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun τ => growing (u τ)) (growingDot (u t)) (Ici 0) t := by
  have h := hu t ht
  have h1 : HasDerivWithinAt (fun τ => (u τ).1) (example₃.field (u t)).1 (Ici 0) t := h.fst
  have h2 : HasDerivWithinAt (fun τ => (u τ).2.1) (example₃.field (u t)).2.1 (Ici 0) t := h.snd.fst
  have h3 : HasDerivWithinAt (fun τ => (u τ).2.2.1) (example₃.field (u t)).2.2.1 (Ici 0) t :=
    h.snd.snd.fst
  have h4 : HasDerivWithinAt (fun τ => (u τ).2.2.2) (example₃.field (u t)).2.2.2 (Ici 0) t :=
    h.snd.snd.snd
  have ha := (h1.const_mul 133).sub_const (133 / 3200)
  have hb := h2.sub_const (133 / 3200)
  have hc := h3.sub_const (133 / 3200)
  have hd := h4.sub_const (133 / 3200)
  refine (((((ha.pow 2).const_mul 157).add ((hb.pow 2).const_mul 1035)).add
    ((hc.pow 2).const_mul 1150)).add ((hd.pow 2).const_mul 826)).add
    ((((((ha.const_mul 8).mul hb).sub ((ha.const_mul 35).mul hc)).sub
      ((ha.const_mul 131).mul hd)).add ((hb.const_mul 1087).mul hc)).add
      ((hb.const_mul 855).mul hd) |>.add ((hc.const_mul 935).mul hd) |>.const_mul 2)
    |>.congr_deriv ?_
  simp only [growingDot, quadDot]
  push_cast
  ring

/-- **The equilibrium with infection is not stable.** -/
theorem not_stable : ¬ StableIn example₃.field admissible endemic := by
  refine not_stableIn_of_growth (L := growing) (D := growingDot) (r := 1 / 10 ^ 11)
    (k := 1 / 1000) (by norm_num) (by norm_num) (by unfold growing quad; fun_prop)
    (fun u hu t ht => hasDerivWithinAt_growing hu ht) (fun s hs => growing_le hs) fun η hη => ?_
  -- slightly more people in the first stage of immunity
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hη (by norm_num : (0 : ℝ) < 1 / 10))
  have hr1 := hr.trans_le (min_le_left _ _)
  have hr2 := hr.trans_le (min_le_right _ _)
  let s : State := (1 / 3200, 133 / 3200 + r, 133 / 3200, 133 / 3200)
  have hs : s ∈ admissible := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ 1 - 1 / 3200 - (133 / 3200 + r) - 133 / 3200 - 133 / 3200
      linarith
    · change (0 : ℝ) ≤ 1 / 3200
      norm_num
    · change 0 ≤ 133 / 3200 + r
      linarith
    · change (0 : ℝ) ≤ 133 / 3200
      norm_num
    · change (0 : ℝ) ≤ 133 / 3200
      norm_num
  obtain ⟨u, hu0, hu, -⟩ := exists_solution hs
  refine ⟨u, hu, hu0 ▸ hs, ?_, ?_⟩
  · rw [hu0]
    simpa [s, endemic, Prod.dist_eq, Real.dist_eq, abs_of_pos hr0] using And.intro hr1 hη
  · rw [hu0]
    have h : growing s = 1035 * r ^ 2 := by
      simp only [growing, quad, s]
      ring
    rw [h]
    positivity

/-- **`ThresholdLaw` fails** for these rates, although `1 < R0`. -/
theorem not_thresholdLaw :
    ¬ ThresholdLaw example₃.field admissible infected diseaseFree example₃.R0 := by
  rintro ⟨-, -, h⟩
  obtain ⟨-, -, e, -, hI, hF, -, hs, -⟩ := h one_lt_R0
  exact not_stable (eq_endemic hI hF ▸ hs)

end ThreeStages

end SIRS.ImmuneStages
