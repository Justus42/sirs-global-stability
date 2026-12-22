module

public import SIRS.Demography.Fractions

@[expose] public section

/-!
# With three stages the equilibrium can be unstable

One city, no births and deaths. An infected person passes through three stages one after the other
and is then immune for a while. Only people in the first stage infect others:

  `x'  = δ z - β x I₁`,  `I₁' = β x I₁ - r₁ I₁`,  `I₂' = r₁ I₁ - r₂ I₂`,  `I₃' = r₂ I₂ - r₃ I₃`,
  `z'  = r₃ I₃ - δ z`,   `x + I₁ + I₂ + I₃ + z = 1`.

So the last two stages act like additional stages of immunity. With `β = 321`, `r₁ = 300` and
`r₂ = r₃ = δ = 1` the basic reproduction number is `321 / 300 > 1`, there is exactly one equilibrium
with infection, and it is **not stable** (`not_stable`): arbitrarily close to it there are solutions
that move away to a fixed distance. Hence `ThresholdLaw` is false for these rates
(`not_thresholdLaw`), and the theorem of `SIRS/TwoStage/Main.lean` has no analogue for three
arbitrary stages.

Nothing is claimed here about what these solutions do later, or about how many solutions converge to
the equilibrium. That several stages can cause oscillations is known in the literature.
-/

open Set Filter Topology

namespace SIRS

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

namespace ThreeStage

/-! ### The model -/

/-- The rates. -/
structure Params where
  /-- Infection rate of people in the first stage. -/
  β : ℝ
  /-- Rate at which people leave the first stage. -/
  r₁ : ℝ
  /-- Rate at which people leave the second stage. -/
  r₂ : ℝ
  /-- Rate at which people leave the third stage. -/
  r₃ : ℝ
  /-- Rate at which immunity is lost. -/
  δ : ℝ

/-- A state `(I₁, I₂, I₃, z)`: the fractions of people in the three stages and of immune people. -/
abbrev State := ℝ × ℝ × ℝ × ℝ

/-- The susceptible fraction. -/
def State.x (s : State) : ℝ := 1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2

/-- All fractions are nonnegative (their sum is `1`). -/
def admissible : Set State := {s | 0 ≤ s.x ∧ 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2.1 ∧ 0 ≤ s.2.2.2}

/-- States with somebody in the first stage, the only one that infects. -/
def infected : Set State := {s | s.1 ≠ 0}

/-- Everybody is susceptible. -/
def diseaseFree : State := (0, 0, 0, 0)

/-- The vector field of the model. -/
def Params.field (P : Params) (s : State) : State :=
  (P.β * s.x * s.1 - P.r₁ * s.1, P.r₁ * s.1 - P.r₂ * s.2.1, P.r₂ * s.2.1 - P.r₃ * s.2.2.1,
    P.r₃ * s.2.2.1 - P.δ * s.2.2.2)

/-- The basic reproduction number: infection rate times mean duration of the first stage. -/
noncomputable def Params.R0 (P : Params) : ENNReal := ENNReal.ofReal (P.β / P.r₁)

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
def example₃ : Params := { β := 321, r₁ := 300, r₂ := 1, r₃ := 1, δ := 1 }

theorem exists_solution {s : State} (hs : s ∈ admissible) :
    ∃ u : ℝ → State, u 0 = s ∧ Solves example₃.field u ∧ ∀ t, 0 ≤ t → u t ∈ admissible := by
  rw [← adm_eq] at hs ⊢
  refine fractions.exists_solution (F := example₃.field)
    (G := fun p => (321 * p 0 * p 1 - 300 * p 1, 300 * p 1 - 1 * p 2, 1 * p 2 - 1 * p 3,
      1 * p 3 - 1 * p 4)) (by fun_prop) (fun s => rfl) (fun p hp k hk => ?_) hs
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  fin_cases k
  · replace hk : p 0 = 0 := hk
    change 0 ≤ -(321 * p 0 * p 1 - 300 * p 1 + (300 * p 1 - 1 * p 2) + (1 * p 2 - 1 * p 3)
      + (1 * p 3 - 1 * p 4))
    rw [hk]
    linarith
  · replace hk : p 1 = 0 := hk
    change 0 ≤ 321 * p 0 * p 1 - 300 * p 1
    simp [hk]
  · replace hk : p 2 = 0 := hk
    change 0 ≤ 300 * p 1 - 1 * p 2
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
noncomputable def endemic : State := (7 / 96407, 2100 / 96407, 2100 / 96407, 2100 / 96407)

theorem one_lt_R0 : 1 < example₃.R0 := by
  rw [Params.R0, ENNReal.one_lt_ofReal]
  norm_num [example₃]

theorem endemic_admissible : endemic ∈ admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [endemic, State.x]

theorem endemic_infected : endemic ∈ infected := by
  change (7 / 96407 : ℝ) ≠ 0
  norm_num

theorem endemic_equilibrium : example₃.field endemic = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    norm_num [endemic, example₃, Params.field, State.x]

/-- It is the only equilibrium with infection. -/
theorem eq_endemic {s : State} (hI : s ∈ infected) (hF : example₃.field s = 0) : s = endemic := by
  have h1 : 321 * s.x * s.1 - 300 * s.1 = 0 := congrArg Prod.fst hF
  have h2 : 300 * s.1 - 1 * s.2.1 = 0 := congrArg (fun p => p.2.1) hF
  have h3 : 1 * s.2.1 - 1 * s.2.2.1 = 0 := congrArg (fun p => p.2.2.1) hF
  have h4 : 1 * s.2.2.1 - 1 * s.2.2.2 = 0 := congrArg (fun p => p.2.2.2) hF
  have h5 : 321 * s.x - 300 = 0 := by
    have h6 : (321 * s.x - 300) * s.1 = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_right hI
  rw [State.x] at h5
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change s.1 = 7 / 96407
    linarith
  · change s.2.1 = 2100 / 96407
    linarith
  · change s.2.2.1 = 2100 / 96407
    linarith
  · change s.2.2.2 = 2100 / 96407
    linarith

/-! ### Instability -/

/-- A quadratic form in the deviations `a` (of `300 * I₁`), `b`, `c`, `d` from the equilibrium. -/
def quad (a b c d : ℝ) : ℝ :=
  22 * a ^ 2 + 160 * b ^ 2 + 176 * c ^ 2 + 128 * d ^ 2
    + 2 * (a * b - 5 * a * c - 19 * a * d + 168 * b * c + 135 * b * d + 146 * c * d)

/-- `quad` as a function of the state. -/
noncomputable def growing (s : State) : ℝ :=
  quad (300 * s.1 - 2100 / 96407) (s.2.1 - 2100 / 96407) (s.2.2.1 - 2100 / 96407)
    (s.2.2.2 - 2100 / 96407)

/-- The derivative of `quad` if `a, b, c, d` have the derivatives `a', b', c', d'`. -/
def quadDot (a b c d a' b' c' d' : ℝ) : ℝ :=
  2 * ((22 * a + b - 5 * c - 19 * d) * a' + (a + 160 * b + 168 * c + 135 * d) * b'
    + (-5 * a + 168 * b + 176 * c + 146 * d) * c' + (-19 * a + 135 * b + 146 * c + 128 * d) * d')

/-- The derivative of `growing` along the model. -/
noncomputable def growingDot (s : State) : ℝ :=
  quadDot (300 * s.1 - 2100 / 96407) (s.2.1 - 2100 / 96407) (s.2.2.1 - 2100 / 96407)
    (s.2.2.2 - 2100 / 96407) (300 * (example₃.field s).1) (example₃.field s).2.1
    (example₃.field s).2.2.1 (example₃.field s).2.2.2

/-- The linear part: a positive quadratic form remains. -/
theorem linear_part (a b c d : ℝ) :
    1 / 100 * quad a b c d
      + 1 / 1000000 * ((22 * a + b - 5 * c - 19 * d) ^ 2 + (a / 300 + b + c + d) ^ 2)
      ≤ quadDot a b c d (-(6300 / 901) * (a / 300 + b + c + d)) (a - b) (b - c) (c - d) := by
  unfold quad quadDot
  linarith [sq_nonneg (a + 1 / 5 * b + 2 / 5 * c + 11 / 10 * d),
    sq_nonneg (b + 31 / 10 * c + 9 / 10 * d), sq_nonneg (c + 1 / 5 * d), sq_nonneg (a + b),
    sq_nonneg (a + 4 * c), sq_nonneg (a - 4 * c), sq_nonneg (a + 8 * d), sq_nonneg (b + 4 * c),
    sq_nonneg (b + 8 * d), sq_nonneg (c + 2 * d)]

/-- Near the equilibrium the function `growing` grows exponentially. -/
theorem growing_le {s : State} (hs : dist s endemic < 1 / 10 ^ 11) :
    1 / 100 * growing s ≤ growingDot s := by
  have h1 : |s.1 - 7 / 96407| < 1 / 10 ^ 11 := (le_max_left _ _).trans_lt hs
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  obtain ⟨a, ha⟩ : ∃ a, a = 300 * s.1 - 2100 / 96407 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = s.2.1 - 2100 / 96407 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = s.2.2.1 - 2100 / 96407 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = s.2.2.2 - 2100 / 96407 := ⟨_, rfl⟩
  have e1 : s.1 = a / 300 + 7 / 96407 := by rw [ha]; ring
  have e2 : s.2.1 = b + 2100 / 96407 := by rw [hb]; ring
  have e3 : s.2.2.1 = c + 2100 / 96407 := by rw [hc]; ring
  have e4 : s.2.2.2 = d + 2100 / 96407 := by rw [hd]; ring
  have f1 : 300 * (example₃.field s).1
      = -(6300 / 901) * (a / 300 + b + c + d) - 321 * a * (a / 300 + b + c + d) := by
    change 300 * (321 * (1 - s.1 - s.2.1 - s.2.2.1 - s.2.2.2) * s.1 - 300 * s.1) = _
    rw [e1, e2, e3, e4]
    ring
  have f2 : (example₃.field s).2.1 = a - b := by
    change 300 * s.1 - 1 * s.2.1 = _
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
  have h5 : 0 ≤ 1 / 1000000 - 321 * a := by
    rw [ha]
    norm_num at h3 ⊢
    linarith
  have h6 : 0 ≤ 1 / 1000000 + 321 * a := by
    rw [ha]
    norm_num at h2 ⊢
    linarith
  have h7 := mul_nonneg h5
    (sq_nonneg ((22 * a + b - 5 * c - 19 * d) + (a / 300 + b + c + d)))
  have h8 := mul_nonneg h6
    (sq_nonneg ((22 * a + b - 5 * c - 19 * d) - (a / 300 + b + c + d)))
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
  have ha := (h1.const_mul 300).sub_const (2100 / 96407)
  have hb := h2.sub_const (2100 / 96407)
  have hc := h3.sub_const (2100 / 96407)
  have hd := h4.sub_const (2100 / 96407)
  refine (((((ha.pow 2).const_mul 22).add ((hb.pow 2).const_mul 160)).add
    ((hc.pow 2).const_mul 176)).add ((hd.pow 2).const_mul 128)).add
    ((((((ha.mul hb).sub ((ha.const_mul 5).mul hc)).sub ((ha.const_mul 19).mul hd)).add
      ((hb.const_mul 168).mul hc)).add ((hb.const_mul 135).mul hd)).add
      ((hc.const_mul 146).mul hd) |>.const_mul 2) |>.congr_deriv ?_
  simp only [growingDot, quadDot]
  push_cast
  ring

/-- **The equilibrium with infection is not stable.** -/
theorem not_stable : ¬ StableIn example₃.field admissible endemic := by
  refine not_stableIn_of_growth (L := growing) (D := growingDot) (r := 1 / 10 ^ 11)
    (k := 1 / 100) (by norm_num) (by norm_num) (by unfold growing quad; fun_prop)
    (fun u hu t ht => hasDerivWithinAt_growing hu ht) (fun s hs => growing_le hs) fun η hη => ?_
  -- slightly more people in the second stage
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hη (by norm_num : (0 : ℝ) < 1 / 10))
  have hr1 := hr.trans_le (min_le_left _ _)
  have hr2 := hr.trans_le (min_le_right _ _)
  let s : State := (7 / 96407, 2100 / 96407 + r, 2100 / 96407, 2100 / 96407)
  have hs : s ∈ admissible := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ 1 - 7 / 96407 - (2100 / 96407 + r) - 2100 / 96407 - 2100 / 96407
      linarith
    · change (0 : ℝ) ≤ 7 / 96407
      norm_num
    · change 0 ≤ 2100 / 96407 + r
      linarith
    · change (0 : ℝ) ≤ 2100 / 96407
      norm_num
    · change (0 : ℝ) ≤ 2100 / 96407
      norm_num
  obtain ⟨u, hu0, hu, -⟩ := exists_solution hs
  refine ⟨u, hu, hu0 ▸ hs, ?_, ?_⟩
  · rw [hu0]
    simpa [s, endemic, Prod.dist_eq, Real.dist_eq, abs_of_pos hr0] using And.intro hr1 hη
  · rw [hu0]
    have h : growing s = 160 * r ^ 2 := by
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

end ThreeStage

end SIRS
