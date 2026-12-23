module

public import SIRS.Unordered.Counterexample.Translate

/-!
# The true model shadows the certified wave

`shadow`: a solution of the true model that starts near the wave stays near it for the whole step.
`Good.tame`: at every time it is where the certified derivative predicts, up to `11 / 10¹²`.
-/

@[expose] public section

open Set Filter Topology Real

namespace SIRS.Unified.Unordered.Counterexample

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pr : Equiv.Perm ι} {K : ℝ}

/-- A solution of the true model whose start and duration are near the certified ones. -/
structure Good (C : Certificate ι pr) (K τ : ℝ) (x : ℝ → Pt ι) : Prop where
  traj : IsTraj K pr τ x
  τ_near : |τ - C.τ| ≤ 5 / 10 ^ 8
  start : ∀ i, |(x 0).start i - C.X 0 i| ≤ 5 / 10 ^ 8
  range : (x 0).Range
  fast : (x 0).Fast

/-- Radius of the tube around the wave. -/
noncomputable def tube : ℝ := 1 / (4 * 10 ^ 6)

omit [Fintype ι] [DecidableEq ι] in
theorem near_range {z q u P : ι → ℝ} (hr : InRange z q) (hu : ∀ j, 0 < u j) (hP : ∀ j, 0 < P j)
    (h : ∀ i, |logs u P i - logs z q i| ≤ tube) (j : ι) :
    (799 / 10000 ≤ u j ∧ u j ≤ 1551 / 1000) ∧ (919 / 1000 ≤ P j ∧ P j ≤ 1081 / 1000) := by
  have h1 := h (.inl j); have h2 := h (.inr j)
  simp only [logs, tube] at h1 h2
  have a1 := hr.z_ge j; have a2 := hr.z_le j; have a3 := hr.q_ge j; have a4 := hr.q_le j
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h2
  have b1 := abs_le.1 (exp_close (hu j) (by linarith) a2 h1 (h1.trans (by norm_num)))
  have b2 := abs_le.1 (exp_close (hP j) (by linarith) a4 (r := 1 / 10 ^ 6) (by linarith) (by linarith))
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {C : Certificate ι pr} {τ : ℝ} {x : ℝ → Pt ι}

omit [Fintype ι] [DecidableEq ι] in
theorem IsTraj.u_cont (h : IsTraj K pr τ x) (j : ι) : ContinuousOn (fun s => (x s).u j) (Icc 0 1) :=
  fun s hs => (h.u s hs j).continuousWithinAt.mono fun _ ht => ht.1

omit [Fintype ι] [DecidableEq ι] in
theorem IsTraj.P_cont (h : IsTraj K pr τ x) (j : ι) : ContinuousOn (fun s => (x s).P j) (Icc 0 1) :=
  fun s hs => (h.P s hs j).continuousWithinAt.mono fun _ ht => ht.1

omit [Fintype ι] [DecidableEq ι] in
theorem IsTraj.ζ_cont (h : IsTraj K pr τ x) (j : ι) : ContinuousOn (fun s => (x s).ζ K j) (Icc 0 1) :=
  fun s hs => (h.ζ s hs j).continuousWithinAt.mono fun _ ht => ht.1

/-- The estimate behind `shadow`, up to a time `T` until which the solution is known to be tame. -/
theorem shadow_aux (hK : 10 ^ 32 ≤ K) (g : Good C K τ x) {T : ℝ} (hT : T ≤ 1)
    (hr : ∀ s ∈ Icc 0 T, (x s).Range) (ht : ∀ s ∈ Icc 0 T, ∀ i, |(x s).slow K i - C.X s i| ≤ tube) :
    ∀ s ∈ Icc 0 T, (x s).Slow K pr ∧ (x s).Fast ∧
      ∀ i, |(x s).slow K i - C.X s i - C.pred (fun i => (x 0).start i - C.X 0 i) (τ - C.τ) s i| ≤ 11 / 10 ^ 12 := by
  have hsub : ∀ s ∈ Icc 0 T, s ∈ Icc (0 : ℝ) 1 := fun s h => ⟨h.1, h.2.trans hT⟩
  have hτ := abs_le.1 g.τ_near; have hτC := abs_le.1 C.τ_near
  have hsl : ∀ s ∈ Icc 0 T, (x s).Slow K pr := fun s hs => ⟨hr s hs, g.traj.rel s (hsub s hs)⟩
  have hf := fast_stays hK (by linarith) hT g.traj hsl g.fast
  have hK0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  have key := C.linearise (T := T) hT (X₁ := fun s => (x s).slow K) (X₂ := C.X)
    (ρ₁ := fun s i => τ * (x s).R K pr i) (ρ₂ := fun s i => C.X' s i - C.τ * C.w s i) (τ₁ := τ) (τ₂ := C.τ)
    (t := tube) (d := tube) (D := 5 / 10 ^ 8) (g₀ := 1 / 10 ^ 20) (b := 1 / 10 ^ 12)
    (G := fun s => 11 / 10 ^ 13 * s) (r := fun _ => 11 / 10 ^ 13)
    (v := fun i => (x 0).start i - C.X 0 i) (by unfold tube; norm_num) (by norm_num) (by norm_num)
    (fun i s hs => (g.traj.slow hK (hsub s hs) (hsl s hs) (hf s hs) i).continuousWithinAt.mono fun _ h => h.1)
    (fun i => (C.X_cont i).mono (Icc_subset_Icc_right hT))
    (fun s hs i => (g.traj.slow hK (hsub s (Ico_subset_Icc_self hs)) (hsl s (Ico_subset_Icc_self hs))
      (hf s (Ico_subset_Icc_self hs)) i).mono fun _ h => hs.1.trans h)
    (fun s hs i => (C.X_deriv ⟨hs.1, hs.2.trans_le hT⟩ i).congr_deriv (by
      rw [C.h_X (hsub s (Ico_subset_Icc_self hs))]; ring))
    (fun s hs => ht s (Ico_subset_Icc_self hs)) (fun s hs i => by simp [tube])
    (fun s hs => ht s (Ico_subset_Icc_self hs)) g.start g.τ_near g.τ_near ?_ ?_ ?_ (by simp) ?_ ?_
  · intro s hs
    refine ⟨hsl s hs, hf s hs, fun i => (key s hs i).trans ?_⟩
    have := (hsub s hs).2; linarith [hs.1]
  · intro i
    have h1 := Pt.start_near hK ⟨g.range, g.traj.rel 0 ⟨le_rfl, zero_le_one⟩⟩ g.fast i
    rwa [show (x 0).slow K i - C.X 0 i - ((x 0).start i - C.X 0 i) = (x 0).slow K i - (x 0).start i by ring]
  · intro s hs i
    have hs' := Ico_subset_Icc_self hs
    have h1 := (Pt.R_le hK (hsl s hs') (hf s hs') i).trans
      ((le_abs_self _).trans (small hK (a := 100000) (by norm_num)))
    have h2 := mul_bd (a := τ) (A := 2) (abs_le.2 ⟨by linarith, by linarith⟩) h1
    have h3 := abs_le.1 (C.X_defect ⟨hs.1, hs.2.trans_le hT⟩ i)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro s; simpa using (hasDerivAt_id s).const_mul (11 / 10 ^ 13 : ℝ)
  · intro s hs; have := hs.1; positivity
  · unfold tube; norm_num

/-- **Shadowing.** -/
theorem shadow (hK : 10 ^ 32 ≤ K) (g : Good C K τ x) :
    ∀ s ∈ Icc (0 : ℝ) 1, (x s).Range ∧ ∀ i, |(x s).slow K i - C.X s i| ≤ tube := by
  set c : ℝ → ι ⊕ ι → ℝ := fun s => logs (fun j => max ((x s).ζ K j) (1 / 100)) (fun j => max ((x s).P j) (1 / 100))
  have cc : ∀ i, ContinuousOn (fun s => c s i) (Icc 0 1) := by
    rintro (j | j)
    · exact ((g.traj.ζ_cont j).sup continuousOn_const).log fun s _ => by
        have := le_max_right ((x s).ζ K j) (1 / 100); positivity
    · exact continuousOn_const.mul (((g.traj.P_cont j).sup continuousOn_const).log fun s _ => by
        have := le_max_right ((x s).P j) (1 / 100); positivity)
  have ceq : ∀ s, (x s).Slow K pr → (x s).Fast → c s = (x s).slow K := fun s h1 h2 => by
    have a1 : (fun j => max ((x s).ζ K j) (1 / 100)) = (x s).ζ K := funext fun j =>
      max_eq_left (by linarith [Pt.ζ_bd hK h1 h2 j])
    have a2 : (fun j => max ((x s).P j) (1 / 100)) = (x s).P := funext fun j =>
      max_eq_left (by linarith [h1.P_ge j])
    simp only [c, a1, a2, Pt.slow]
  have sl0 : (x 0).Slow K pr := ⟨g.range, g.traj.rel 0 ⟨le_rfl, zero_le_one⟩⟩
  have hτ := abs_le.1 g.τ_near; have hτC := abs_le.1 C.τ_near
  -- the bounds in the form of one family
  let f : (ι ⊕ ι) ⊕ (ι ⊕ ι) → ℝ → ℝ := fun k s => match k with
    | .inl i => c s i - C.X s i
    | .inr (.inl j) => (x s).u j - 8375 / 10000
    | .inr (.inr j) => (x s).P j - 1
  let b : (ι ⊕ ι) ⊕ (ι ⊕ ι) → ℝ := fun k => match k with
    | .inl _ => tube
    | .inr (.inl _) => 7625 / 10000
    | .inr (.inr _) => 1 / 10
  have range_of : ∀ s, (∀ k, |f k s| ≤ b k) → (x s).Range := fun s h => by
    have h1 : ∀ j, |(x s).u j - 8375 / 10000| ≤ 7625 / 10000 := fun j => h (.inr (.inl j))
    have h2 : ∀ j, |(x s).P j - 1| ≤ 1 / 10 := fun j => h (.inr (.inr j))
    exact ⟨fun j => by linarith [abs_le.1 (h1 j)], fun j => by linarith [abs_le.1 (h1 j)],
      fun j => by linarith [abs_le.1 (h2 j)], fun j => by linarith [abs_le.1 (h2 j)]⟩
  have tame : ∀ T ≤ 1, (∀ s ∈ Icc 0 T, ∀ k, |f k s| ≤ b k) → ∀ s ∈ Icc 0 T, (x s).Range ∧
      ∀ i, |(x s).slow K i - C.X s i| ≤ tube := fun T hT h => by
    have hr : ∀ s ∈ Icc 0 T, (x s).Range := fun s hs => range_of s (h s hs)
    have hsl : ∀ s ∈ Icc 0 T, (x s).Slow K pr := fun s hs => ⟨hr s hs, g.traj.rel s ⟨hs.1, hs.2.trans hT⟩⟩
    have hf := fast_stays hK (by linarith) hT g.traj hsl g.fast
    exact fun s hs => ⟨hr s hs, fun i => by rw [← ceq s (hsl s hs) (hf s hs)]; exact h s hs (.inl i)⟩
  have key := bootstrap (f := f) (b := b) ?_ ?_ ?_
  · exact tame 1 le_rfl key
  · rintro (i | j | j)
    exacts [(cc i).sub (C.X_cont i), (g.traj.u_cont j).sub continuousOn_const,
      (g.traj.P_cont j).sub continuousOn_const]
  · rintro (i | j | j)
    · change |c 0 i - C.X 0 i| ≤ tube
      rw [ceq 0 sl0 g.fast]
      have h1 := abs_le.1 (Pt.start_near hK sl0 g.fast i); have h2 := abs_le.1 (g.start i)
      unfold tube; exact abs_le.2 ⟨by linarith, by linarith⟩
    · change |(x 0).u j - 8375 / 10000| ≤ 7625 / 10000
      exact abs_le.2 ⟨by linarith [g.range.u_ge j], by linarith [g.range.u_le j]⟩
    · change |(x 0).P j - 1| ≤ 1 / 10
      exact abs_le.2 ⟨by linarith [g.range.P_ge j], by linarith [g.range.P_le j]⟩
  · intro T hT h
    have ht := tame T hT.2 h
    obtain ⟨h1, h2, h3⟩ := shadow_aux hK g hT.2 (fun s hs => (ht s hs).1) (fun s hs => (ht s hs).2) T ⟨hT.1, le_rfl⟩
    have h4 := (ht T ⟨hT.1, le_rfl⟩).2
    have h5 := near_range (C.range T hT) (fun j => by linarith [Pt.ζ_bd hK h1 h2 j])
      (fun j => by linarith [h1.P_ge j]) h4
    rintro (i | j | j)
    · change |c T i - C.X T i| < tube
      rw [ceq T h1 h2]
      have h6 := abs_le.1 (h3 i); have h7 := abs_le.1 (C.pred_le g.start g.τ_near hT i)
      unfold tube; exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have h6 := h5 j
      have h7 := abs_le.1 (small hK ((Pt.E_le hK h1 h2 j).1.trans (by norm_num)))
      have h8 := Pt.ζ_eq K (x T) j
      change |(x T).u j - 8375 / 10000| < 7625 / 10000
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have h6 := h5 j
      change |(x T).P j - 1| < 1 / 10
      exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem Good.tame (hK : 10 ^ 32 ≤ K) (g : Good C K τ x) : ∀ s ∈ Icc (0 : ℝ) 1, (x s).Slow K pr ∧ (x s).Fast ∧
    ∀ i, |(x s).slow K i - C.X s i - C.pred (fun i => (x 0).start i - C.X 0 i) (τ - C.τ) s i| ≤ 11 / 10 ^ 12 :=
  shadow_aux hK g le_rfl (fun s hs => (shadow hK g s hs).1) fun s hs => (shadow hK g s hs).2

end SIRS.Unified.Unordered.Counterexample
