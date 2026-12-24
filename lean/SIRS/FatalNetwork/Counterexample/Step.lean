module

public import SIRS.FatalNetwork.Counterexample.Shadow

/-!
# Two solutions near the wave

`step`: at the end of the step, the difference of the slow variables of two solutions is what the certified
derivative predicts, up to a relative error of about `10⁻⁴`, and the fast variables have contracted by the
factor `20 / S`.
-/

@[expose] public section

open Set Filter Topology Real

namespace SIRS.FatalNetwork.Counterexample

open SIRS.Unified.Unordered.Counterexample (K_ge mul_bd logs Certificate tube bootstrap wall exp_close)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pr : Equiv.Perm ι} {K S : ℝ}
  {C : Certificate ι pr} {τ τ' : ℝ} {x y : ℝ → Pt ι}

/-- The estimate behind `step`, up to a time `T` until which the slow variables are known to be close. -/
theorem step_aux (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) (g : Good C K τ x) (g' : Good C K τ' y) {D : ℝ} (hD : 0 < D)
    (hττ : |τ - τ'| ≤ D) (hv : ∀ i, |(x 0).start i - (y 0).start i| ≤ D)
    (hf0 : ∀ k, |(x 0).fast k - (y 0).fast k| ≤ diffSize k.2 * (S * D)) {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1)
    (hd : ∀ s ∈ Icc 0 T, ∀ i, |(x s).slow K i - (y s).slow K i| ≤ 5 * D)
    (hu : ∀ s ∈ Icc 0 T, ∀ j, |(x s).v j - (y s).v j| ≤ 20 * D) :
    ∀ s ∈ Icc 0 T, Compare K S (wall S s) (20 * D) pr (x s) (y s) ∧
      ∀ i, |(x s).slow K i - (y s).slow K i -
        C.pred (fun i => (x 0).start i - (y 0).start i) (τ - τ') s i| ≤ 143 / 10 ^ 6 * D := by
  have hK' := K_ge hS hK
  have hS0 : 0 < S := by linarith [show (0 : ℝ) < 10 ^ 16 by norm_num]
  have hK0 : 0 < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  have hsub : ∀ s ∈ Icc 0 T, s ∈ Icc (0 : ℝ) 1 := fun s h => ⟨h.1, h.2.trans hT⟩
  have hτ := abs_le.1 g.τ_near; have hτ' := abs_le.1 g'.τ_near; have hτC := abs_le.1 C.τ_near
  have hx := g.tame hK'; have hy := g'.tame hK'
  have hP : ∀ s ∈ Icc 0 T, ∀ j, |(x s).P j - (y s).P j| ≤ 20 * D := fun s hs j => by
    have h1 := hd s hs (.inr j)
    have h2 := abs_le.1 ((shadow hK' g s (hsub s hs)).2 (.inr j))
    have h3 := abs_le.1 ((shadow hK' g' s (hsub s hs)).2 (.inr j))
    simp only [Pt.slow, logs] at h1 h2 h3
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h1
    refine (exp_close (B := 11 / 10) (r := D / 4) (by linarith [(hx s (hsub s hs)).1.P_ge j])
      (by linarith [(hy s (hsub s hs)).1.P_ge j]) ((hy s (hsub s hs)).1.P_le j) (by linarith) ?_).trans (by linarith)
    unfold tube at h2 h3; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hc := diff_stays (Δ := 20 * D) hS hK (by positivity) (τ := τ) (τ' := τ') (by linarith) (by linarith)
    (by linarith) hT g.traj g'.traj (fun s hs => (hx s (hsub s hs)).1) (fun s hs => (hy s (hsub s hs)).1)
    (fun s hs => (hx s (hsub s hs)).2.1) (fun s hs => (hy s (hsub s hs)).2.1) hu hP (fun k => (hf0 k).trans (by
      have : 0 ≤ diffSize k.2 := by rcases k with ⟨i, k⟩; fin_cases k <;> norm_num [diffSize]
      refine mul_le_mul_of_nonneg_left ?_ this
      have : 0 < S * D := by positivity
      unfold wall; linarith))
  set a : ℝ := 13000000 * (20 * D) / K with ha
  have ha0 : 0 < a := by positivity
  have haS : a * S ≤ 1 / 10 ^ 7 * D := by
    rw [ha, hK, show 13000000 * (20 * D) / S ^ 2 * S = 260000000 * D / S by field_simp; ring, div_le_iff₀ hS0]
    nlinarith
  have key := C.linearise (T := T) hT (X₁ := fun s => (x s).slow K) (X₂ := fun s => (y s).slow K)
    (ρ₁ := fun s i => τ * (x s).R K pr i) (ρ₂ := fun s i => τ' * (y s).R K pr i) (τ₁ := τ) (τ₂ := τ')
    (t := tube) (d := 5 * D) (D := D) (g₀ := 20 * D / 10 ^ 8) (b := 28 / 10 ^ 6 * D)
    (G := fun s => a * (S * (s - s ^ 2 / 2) + s)) (r := fun s => a * wall S s)
    (v := fun i => (x 0).start i - (y 0).start i) (by unfold tube; norm_num) (by positivity) (by positivity)
    (fun i s hs => (g.traj.slow hK' (hsub s hs) (hx s (hsub s hs)).1 (hx s (hsub s hs)).2.1 i).continuousWithinAt.mono
      fun _ h => h.1)
    (fun i s hs => (g'.traj.slow hK' (hsub s hs) (hy s (hsub s hs)).1 (hy s (hsub s hs)).2.1 i).continuousWithinAt.mono
      fun _ h => h.1)
    (fun s hs i => (g.traj.slow hK' (hsub s (Ico_subset_Icc_self hs)) (hx s (hsub s (Ico_subset_Icc_self hs))).1
      (hx s (hsub s (Ico_subset_Icc_self hs))).2.1 i).mono fun _ h => hs.1.trans h)
    (fun s hs i => (g'.traj.slow hK' (hsub s (Ico_subset_Icc_self hs)) (hy s (hsub s (Ico_subset_Icc_self hs))).1
      (hy s (hsub s (Ico_subset_Icc_self hs))).2.1 i).mono fun _ h => hs.1.trans h)
    (fun s hs => (shadow hK' g s (hsub s (Ico_subset_Icc_self hs))).2)
    (fun s hs => (shadow hK' g' s (hsub s (Ico_subset_Icc_self hs))).2)
    (fun s hs => hd s (Ico_subset_Icc_self hs)) hv hττ g.τ_near ?_ ?_ ?_ (by simp) ?_ ?_
  · refine fun s hs => ⟨hc s hs, fun i => (key s hs i).trans ?_⟩
    have h1 := (hsub s hs).2
    have h2 : a * (S * (s - s ^ 2 / 2) + s) ≤ a * (2 * S) := by
      refine mul_le_mul_of_nonneg_left ?_ ha0.le
      have : S * (s - s ^ 2 / 2) ≤ S * 1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) hS0.le
      linarith [show (1 : ℝ) ≤ 10 ^ 16 by norm_num]
    have h3 : 28 / 10 ^ 6 * D * s ≤ 28 / 10 ^ 6 * D * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  · intro i
    have := (hc 0 ⟨le_rfl, hT0⟩).dstart i
    rwa [show (x 0).slow K i - (y 0).slow K i - ((x 0).start i - (y 0).start i) =
      (x 0).slow K i - (x 0).start i - ((y 0).slow K i - (y 0).start i) by ring]
  · intro s hs i
    have hs' := Ico_subset_Icc_self hs
    have h := hc s hs'
    have h1 := mul_bd (a := τ) (A := 1001 / 1000) (abs_le.2 ⟨by linarith, by linarith⟩) (h.dR i)
    have h2 := mul_bd hττ (Pt.R_le hK' h.hy h.hyf i)
    have h3 : D * (100000 / K) ≤ 100000 * (wall S s * (20 * D)) / K := by
      rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hK0.le
      have : 20 * D ≤ wall S s * (20 * D) := le_mul_of_one_le_left (by positivity) h.hQ
      linarith
    have h4 : 0 < wall S s * (20 * D) / K := div_pos h.QΔ_pos hK0
    have h5 : a * wall S s = 13000000 * (wall S s * (20 * D) / K) := by rw [ha]; ring
    rw [show τ * (x s).R K pr i - τ' * (y s).R K pr i =
      τ * ((x s).R K pr i - (y s).R K pr i) + (τ - τ') * (y s).R K pr i by ring, h5]
    rw [mul_div_assoc] at h1 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro s
    have h1 := (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).const_mul S).add (hasDerivAt_id s)
    exact (h1.const_mul a).congr_deriv (by unfold wall; simp)
  · intro s hs
    have h1 := (hsub s hs).2; have h2 := hs.1
    have : 0 ≤ s - s ^ 2 / 2 := by nlinarith
    positivity
  · unfold tube; linarith

/-- **Two solutions near the wave.** -/
theorem step (hS : 10 ^ 16 ≤ S) (hK : K = S ^ 2) (g : Good C K τ x) (g' : Good C K τ' y) {D : ℝ} (hD : 0 < D)
    (hττ : |τ - τ'| ≤ D) (hv : ∀ i, |(x 0).start i - (y 0).start i| ≤ D)
    (hf0 : ∀ k, |(x 0).fast k - (y 0).fast k| ≤ diffSize k.2 * (S * D)) :
    (∀ i, |(x 1).start i - (y 1).start i -
      C.pred (fun i => (x 0).start i - (y 0).start i) (τ - τ') 1 i| ≤ 144 / 10 ^ 6 * D) ∧
    ∀ k, |(x 1).fast k - (y 1).fast k| ≤ diffSize k.2 * (20 * D) := by
  have hK' := K_ge hS hK
  have hx := g.tame hK'; have hy := g'.tame hK'
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let f : (ι ⊕ ι) ⊕ ι → ℝ → ℝ := fun k s => match k with
    | .inl i => (x s).slow K i - (y s).slow K i
    | .inr j => (x s).v j - (y s).v j
  let b : (ι ⊕ ι) ⊕ ι → ℝ := fun k => match k with
    | .inl _ => 5 * D
    | .inr _ => 20 * D
  -- `u` is controlled by `log ζ` and by `log u`
  have u_of : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j r, |(x s).start (.inl j) - (y s).start (.inl j)| ≤ r →
      |(x s).v j - (y s).v j| ≤ 32 / 10 * r := fun s hs j r h => by
    have a1 := abs_le.1 ((shadow hK' g s hs).2 (.inl j)); have a2 := abs_le.1 ((shadow hK' g' s hs).2 (.inl j))
    have a3 := abs_le.1 (Pt.start_near hK' (hx s hs).1 (hx s hs).2.1 (.inl j))
    have a4 := abs_le.1 (Pt.start_near hK' (hy s hs).1 (hy s hs).2.1 (.inl j))
    refine (exp_close (B := 16 / 10) (r := r) (by linarith [(hx s hs).1.v_ge j])
      (by linarith [(hy s hs).1.v_ge j]) ((hy s hs).1.v_le j) h ?_).trans (by linarith)
    unfold tube at a1 a2
    change |(x s).start (.inl j) - (y s).start (.inl j)| ≤ 1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have aux := fun (T : ℝ) (hT : T ∈ Icc (0 : ℝ) 1) (h : ∀ s ∈ Icc 0 T, ∀ k, |f k s| ≤ b k) =>
    step_aux hS hK g g' hD hττ hv hf0 hT.1 hT.2 (fun s hs i => h s hs (.inl i)) (fun s hs j => h s hs (.inr j))
  have u0 : ∀ j, |(x 0).v j - (y 0).v j| ≤ 32 / 10 * D := fun j => u_of 0 h00 j D (hv _)
  have key := bootstrap (f := f) (b := b) ?_ ?_ ?_
  · obtain ⟨h1, h2⟩ := aux 1 ⟨zero_le_one, le_rfl⟩ key 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have h3 := abs_le.1 (h1.dstart i); have h4 := abs_le.1 (h2 i)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have := (close_iff.1 h1.toClose).2.2 k
      simpa [wall] using this
  · rintro (i | j)
    · exact fun s hs => ((g.traj.slow hK' hs (hx s hs).1 (hx s hs).2.1 i).sub
        (g'.traj.slow hK' hs (hy s hs).1 (hy s hs).2.1 i)).continuousWithinAt.mono fun _ h => h.1
    · exact (g.traj.v_cont j).sub (g'.traj.v_cont j)
  · rintro (i | j)
    · change |(x 0).slow K i - (y 0).slow K i| ≤ 5 * D
      have hP0 : ∀ j, |(x 0).P j - (y 0).P j| ≤ 20 * D := fun j => by
        have h1 := hv (.inr j)
        have h2 := abs_le.1 (g.start (.inr j)); have h3 := abs_le.1 (g'.start (.inr j))
        simp only [Pt.start, logs] at h1 h2 h3
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h1
        exact (exp_close (B := 11 / 10) (r := D) (by linarith [g.range.P_ge j]) (by linarith [g'.range.P_ge j])
          (g'.range.P_le j) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)).trans (by linarith)
      have hS0 : 0 < S := by linarith [show (0 : ℝ) < 10 ^ 16 by norm_num]
      have hw : S * D ≤ wall S 0 * (20 * D) := by
        have : 0 < S * D := by positivity
        unfold wall; linarith
      have hc : Compare K S (wall S 0) (20 * D) pr (x 0) (y 0) :=
        ⟨close_iff.2 ⟨fun j => (u0 j).trans (by linarith), hP0, fun k => (hf0 k).trans
          (mul_le_mul_of_nonneg_left hw (by rcases k with ⟨i, k⟩; fin_cases k <;> norm_num [diffSize]))⟩,
          hS, hK, by positivity, by unfold wall; linarith,
          by unfold wall; linarith [show (1 : ℝ) ≤ 10 ^ 16 by norm_num],
          (hx 0 h00).1, (hy 0 h00).1, g.fast, g'.fast⟩
      have h1 := abs_le.1 (hc.dstart i); have h2 := abs_le.1 (hv i)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact (u0 j).trans (by change _ ≤ 20 * D; linarith)
  · intro T hT h
    obtain ⟨h1, h2⟩ := aux T hT h T ⟨hT.1, le_rfl⟩
    have h3 := fun i => abs_le.1 (C.pred_le hv hττ hT i)
    have h4 : ∀ i, |(x T).slow K i - (y T).slow K i| ≤ 42 / 10 * D := fun i => by
      have := abs_le.1 (h2 i); have := h3 i; exact abs_le.2 ⟨by linarith, by linarith⟩
    rintro (i | j)
    · exact (h4 i).trans_lt (by change _ < 5 * D; linarith)
    · change |(x T).v j - (y T).v j| < 20 * D
      refine (u_of T hT j (43 / 10 * D) ?_).trans_lt (by linarith)
      have := abs_le.1 (h4 (.inl j)); have := abs_le.1 (h1.dstart (.inl j))
      exact abs_le.2 ⟨by linarith, by linarith⟩

end SIRS.FatalNetwork.Counterexample
