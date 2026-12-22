import SIRS

/-! Audit of pull request 9, commit d654c94. Not part of the Lean project and not run by GitHub Actions.
Independent restatement: the statement of `raw` uses only Mathlib notions, both cities written out.
Run inside `lean/` after the build: `lake env lean ../pruefungen/code/pr009_restatement.lean`. -/
open Set

/-- Everything in plain reals. V is differentiated here from scratch. -/
theorem raw (W : Fin 2 → Fin 2 → ℝ) (γ δ xs ys zs : Fin 2 → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (h01 : 0 < W 0 1) (h10 : 0 < W 1 0)
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hs : ∀ i, xs i + ys i + zs i = 1) (hx : ∀ i, 0 ≤ xs i) (hy : ∀ i, 0 ≤ ys i)
    (hz : ∀ i, 0 ≤ zs i) (hne : ∃ i, ys i ≠ 0)
    (e1 : ∀ i, xs i * (W i 0 * ys 0 + W i 1 * ys 1) - γ i * ys i = 0)
    (e2 : ∀ i, γ i * ys i - δ i * zs i = 0)
    (Q1 Q2 c1 c2 a1 a2 b1 b2 : ℝ)
    (hQ1 : Q1 = xs 0 * zs 0 * W 0 1 * ys 1 / ((γ 0 + δ 0) * (1 - zs 0) * ys 0))
    (hQ2 : Q2 = xs 1 * zs 1 * W 1 0 * ys 0 / ((γ 1 + δ 1) * (1 - zs 1) * ys 1))
    (hB : (Q1 + Q2 / 4 ≤ 1 ∧ Q2 + Q1 / 4 ≤ 1) ∨ ∀ i, 3 / 4 * γ i ≤ δ i)
    (hc1 : c1 = W 1 0 * ys 0 * (1 - zs 1)) (hc2 : c2 = W 0 1 * ys 1 * (1 - zs 0))
    (ha1 : a1 = c1 / xs 0) (ha2 : a2 = c2 / xs 1)
    (hb1 : b1 = c1 * δ 0 / (xs 0 * γ 0)) (hb2 : b2 = c2 * δ 1 / (xs 1 * γ 1)) :
    (0 < a1 ∧ 0 < a2 ∧ 0 < b1 ∧ 0 < b2 ∧ 0 < c1 ∧ 0 < c2) ∧
    (Q1 + Q2 / 4 ≤ 1 ∧ Q2 + Q1 / 4 ≤ 1) ∧
    ∀ (X1 Y1 Z1 X2 Y2 Z2 : ℝ → ℝ) (t : ℝ),
      (∀ τ, X1 τ + Y1 τ + Z1 τ = 1) → (∀ τ, X2 τ + Y2 τ + Z2 τ = 1) →
      0 ≤ X1 t → 0 < Y1 t → 0 ≤ Z1 t → 0 ≤ X2 t → 0 < Y2 t → 0 ≤ Z2 t →
      HasDerivAt Y1 (X1 t * (W 0 0 * Y1 t + W 0 1 * Y2 t) - γ 0 * Y1 t) t →
      HasDerivAt Z1 (γ 0 * Y1 t - δ 0 * Z1 t) t →
      HasDerivAt Y2 (X2 t * (W 1 0 * Y1 t + W 1 1 * Y2 t) - γ 1 * Y2 t) t →
      HasDerivAt Z2 (γ 1 * Y2 t - δ 1 * Z2 t) t →
      ∃ D : ℝ, HasDerivAt (fun τ =>
          a1 / 2 * (X1 τ - xs 0) ^ 2 + b1 / 2 * (Z1 τ - zs 0) ^ 2
            + c1 * (Y1 τ - ys 0 - ys 0 * Real.log (Y1 τ / ys 0))
          + (a2 / 2 * (X2 τ - xs 1) ^ 2 + b2 / 2 * (Z2 τ - zs 1) ^ 2
            + c2 * (Y2 τ - ys 1 - ys 1 * Real.log (Y2 τ / ys 1)))) D t ∧
        ((X1 t = xs 0 ∧ Y1 t = ys 0 ∧ Z1 t = zs 0 ∧ X2 t = xs 1 ∧ Y2 t = ys 1 ∧ Z2 t = zs 1) →
          D = 0) ∧
        (¬(X1 t = xs 0 ∧ Y1 t = ys 0 ∧ Z1 t = zs 0 ∧ X2 t = xs 1 ∧ Y2 t = ys 1 ∧ Z2 t = zs 1) →
          D < 0) := by
  -- translate to the objects of the repository
  let P : SIRS.Params (Fin 2) := ⟨Matrix.of W, γ, δ⟩
  let e : SIRS.State (Fin 2) := (ys, zs)
  have hex : ∀ i, e.x i = xs i := fun i => by
    change 1 - ys i - zs i = xs i; linarith [hs i]
  have hP : P.Valid := by
    refine ⟨⟨hW, fun i j => ?_⟩, hγ, hδ⟩
    let _ := Matrix.toQuiver P.W
    have p01 : (0 : Fin 2) ⟶ (1 : Fin 2) := ⟨h01⟩
    have p10 : (1 : Fin 2) ⟶ (0 : Fin 2) := ⟨h10⟩
    fin_cases i <;> fin_cases j
    · exact ⟨(p01.toPath).cons p10, by simp [Quiver.Path.length_cons]⟩
    · exact ⟨p01.toPath, by simp⟩
    · exact ⟨p10.toPath, by simp⟩
    · exact ⟨(p10.toPath).cons p01, by simp [Quiver.Path.length_cons]⟩
  have he : P.IsEndemic e := by
    refine ⟨⟨fun i => by rw [hex]; exact hx i, hy, hz⟩, ?_, ?_⟩
    · intro h; obtain ⟨i, hi⟩ := hne; exact hi (congrFun h i)
    · refine Prod.ext (funext fun i => ?_) (funext fun i => e2 i)
      change e.x i * ∑ j, W i j * ys j - γ i * ys i = 0
      rw [hex, Fin.sum_univ_two]; exact e1 i
  have hcond : SIRS.ClassicalCondition P e := by
    rcases hB with ⟨h1, h2⟩ | h
    · intro i
      fin_cases i
      · change e.x 0 * zs 0 * W 0 1 * ys 1 / ((γ 0 + δ 0) * (1 - zs 0) * ys 0) +
          e.x 1 * zs 1 * W 1 0 * ys 0 / ((γ 1 + δ 1) * (1 - zs 1) * ys 1) / 4 ≤ 1
        rw [hex, hex, ← hQ1, ← hQ2]; exact h1
      · change e.x 1 * zs 1 * W 1 0 * ys 0 / ((γ 1 + δ 1) * (1 - zs 1) * ys 1) +
          e.x 0 * zs 0 * W 0 1 * ys 1 / ((γ 0 + δ 0) * (1 - zs 0) * ys 0) / 4 ≤ 1
        rw [hex, hex, ← hQ1, ← hQ2]; exact h2
    · exact SIRS.classicalCondition_of_rates hP he h
  have hcond' : Q1 + Q2 / 4 ≤ 1 ∧ Q2 + Q1 / 4 ≤ 1 := by
    have h0 := hcond 0
    have h1 := hcond 1
    change e.x 0 * zs 0 * W 0 1 * ys 1 / ((γ 0 + δ 0) * (1 - zs 0) * ys 0) +
      e.x 1 * zs 1 * W 1 0 * ys 0 / ((γ 1 + δ 1) * (1 - zs 1) * ys 1) / 4 ≤ 1 at h0
    change e.x 1 * zs 1 * W 1 0 * ys 0 / ((γ 1 + δ 1) * (1 - zs 1) * ys 1) +
      e.x 0 * zs 0 * W 0 1 * ys 1 / ((γ 0 + δ 0) * (1 - zs 0) * ys 0) / 4 ≤ 1 at h1
    rw [hex, hex, ← hQ1, ← hQ2] at h0 h1
    exact ⟨h0, h1⟩
  -- the weights of the repository are the ones written here
  have wc0 : (SIRS.twoCityWeights P e).c 0 = c1 := hc1.symm
  have wc1 : (SIRS.twoCityWeights P e).c 1 = c2 := hc2.symm
  have wa0 : (SIRS.twoCityWeights P e).a 0 = a1 := by
    rw [ha1, hc1, ← hex]; rfl
  have wa1 : (SIRS.twoCityWeights P e).a 1 = a2 := by
    rw [ha2, hc2, ← hex]; rfl
  have wb0 : (SIRS.twoCityWeights P e).b 0 = b1 := by
    rw [hb1, hc1, ← hex]; rfl
  have wb1 : (SIRS.twoCityWeights P e).b 1 = b2 := by
    rw [hb2, hc2, ← hex]; rfl
  have hpos := SIRS.twoCityWeights_pos hP he
  refine ⟨⟨wa0 ▸ hpos.a_pos 0, wa1 ▸ hpos.a_pos 1, wb0 ▸ hpos.b_pos 0, wb1 ▸ hpos.b_pos 1,
    wc0 ▸ hpos.c_pos 0, wc1 ▸ hpos.c_pos 1⟩, hcond', ?_⟩
  intro X1 Y1 Z1 X2 Y2 Z2 t s1 s2 x1 y1 z1 x2 y2 z2 dY1 dZ1 dY2 dZ2
  have hy0 : 0 < ys 0 := he.y_pos hP 0
  have hy1 : 0 < ys 1 := he.y_pos hP 1
  -- derivative of V, computed here
  have dX : ∀ {X Y Z : ℝ → ℝ} {p q : ℝ}, (∀ τ, X τ + Y τ + Z τ = 1) → HasDerivAt Y p t →
      HasDerivAt Z q t → HasDerivAt X (-(p + q)) t := by
    intro X Y Z p q h hY hZ
    have : X = fun τ => 1 - Y τ - Z τ := funext fun τ => by linarith [h τ]
    rw [this]
    exact ((hY.const_sub 1).sub hZ).congr_deriv (by ring)
  have dV : ∀ {X Y Z : ℝ → ℝ} {p q a b c x0 y0 z0 : ℝ}, (∀ τ, X τ + Y τ + Z τ = 1) → 0 < Y t →
      0 < y0 → HasDerivAt Y p t → HasDerivAt Z q t →
      HasDerivAt (fun τ => a / 2 * (X τ - x0) ^ 2 + b / 2 * (Z τ - z0) ^ 2
        + c * (Y τ - y0 - y0 * Real.log (Y τ / y0)))
        (a * (X t - x0) * (-(p + q)) + b * (Z t - z0) * q + c * (1 - y0 / Y t) * p) t := by
    intro X Y Z p q a b c x0 y0 z0 h hYp hy0 hY hZ
    have hX := dX h hY hZ
    have hl := (hY.div_const y0).log (div_pos hYp hy0).ne'
    have := ((((hX.sub_const x0).pow 2).const_mul (a / 2)).add
      (((hZ.sub_const z0).pow 2).const_mul (b / 2))).add
      (((hY.sub_const y0).sub (hl.const_mul y0)).const_mul c)
    refine this.congr_deriv ?_
    have := hYp.ne'
    have := hy0.ne'
    field_simp
    ring
  refine ⟨_, (dV (a := a1) (b := b1) (c := c1) (x0 := xs 0) (z0 := zs 0) s1 y1 hy0 dY1 dZ1).add
    (dV (a := a2) (b := b2) (c := c2) (x0 := xs 1) (z0 := zs 1) s2 y2 hy1 dY2 dZ2), ?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have := e1 0; have := e1 1; have := e2 0; have := e2 1
    simp [h1, h2, h3, h4, h5, h6, hy0.ne', hy1.ne']
  · intro hn
    let s : SIRS.State (Fin 2) := (![Y1 t, Y2 t], ![Z1 t, Z2 t])
    have sx0 : s.x 0 = X1 t := by change 1 - Y1 t - Z1 t = X1 t; linarith [s1 t]
    have sx1 : s.x 1 = X2 t := by change 1 - Y2 t - Z2 t = X2 t; linarith [s2 t]
    have hsne : s ≠ e := by
      intro h
      have a0 : Y1 t = ys 0 := congrFun (congrArg Prod.fst h) 0
      have a1' : Y2 t = ys 1 := congrFun (congrArg Prod.fst h) 1
      have a2' : Z1 t = zs 0 := congrFun (congrArg Prod.snd h) 0
      have a3 : Z2 t = zs 1 := congrFun (congrArg Prod.snd h) 1
      exact hn ⟨by linarith [s1 t, hs 0], a0, a2', by linarith [s2 t, hs 1], a1', a3⟩
    have key := SIRS.twoCity_strictlyDecreasing hP he hcond s
      ⟨by intro i; fin_cases i
          · exact sx0 ▸ x1
          · exact sx1 ▸ x2,
        by intro i; fin_cases i; exacts [y1.le, y2.le],
        by intro i; fin_cases i; exacts [z1, z2]⟩
      (by intro i; fin_cases i; exacts [y1, y2]) hsne
    rw [SIRS.Vdot, Fin.sum_univ_two, wa0, wa1, wb0, wb1, wc0, wc1, sx0, sx1, hex, hex] at key
    simp only [SIRS.Params.dy, SIRS.Params.dz, Fin.sum_univ_two, sx0, sx1] at key
    exact key

#print axioms raw
