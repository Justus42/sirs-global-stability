module

public import SIRS.Unified.Equilibrium

@[expose] public section

/-!
# `R0 ≤ 1`: the disease dies out

With weights `v i > 0` that the infection does not enlarge, and the combination
`Q i = (x i - x₀ i) + y i + s i * (z i - z₀ i)`, for which `Q i' = -L i * Q i - G i * y i`, the
largest of the numbers

  `y i / v i`, `K₁ i * (x i - x₀ i + η i * y i)`, `K₂ i * Q i`, `-k₁ i * Q i`, `-k₂ i * (x i - x₀ i)`

decreases as long as it is positive. The general theorem `extinction` of
`SIRS/Demography/Fractions.lean` does the rest.
-/

open Set Filter Topology

namespace SIRS.Unified

/-- The numbers `s`, `L`, `G` of one city. -/
theorem exists_rate {γ δ ν μS μI μR : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hν : 0 ≤ ν) (hS : 0 ≤ μS)
    (hI : μS ≤ μI) (hR : μS ≤ μR) (hRI : γ < ν → μR ≤ μI) (hc : μS = 0 → μI = 0 ∧ μR = 0) :
    ∃ s L G, 0 < s ∧ 0 ≤ L ∧ 0 ≤ G ∧ L = μS + ν - s * ν ∧ s * L = s * (δ + μR) - δ ∧
      G = γ + μI - s * γ - L ∧ (L = 0 → μS = 0 ∧ s = 1) := by
  rcases hS.eq_or_lt with h | h
  · obtain ⟨h1, h2⟩ := hc h.symm
    exact ⟨1, 0, 0, one_pos, le_rfl, le_rfl, by rw [← h]; ring, by rw [h2]; ring,
      by rw [h1]; ring, fun _ => ⟨h.symm, rfl⟩⟩
  -- the positive root of `ν s² + (δ + μR - μS - ν) s - δ`, between `0` and `1`
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ : ∃ s ∈ Icc (0 : ℝ) 1,
      ν * s ^ 2 + (δ + μR - μS - ν) * s - δ = 0 := by
    refine intermediate_value_Icc zero_le_one
      (f := fun s => ν * s ^ 2 + (δ + μR - μS - ν) * s - δ) (by fun_prop) ⟨?_, ?_⟩
    · norm_num; exact hδ.le
    · norm_num; linarith
  have hs0 : 0 < s := hs0.lt_of_ne' fun h0 => by rw [h0] at hs; norm_num at hs; exact hδ.ne' hs
  have hL : 0 < μS + ν - s * ν := by
    have := mul_nonneg hν (sub_nonneg.2 hs1)
    linarith
  have hsL : s * (μS + ν - s * ν) = s * (δ + μR) - δ := by linear_combination -hs
  refine ⟨s, _, _, hs0, hL.le, ?_, rfl, hsL, rfl, fun h0 => absurd h0 hL.ne'⟩
  rcases le_or_gt ν γ with h1 | h1
  · have := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h1)
    linarith
  · have h2 : μS + ν - s * ν ≤ μR := by
      refine le_of_mul_le_mul_left ?_ hs0
      have := mul_le_mul_of_nonneg_left hs1 hδ.le
      linarith
    have := mul_nonneg hγ.le (sub_nonneg.2 hs1)
    linarith [hRI h1]

/-- **The weights of one city.** Here `X = x - x₀`, and `f` is the force of infection. -/
theorem exists_barrier {a d r x₀ v L G : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hr : 0 < r)
    (hv : 0 < v) (hL : 0 ≤ L) (hG : 0 ≤ G) :
    ∃ η K₁ K₂ k₁ k₂ : ℝ, 0 < η ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < k₁ ∧ 0 < k₂ ∧
      ∀ m X y Q f : ℝ, 0 < m → 0 ≤ x₀ + X → 0 ≤ y → 0 ≤ f → x₀ * f ≤ r * v * m → (L = 0 → Q = 0) →
        y ≤ v * m → K₁ * (X + η * y) ≤ m → K₂ * Q ≤ m → -(k₁ * Q) ≤ m → -(k₂ * X) ≤ m →
        (y = v * m → (x₀ + X) * f - r * y < 0) ∧
        (K₁ * (X + η * y) = m → -(a + d) * X + d * (Q - y) - (x₀ + X) * f
          + η * ((x₀ + X) * f - r * y) < 0) ∧
        (K₂ * Q = m → -L * Q - G * y < 0) ∧
        (-(k₁ * Q) = m → 0 < -L * Q - G * y) ∧
        (-(k₂ * X) = m → 0 < -(a + d) * X + d * (Q - y) - (x₀ + X) * f) := by
  have had : 0 < a + d := by linarith
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η, 0 < η ∧ η ≤ 1 ∧ η * (a + d) = d :=
    ⟨d / (a + d), by positivity, (div_le_one had).2 (by linarith), div_mul_cancel₀ _ had.ne'⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 < K ∧ K * (η * v) = 2 :=
    ⟨2 / (η * v), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨k₁, hk₁, hk₁L⟩ : ∃ k, 0 < k ∧ (L = 0 ∨ k * (G * v) < L) := by
    rcases hL.eq_or_lt with h | h
    · exact ⟨1, one_pos, Or.inl h.symm⟩
    · have h1 : 0 < G * v + 1 := by positivity
      refine ⟨L / (G * v + 1), by positivity, Or.inr ?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
      linarith
  obtain ⟨k₂, hk₂, hk₂d⟩ : ∃ k, 0 < k ∧ k * (d / k₁ + d * v + r * v) < a + d := by
    have h1 : 0 < d / k₁ + d * v + r * v + 1 := by positivity
    refine ⟨(a + d) / (d / k₁ + d * v + r * v + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ h1]
    linarith
  refine ⟨η, K, 2 * K, k₁, k₂, hη0, hK0, by positivity, hk₁, hk₂,
    fun m X y Q f hm hx hy hf hxf hQ hyv h1 h2 h3 h4 => ⟨fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_⟩⟩
  · -- the infection
    have hX : X < 0 := by
      have h5 : K * (X + η * y) = K * X + 2 * m := by rw [h]; linear_combination m * hK
      have h6 : K * X < 0 := by linarith
      exact neg_of_mul_neg_right h6 hK0.le
    have hry : 0 < r * y := by rw [h]; positivity
    rcases hf.eq_or_lt with h5 | h5
    · rw [← h5]; linarith
    · have h6 := mul_neg_of_neg_of_pos hX h5
      have h7 : r * y = r * v * m := by rw [h]; ring
      linarith
  · -- the upper bound for `X`
    have h5 : d * (2 * K * Q) ≤ d * m := mul_le_mul_of_nonneg_left h2 hd.le
    have h6 := mul_nonneg hx hf
    have h7 := mul_nonneg (sub_nonneg.2 hη1) h6
    have h8 := mul_nonneg hη0.le (mul_nonneg hr.le hy)
    have h9 : K * (d * Q) < K * ((a + d) * (X + η * y)) := by
      have : K * ((a + d) * (X + η * y)) = (a + d) * m := by rw [← h]; ring
      rw [this]
      have := mul_pos hd hm
      have := mul_nonneg ha hm.le
      linarith
    have h10 := lt_of_mul_lt_mul_left h9 hK0.le
    have h11 : (a + d) * (X + η * y) = (a + d) * X + d * y := by linear_combination y * hη
    linarith
  · have hQ0 : 0 < Q := pos_of_mul_pos_right (h ▸ hm : 0 < 2 * K * Q) (by positivity)
    have hL0 : 0 < L := hL.lt_of_ne' fun h0 => hQ0.ne' (hQ h0)
    linarith [mul_pos hL0 hQ0, mul_nonneg hG hy]
  · have hQ0 : Q ≠ 0 := fun h0 => by rw [h0] at h; linarith
    have h5 := hk₁L.resolve_left fun h0 => hQ0 (hQ h0)
    have h6 := mul_le_mul_of_nonneg_left hyv hG
    have h7 : k₁ * (G * (v * m)) < L * m := by
      have := mul_lt_mul_of_pos_right h5 hm
      linarith
    have h8 := mul_le_mul_of_nonneg_left h6 hk₁.le
    have h9 : 0 < k₁ * (-L * Q - G * y) := by
      have : k₁ * (-L * Q) = L * m := by rw [← h]; ring
      linarith
    exact pos_of_mul_pos_right h9 hk₁.le
  · have hX : X < 0 := by
      have : k₂ * X < 0 := by linarith
      exact neg_of_mul_neg_right this hk₂.le
    have h5 : X * f ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le hf
    have h6 : -(d * (m / k₁)) ≤ d * Q := by
      have h7 : -Q ≤ m / k₁ := by rw [le_div_iff₀ hk₁]; linarith
      have := mul_le_mul_of_nonneg_left h7 hd.le
      linarith
    have h7 := mul_le_mul_of_nonneg_left hyv hd.le
    have h8 := mul_lt_mul_of_pos_right hk₂d hm
    have h9 : k₂ * (d * (m / k₁) + d * (v * m) + r * v * m) < k₂ * (-(a + d) * X) := by
      have e1 : k₂ * (-(a + d) * X) = (a + d) * m := by rw [← h]; ring
      have e2 : k₂ * (d * (m / k₁) + d * (v * m) + r * v * m)
          = k₂ * (d / k₁ + d * v + r * v) * m := by ring
      rw [e1, e2]; exact h8
    have h10 := lt_of_mul_lt_mul_left h9 hk₂.le
    linarith

variable {ι : Type*} [Fintype ι] {P : Params ι}

/-- The general form: `K` is an invariant compact set of admissible states on which the infection
does not enlarge the weights `v`. -/
theorem extinction_on (hP : P.Valid) {K : Set (State ι)} (hK : IsCompact K)
    (hKA : K ⊆ P.admissible) (hinv : ∀ u, Solves P.field u → u 0 ∈ K → ∀ t, 0 ≤ t → u t ∈ K)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hvK : ∀ s ∈ K, ∀ m, 0 < m → (∀ j, s.y j ≤ v j * m) → ∀ i,
      P.x₀ i * ∑ j, P.W i j * P.g i j (s.y j) ≤ (P.γ i + P.μI i) * v i * m) :
    StableIn P.field K P.diseaseFree ∧
      ∀ u, Solves P.field u → u 0 ∈ K → Tendsto u atTop (𝓝 P.diseaseFree) := by
  choose σ L G hσ hL hG hLa hσL hGr hL0 using fun i => exists_rate (hP.γ_pos i) (hP.δ_pos i)
    (hP.ν_nonneg i) (hP.μS_nonneg i) (hP.μS_le_μI i) (hP.μS_le_μR i) (hP.μR_le_μI i) (hP.closed i)
  choose η K₁ K₂ k₁ k₂ hη hK₁ hK₂ hk₁ hk₂ hb using fun i => exists_barrier
    (add_nonneg (hP.μS_nonneg i) (hP.ν_nonneg i)) (div_pos (hP.δ_pos i) (hσ i)) (hP.removal_pos i)
    (hv i) (hL i) (hG i)
  let Q : ι → State ι → ℝ := fun i s =>
    s.x i - P.x₀ i + s.y i + σ i * (s.z i - P.diseaseFree.z i)
  let dQ : ι → State ι → ℝ := fun i s =>
    (P.field s).x i + (P.field s).y i + σ i * (P.field s).z i
  -- the equations in the new variables
  have ex : ∀ s i, (P.field s).x i = -(P.μS i + P.ν i + P.δ i / σ i) * (s.x i - P.x₀ i)
      + P.δ i / σ i * (Q i s - s.y i) - s.x i * ∑ j, P.W i j * P.g i j (s.y j) := fun s i => by
    change P.μS i * (1 - s.x i) - P.ν i * s.x i + P.δ i * s.z i
      - s.x i * ∑ j, P.W i j * P.g i j (s.y j) = _
    have h1 := (hP.diseaseFree_spec i).1
    have h2 : P.δ i / σ i * (Q i s - s.y i)
        = P.δ i / σ i * (s.x i - P.x₀ i) + P.δ i * (s.z i - P.diseaseFree.z i) := by
      have := (hσ i).ne'
      simp only [Q]
      field_simp
      ring
    rw [h2]
    linear_combination h1
  have eQ : ∀ s i, dQ i s = -L i * Q i s - G i * s.y i := fun s i => by
    change P.μS i * (1 - s.x i) - P.ν i * s.x i + P.δ i * s.z i
        - s.x i * ∑ j, P.W i j * P.g i j (s.y j)
      + (s.x i * ∑ j, P.W i j * P.g i j (s.y j) - (P.γ i + P.μI i) * s.y i)
      + σ i * (P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μR i) * s.z i)
      = -L i * (s.x i - P.x₀ i + s.y i + σ i * (s.z i - P.diseaseFree.z i)) - G i * s.y i
    obtain ⟨h1, h2, -⟩ := hP.diseaseFree_spec i
    rw [hGr i]
    linear_combination h1 + σ i * h2 + (s.x i - P.x₀ i) * hLa i
      + (s.z i - P.diseaseFree.z i) * hσL i
  have hQ0 : ∀ s ∈ K, ∀ i, L i = 0 → Q i s = 0 := fun s hs i h => by
    obtain ⟨h1, h2⟩ := hL0 i h
    have h3 := (hKA hs i).2.2.2 h1
    have h4 := (hP.diseaseFree_spec i).2.2.2.1 h1
    simp only [Q, h2]
    linarith
  have cQ : ∀ i, Continuous (Q i) := fun i => (((State.continuous_x i).sub continuous_const).add
    (State.continuous_y i)).add (continuous_const.mul ((State.continuous_z i).sub continuous_const))
  have cF := hP.continuous_field
  have cx := fun i => (State.continuous_x i).comp cF
  have cy := fun i => (State.continuous_y i).comp cF
  have cz := fun i => (State.continuous_z i).comp cF
  have cdQ : ∀ i, Continuous (dQ i) := fun i =>
    ((cx i).add (cy i)).add (continuous_const.mul (cz i))
  have dQ' : ∀ u, Solves P.field u → ∀ i t, 0 ≤ t →
      HasDerivWithinAt (fun τ => Q i (u τ)) (dQ i (u t)) (Ici 0) t := fun u hu i t ht =>
    (((State.hasDerivWithinAt_x (hu t ht) i).sub_const _).add
      (State.hasDerivWithinAt_y (hu t ht) i)).add
      (((State.hasDerivWithinAt_z (hu t ht) i).sub_const _).const_mul _)
  refine extinction (κ := ι × Fin 5) hK
    (f := fun k s => ![s.y k.1 / v k.1, K₁ k.1 * (s.x k.1 - P.x₀ k.1 + η k.1 * s.y k.1),
      K₂ k.1 * Q k.1 s, -(k₁ k.1 * Q k.1 s), -(k₂ k.1 * (s.x k.1 - P.x₀ k.1))] k.2)
    (d := fun k s => ![(P.field s).y k.1 / v k.1,
      K₁ k.1 * ((P.field s).x k.1 + η k.1 * (P.field s).y k.1),
      K₂ k.1 * dQ k.1 s, -(k₁ k.1 * dQ k.1 s), -(k₂ k.1 * (P.field s).x k.1)] k.2)
    ?_ ?_ ?_ ?_ ?_ ?_ hinv
  · rintro ⟨i, l⟩
    fin_cases l
    · exact (State.continuous_y i).div_const _
    · exact continuous_const.mul (((State.continuous_x i).sub continuous_const).add
        (continuous_const.mul (State.continuous_y i)))
    · exact continuous_const.mul (cQ i)
    · exact (continuous_const.mul (cQ i)).neg
    · exact (continuous_const.mul ((State.continuous_x i).sub continuous_const)).neg
  · rintro ⟨i, l⟩
    fin_cases l
    · exact (cy i).div_const _
    · exact continuous_const.mul ((cx i).add (continuous_const.mul (cy i)))
    · exact continuous_const.mul (cdQ i)
    · exact (continuous_const.mul (cdQ i)).neg
    · exact (continuous_const.mul (cx i)).neg
  · rintro u hu ⟨i, l⟩ t ht
    have hx := State.hasDerivWithinAt_x (hu t ht) i
    have hy := State.hasDerivWithinAt_y (hu t ht) i
    fin_cases l
    · exact hy.div_const _
    · exact ((hx.sub_const _).add (hy.const_mul _)).const_mul _
    · exact (dQ' u hu i t ht).const_mul _
    · exact ((dQ' u hu i t ht).const_mul _).neg
    · exact ((hx.sub_const _).const_mul _).neg
  · rintro s hs ⟨i, l⟩ hpos hmax
    obtain ⟨m, hm⟩ : ∃ m, m = ![s.y i / v i, K₁ i * (s.x i - P.x₀ i + η i * s.y i),
      K₂ i * Q i s, -(k₁ i * Q i s), -(k₂ i * (s.x i - P.x₀ i))] l := ⟨_, rfl⟩
    have hm0 : 0 < m := hm ▸ hpos
    have hy : ∀ j, s.y j ≤ v j * m := fun j => by
      have h1 : s.y j / v j ≤ m := hm ▸ hmax (j, 0)
      rw [div_le_iff₀ (hv j)] at h1
      linarith
    have h1 : K₁ i * (s.x i - P.x₀ i + η i * s.y i) ≤ m := hm ▸ hmax (i, 1)
    have h2 : K₂ i * Q i s ≤ m := hm ▸ hmax (i, 2)
    have h3 : -(k₁ i * Q i s) ≤ m := hm ▸ hmax (i, 3)
    have h4 : -(k₂ i * (s.x i - P.x₀ i)) ≤ m := hm ▸ hmax (i, 4)
    have hsi := hKA hs i
    have hx0 : P.x₀ i + (s.x i - P.x₀ i) = s.x i := by ring
    have key := hb i m (s.x i - P.x₀ i) (s.y i) (Q i s) (∑ j, P.W i j * P.g i j (s.y j)) hm0
      (by rw [hx0]; exact hsi.1) hsi.2.1 (force_nonneg hP (fun j => (hKA hs j).2.1) i)
      (hvK s hs m hm0 hy i) (hQ0 s hs i) (hy i) h1 h2 h3 h4
    rw [hx0, ← ex, ← eQ] at key
    obtain ⟨c0, c1, c2, c3, c4⟩ := key
    fin_cases l
    · refine div_neg_of_neg_of_pos (c0 ?_) (hv i)
      have h5 : m = s.y i / v i := hm
      rw [h5, mul_div_cancel₀ _ (hv i).ne']
    · exact mul_neg_of_pos_of_neg (hK₁ i) (c1 hm.symm)
    · exact mul_neg_of_pos_of_neg (hK₂ i) (c2 hm.symm)
    · exact neg_neg_of_pos (mul_pos (hk₁ i) (c3 hm.symm))
    · exact neg_neg_of_pos (mul_pos (hk₂ i) (c4 hm.symm))
  · have h1 : ∀ i, P.diseaseFree.y i = 0 := fun i => rfl
    have h2 : ∀ i, P.diseaseFree.x i = P.x₀ i := fun i => rfl
    have h3 : ∀ i, Q i P.diseaseFree = 0 := fun i => by simp [Q, h1, h2]
    rintro ⟨i, l⟩
    fin_cases l <;> simp [h1, h2, h3]
  · intro s hs h
    refine State.ext fun i => ?_
    have h0 : s.y i / v i ≤ 0 := h (i, 0)
    have h1 : K₁ i * (s.x i - P.x₀ i + η i * s.y i) ≤ 0 := h (i, 1)
    have h2 : K₂ i * Q i s ≤ 0 := h (i, 2)
    have h3 : -(k₁ i * Q i s) ≤ 0 := h (i, 3)
    have h4 : -(k₂ i * (s.x i - P.x₀ i)) ≤ 0 := h (i, 4)
    rw [div_le_iff₀ (hv i), zero_mul] at h0
    have hy : s.y i = 0 := le_antisymm h0 (hKA hs i).2.1
    have h1 := nonpos_of_mul_nonpos_right h1 (hK₁ i)
    have h2 := nonpos_of_mul_nonpos_right h2 (hK₂ i)
    have h3 : 0 ≤ Q i s := nonneg_of_mul_nonneg_right (by linarith) (hk₁ i)
    have h4 : 0 ≤ s.x i - P.x₀ i := nonneg_of_mul_nonneg_right (by linarith) (hk₂ i)
    rw [hy, mul_zero, add_zero] at h1
    have hx : s.x i = P.x₀ i := by linarith
    refine ⟨hx, hy, ?_⟩
    have h5 : σ i * (s.z i - P.diseaseFree.z i) = 0 := by
      have h6 : Q i s = 0 := le_antisymm h2 h3
      simp only [Q, hx, hy] at h6
      linarith
    linarith [(mul_eq_zero.1 h5).resolve_left (hσ i).ne']

/-- Stability among the states bounded by `2` is stability among all admissible states. -/
theorem stableIn_of_bounded (hP : P.Valid)
    (h : StableIn P.field (P.admissible ∩ Bounded ι 2) P.diseaseFree) :
    StableIn P.field P.admissible P.diseaseFree := by
  intro ε hε
  obtain ⟨η, hη, h1⟩ := h ε hε
  refine ⟨min η (1 / 3), lt_min hη (by norm_num), fun u hu h0 hd => h1 u hu ⟨h0, fun i => ?_⟩
    (hd.trans_le (min_le_left _ _))⟩
  have hd : dist (u 0) P.diseaseFree < 1 / 3 := hd.trans_le (min_le_right _ _)
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hd
  have hx := (abs_lt.1 ((dist_le_pi_dist _ _ i).trans_lt hd.1)).2
  have hy := (abs_lt.1 ((dist_le_pi_dist _ _ i).trans_lt hd.2.1)).2
  have hz := (abs_lt.1 ((dist_le_pi_dist _ _ i).trans_lt hd.2.2)).2
  change (u 0).x i - P.x₀ i < 1 / 3 at hx
  change (u 0).y i - 0 < 1 / 3 at hy
  change (u 0).z i - P.diseaseFree.z i < 1 / 3 at hz
  linarith [(hP.diseaseFree_spec i).2.2.2.2]

/-- **Extinction if `R0 ≤ 1`**: the disease-free state is stable and attracts every admissible
solution. -/
theorem extinction_of_R0_le_one [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ P.admissible →
        Tendsto u atTop (𝓝 P.diseaseFree) := by
  obtain ⟨v, hv, hvW⟩ := hP.exists_subinvariant hR
  have key : ∀ M : ℝ, 1 ≤ M → _ := fun M hM =>
    extinction_on hP (isCompact_bounded P M) inter_subset_left
      (fun u hu h0 t ht => stays_bounded hP hu hM h0 ht) hv fun s hs m hm hy i => by
        have h1 := force_le hP (fun j => (hs.1 j).2.1) i
        have h2 : ∑ j, P.W i j * s.y j ≤ (∑ j, P.W i j * v j) * m := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          have := mul_le_mul_of_nonneg_left (hy j) (hP.irreducible.nonneg i j)
          linarith
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (hP.x₀_pos i).le
        have h4 := mul_le_mul_of_nonneg_right (hvW i) hm.le
        linarith
  refine ⟨stableIn_of_bounded hP (key 2 one_le_two).1, fun u hu h0 => ?_⟩
  obtain ⟨M, hM, hsM⟩ := exists_bound (u 0)
  exact (key M hM).2 u hu ⟨h0, hsM⟩

/-- **Without infection at time `0`** every solution converges to the disease-free state, also if
`1 < R0`. -/
theorem tendsto_of_not_infected (hP : P.Valid) {u : ℝ → State ι} (hu : Solves P.field u)
    (h0 : u 0 ∈ P.admissible) (hI : u 0 ∉ infected ι) : Tendsto u atTop (𝓝 P.diseaseFree) := by
  obtain ⟨M, hM, hsM⟩ := exists_bound (u 0)
  have hK : IsCompact ((P.admissible ∩ Bounded ι M) ∩ ⋂ i, {s | s.y i = 0}) :=
    (isCompact_bounded P M).inter_right
      (isClosed_iInter fun i => isClosed_eq (State.continuous_y i) continuous_const)
  refine (extinction_on hP hK (fun s hs => hs.1.1) (fun u hu h0 t ht =>
    ⟨stays_bounded hP hu hM h0.1 ht, mem_iInter.2 fun i =>
      no_infection hP hu h0.1.1 (fun i => mem_iInter.1 h0.2 i) ht i⟩) (v := fun _ => 1)
    (fun _ => one_pos) fun s hs m hm _ i => ?_).2 u hu
    ⟨⟨h0, hsM⟩, mem_iInter.2 fun i => by_contra fun h => hI ⟨i, h⟩⟩
  have h1 : ∀ j, P.g i j (s.y j) = 0 := fun j => by
    have h2 : s.y j = 0 := mem_iInter.1 hs.2 j
    rw [h2, (hP.saturating i j).zero]
  simp only [h1, mul_zero, Finset.sum_const_zero, mul_one]
  exact (mul_pos (hP.removal_pos i) hm).le

end SIRS.Unified
