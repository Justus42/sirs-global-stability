module

public import SIRS.Unordered.CityFree
public import SIRS.Unordered.Model
public import SIRS.Unordered.Tools

@[expose] public section

/-!
# `R0 ≤ 1`: the disease dies out, for arbitrary death rates

The function is `V = ∑ i, c i * y i + c i / x₀ i * Φ i`, with weights `c i > 0` that satisfy
`∑ i, c i * x₀ i * W i j ≤ c j * (γ j + μI j)`, and the quadratic functions `Φ i` of
`SIRS/Unordered/CityFree.lean`. It strictly decreases except at the disease-free state.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

variable {ι : Type*} [Fintype ι] {P : Params ι}

/-- **Weights for `R0 ≤ 1`.** -/
theorem Valid.exists_left_weights [DecidableEq ι] (hP : Valid P) (hR : P.R0 ≤ 1) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ j, ∑ i, c i * (P.x₀ i * P.W i j) ≤ c j * (P.γ j + P.μI j) := by
  obtain ⟨v, hv, hvW⟩ := hP.exists_subinvariant hR
  rcases isEmpty_or_nonempty ι with h0 | h0
  · exact ⟨fun _ => 1, fun _ => one_pos, fun j => (h0.false j).elim⟩
  have hr := hP.removal_pos
  -- a matrix with row sums at most `1`, and the missing part added on the diagonal
  let B : ι → ι → ℝ := fun i j => P.x₀ i * P.W i j * v j / ((P.γ i + P.μI i) * v i)
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => div_nonneg (mul_nonneg (mul_nonneg (hP.x₀_pos i).le
    (hP.irreducible.nonneg i j)) (hv j).le) (mul_pos (hr i) (hv i)).le
  have hB1 : ∀ i, ∑ j, B i j ≤ 1 := fun i => by
    rw [← Finset.sum_div, div_le_one (mul_pos (hr i) (hv i))]
    refine le_trans (le_of_eq ?_) (hvW i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  let A : Matrix ι ι ℝ := fun i j => B i j + if i = j then 1 - ∑ l, B i l else 0
  have hAB : ∀ i j, B i j ≤ A i j := fun i j => by
    change _ ≤ _ + _
    split_ifs
    · linarith [hB1 i]
    · linarith
  have hA1 : ∀ i, ∑ j, A i j = 1 := fun i => by
    change ∑ j, (_ + _) = _
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  obtain ⟨d, hd, hdA⟩ := exists_balancing_weights (A := A) hP.irreducible
    (fun i j => (hB0 i j).trans (hAB i j)) fun i j h => (div_pos (mul_pos (mul_pos (hP.x₀_pos i) h)
      (hv j)) (mul_pos (hr i) (hv i))).trans_le (hAB i j)
  refine ⟨fun i => d i / ((P.γ i + P.μI i) * v i), fun i => div_pos (hd i) (mul_pos (hr i) (hv i)),
    fun j => ?_⟩
  have h1 : ∑ i, d i * B i j ≤ d j := by
    have h2 := hdA j
    rw [← Finset.mul_sum, hA1, mul_one] at h2
    rw [h2]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAB i j) (hd i).le
  refine le_of_mul_le_mul_right ?_ (hv j)
  have h3 : d j / ((P.γ j + P.μI j) * v j) * (P.γ j + P.μI j) * v j = d j := by
    have := (hr j).ne'
    have := (hv j).ne'
    field_simp
  rw [h3, Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
  simp only [B]
  ring

/-- The squared distance of city `i` from the disease-free state, in the coordinates `x`, `x + y`, `z`. -/
noncomputable def devSq (P : Params ι) (s : State ι) (i : ι) : ℝ :=
  (s.x i - P.x₀ i) ^ 2 + (s.x i - P.x₀ i + s.y i) ^ 2 + (s.z i - P.diseaseFree.z i) ^ 2

omit [Fintype ι] in
theorem devSq_nonneg (s : State ι) (i : ι) : 0 ≤ devSq P s i := by unfold devSq; positivity

omit [Fintype ι] in
theorem exists_devSq_pos {s : State ι} (hs : s ≠ P.diseaseFree) : ∃ i, 0 < devSq P s i := by
  by_contra! h
  refine hs (State.ext fun i => ?_)
  have h1 := h i
  unfold devSq at h1
  have a1 := sq_nonneg (s.x i - P.x₀ i)
  have a2 := sq_nonneg (s.x i - P.x₀ i + s.y i)
  have a3 := sq_nonneg (s.z i - P.diseaseFree.z i)
  have b1 : s.x i - P.x₀ i = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b2 : s.x i - P.x₀ i + s.y i = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b3 : s.z i - P.diseaseFree.z i = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  refine ⟨sub_eq_zero.1 b1, ?_, sub_eq_zero.1 b3⟩
  change s.y i = 0
  linarith

/-- The squares of the numbers of new infections are bounded by the distance. -/
theorem exists_infection_bound (hP : Valid P) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ P.admissible, (∀ i, s.x i ≤ M) → ∀ i,
      P.newInfections s i ^ 2 ≤ C * ∑ j, a j * devSq P s j := by
  obtain ⟨w, hw⟩ : ∃ w, w = ∑ i, ∑ j, P.W i j := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ j, 1 / a j := ⟨_, rfl⟩
  have hW := hP.irreducible.nonneg
  have hw0 : 0 ≤ w := hw ▸ Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j
  have hb0 : 0 ≤ b := hb ▸ Finset.sum_nonneg fun i _ => (div_pos one_pos (ha i)).le
  refine ⟨(M * w) ^ 2 * (2 * b), by positivity, fun s hs hsM i => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, a j * devSq P s j := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun j _ => mul_nonneg (ha j).le (devSq_nonneg s j)
  rw [← hS]
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ R ^ 2 = 2 * b * S :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hy : ∀ j, s.y j ≤ R := fun j => by
    refine abs_le_of_sq_le_sq' ?_ hR0 |>.2
    have h1 : a j * devSq P s j ≤ S := hS ▸ Finset.single_le_sum
      (fun j _ => mul_nonneg (ha j).le (devSq_nonneg s j)) (Finset.mem_univ j)
    have h2 : 1 / a j ≤ b := hb ▸ Finset.single_le_sum
      (f := fun j => 1 / a j) (fun j _ => (div_pos one_pos (ha j)).le) (Finset.mem_univ j)
    have h3 : devSq P s j ≤ b * S := by
      calc devSq P s j = 1 / a j * (a j * devSq P s j) := by have := (ha j).ne'; field_simp
        _ ≤ b * S := mul_le_mul h2 h1 (mul_nonneg (ha j).le (devSq_nonneg s j)) hb0
    have h4 : s.y j ^ 2 ≤ 2 * devSq P s j := by
      unfold devSq
      linarith [sq_nonneg (2 * (s.x j - P.x₀ j) + s.y j), sq_nonneg (s.z j - P.diseaseFree.z j)]
    rw [hR]; linarith
  have h1 : 0 ≤ ∑ j, P.W i j * P.g i j (s.y j) := force_nonneg hP (fun j => (hs j).2.1) i
  have h2 : ∑ j, P.W i j * P.g i j (s.y j) ≤ w * R := by
    refine (force_le hP (fun j => (hs j).2.1) i).trans ?_
    calc ∑ j, P.W i j * s.y j ≤ ∑ j, P.W i j * R :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (hW i j)
      _ = (∑ j, P.W i j) * R := (Finset.sum_mul _ _ _).symm
      _ ≤ w * R := mul_le_mul_of_nonneg_right (hw ▸ Finset.single_le_sum
          (f := fun i => ∑ j, P.W i j) (fun i _ => Finset.sum_nonneg fun j _ => hW i j)
          (Finset.mem_univ i)) hR0
  have h3 : P.newInfections s i ≤ M * (w * R) :=
    mul_le_mul (hsM i) h2 h1 hM
  have h4 : 0 ≤ P.newInfections s i := mul_nonneg (hs i).1 h1
  calc P.newInfections s i ^ 2 ≤ (M * (w * R)) ^ 2 := pow_le_pow_left₀ h4 h3 2
    _ = (M * w) ^ 2 * R ^ 2 := by ring
    _ = _ := by rw [hR]; ring

/-- **The function `V`** on a set `K` of admissible states on which the weights `c` work. -/
theorem exists_lyapunov_free (hP : Valid P) {K : Set (State ι)} (hKA : K ⊆ P.admissible) {M : ℝ}
    (hM : 0 ≤ M) (hKM : ∀ s ∈ K, ∀ i, s.x i ≤ M) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hcK : ∀ s ∈ K, ∑ i, c i * (P.x₀ i * ∑ j, P.W i j * P.g i j (s.y j))
      ≤ ∑ i, c i * ((P.γ i + P.μI i) * s.y i)) :
    ∃ V D : State ι → ℝ, Continuous V ∧ Continuous D ∧ D P.diseaseFree = 0 ∧
      (∀ s ∈ K, s ≠ P.diseaseFree → V P.diseaseFree < V s ∧ D s < 0) ∧
      ∀ u, Solves P.field u → ∀ t, 0 ≤ t →
        HasDerivWithinAt (fun τ => V (u τ)) (D (u t)) (Ici 0) t := by
  obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, a = fun i => c i / P.x₀ i := ⟨_, rfl⟩
  have ha0 : ∀ i, 0 < a i := fun i => by rw [ha]; exact div_pos (hc i) (hP.x₀_pos i)
  have hac : ∀ i, a i * P.x₀ i = c i := fun i => by
    rw [ha]; exact div_mul_cancel₀ _ (hP.x₀_pos i).ne'
  obtain ⟨C, hC0, hC⟩ := exists_infection_bound hP ha0 hM
  have hA0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => (ha0 i).le
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ, 0 < τ ∧ τ * ((∑ i, a i) * C) ≤ 1 / 2 := by
    refine ⟨1 / (2 * ((∑ i, a i) * C + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    linarith [mul_nonneg hA0 hC0]
  choose κ hκ0 hκ using fun i => exists_dfe_storage (hP.γ_pos i) (hP.δ_pos i) (hP.ν_nonneg i)
    (hP.deaths i) hτ0
  obtain ⟨k, hk0, hk⟩ : ∃ k, 0 < k ∧ ∀ i, k ≤ κ i := by
    rcases isEmpty_or_nonempty ι with h0 | h0
    · exact ⟨1, one_pos, fun i => (h0.false i).elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min κ
      exact ⟨κ i, hκ0 i, hi⟩
  choose q m n η hst using fun i => hκ i k hk0 (hk i)
  choose b hb0 hb using fun i => (hst i).1
  let X : ι → State ι → ℝ := fun i s => s.x i - P.x₀ i
  let N : ι → State ι → ℝ := fun i s => s.x i - P.x₀ i + s.y i
  let Z : ι → State ι → ℝ := fun i s => s.z i - P.diseaseFree.z i
  let V : State ι → ℝ := fun s => ∑ i, (c i * s.y i + a i * (X i s ^ 2 / 2
    + (q i * N i s ^ 2 + 2 * m i * N i s * Z i s + n i * Z i s ^ 2) / 2 + η i * X i s * N i s))
  let D : State ι → ℝ := fun s => ∑ i, (c i * (P.field s).y i
    + a i * ((X i s + η i * N i s) * (P.field s).x i
      + (q i * N i s + m i * Z i s + η i * X i s) * ((P.field s).x i + (P.field s).y i)
      + (m i * N i s + n i * Z i s) * (P.field s).z i))
  have cX : ∀ i, Continuous (X i) := fun i => (State.continuous_x i).sub continuous_const
  have cN : ∀ i, Continuous (N i) := fun i => (cX i).add (State.continuous_y i)
  have cZ : ∀ i, Continuous (Z i) := fun i => (State.continuous_z i).sub continuous_const
  have cF := hP.continuous_field
  have cx := fun i => (State.continuous_x i).comp cF
  have cy := fun i => (State.continuous_y i).comp cF
  have cz := fun i => (State.continuous_z i).comp cF
  simp only [Function.comp_def] at cx cy cz
  have cy' := State.continuous_y (ι := ι)
  have hclosed : ∀ s ∈ P.admissible, ∀ i, P.μS i = 0 → Z i s = -N i s := fun s hs i h => by
    have h1 := (hs i).2.2.2 h
    have h2 := (hP.diseaseFree_spec i).2.2.2 h
    simp only [Z, N]; linarith
  have hV0 : V P.diseaseFree = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : X i P.diseaseFree = 0 := sub_self _
    have h2 : P.diseaseFree.y i = 0 := rfl
    have h3 : N i P.diseaseFree = 0 := by
      change X i P.diseaseFree + P.diseaseFree.y i = 0
      rw [h1, h2, add_zero]
    have h4 : Z i P.diseaseFree = 0 := sub_self _
    rw [h1, h2, h3, h4]; ring
  refine ⟨V, D, ?_, ?_, ?_, fun s hs hne => ⟨?_, ?_⟩, fun u hu t ht => ?_⟩
  · refine continuous_finsetSum _ fun i _ => ?_
    have := cX i
    have := cN i
    have := cZ i
    have := cy' i
    fun_prop
  · refine continuous_finsetSum _ fun i _ => ?_
    have := cX i
    have := cN i
    have := cZ i
    have := cx i
    have := cy i
    have := cz i
    fun_prop
  · refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : (P.field P.diseaseFree).x i = 0 := by rw [hP.field_diseaseFree]; rfl
    have h2 : (P.field P.diseaseFree).y i = 0 := by rw [hP.field_diseaseFree]; rfl
    have h3 : (P.field P.diseaseFree).z i = 0 := by rw [hP.field_diseaseFree]; rfl
    rw [h1, h2, h3]; ring
  · -- `V` is positive
    rw [hV0]
    obtain ⟨i, hi⟩ := exists_devSq_pos hne
    have h1 : ∀ i, a i * (b i * devSq P s i) ≤ c i * s.y i + a i * (X i s ^ 2 / 2
        + (q i * N i s ^ 2 + 2 * m i * N i s * Z i s + n i * Z i s ^ 2) / 2
        + η i * X i s * N i s) := fun i => by
      have h2 := mul_le_mul_of_nonneg_left (hb i (X i s) (N i s) (Z i s) (hclosed s (hKA hs) i))
        (ha0 i).le
      have h3 := mul_nonneg (hc i).le (hKA hs i).2.1
      unfold devSq
      linarith
    refine Finset.sum_pos' (fun i _ => le_trans (mul_nonneg (ha0 i).le
      (mul_nonneg (hb0 i).le (devSq_nonneg s i))) (h1 i)) ⟨i, Finset.mem_univ i, ?_⟩
    exact (mul_pos (ha0 i) (mul_pos (hb0 i) hi)).trans_le (h1 i)
  · -- `V` decreases
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, a j * devSq P s j := ⟨_, rfl⟩
    have hS0 : 0 < S := by
      obtain ⟨i, hi⟩ := exists_devSq_pos hne
      rw [hS]
      exact Finset.sum_pos' (fun i _ => mul_nonneg (ha0 i).le (devSq_nonneg s i))
        ⟨i, Finset.mem_univ i, mul_pos (ha0 i) hi⟩
    have h1 : ∀ i, c i * (P.field s).y i
        + a i * ((X i s + η i * N i s) * (P.field s).x i
          + (q i * N i s + m i * Z i s + η i * X i s) * ((P.field s).x i + (P.field s).y i)
          + (m i * N i s + n i * Z i s) * (P.field s).z i)
        ≤ (c i * (P.x₀ i * ∑ j, P.W i j * P.g i j (s.y j)) - c i * ((P.γ i + P.μI i) * s.y i))
          - k * (a i * devSq P s i) + τ * k * (a i * (C * S)) := fun i => by
      obtain ⟨f, hf⟩ : ∃ f, f = ∑ j, P.W i j * P.g i j (s.y j) := ⟨_, rfl⟩
      have hf0 : 0 ≤ f := hf ▸ force_nonneg hP (fun j => (hKA hs j).2.1) i
      have h2 := (hst i).2 (X i s) (N i s) (Z i s) (s.x i * f) (hclosed s (hKA hs) i)
      obtain ⟨d1, d2, -⟩ := hP.diseaseFree_spec i
      have e1 : (P.field s).x i
          = -(P.μS i + P.ν i) * X i s + P.δ i * Z i s - s.x i * f := by
        change P.μS i * (1 - s.x i) - P.ν i * s.x i + P.δ i * s.z i
          - s.x i * ∑ j, P.W i j * P.g i j (s.y j) = _
        rw [← hf]; simp only [X, Z]; linear_combination d1
      have e2 : (P.field s).x i + (P.field s).y i = -(P.γ i + P.μI i) * N i s
          + (P.γ i + P.μI i - (P.μS i + P.ν i)) * X i s + P.δ i * Z i s := by
        rw [e1]
        change _ + (s.x i * ∑ j, P.W i j * P.g i j (s.y j) - (P.γ i + P.μI i) * s.y i) = _
        rw [← hf]; simp only [X, N, Z]; ring
      have e3 : (P.field s).z i = P.γ i * N i s + (P.ν i - P.γ i) * X i s
          - (P.δ i + P.μR i) * Z i s := by
        change P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μR i) * s.z i = _
        simp only [X, N, Z]; linear_combination d2
      have e4 : (P.field s).y i = s.x i * f - (P.γ i + P.μI i) * s.y i := by rw [hf]; rfl
      rw [← e1, ← e2, ← e3] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (ha0 i).le
      have h4 : (s.x i * f) ^ 2 ≤ C * S := by
        rw [hf, hS]; exact hC s (hKA hs) (hKM s hs) i
      have h5 := mul_le_mul_of_nonneg_left h4 (by have := ha0 i; positivity : 0 ≤ a i * (τ * k))
      have h6 : 0 ≤ a i * (f * X i s ^ 2) := by have := ha0 i; positivity
      have h7 : c i * (s.x i * f) - a i * (s.x i * f * X i s)
          = c i * (P.x₀ i * f) - a i * (f * X i s ^ 2) := by
        have : s.x i = X i s + P.x₀ i := by simp only [X]; ring
        rw [this, ← hac i]; ring
      have h8 : devSq P s i = X i s ^ 2 + N i s ^ 2 + Z i s ^ 2 := rfl
      rw [← hf, h8]
      have h9 : c i * (P.field s).y i
          = c i * (s.x i * f) - c i * ((P.γ i + P.μI i) * s.y i) := by rw [e4]; ring
      linarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_lt ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← hS, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 := hcK s hs
    have h3 := mul_le_mul_of_nonneg_right hτ (mul_pos hk0 hS0).le
    have h4 := mul_pos hk0 hS0
    linarith
  · refine HasDerivWithinAt.fun_sum fun i _ => ?_
    have dx := State.hasDerivWithinAt_x (hu t ht) i
    have dy := State.hasDerivWithinAt_y (hu t ht) i
    have dz := State.hasDerivWithinAt_z (hu t ht) i
    have dX : HasDerivWithinAt (fun τ => X i (u τ)) ((P.field (u t)).x i) (Ici 0) t :=
      dx.sub_const _
    have dN : HasDerivWithinAt (fun τ => N i (u τ)) ((P.field (u t)).x i + (P.field (u t)).y i)
      (Ici 0) t := dX.add dy
    have dZ : HasDerivWithinAt (fun τ => Z i (u τ)) ((P.field (u t)).z i) (Ici 0) t :=
      dz.sub_const _
    refine ((dy.const_mul (c i)).add (((((dX.pow 2).div_const 2).add ((((dN.pow 2).const_mul (q i)).add
      ((dN.const_mul (2 * m i)).mul dZ)).add ((dZ.pow 2).const_mul (n i)) |>.div_const 2)).add
      ((dX.const_mul (η i)).mul dN)).const_mul (a i))).congr_deriv ?_
    push_cast
    ring

/-- Convergence on a compact invariant set. -/
theorem extinction_on (hP : Valid P) {K : Set (State ι)} (hK : IsCompact K)
    (hKA : K ⊆ P.admissible) (hinv : ∀ u, Solves P.field u → u 0 ∈ K → ∀ t, 0 ≤ t → u t ∈ K)
    {M : ℝ} (hM : 0 ≤ M) (hKM : ∀ s ∈ K, ∀ i, s.x i ≤ M) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hcK : ∀ s ∈ K, ∑ i, c i * (P.x₀ i * ∑ j, P.W i j * P.g i j (s.y j))
      ≤ ∑ i, c i * ((P.γ i + P.μI i) * s.y i)) {u : ℝ → State ι} (hu : Solves P.field u)
    (h0 : u 0 ∈ K) : Tendsto u atTop (𝓝 P.diseaseFree) := by
  obtain ⟨V, D, hV, hD, hDe, h1, hder⟩ := exists_lyapunov_free hP hKA hM hKM hc hcK
  refine tendsto_of_strictLyapunov (t₀ := 0) hV.continuousOn hD.continuousOn
    (fun s hs hne => (h1 s hs hne).1) (fun _ => ⟨K, Subset.rfl, hK, fun s hs _ => hs⟩) (fun s hs => ?_)
    (fun s hs hne => (h1 s hs hne).2) (hinv u hu h0) (hder u hu)
  rcases eq_or_ne s P.diseaseFree with rfl | h
  · exact hDe.le
  · exact (h1 s hs h).2.le

omit [Fintype ι] in
theorem x_le_of_bounded {M : ℝ} {s : State ι} (hs : s ∈ P.admissible ∩ Bounded ι M) (i : ι) :
    s.x i ≤ M := by linarith [hs.2 i, (hs.1 i).2.1, (hs.1 i).2.2.1]

/-- **Extinction if `R0 ≤ 1`**, without any order between the death rates. -/
theorem extinction_of_R0_le_one [DecidableEq ι] (hP : Valid P) (hR : P.R0 ≤ 1) :
    StableIn P.field P.admissible P.diseaseFree ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ P.admissible →
        Tendsto u atTop (𝓝 P.diseaseFree) := by
  obtain ⟨c, hc, hcW⟩ := hP.exists_left_weights hR
  have hcK : ∀ s ∈ P.admissible, ∑ i, c i * (P.x₀ i * ∑ j, P.W i j * P.g i j (s.y j))
      ≤ ∑ i, c i * ((P.γ i + P.μI i) * s.y i) := fun s hs => by
    calc _ ≤ ∑ i, c i * (P.x₀ i * ∑ j, P.W i j * s.y j) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (force_le hP (fun j => (hs j).2.1) i) (hP.x₀_pos i).le) (hc i).le
      _ = ∑ j, (∑ i, c i * (P.x₀ i * P.W i j)) * s.y j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j, c j * (P.γ j + P.μI j) * s.y j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcW j) (hs j).2.1
      _ = _ := Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  constructor
  · obtain ⟨M, hM, hsM⟩ := exists_bound hP P.diseaseFree
    have hM0 : 0 ≤ M + 1 := by linarith [hM.1]
    obtain ⟨V, D, hV, hD, hDe, h1, hder⟩ := exists_lyapunov_free hP
      (K := P.admissible ∩ Bounded ι (M + 1)) inter_subset_left hM0 (fun s hs => x_le_of_bounded hs)
      hc fun s hs => hcK s hs.1
    have hU : {s : State ι | ∀ i, s.x i + s.y i + s.z i < M + 1} ∈ 𝓝 P.diseaseFree := by
      refine eventually_all.2 fun i => ?_
      refine (((State.continuous_x i).add (State.continuous_y i)).add
        (State.continuous_z i)).continuousAt.eventually_lt_const ?_
      exact (hsM i).trans_lt (lt_add_one M)
    refine stableIn_of_local (isClosed_admissible P) hP.diseaseFree_mem hU hV.continuousOn
      (fun s hs hne => (h1 s ⟨hs.2, fun i => (hs.1 i).le⟩ hne).1) (fun s hs => ?_)
      (fun u hu h0 t ht => stays_admissible hP hu h0 ht) fun u hu t ht _ => hder u hu t ht
    rcases eq_or_ne s P.diseaseFree with rfl | h
    · exact hDe.le
    · exact (h1 s ⟨hs.2, fun i => (hs.1 i).le⟩ h).2.le
  · intro u hu h0
    obtain ⟨M, hM, hsM⟩ := exists_bound hP (u 0)
    exact extinction_on hP (isCompact_bounded P M) inter_subset_left
      (fun u hu h0 t ht => stays_bounded hP hu hM h0 ht) (by linarith [hM.1])
      (fun s hs => x_le_of_bounded hs) hc (fun s hs => hcK s hs.1) hu ⟨h0, hsM⟩

/-- **Without infection at time `0`** every solution converges to the disease-free state, also if
`1 < R0`. -/
theorem tendsto_of_not_infected (hP : Valid P) {u : ℝ → State ι} (hu : Solves P.field u)
    (h0 : u 0 ∈ P.admissible) (hI : u 0 ∉ infected ι) : Tendsto u atTop (𝓝 P.diseaseFree) := by
  obtain ⟨M, hM, hsM⟩ := exists_bound hP (u 0)
  have hK : IsCompact ((P.admissible ∩ Bounded ι M) ∩ ⋂ i, {s | s.y i = 0}) :=
    (isCompact_bounded P M).inter_right
      (isClosed_iInter fun i => isClosed_eq (State.continuous_y i) continuous_const)
  refine extinction_on hP hK (fun s hs => hs.1.1) (fun u hu h0 t ht =>
    ⟨stays_bounded hP hu hM h0.1 ht, mem_iInter.2 fun i =>
      no_infection hP hu h0.1.1 (fun i => mem_iInter.1 h0.2 i) ht i⟩) (by linarith [hM.1])
    (fun s hs => x_le_of_bounded hs.1) (c := fun _ => 1) (fun _ => one_pos) (fun s hs => ?_) hu
    ⟨⟨h0, hsM⟩, mem_iInter.2 fun i => by_contra fun h => hI ⟨i, h⟩⟩
  have h1 : ∀ i, s.y i = 0 := fun i => mem_iInter.1 hs.2 i
  have h2 : ∀ i j, P.g i j 0 = 0 := fun i j => (hP.saturating i j).zero
  simp [h1, h2]

end SIRS.Unified.Unordered
