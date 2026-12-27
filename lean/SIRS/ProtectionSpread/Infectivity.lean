module

public import SIRS.ProtectionSpread.Transform

@[expose] public section

/-!
# An infectivity with given first Fourier coefficient and no other resonance

The infectivity is a step function: much of it at once, the rest later, and a small correction near the time of infection.
-/

open Set Filter Topology MeasureTheory
open scoped lp ENNReal

namespace SIRS.ProtectionSpread

/-- Every point of the open lower half of the unit disc lies on a chord from `1` to a point of the open lower half circle. -/
lemma chord {w : ℂ} (h1 : ‖w‖ < 1) (h2 : w.im < 0) :
    ∃ ε θ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < θ ∧ θ < Real.pi ∧ w = (1 - ε) + ε * Complex.exp ((-θ : ℝ) * Complex.I) := by
  set A := 1 - w.re with hA
  set B := -w.im with hB
  have hn : w.re ^ 2 + w.im ^ 2 < 1 := by
    have := Complex.sq_norm w
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg w]
  have hA0 : 0 < A := by nlinarith [sq_nonneg w.im, sq_nonneg (w.re - 1)]
  have hB0 : 0 < B := by linarith
  have hs : 0 < A ^ 2 + B ^ 2 := by positivity
  set c := (B ^ 2 - A ^ 2) / (A ^ 2 + B ^ 2) with hc
  have hc1 : -1 < c := by rw [hc, lt_div_iff₀ hs]; nlinarith
  have hc2 : c < 1 := by rw [hc, div_lt_one hs]; nlinarith
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1.le hc2.le
  have hsin : Real.sin (Real.arccos c) = 2 * A * B / (A ^ 2 + B ^ 2) := by
    rw [Real.sin_arccos, Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity), hc]
    field_simp; ring
  refine ⟨(A ^ 2 + B ^ 2) / (2 * A), Real.arccos c, by positivity, ?_, Real.arccos_pos.2 hc2, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; nlinarith
  · refine lt_of_le_of_ne (Real.arccos_le_pi c) fun h => ?_
    rw [Real.arccos_eq_pi] at h; linarith
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos, hsin]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
      rw [hc]; field_simp; ring_nf; rw [hA]; ring
    · simp only [Complex.add_re, Complex.sub_im, Complex.one_im, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
      rw [hc]; field_simp; ring_nf; rw [hB]; ring

variable {ω : ℝ}

/-- A short block looks like a point mass. -/
lemma block_ratio (hω : 0 < ω) : Tendsto (fun h : ℝ => tr ω (block 0 h) 1 / h) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun h : ℝ => Complex.exp ((-(ω * h) : ℝ) * Complex.I)) (-(ω * Complex.I)) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => ((-(ω * h) : ℝ) : ℂ) * Complex.I) (-(ω * Complex.I)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul ω).neg.ofReal_comp).mul_const Complex.I
      refine this.congr_deriv ?_
      push_cast; ring
    simpa using h1.cexp
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left (nhdsGT_le_nhdsNE 0)
  have hc : (ω * Complex.I : ℂ) ≠ 0 := by simp [hω.ne']
  have h3 := h2.div_const (-(ω * Complex.I))
  rw [div_self (neg_ne_zero.2 hc)] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hh)
  rw [tr_block_ne hω hh one_ne_zero]
  simp only [zero_add, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Int.cast_one, one_mul,
    Complex.real_smul, Complex.ofReal_inv]
  field_simp
  ring

/-- The real version of `block`. -/
noncomputable def rblock (s h : ℝ) : ℝ → ℝ := indicator (Ico s (s + h)) 1

lemma rblock_cast (s h a : ℝ) : ((rblock s h a : ℝ) : ℂ) = block s h a := by
  unfold rblock block indicator; split_ifs <;> simp

lemma rblock_measurable (s h : ℝ) : Measurable (rblock s h) := measurable_one.indicator measurableSet_Ico

lemma rblock_nonneg (s h a : ℝ) : 0 ≤ rblock s h a := by unfold rblock indicator; split_ifs <;> simp

lemma rblock_le (s h a : ℝ) : rblock s h a ≤ 1 := by unfold rblock indicator; split_ifs <;> simp

lemma rblock_eq_zero {s h a : ℝ} (ha : a ∉ Ico s (s + h)) : rblock s h a = 0 := indicator_of_notMem ha _

lemma rblock_eq_one {s h a : ℝ} (ha : a ∈ Ico s (s + h)) : rblock s h a = 1 := indicator_of_mem ha _

lemma block_eq_zero {s h a : ℝ} (ha : a ∉ Ico s (s + h)) : block s h a = 0 := indicator_of_notMem ha _

/-- A step function with four steps of length `k`. -/
noncomputable def steps (k : ℝ) (c₀ c₁ c₂ c₃ : ℂ) (a : ℝ) : ℂ :=
  c₀ * block 0 k a + c₁ * block k k a + c₂ * block (2 * k) k a + c₃ * block (3 * k) k a

lemma steps_measurable (k : ℝ) (c₀ c₁ c₂ c₃ : ℂ) : Measurable (steps k c₀ c₁ c₂ c₃) := by
  have := block_measurable 0 k; have := block_measurable k k
  have := block_measurable (2 * k) k; have := block_measurable (3 * k) k
  unfold steps; fun_prop

lemma steps_integrable (k : ℝ) (c₀ c₁ c₂ c₃ : ℂ) : IntegrableOn (steps k c₀ c₁ c₂ c₃) (Ioi 0) :=
  ((((block_integrable 0 k).const_mul c₀).add ((block_integrable k k).const_mul c₁)).add
    ((block_integrable (2 * k) k).const_mul c₂)).add ((block_integrable (3 * k) k).const_mul c₃)

lemma norm_steps_le (k : ℝ) (c₀ c₁ c₂ c₃ : ℂ) (a : ℝ) : ‖steps k c₀ c₁ c₂ c₃ a‖ ≤ ‖c₀‖ + ‖c₁‖ + ‖c₂‖ + ‖c₃‖ := by
  have h : ∀ (c : ℂ) (s : ℝ), ‖c * block s k a‖ ≤ ‖c‖ := fun c s => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_block_le _ _ _)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (h _ _) (h _ _))) (h _ _))) (h _ _))

lemma steps_eq_zero {k h : ℝ} (hk : 0 < k) (hkh : 4 * k ≤ h) (c₀ c₁ c₂ c₃ : ℂ) {a : ℝ} (ha : a ∉ Ico 0 h) :
    steps k c₀ c₁ c₂ c₃ a = 0 := by
  have h1 : ∀ s : ℝ, 0 ≤ s → s ≤ 3 * k → block s k a = 0 := fun s hs hs' =>
    block_eq_zero fun h2 => ha ⟨hs.trans h2.1, h2.2.trans_le (by linarith)⟩
  simp only [steps, h1 0 le_rfl (by linarith), h1 k hk.le (by linarith), h1 (2 * k) (by linarith) (by linarith),
    h1 (3 * k) (by linarith) le_rfl]
  ring

/-- The transform of a step function is a polynomial in `exp (-n * ω * k * I)`. -/
lemma tr_steps {k : ℝ} (hk : 0 < k) (c₀ c₁ c₂ c₃ : ℂ) (n : ℤ) :
    tr ω (steps k c₀ c₁ c₂ c₃) n = tr ω (block 0 k) n * (c₀ + c₁ * Complex.exp ((-(n * (ω * k)) : ℝ) * Complex.I) +
      c₂ * Complex.exp ((-(n * (ω * k)) : ℝ) * Complex.I) ^ 2 + c₃ * Complex.exp ((-(n * (ω * k)) : ℝ) * Complex.I) ^ 3) := by
  have i0 := (block_integrable 0 k).const_mul c₀
  have i1 := (block_integrable k k).const_mul c₁
  have i2 := (block_integrable (2 * k) k).const_mul c₂
  have i3 := (block_integrable (3 * k) k).const_mul c₃
  have h := tr_add (ω := ω) ((i0.add i1).add i2) i3 n
  have h' := tr_add (ω := ω) (i0.add i1) i2 n
  have h'' := tr_add (ω := ω) i0 i1 n
  have e : tr ω (steps k c₀ c₁ c₂ c₃) n = tr ω (fun a => c₀ * block 0 k a) n + tr ω (fun a => c₁ * block k k a) n +
      tr ω (fun a => c₂ * block (2 * k) k a) n + tr ω (fun a => c₃ * block (3 * k) k a) n := by
    refine h.trans ?_
    congr 1
    refine h'.trans ?_
    congr 1
  rw [e, tr_const_mul, tr_const_mul, tr_const_mul, tr_const_mul, tr_block hk.le, tr_block (by positivity : 0 ≤ 2 * k),
    tr_block (by positivity : 0 ≤ 3 * k), ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  have e2 : ((-(n * (ω * (2 * k))) : ℝ) : ℂ) * Complex.I = (2 : ℕ) * ((-(n * (ω * k)) : ℝ) * Complex.I) := by push_cast; ring
  have e3 : ((-(n * (ω * (3 * k))) : ℝ) : ℂ) * Complex.I = (3 : ℕ) * ((-(n * (ω * k)) : ℝ) * Complex.I) := by push_cast; ring
  rw [e2, e3]
  ring

/-- **The infectivity `l`** has mass `1` and first coefficient `z`, vanishes from `D` on, and its coefficients at
`n ≠ 0, 1, -1` avoid the given numbers `q n`. The complex function `r` can be used to change the first coefficient. -/
theorem exists_kernel {D : ℝ} (hω : 0 < ω) (hD : Real.pi / ω < D) {z : ℂ} (hz : ‖z‖ < 1) (him : z.im < 0) (q : ℤ → ℂ) :
    ∃ (l : ℝ → ℝ) (r : ℝ → ℂ) (δ C : ℝ), 0 < δ ∧ Measurable l ∧ Measurable r ∧ (∀ a, 0 ≤ l a) ∧ (∀ a, l a ≤ C) ∧
      (∀ a, ‖r a‖ ≤ C) ∧ (∀ a, D ≤ a → l a = 0) ∧ (∀ a, r a ≠ 0 → δ ≤ l a) ∧
      tr ω (fun a => (l a : ℂ)) 0 = 1 ∧ tr ω (fun a => (l a : ℂ)) 1 = z ∧ tr ω r 0 = 0 ∧ tr ω r 1 = 1 ∧ tr ω r (-1) = 0 ∧
      ∀ n, n ≠ 0 → n ≠ 1 → n ≠ -1 → tr ω (fun a => (l a : ℂ)) n ≠ q n := by
  have hp := Real.pi_pos
  -- the length `h` of the two blocks
  obtain ⟨h, hh0, hhD, hβ0, hw1, hw2⟩ : ∃ h : ℝ, 0 < h ∧ h < D - Real.pi / ω ∧ tr ω (block 0 h) 1 / h ≠ 0 ∧
      ‖z / (tr ω (block 0 h) 1 / h)‖ < 1 ∧ (z / (tr ω (block 0 h) 1 / h)).im < 0 := by
    have t1 := block_ratio hω
    have t2 : Tendsto (fun h : ℝ => z / (tr ω (block 0 h) 1 / h)) (𝓝[>] 0) (𝓝 z) := by
      have := (tendsto_const_nhds (x := z)).div t1 one_ne_zero
      rwa [div_one] at this
    have e1 : ∀ᶠ h : ℝ in 𝓝[>] 0, h < D - Real.pi / ω := (gt_mem_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    have e2 := t1.eventually_ne one_ne_zero
    have e3 := t2.norm.eventually_lt_const hz
    have e4 := ((Complex.continuous_im.tendsto z).comp t2).eventually_lt_const him
    obtain ⟨h, a0, a1, a2, a3, a4⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (e1.and (e2.and (e3.and e4)))).exists
    exact ⟨h, a0, a1, a2, a3, a4⟩
  obtain ⟨ε, θ, hε0, hε1, hθ0, hθ1, hw⟩ := chord hw1 hw2
  set d := θ / ω with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d < Real.pi / ω := by rw [hd]; gcongr
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
  -- the two blocks
  set l₀ : ℝ → ℝ := fun a => (1 - ε) / h * rblock 0 h a + ε / h * rblock d h a with hl₀
  have hl₀c : (fun a => (l₀ a : ℂ)) = fun a => ((1 - ε) / h : ℂ) * block 0 h a + (ε / h : ℂ) * block d h a := by
    ext a; rw [hl₀]; push_cast [rblock_cast]; ring
  have hl₀i : IntegrableOn (fun a => (l₀ a : ℂ)) (Ioi 0) := by
    rw [hl₀c]; exact ((block_integrable 0 h).const_mul _).add ((block_integrable d h).const_mul _)
  have hl₀t : ∀ n, tr ω (fun a => (l₀ a : ℂ)) n = tr ω (block 0 h) n / h *
      ((1 - ε) + ε * Complex.exp ((-(n * (ω * d)) : ℝ) * Complex.I)) := by
    intro n
    rw [hl₀c, tr_add ((block_integrable 0 h).const_mul _) ((block_integrable d h).const_mul _), tr_const_mul, tr_const_mul,
      tr_block hd0.le]
    ring
  have hl₀0 : ∀ a, 0 ≤ l₀ a := fun a => by
    have h1 := rblock_nonneg 0 h a; have h2 := rblock_nonneg d h a
    have h3 : 0 < 1 - ε := by linarith
    positivity
  -- the length `k` of the small steps
  obtain ⟨y, hy, hy0, hy1⟩ := exists_irrational_btwn (show (0 : ℝ) < ω * h / (8 * Real.pi) by positivity)
  set k := 2 * Real.pi * y / ω with hk
  have hk0 : 0 < k := by positivity
  have hωk : ω * k = 2 * Real.pi * y := by rw [hk]; field_simp
  have hk1 : 4 * k ≤ h := by
    have := mul_lt_mul_of_pos_left hy1 (show 0 < 8 * Real.pi / ω by positivity)
    have e1 : 8 * Real.pi / ω * (ω * h / (8 * Real.pi)) = h := by field_simp
    have e2 : 8 * Real.pi / ω * y = 4 * k := by rw [hk]; ring
    linarith
  set X : ℤ → ℂ := fun n => Complex.exp ((-(n * (ω * k)) : ℝ) * Complex.I) with hX
  have hXadd : ∀ m n, X (m + n) = X m * X n := fun m n => by
    simp only [hX]; rw [← Complex.exp_add]; push_cast; ring_nf
  have hX0 : X 0 = 1 := by simp [hX]
  have hXne : ∀ n : ℤ, n ≠ 0 → X n ≠ 1 := by
    intro n hn h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    have h2 := congrArg Complex.im hm
    rw [hωk] at h2
    simp at h2
    have h3 : (n : ℝ) * y = -(m : ℝ) := by
      have : 2 * Real.pi * (n * y + m) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · linarith
    have h4 : Irrational ((n : ℝ) * y) := hy.intCast_mul hn
    exact h4 ⟨(-m : ℤ), by rw [h3]; push_cast; rfl⟩
  have hXinv : X 1 * X (-1) = 1 := by rw [← hXadd]; simpa using hX0
  have hXn0 : ∀ n, X n ≠ 0 := fun n => Complex.exp_ne_zero _
  have hX1 : ∀ n : ℤ, n ≠ 1 → X n - X 1 ≠ 0 := fun n hn h1 => by
    have h2 := hXadd (n - 1) 1
    rw [sub_add_cancel, sub_eq_zero.1 h1] at h2
    exact hXne (n - 1) (sub_ne_zero.2 hn) (mul_right_cancel₀ (hXn0 1) (by rw [← h2, one_mul]))
  have hX2 : ∀ n : ℤ, n ≠ -1 → X n - X (-1) ≠ 0 := fun n hn h1 => by
    have h2 := hXadd (n - (-1)) (-1)
    rw [sub_add_cancel, sub_eq_zero.1 h1] at h2
    exact hXne (n - (-1)) (sub_ne_zero.2 hn) (mul_right_cancel₀ (hXn0 (-1)) (by rw [← h2, one_mul]))
  have hTne : ∀ n : ℤ, n ≠ 0 → tr ω (block 0 k) n ≠ 0 := fun n hn => by
    rw [tr_block_ne hω hk0 hn]
    have h1 : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    exact div_ne_zero (sub_ne_zero.2 (hXne n hn).symm) (by simp [h1, h2])
  -- the correction that avoids resonances
  set s := 1 + 2 * Real.cos (ω * k) with hs
  have hsC : (s : ℂ) = 1 + X 1 + X (-1) := by
    simp only [hX, hs]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    simp only [one_mul, neg_mul, neg_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  have hs3 : |s| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (ω * k), Real.cos_le_one (ω * k)]
  set g : ℝ → ℝ := fun a => -rblock 0 k a + s * rblock k k a - s * rblock (2 * k) k a + rblock (3 * k) k a with hg
  have hgc : (fun a => (g a : ℂ)) = steps k (-1) s (-s) 1 := by
    ext a; rw [hg, steps]; push_cast [rblock_cast]; ring
  have hgt : ∀ n, tr ω (fun a => (g a : ℂ)) n = tr ω (block 0 k) n * ((X n - 1) * (X n - X 1) * (X n - X (-1))) := by
    intro n
    rw [hgc, tr_steps hk0]
    change _ * (-1 + s * X n + -s * X n ^ 2 + 1 * X n ^ 3) = _
    rw [hsC]
    linear_combination (-tr ω (block 0 k) n * (X n - 1)) * hXinv
  have hgi : IntegrableOn (fun a => (g a : ℂ)) (Ioi 0) := by rw [hgc]; exact steps_integrable _ _ _ _ _
  have hg8 : ∀ a, |g a| ≤ 8 := by
    intro a
    have h1 := norm_steps_le k (-1) s (-s) 1 a
    rw [← hgc] at h1
    simp only [Complex.norm_real, norm_neg, norm_one, Real.norm_eq_abs] at h1
    linarith
  have hg0 : ∀ a, a ∉ Ico 0 h → g a = 0 := by
    intro a ha
    have h1 := congrFun hgc a
    rw [steps_eq_zero hk0 hk1 _ _ _ _ ha] at h1
    exact_mod_cast h1
  -- the size of the correction
  set τ₀ := (1 - ε) / (16 * h) with hτ₀
  have hτ₀0 : 0 < τ₀ := div_pos (by linarith) (by positivity)
  obtain ⟨τ, hτ, hτb⟩ : ∃ τ ∈ Ioo 0 τ₀, ∀ n : ℤ, n ≠ 0 → n ≠ 1 → n ≠ -1 →
      tr ω (fun a => (l₀ a : ℂ)) n + τ * tr ω (fun a => (g a : ℂ)) n ≠ q n := by
    set bad : Set ℝ := ⋃ n ∈ {n : ℤ | n ≠ 0 ∧ n ≠ 1 ∧ n ≠ -1},
      {τ : ℝ | tr ω (fun a => (l₀ a : ℂ)) n + τ * tr ω (fun a => (g a : ℂ)) n = q n} with hbad
    have hcount : bad.Countable := by
      refine (Set.to_countable _).biUnion fun n hn => Set.Subsingleton.countable ?_
      intro τ₁ h1 τ₂ h2
      have h3 : tr ω (fun a => (g a : ℂ)) n ≠ 0 := by
        rw [hgt]
        exact mul_ne_zero (hTne n hn.1) (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hXne n hn.1)) (hX1 n hn.2.1)) (hX2 n hn.2.2))
      have h4 : (τ₁ : ℂ) * tr ω (fun a => (g a : ℂ)) n = τ₂ * tr ω (fun a => (g a : ℂ)) n :=
        add_left_cancel (h1.trans h2.symm)
      exact_mod_cast mul_right_cancel₀ h3 h4
    obtain ⟨τ, h1, h2⟩ := (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hτ₀0)
    refine ⟨τ, h2, fun n a b c h3 => h1 ?_⟩
    exact mem_biUnion (show n ∈ {n : ℤ | n ≠ 0 ∧ n ≠ 1 ∧ n ≠ -1} from ⟨a, b, c⟩) h3
  -- the function that changes the first coefficient
  set K := tr ω (block 0 k) 1 * ((X 1 - 1) * (X 1 - X (-1))) with hK
  have hK0 : K ≠ 0 := mul_ne_zero (hTne 1 one_ne_zero)
    (mul_ne_zero (sub_ne_zero.2 (hXne 1 one_ne_zero)) (hX2 1 (by norm_num)))
  set r := steps k (X (-1) / K) (-(1 + X (-1)) / K) (1 / K) 0 with hr
  have hrt : ∀ n, tr ω r n = tr ω (block 0 k) n * ((X n - 1) * (X n - X (-1))) / K := by
    intro n
    rw [hr, tr_steps hk0]
    change _ * (X (-1) / K + -(1 + X (-1)) / K * X n + 1 / K * X n ^ 2 + 0 * X n ^ 3) = _
    field_simp
    ring
  have hcast : (fun a => ((l₀ a + τ * g a : ℝ) : ℂ)) = fun a => (l₀ a : ℂ) + (τ : ℂ) * (g a : ℂ) := by ext a; push_cast; ring
  have hlt : ∀ n, tr ω (fun a => ((l₀ a + τ * g a : ℝ) : ℂ)) n =
      tr ω (fun a => (l₀ a : ℂ)) n + τ * tr ω (fun a => (g a : ℂ)) n := fun n => by
    rw [hcast, tr_add hl₀i (hgi.const_mul _), tr_const_mul]
  have hin : ∀ a ∈ Ico 0 h, (1 - ε) / (2 * h) ≤ l₀ a + τ * g a := by
    intro a ha
    have h1 : (1 - ε) / h ≤ l₀ a := by
      have := rblock_nonneg d h a
      simp only [hl₀]
      rw [rblock_eq_one (by simpa using ha), mul_one]
      have : 0 ≤ ε / h * rblock d h a := by positivity
      linarith
    have h2 : -(8 * τ₀) ≤ τ * g a := by
      have h3 := (abs_le.1 (hg8 a)).1
      nlinarith [hτ.1, hτ.2]
    have e1 : 8 * τ₀ = (1 - ε) / (2 * h) := by rw [hτ₀]; field_simp; norm_num
    have e2 : (1 - ε) / h = (1 - ε) / (2 * h) + (1 - ε) / (2 * h) := by field_simp; norm_num
    linarith
  have hδ : 0 < (1 - ε) / (2 * h) := div_pos (by linarith) (by positivity)
  refine ⟨fun a => l₀ a + τ * g a, r, (1 - ε) / (2 * h),
    max ((1 - ε) / h + ε / h + τ * 8) (‖X (-1) / K‖ + ‖-(1 + X (-1)) / K‖ + ‖1 / K‖ + ‖(0 : ℂ)‖), hδ, ?_, steps_measurable _ _ _ _ _,
    ?_, ?_, fun a => (norm_steps_le _ _ _ _ _ _).trans (le_max_right _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have m1 := rblock_measurable 0 h; have m2 := rblock_measurable d h; have m3 := rblock_measurable 0 k
    have m4 := rblock_measurable k k; have m5 := rblock_measurable (2 * k) k; have m6 := rblock_measurable (3 * k) k
    simp only [hl₀, hg]
    fun_prop
  · intro a
    by_cases ha : a ∈ Ico 0 h
    · exact hδ.le.trans (hin a ha)
    · simp only [hg0 a ha, mul_zero, add_zero]; exact hl₀0 a
  · intro a
    refine le_trans ?_ (le_max_left _ _)
    have h1 := rblock_le 0 h a; have h2 := rblock_le d h a
    have h3 : 0 ≤ (1 - ε) / h := div_nonneg (by linarith) hh0.le
    have h4 : 0 ≤ ε / h := by positivity
    have h5 := (abs_le.1 (hg8 a)).2
    simp only [hl₀]
    refine add_le_add (add_le_add (mul_le_of_le_one_right h3 h1) (mul_le_of_le_one_right h4 h2)) ?_
    exact mul_le_mul_of_nonneg_left h5 hτ.1.le
  · intro a ha
    have h1 : a ∉ Ico 0 h := fun h1 => by have : 0 < Real.pi / ω := by positivity
                                          linarith [h1.2]
    have h2 : a ∉ Ico d (d + h) := fun h2 => by linarith [h2.2]
    simp only [hg0 a h1, hl₀]
    rw [rblock_eq_zero (by simpa using h1), rblock_eq_zero h2]; ring
  · intro a ha
    exact hin a (by by_contra h1; exact ha (steps_eq_zero hk0 hk1 _ _ _ _ h1))
  · rw [hlt, hl₀t, hgt, tr_block_zero hh0, hX0]
    simp [hhC]
  · rw [hlt, hgt, hl₀t]
    have e1 : ((-((1 : ℤ) * (ω * d)) : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) := by
      congr 1; rw [hd]; push_cast; field_simp
    rw [e1, ← hw, mul_div_cancel₀ _ hβ0]
    ring
  · rw [hrt, hX0]; simp
  · rw [hrt, ← hK, div_self hK0]
  · rw [hrt]; simp
  · intro n h0 h1 h2
    rw [hlt]
    exact hτb n h0 h1 h2

end SIRS.ProtectionSpread
