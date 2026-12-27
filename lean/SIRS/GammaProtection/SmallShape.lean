module

public import SIRS.GammaProtection.Core
public import SIRS.GammaProtection.Kaluza

@[expose] public section

/-!
# The gap condition if the protection ends the later, the longer it has lasted

If `P (t + h) / P t` does not fall with `t`, as for the gamma distribution of shape at most `1`, the gap condition of `Core.lean`
holds. `small_shape_bound` replaces the time by a grid, applies `exists_weights`, and refines the grid.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.GammaProtection

open SIRS.AgeStructure SIRS.InfectionAge

/-! ## Grids -/

theorem integral_floor {h : ℝ} (hh : 0 < h) (F : ℕ → ℝ) (N : ℕ) :
    ∫ s in 0..N * h, F ⌊s / h⌋₊ = h * ∑ i ∈ Finset.range N, F i := by
  have hm : Measurable fun s : ℝ => F ⌊s / h⌋₊ :=
    (measurable_from_nat (f := F)).comp (Nat.measurable_floor.comp (measurable_id.div_const h))
  have hcell : ∀ i : ℕ, ∀ s ∈ Ico ((i : ℝ) * h) ((i + 1 : ℕ) * h), ⌊s / h⌋₊ = i := fun i s hs => by
    refine (Nat.floor_eq_iff (div_nonneg ((by positivity : (0 : ℝ) ≤ i * h).trans hs.1) hh.le)).2 ⟨?_, ?_⟩
    · rw [le_div_iff₀ hh]; exact hs.1
    · rw [div_lt_iff₀ hh]; exact_mod_cast hs.2
  have hae : ∀ i : ℕ, ∀ᵐ s, s ∈ uIoc ((i : ℝ) * h) ((i + 1 : ℕ) * h) → F ⌊s / h⌋₊ = F i := fun i => by
    have hle : (i : ℝ) * h ≤ (i + 1 : ℕ) * h := by push_cast; nlinarith
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (((i + 1 : ℕ) : ℝ) * h))] with s hs hs'
    rw [uIoc_of_le hle] at hs'
    rw [hcell i s ⟨hs'.1.le, lt_of_le_of_ne hs'.2 hs⟩]
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun s => F ⌊s / h⌋₊)
    (a := fun i : ℕ => (i : ℝ) * h) (n := N) fun i _ => by
      refine (intervalIntegrable_const (c := F i)).congr_ae ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae i] with s hs hs' using (hs hs').symm
  simp only [Nat.cast_zero, zero_mul] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_congr_ae (hae i), intervalIntegral.integral_const, smul_eq_mul]
  push_cast; ring

/-- The last grid point before `s` tends to `s`. -/
theorem floor_tendsto {h : ℕ → ℝ} (h0 : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => (⌊s / h n⌋₊ : ℝ) * h n) atTop (𝓝 s) := by
  have h1 : Tendsto (fun n => s - h n) atTop (𝓝 s) := by simpa using hl.const_sub s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) fun n => ?_
  · have := Nat.lt_floor_add_one (s / h n)
    rw [div_lt_iff₀ (h0 n)] at this
    simp only; linarith
  · have := Nat.floor_le (div_nonneg hs (h0 n).le)
    rwa [le_div_iff₀ (h0 n)] at this

/-! ## The bound -/

variable {f P : ℝ → ℝ} {T C κ : ℝ}

theorem Law.sum_bounds (L : Law f P T C κ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    h * ∑ i ∈ Finset.range n, P (i * h) ≤ T + h ∧ ∫ s in 0..n * h, P s ≤ h * ∑ i ∈ Finset.range n, P (i * h) := by
  have hanti : ∀ b : ℝ, AntitoneOn (fun y => P (y * h)) (Icc (0 : ℝ) (0 + b)) := fun b x hx y _ hxy =>
    L.P_anti (mul_nonneg hx.1 hh.le) (mul_le_mul_of_nonneg_right hxy hh.le)
  have hint : ∀ m : ℕ, ∫ y in (0 : ℝ)..0 + m, P (y * h) = h⁻¹ * ∫ s in 0..m * h, P s := fun m => by
    rw [intervalIntegral.integral_comp_mul_right (fun s => P s) hh.ne', zero_mul, zero_add, smul_eq_mul]
  have hPT : ∀ b : ℝ, 0 ≤ b → ∫ s in 0..b, P s ≤ T := fun b hb => by
    rw [← L.P_integral, ← L.decays.integral_Ioi, intervalIntegral.integral_of_le hb]
    exact setIntegral_mono_set L.P_int.integrableOn (ae_of_all _ L.P_nonneg) (ae_of_all _ Ioc_subset_Ioi_self)
  constructor
  · rcases n with _ | n
    · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; linarith [L.T_pos]
    · have h1 := AntitoneOn.sum_le_integral (a := n) (hanti n)
      rw [hint] at h1
      simp only [zero_add] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hh.le
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at h2
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, L.P_zero, mul_add]
      linarith [hPT (n * h) (by positivity)]
  · have h1 := AntitoneOn.integral_le_sum (a := n) (hanti n)
    rw [hint] at h1
    simp only [zero_add] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at h2

theorem sum_exp_le (q : ℝ) (n : ℕ) : q * ∑ m ∈ Finset.range n, Real.exp (-(q * (m + 1))) ≤ 1 := by
  have h1 : q * ∑ m ∈ Finset.range n, Real.exp (-(q * (m + 1))) ≤ 1 - Real.exp (-(q * n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have e : Real.exp (-(q * n)) = Real.exp (-(q * (n + 1))) * Real.exp q := by rw [← Real.exp_add]; congr 1; ring
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp q) (Real.exp_pos (-(q * (n + 1)))).le
      push_cast
      linarith
  linarith [Real.exp_pos (-(q * n))]

/-- The weights of `exists_weights` for a grid with step `h`. -/
theorem weights_grid (L : Law f P T C κ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hT₁ : T / 2 ≤ ∫ s in 0..t₁, P s) {h : ℝ} (hh : 0 < h)
    {β : ℕ → ℝ} (h1 : ∀ n, 1 / ((T + h) / h) ≤ β n)
    (h2 : ∀ n, ∑ i ∈ Finset.range (n + 1), β i * P ((n - i : ℕ) * h) = 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, (β n - 1 / ((T + h) / h)) ≤ 2 / T ^ 2 * (2 * ((N * h + t₁ + h) * h) + C / κ ^ 2) := by
  have hT := L.T_pos
  have hκ := L.κ_pos
  have hC := L.decays.C_nonneg
  have hσ : 0 < (T + h) / h := by positivity
  set σ := (T + h) / h with hσd
  set N' := N + ⌈t₁ / h⌉₊ with hN'
  have hN1 : t₁ ≤ N' * h := by
    have h3 := Nat.le_ceil (t₁ / h)
    rw [div_le_iff₀ hh] at h3
    have h4 : (0 : ℝ) ≤ N * h := by positivity
    rw [hN']; push_cast; linarith
  have hN2 : N' * h ≤ N * h + t₁ + h := by
    have h3 := (Nat.ceil_lt_add_one (div_nonneg ht₁ hh.le)).le
    have h4 := mul_le_mul_of_nonneg_right h3 hh.le
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h4
    rw [hN']; push_cast; linarith
  have hsum := weights_sum (p := fun i : ℕ => P (i * h)) (fun n => L.P_pos (by positivity)) h1 h2 N'
  have hP0 : ∀ n : ℕ, 0 ≤ β n - 1 / σ := fun n => sub_nonneg.2 (h1 n)
  -- the first factor
  have h3 : T / 2 ≤ h * ∑ i ∈ Finset.range N', P (i * h) := by
    refine hT₁.trans (le_trans ?_ (L.sum_bounds hh N').2)
    exact intervalIntegral.integral_mono_interval le_rfl ht₁ hN1 (ae_of_all _ L.P_nonneg) L.P_int.intervalIntegrable
  -- the second factor
  have h4 : ∀ m : ℕ, 1 - (∑ i ∈ Finset.range (m + 1), P (i * h)) / σ ≤
      1 / T * (h + C / κ * Real.exp (-(κ * h * (m + 1)))) := fun m => by
    have h5 := (L.sum_bounds hh (m + 1)).2
    obtain ⟨h6, -, h7⟩ := L.decays.tail (u := (m + 1 : ℕ) * h) (by positivity)
    rw [L.P_integral] at h6
    have e : -(κ * (((m + 1 : ℕ) : ℝ) * h)) = -(κ * h * (m + 1)) := by push_cast; ring
    rw [e] at h7
    set W := ∑ i ∈ Finset.range (m + 1), P (i * h) with hW
    have e2 : 1 - W / σ = (T + h - h * W) / (T + h) := by rw [hσd]; field_simp
    have h8 : T + h - h * W ≤ h + C / κ * Real.exp (-(κ * h * (m + 1))) := by linarith
    have h9 : 0 ≤ h + C / κ * Real.exp (-(κ * h * (m + 1))) := by positivity
    rw [e2, one_div_mul_eq_div]
    exact (div_le_div_of_nonneg_right h8 (by positivity)).trans
      (div_le_div_of_nonneg_left h9 hT (by linarith))
  have h5 := (hsum.trans (Finset.sum_le_sum fun m _ => h4 m))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, nsmul_eq_mul] at h5
  have h6 := sum_exp_le (κ * h) (2 * N')
  set E := ∑ m ∈ Finset.range (2 * N'), Real.exp (-(κ * h * (m + 1))) with hE
  set X := ∑ n ∈ Finset.range N', (β n - 1 / σ) with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun n _ => hP0 n
  have h7 : X * (T / 2) ≤ h * (1 / T * (((2 * N' : ℕ) : ℝ) * h + C / κ * E)) := by
    calc X * (T / 2) ≤ X * (h * ∑ i ∈ Finset.range N', P (i * h)) := mul_le_mul_of_nonneg_left h3 hX0
      _ = h * (X * ∑ i ∈ Finset.range N', P (i * h)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hh.le
  have h8 : ∑ n ∈ Finset.range N, (β n - 1 / σ) ≤ X :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun n _ _ => hP0 n
  have h9 : h * (1 / T * (((2 * N' : ℕ) : ℝ) * h + C / κ * E)) ≤
      1 / T * (2 * ((N * h + t₁ + h) * h) + C / κ ^ 2) := by
    have e : h * (1 / T * (((2 * N' : ℕ) : ℝ) * h + C / κ * E)) =
        1 / T * (2 * (N' * h * h) + C / κ ^ 2 * (κ * h * E)) := by push_cast; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN2 hh.le) two_pos.le
    · exact mul_le_of_le_one_right (by positivity) h6
  refine h8.trans ?_
  have h10 : X = 2 / T * (X * (T / 2)) := by field_simp
  rw [h10]
  refine (mul_le_mul_of_nonneg_left (h7.trans h9) (by positivity)).trans (le_of_eq ?_)
  ring

/-- **The bound.** If the protection ends the later, the longer it has lasted, and `φ` does not fall, the integral of
`φ (Z s) * (x s - Z s / T)` is bounded from below. -/
theorem small_shape_bound (L : Law f P T C κ)
    (hlc : ∀ s t h, 0 ≤ s → s ≤ t → 0 ≤ h → P (s + h) * P t ≤ P (t + h) * P s) {φ Φ : ℝ → ℝ} {A M : ℝ}
    (hφc : Continuous φ) (hφ : ∀ u v, Φ u - Φ v ≤ φ u * (u - v)) (hΦ0 : Φ 0 = 0) (hφA : ∀ u, |φ u| ≤ A) {x Z : ℝ → ℝ}
    (hx : Continuous x) (hx0 : ∀ s, 0 ≤ s → 0 ≤ x s ∧ x s ≤ M) (hZ : ∀ t, 0 ≤ t → Z t = ∫ s in 0..t, P (t - s) * x s) :
    ∃ K, ∀ t, 0 ≤ t → -K ≤ ∫ s in 0..t, φ (Z s) * (x s - Z s / T) := by
  have hT := L.T_pos
  have hκ := L.κ_pos
  have hC := L.decays.C_nonneg
  have hM : 0 ≤ M := (hx0 0 le_rfl).1.trans (hx0 0 le_rfl).2
  have hA : 0 ≤ A := (abs_nonneg _).trans (hφA 0)
  obtain ⟨t₁, ht₁, hT₁⟩ : ∃ t₁ ≥ 0, T / 2 ≤ ∫ s in 0..t₁, P s := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 (L.P_int.integrableOn (s := Ioi 0)) tendsto_id
    rw [L.decays.integral_Ioi, L.P_integral] at h1
    obtain ⟨t₁, h2, h3⟩ := ((h1.eventually (le_mem_nhds (half_lt_self hT))).and (eventually_ge_atTop 0)).exists
    exact ⟨t₁, h3, h2⟩
  set A₁ := A * ((T + 1) * M) with hA₁
  set K := 3 * A₁ * (2 / T ^ 2 * (2 + C / κ ^ 2)) with hK
  refine ⟨K, fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [intervalIntegral.integral_same]; exact neg_nonpos.2 (by positivity)
  -- the grid
  set h : ℕ → ℝ := fun n => t / (n + 1) with hh
  have hh0 : ∀ n, 0 < h n := fun n => by positivity
  have hhl : Tendsto h atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t |>.comp (tendsto_add_atTop_nat 1) |>.congr
    fun n => by simp [hh]
  have hNh : ∀ n, ((n + 1 : ℕ) : ℝ) * h n = t := fun n => by simp only [hh]; push_cast; field_simp
  set z : ℕ → ℕ → ℝ := fun n i => ∑ m ∈ Finset.range (i + 1), P ((i - m : ℕ) * h n) * (h n * x (m * h n)) with hz
  have hz0 : ∀ n i, 0 ≤ z n i := fun n i => Finset.sum_nonneg fun m _ =>
    mul_nonneg (L.P_nonneg _) (mul_nonneg (hh0 n).le (hx0 _ (by have := hh0 n; positivity)).1)
  have hzM : ∀ n i, h n ≤ 1 → z n i ≤ (T + 1) * M := fun n i hn => by
    have h1 : z n i ≤ ∑ m ∈ Finset.range (i + 1), P ((i - m : ℕ) * h n) * (h n * M) :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hx0 _ (by have := hh0 n; positivity)).2 (hh0 n).le) (L.P_nonneg _)
    have h2 := Finset.sum_range_reflect (fun m : ℕ => P (m * h n)) (i + 1)
    simp only [Nat.add_sub_cancel] at h2
    rw [← Finset.sum_mul, h2] at h1
    have h3 := mul_le_mul_of_nonneg_right (L.sum_bounds (hh0 n) (i + 1)).1 hM
    have h4 := mul_le_mul_of_nonneg_right hn hM
    linarith
  -- the bound for the sums
  have hsmall : ∀ᶠ n in atTop, h n ≤ 1 := hhl.eventually (ge_mem_nhds one_pos)
  have hsmall' : ∀ᶠ n in atTop, (t + t₁ + h n) * h n ≤ 1 := by
    have h1 : Tendsto (fun n => (t + t₁ + h n) * h n) atTop (𝓝 ((t + t₁ + 0) * 0)) := (hhl.const_add _).mul hhl
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds one_pos)
  set G : ℕ → ℕ → ℝ := fun n i => φ (z n i) * (x (i * h n) - z n i / (T + h n)) with hG
  have hlow : ∀ᶠ n in atTop, -K ≤ h n * ∑ i ∈ Finset.range (n + 1), G n i := by
    filter_upwards [hsmall, hsmall'] with n hn hn'
    have h0 := hh0 n
    have hσ : 0 < (T + h n) / h n := by positivity
    obtain ⟨β, h1, h2, h3⟩ := exists_weights (p := fun i : ℕ => P (i * h n)) (σ := (T + h n) / h n)
      (by simp [L.P_zero]) (fun i => L.P_pos (by positivity))
      (fun i k hik => L.P_anti (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast hik) h0.le))
      (fun m k hmk => by
        have := hlc (m * h n) (k * h n) (h n) (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) h0.le) h0.le
        push_cast
        rw [add_mul, add_mul, one_mul]
        exact this)
      (L.P_tendsto.comp (tendsto_natCast_atTop_atTop.atTop_mul_const h0))
      (fun k => by rw [le_div_iff₀ h0, mul_comm]; exact (L.sum_bounds h0 k).1)
    have h4 := h3 φ Φ A₁ (fun i => h n * x (i * h n)) (z n) (n + 1) hφ (fun _ => rfl) fun i _ => by
      have a1 := hzM n i hn
      have a2 := hz0 n i
      have a3 : A * z n i ≤ A₁ := mul_le_mul_of_nonneg_left a1 hA
      refine ⟨?_, ?_⟩
      · rw [abs_mul, abs_of_nonneg a2]
        exact (mul_le_mul_of_nonneg_right (hφA _) a2).trans a3
      · have b1 := hφ (z n i) 0
        have b2 := hφ 0 (z n i)
        rw [hΦ0, sub_zero, sub_zero] at b1
        rw [hΦ0, zero_sub, zero_sub] at b2
        have b3 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hφA (z n i))) a2
        have b4 := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hφA 0)) a2
        rw [abs_le]
        constructor <;> linarith
    have h5 := weights_grid L ht₁ hT₁ h0 h1 h2 (n + 1)
    rw [hNh n] at h5
    have e : ∑ i ∈ Finset.range (n + 1), φ (z n i) * (h n * x (i * h n) - z n i / ((T + h n) / h n)) =
        h n * ∑ i ∈ Finset.range (n + 1), G n i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hG]
      field_simp
    rw [e] at h4
    refine le_trans ?_ h4
    have h6 : 2 / T ^ 2 * (2 * ((t + t₁ + h n) * h n) + C / κ ^ 2) ≤ 2 / T ^ 2 * (2 + C / κ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h7 := mul_le_mul_of_nonneg_left (h5.trans h6) (show 0 ≤ 3 * A₁ by positivity)
    linarith
  -- the sums as integrals
  have hfl : ∀ n (F : ℕ → ℝ), ∫ s in 0..t, F ⌊s / h n⌋₊ = h n * ∑ i ∈ Finset.range (n + 1), F i := fun n F => by
    have := integral_floor (hh0 n) F (n + 1)
    rwa [hNh n] at this
  have hmeas : ∀ n (F : ℕ → ℝ), AEStronglyMeasurable (fun s : ℝ => F ⌊s / h n⌋₊) (volume.restrict (uIoc 0 t)) :=
    fun n F => ((measurable_from_nat (f := F)).comp
      (Nat.measurable_floor.comp (measurable_id.div_const (h n)))).aestronglyMeasurable
  have hltN : ∀ n s, s ∈ Ioo 0 t → ⌊s / h n⌋₊ < n + 1 := fun n s hs => by
    rw [Nat.floor_lt (div_nonneg hs.1.le (hh0 n).le), div_lt_iff₀ (hh0 n), hNh n]; exact hs.2
  have hzt : ∀ s ∈ Ioo 0 t, Tendsto (fun n => z n ⌊s / h n⌋₊) atTop (𝓝 (Z s)) := by
    intro s hs
    let F : ℕ → ℕ → ℝ := fun n m => if m ≤ ⌊s / h n⌋₊ then P ((⌊s / h n⌋₊ - m : ℕ) * h n) * x (m * h n) else 0
    have e1 : ∀ n, z n ⌊s / h n⌋₊ = ∫ q in 0..t, F n ⌊q / h n⌋₊ := fun n => by
      rw [hfl n (F n), Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      simp only [hz]
      refine Finset.sum_congr ?_ fun m _ => by ring
      ext m
      have := hltN n s hs
      simp only [Finset.mem_range, Finset.mem_filter]; omega
    have e2 : Z s = ∫ q in 0..t, if q < s then P (s - q) * x q else 0 := by
      rw [hZ s hs.1.le, intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le ht.le,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      by_cases h1 : q ∈ Ioo 0 s
      · simp only [indicator_of_mem h1, indicator_of_mem (show q ∈ Ioc 0 t from ⟨h1.1, (h1.2.trans hs.2).le⟩), h1.2,
          ite_true]
      · rw [indicator_of_notMem h1]
        by_cases h2 : q ∈ Ioc 0 t
        · rw [indicator_of_mem h2, ite_eq_right fun h3 => h1 ⟨h2.1, h3⟩]
        · rw [indicator_of_notMem h2]
    simp only [e1]
    rw [e2]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun n => hmeas n (F n)) (Eventually.of_forall fun n => ae_of_all _ fun q _ => ?_)
      intervalIntegrable_const ?_
    · simp only [F]
      split_ifs
      · obtain ⟨a1, a2⟩ := hx0 (⌊q / h n⌋₊ * h n) (by have := hh0 n; positivity)
        rw [Real.norm_of_nonneg (mul_nonneg (L.P_nonneg _) a1)]
        exact (mul_le_of_le_one_left a1 (L.P_le_one _)).trans a2
      · rw [norm_zero]; exact hM
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton s)] with q hqs hq
      rw [uIoc_of_le ht.le] at hq
      have hfq := floor_tendsto hh0 hhl hq.1.le
      have hfs := floor_tendsto hh0 hhl hs.1.le
      rcases lt_or_gt_of_ne (show q ≠ s from hqs) with h1 | h1
      · simp only [h1, ite_true]
        have h2 : ∀ n, ⌊q / h n⌋₊ ≤ ⌊s / h n⌋₊ := fun n =>
          Nat.floor_le_floor (div_le_div_of_nonneg_right h1.le (hh0 n).le)
        have h3 : ∀ n, F n ⌊q / h n⌋₊ = P (⌊s / h n⌋₊ * h n - ⌊q / h n⌋₊ * h n) * x (⌊q / h n⌋₊ * h n) := fun n => by
          simp only [F, h2 n, ite_true]
          rw [Nat.cast_sub (h2 n), sub_mul]
        simp only [h3]
        have h4 : ContinuousAt P (s - q) := L.P_cont.continuousAt (Ici_mem_nhds (by linarith))
        exact (h4.tendsto.comp (hfs.sub hfq)).mul ((hx.tendsto q).comp hfq)
      · simp only [not_lt.2 h1.le, ite_false]
        refine tendsto_const_nhds.congr' ?_
        have h2 := hfq.sub hfs
        filter_upwards [h2.eventually (lt_mem_nhds (show 0 < q - s by linarith))] with n hn
        have h3 : ⌊s / h n⌋₊ < ⌊q / h n⌋₊ := by
          have h4 : (⌊s / h n⌋₊ : ℝ) * h n < ⌊q / h n⌋₊ * h n := by linarith
          exact_mod_cast lt_of_mul_lt_mul_right h4 (hh0 n).le
        simp only [F, not_le.2 h3, ite_false]
  -- the limit
  have hlim : Tendsto (fun n => h n * ∑ i ∈ Finset.range (n + 1), G n i) atTop
      (𝓝 (∫ s in 0..t, φ (Z s) * (x s - Z s / T))) := by
    simp only [← hfl _ (G _)]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A * (M + (T + 1) * M / T))
      (Eventually.of_forall fun n => hmeas n (G n)) ?_ intervalIntegrable_const ?_
    · filter_upwards [hsmall] with n hn
      refine ae_of_all _ fun s _ => ?_
      simp only [hG]
      set i := ⌊s / h n⌋₊
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hφA _) ?_ (abs_nonneg _) hA
      obtain ⟨a1, a2⟩ := hx0 (i * h n) (by have := hh0 n; positivity)
      have a3 : z n i / (T + h n) ≤ (T + 1) * M / T :=
        div_le_div₀ (by positivity) (hzM n i hn) hT (by linarith [hh0 n])
      have a4 : 0 ≤ z n i / (T + h n) := div_nonneg (hz0 n i) (by linarith [hh0 n])
      rw [abs_le]
      constructor <;> linarith
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)] with s hst hs
      rw [uIoc_of_le ht.le] at hs
      have hs' : s ∈ Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
      have h1 := hzt s hs'
      have h2 : Tendsto (fun n => T + h n) atTop (𝓝 T) := by simpa using hhl.const_add T
      exact ((hφc.tendsto _).comp h1).mul (((hx.tendsto _).comp (floor_tendsto hh0 hhl hs.1.le)).sub
        (h1.div h2 hT.ne'))
  exact ge_of_tendsto hlim hlow

/-! ## The gap condition -/

variable {g j S F : ℝ → ℝ} {C' B M a : ℝ}

theorem gap_small (L : Law f P T C κ) (R : Regular P g j S F B M) (H : Decays g C' κ)
    (hlc : ∀ s t h, 0 ≤ s → s ≤ t → 0 ≤ h → P (s + h) * P t ≤ P (t + h) * P s) {ρ s₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ha : 0 ≤ a) (hs₀ : 0 < s₀) (hS : ∀ t, a ≤ t → s₀ ≤ S t) :
    Gap f P T a 0 ρ j fun x => (x - ρ) ^ 2 / (T * x) := by
  have hT := L.T_pos
  set v := virtual a 0 j with hv
  set Z := conv P v with hZd
  set r := conv f v with hr
  have hv0 : ∀ s ≤ a, v s = 0 := fun s hs => virtual_of_le hs
  have hvb : ∀ s, |v s| ≤ M := fun s => by simpa using R.v_abs (a := a) le_rfl s
  have hZb : ∀ t, a ≤ t → s₀ / 2 ≤ 1 - Z t := fun t ht => (R.v_bounds L le_rfl (by simp; linarith) (hS t ht)).1
  have hZ0 : ∀ t, 0 ≤ Z t := conv_nonneg L.P_nonneg (R.v_nonneg le_rfl)
  have hZc : Continuous Z := (conv_uc L.P_int R.v_meas hvb).continuous
  have hrc : Continuous r := (conv_uc L.f_int R.v_meas hvb).continuous
  -- the function `φ`, continued beyond the values that occur
  set φ : ℝ → ℝ := fun z => ρ / max (1 - z) (s₀ / 2) - 1 with hφ
  have hmax : ∀ z, 0 < max (1 - z) (s₀ / 2) := fun z => lt_max_of_lt_right (by positivity)
  have hφc : Continuous φ := by
    refine (continuous_const.div (by fun_prop) fun z => (hmax z).ne').sub continuous_const
  have hφm : Monotone φ := fun u w huw => sub_le_sub_right (div_le_div_of_nonneg_left hρ0.le (hmax w)
    (max_le_max (by linarith) le_rfl)) _
  have hφe : ∀ t, a ≤ t → φ (Z t) = ρ / (1 - Z t) - 1 := fun t ht => by simp only [hφ, max_eq_left (hZb t ht)]
  set A := 2 * ρ / s₀ + 1 with hA
  have hφA : ∀ u, |φ u| ≤ A := fun u => by
    have h1 : 0 ≤ ρ / max (1 - u) (s₀ / 2) := div_nonneg hρ0.le (hmax u).le
    have h2 : ρ / max (1 - u) (s₀ / 2) ≤ ρ / (s₀ / 2) :=
      div_le_div_of_nonneg_left hρ0.le (by positivity) (le_max_right _ _)
    have e : ρ / (s₀ / 2) = 2 * ρ / s₀ := by field_simp
    rw [e] at h2
    have h3 : 0 ≤ 2 * ρ / s₀ := by positivity
    simp only [hφ]
    rw [abs_le]
    constructor <;> linarith
  set Φ : ℝ → ℝ := fun u => ∫ w in 0..u, φ w with hΦ
  have hΦi : ∀ u w, IntervalIntegrable φ volume u w := fun u w => hφc.intervalIntegrable u w
  have hΦ1 : ∀ u w, Φ u - Φ w ≤ φ u * (u - w) := fun u w => by
    simp only [hΦ]
    rw [intervalIntegral.integral_interval_sub_left (hΦi _ _) (hΦi _ _)]
    rcases le_total w u with h | h
    · have := intervalIntegral.integral_mono_on h (hΦi w u) intervalIntegrable_const fun q hq => hφm hq.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have := intervalIntegral.integral_mono_on h intervalIntegrable_const (hΦi u w) fun q hq => hφm hq.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]
      linarith
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  obtain ⟨K, hK⟩ := small_shape_bound L hlc hφc hΦ1 hΦ0 hφA (M := M) (x := fun s => S (a + s) * F (a + s))
    (Z := fun s => Z (a + s)) (((R.S_uc L).continuous.comp (by fun_prop)).mul ((R.F_uc H).continuous.comp (by fun_prop)))
    (fun s hs => by rw [← R.j_eq (a + s) (by linarith)]; exact ⟨R.j_nonneg _, R.j_le _⟩) (fun t ht => by
      simp only [hZd]
      rw [conv_from L.P_neg hv0 (by linarith)]
      have := intervalIntegral.integral_comp_add_left (a := 0) (b := t) (fun s => P (a + t - s) * v s) a
      rw [add_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [uIoc_of_le ht] at hs
      rw [hv, virtual_of_lt (show a < a + s by linarith [hs.1]), R.j_eq _ (by linarith [hs.1]),
        show a + t - (a + s) = t - s by ring])
  refine ⟨K + A, fun t ht => ?_⟩
  have hK' : -K ≤ ∫ s in a..t, φ (Z s) * (v s - Z s / T) := by
    refine (hK (t - a) (by linarith)).trans (le_of_eq ?_)
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := t - a) (fun s => φ (Z s) * (v s - Z s / T)) a
    rw [add_zero, add_sub_cancel] at this
    rw [← this]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le (by linarith)] at hs
    rw [hv, virtual_of_lt (show a < a + s by linarith [hs.1]), R.j_eq _ (by linarith [hs.1])]
  have hvi : IntervalIntegrable v volume a t := intervalIntegrable_of_bounded R.v_meas ht fun s _ => hvb s
  have hd := (L.conv_deriv R.v_meas hvb hv0 ht).comp ht isOpen_univ (F := Φ) (F' := φ)
    (fun u _ => (intervalIntegral.integral_hasDerivAt_right (hΦi 0 u)
      hφc.stronglyMeasurable.stronglyMeasurableAtFilter hφc.continuousAt)) hφc.continuousOn (mapsTo_univ _ _)
  have h1 := hd.integral_eq ht
  have hZa : conv P v a = 0 := conv_before L.P_neg hv0 le_rfl
  rw [hZa, hΦ0, sub_zero] at h1
  have h2 : Φ (Z t) ≤ A := by
    have h3 := hΦ1 (Z t) 0
    rw [hΦ0, sub_zero, sub_zero] at h3
    have h4 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hφA (Z t))) (hZ0 t)
    have h5 : A * Z t ≤ A := mul_le_of_le_one_right (by positivity) (by linarith [hZb t ht])
    linarith
  have hne : ∀ s ∈ uIcc a t, 1 - Z s ≠ 0 := fun s hs => by
    rw [uIcc_of_le ht] at hs
    linarith [hZb s hs.1]
  have hSc : ContinuousOn (fun s => 1 - Z s) (uIcc a t) := (continuous_const.sub hZc).continuousOn
  have hDi : IntervalIntegrable (fun s => ((1 - Z s) - ρ) ^ 2 / (T * (1 - Z s))) volume a t :=
    ContinuousOn.intervalIntegrable (((hSc.sub continuousOn_const).pow 2).div (continuousOn_const.mul hSc)
      fun s hs => mul_ne_zero hT.ne' (hne s hs))
  have hφZ : Continuous fun s => φ (Z s) := hφc.comp hZc
  have hi1 : IntervalIntegrable (fun s => φ (Z s) * (v s - Z s / T)) volume a t :=
    (hvi.sub ((hZc.div_const T).intervalIntegrable _ _)).continuousOn_mul hφZ.continuousOn
  have hi2 : IntervalIntegrable (fun s => φ (Z s) * (v s - r s)) volume a t :=
    (hvi.sub (hrc.intervalIntegrable _ _)).continuousOn_mul hφZ.continuousOn
  have h3 : ∫ s in a..t, (((1 - Z s) - ρ) ^ 2 / (T * (1 - Z s)) + (φ (Z s) * (v s - Z s / T) - φ (Z s) * (v s - r s))) ≤
      ∫ s in a..t, ((1 - ρ) / T * Real.log ((1 - Z s) / ρ) - r s * (1 - ρ / (1 - Z s))) := by
    refine intervalIntegral.integral_mono_on ht (hDi.add (hi1.sub hi2)) ?_ fun s hs => ?_
    · exact ContinuousOn.intervalIntegrable ((continuousOn_const.mul ((hSc.div_const ρ).log fun s hs =>
        div_ne_zero (hne s hs) hρ0.ne')).sub (hrc.continuousOn.mul (continuousOn_const.sub
          (continuousOn_const.div hSc hne))))
    · rw [hφe s hs.1]
      have b0 : 0 < 1 - Z s := by linarith [hZb s hs.1]
      set x := 1 - Z s with hx
      have h4 := Real.one_sub_inv_le_log_of_pos (div_pos b0 hρ0)
      rw [inv_div] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1 - ρ) / T from div_nonneg (by linarith) hT.le)
      have e : (x - ρ) ^ 2 / (T * x) + ((ρ / x - 1) * (v s - Z s / T) - (ρ / x - 1) * (v s - r s)) =
          (1 - ρ) / T * (1 - ρ / x) - r s * (1 - ρ / x) := by
        rw [show Z s = 1 - x by rw [hx]; ring]
        field_simp
        ring
      rw [e]
      linarith
  rw [intervalIntegral.integral_add hDi (hi1.sub hi2), intervalIntegral.integral_sub hi1 hi2, h1] at h3
  change ∫ s in a..t, ((1 - Z s) - ρ) ^ 2 / (T * (1 - Z s)) ≤ _
  linarith

end SIRS.GammaProtection
