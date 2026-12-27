module

public import SIRS.FixedProtection.Numbers

@[expose] public section

/-!
# Consequences of the equation of the wave

`WaveEq U p`: `U` is continuous, positive, has period `p > 2`, and `U t = ∫ s in t..t + 1, U s * U (s - 1)` for all `t`. The
integrals of `U s * U (s - 1)` over the last unit of time and over `n` periods without one unit of time are computed from this.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.FixedProtection

/-- The equation of the wave. -/
structure WaveEq (U : ℝ → ℝ) (p : ℝ) : Prop where
  cont : Continuous U
  pos : ∀ t, 0 < U t
  two_lt : 2 < p
  periodic : ∀ t, U (t + p) = U t
  eq : ∀ t, U t = ∫ s in t..t + 1, U s * U (s - 1)

/-- The integral of `U s * U (s - 1)` over one period. -/
noncomputable def total (U : ℝ → ℝ) (p : ℝ) : ℝ := ∫ s in 0..p, U s * U (s - 1)

namespace WaveEq

variable {U : ℝ → ℝ} {p : ℝ}

theorem prod_continuous (H : WaveEq U p) : Continuous fun s => U s * U (s - 1) :=
  H.cont.mul (H.cont.comp (continuous_id.sub continuous_const))

theorem prod_pos (H : WaveEq U p) (s : ℝ) : 0 < U s * U (s - 1) := mul_pos (H.pos _) (H.pos _)

theorem prod_periodic (H : WaveEq U p) : Function.Periodic (fun s => U s * U (s - 1)) p := fun s => by
  simp only [H.periodic, show s + p - 1 = s - 1 + p by ring]

theorem last_unit (H : WaveEq U p) (t : ℝ) : ∫ s in t - 1..t, U s * U (s - 1) = U (t - 1) := by
  rw [H.eq (t - 1), sub_add_cancel]

theorem periods (H : WaveEq U p) (n : ℕ) (t : ℝ) : ∫ s in t..t + n * p, U s * U (s - 1) = n * total U p := by
  have h := H.prod_periodic.intervalIntegral_add_zsmul_eq n t
    fun a b => H.prod_continuous.intervalIntegrable a b
  rw [H.prod_periodic.intervalIntegral_add_eq t 0, zero_add] at h
  simpa [total, zsmul_eq_mul] using h

theorem last_periods (H : WaveEq U p) (n : ℕ) (t : ℝ) :
    ∫ s in t - (n * p - 1)..t, U s * U (s - 1) = n * total U p - U t := by
  have hi := fun a b => H.prod_continuous.intervalIntegrable (μ := volume) a b
  have h1 := H.periods n (t - (n * p - 1))
  rw [show t - (n * p - 1) + n * p = t + 1 by ring] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (t - (n * p - 1)) t) (hi t (t + 1))
  rw [← H.eq t] at h2
  linarith

theorem lt_total (H : WaveEq U p) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : U t < n * total U p := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : t - (n * p - 1) < t := by nlinarith [H.two_lt]
  have h := intervalIntegral.intervalIntegral_pos_of_pos (H.prod_continuous.intervalIntegrable (μ := volume) _ _)
    H.prod_pos hr
  rw [H.last_periods] at h
  linarith

/-- The basic reproduction number of the wave is larger than one. -/
theorem one_lt_total (H : WaveEq U p) {n : ℕ} (hn : 1 ≤ n) : 1 < n * total U p := by
  have hp : 0 < p := by linarith [H.two_lt]
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hp.le) H.cont.continuousOn (s := Icc 0 p)
  have hmax : ∀ t, U t ≤ U t₀ := fun t => by
    obtain ⟨s, hs, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := U) H.periodic hp t
    rw [e]
    exact ht₀ ⟨hs.1, hs.2.le⟩
  have h1 : U t₀ ≤ U t₀ * U t₀ := by
    have h2 : ∫ s in t₀..t₀ + 1, U s * U (s - 1) ≤ ∫ _ in t₀..t₀ + 1, U t₀ * U t₀ :=
      intervalIntegral.integral_mono_on (by linarith) (H.prod_continuous.intervalIntegrable _ _) (by simp)
        fun s _ => mul_le_mul (hmax _) (hmax _) (H.pos _).le (H.pos _).le
    rw [← H.eq t₀] at h2
    simpa using h2
  exact (le_of_mul_le_mul_left (by linarith) (H.pos t₀) : 1 ≤ U t₀).trans_lt (H.lt_total hn t₀)

end WaveEq

variable {m φ : ℝ}

/-- The profile satisfies the equation of the wave if `gap m φ = 0`. -/
theorem profile_waveEq (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (hg : gap m φ = 0) :
    WaveEq (profile m φ) (period m φ) where
  cont := profile_continuous h0 h1 hφ hφ'
  pos := profile_pos h0 h1 hφ hφ'
  two_lt := two_lt_period h0 h1 hφ hφ'
  periodic := profile_period h0 h1 hφ hφ'
  eq t := by linarith [profile_integral h0 h1 hφ hφ' t]

theorem excess_pi (h0 : 0 ≤ m) (h1 : m < 1) : excess m Real.pi = 2 * excess m (Real.pi / 2) := by
  have hc := inv_root_continuous h0 h1
  have hi : ∀ a b, IntervalIntegrable (fun θ => m * Real.sin θ ^ 2 * (root m θ)⁻¹) volume a b := fun a b =>
    Continuous.intervalIntegrable (by fun_prop) a b
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
    (fun θ => m * Real.sin θ ^ 2 * (root m θ)⁻¹) Real.pi
  simp only [root, Real.sin_pi_sub, sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 2)) (hi (Real.pi / 2) Real.pi)
  unfold excess
  unfold root at h2 ⊢
  linarith

theorem profile_total (h0 : 0 ≤ m) (h1 : m < 1) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) :
    total (profile m φ) (period m φ) = period m φ * level m φ ^ 2 - 2 * time m φ * excess m (Real.pi / 2) := by
  have hb := (shape_pos h0 h1 hφ hφ').2.2
  have hU := profile_continuous h0 h1 hφ hφ'
  have hper : Function.Periodic (fun s => profile m φ s * profile m φ (s - 1)) (period m φ) := fun s => by
    simp only [profile_period h0 h1 hφ hφ', show s + period m φ - 1 = s - 1 + period m φ by ring]
  have h := hper.intervalIntegral_add_eq 0 (1 / 2)
  rw [zero_add] at h
  rw [total, h]
  have h4 : ∀ s, profile m φ s * profile m φ (s - 1) =
      level m φ ^ 2 - time m φ * (time m φ * (m * sn m (time m φ * s - time m φ * (1 / 2)) ^ 2)) := fun s => by
    rw [profile_mul h0 h1 hφ hφ', mul_sub]
    ring
  simp only [h4]
  have hcs : Continuous fun s => time m φ * (m * sn m (time m φ * s - time m φ * (1 / 2)) ^ 2) := by
    have := sn_continuous h0 h1
    fun_prop
  have e : time m φ * (1 / 2 + period m φ) - time m φ * (1 / 2) = time m Real.pi := by
    rw [time_pi h0 h1, period]; field_simp; ring
  rw [intervalIntegral.integral_sub (by simp) ((hcs.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (fun u => m * sn m u ^ 2) hb.ne', sub_self, e, integral_sn_sq h0 h1,
    excess_pi h0 h1]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

end SIRS.FixedProtection
