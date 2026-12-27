module

public import SIRS.FixedProtection.Statement
public import SIRS.FixedProtection.WaveFacts

@[expose] public section

/-!
# Permanent waves with a fixed time of protection

`wavesExist` and `waveInNumbers` prove the statements of the same name in `Statement.lean`. If `U` satisfies the equation of
the wave with period `p`, then `S t = U t / R`, `F t = U (t - 1)` is a wave with `R = n * total U p` and `r = n * p - 1`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.FixedProtection

/-- A function that is periodic from time `0` on and takes two different values has no limit. -/
theorem no_limit {f : ℝ → ℝ} {p t₁ t₂ : ℝ} (hp : 0 < p) (hf : ∀ t, 0 ≤ t → f (t + p) = f t) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (hne : f t₁ ≠ f t₂) : ¬ ∃ s, Tendsto f atTop (𝓝 s) := by
  rintro ⟨s, hs⟩
  have key : ∀ t, 0 ≤ t → f t = s := fun t ht => by
    have h : ∀ k : ℕ, f (t + k * p) = f t := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih, ← hf (t + k * p) (by positivity)]
        congr 1
        push_cast
        ring
    have h3 : Tendsto (fun k : ℕ => t + k * p) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (h k).symm) (hs.comp h3)
  exact hne ((key _ h₁).trans (key _ h₂).symm)

/-- What the infections `h` in the last time `ℓ` contribute, split at time `0`. -/
theorem window {h J₀ : ℝ → ℝ} (hc : Continuous h) {ℓ r k t : ℝ} (hℓ : ℓ ≤ r) (ht : 0 ≤ t)
    (hJ : ∀ u, -r < u → u < 0 → J₀ u = h u) :
    (∫ u in Iio 0, (if t - u < ℓ then k else 0) * J₀ u) + ∫ s in 0..t, (if t - s < ℓ then k else 0) * h s =
      k * ∫ s in Ioc (t - ℓ) t, h s := by
  set f : ℝ → ℝ := (Ioi (t - ℓ)).indicator fun s => k * h s with hf
  have e1 : ∫ u in Iio 0, (if t - u < ℓ then k else 0) * J₀ u = ∫ u in Iic 0, f u := by
    rw [integral_Iic_eq_integral_Iio]
    refine setIntegral_congr_fun measurableSet_Iio fun u hu => ?_
    simp only [hf]
    by_cases h1 : t - u < ℓ
    · rw [ite_eq_left h1, indicator_of_mem (show u ∈ Ioi (t - ℓ) from by simp only [mem_Ioi]; linarith),
        hJ u (by linarith) hu]
    · rw [ite_eq_right h1, indicator_of_notMem (show u ∉ Ioi (t - ℓ) from by simp only [mem_Ioi]; linarith), zero_mul]
  have e2 : ∫ s in 0..t, (if t - s < ℓ then k else 0) * h s = ∫ s in 0..t, f s := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hf]
    by_cases h1 : t - u < ℓ
    · rw [ite_eq_left h1, indicator_of_mem (show u ∈ Ioi (t - ℓ) from by simp only [mem_Ioi]; linarith)]
    · rw [ite_eq_right h1, indicator_of_notMem (show u ∉ Ioi (t - ℓ) from by simp only [mem_Ioi]; linarith), zero_mul]
  have hi : IntegrableOn f (Iic t) := by
    rw [hf, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Iic]
    exact (hc.const_mul k).integrableOn_Ioc
  rw [e1, e2, ← intervalIntegral.integral_Iic_sub_Iic (hi.mono_set (Iic_subset_Iic.2 ht)) hi, add_sub_cancel, hf,
    setIntegral_indicator measurableSet_Ioi, Iic_inter_Ioi, integral_const_mul]

variable {U : ℝ → ℝ} {p : ℝ}

/-- The infections before time `0`: those of the wave during the last time `r`. -/
noncomputable def wavePast (U : ℝ → ℝ) (R r : ℝ) : ℝ → ℝ := (Ioo (-r) 0).indicator fun u => U u * U (u - 1) / R

/-- Every solution of the equation of the wave gives a wave. -/
theorem WaveEq.isWave (H : WaveEq U p) {n : ℕ} (hn : 1 ≤ n) {q t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (hq : q * U t₂ ≤ U t₁) (hne : U t₁ ≠ U t₂) :
    IsWave (n * p - 1) (n * total U p) p q (wavePast U (n * total U p) (n * p - 1)) (fun t => U t / (n * total U p))
      fun t => U (t - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR1 := H.one_lt_total hn
  have hlt := H.lt_total hn
  have hlast := H.last_periods n
  have hp : 0 < p := by linarith [H.two_lt]
  have hr : 1 ≤ n * p - 1 := by nlinarith [H.two_lt]
  set R := n * total U p with hR
  set r := n * p - 1 with hrd
  have hR0 : 0 < R := by linarith
  have hc : Continuous fun u => U u * U (u - 1) / R := H.prod_continuous.div_const R
  have hJ : ∀ u, -r < u → u < 0 → wavePast U R r u = U u * U (u - 1) / R := fun u h1 h2 =>
    indicator_of_mem (show u ∈ Ioo (-r) 0 from ⟨h1, h2⟩) _
  have hJF : ∀ s, U s / R * U (s - 1) = U s * U (s - 1) / R := fun s => by ring
  have hioc : ∀ ℓ t, 0 ≤ ℓ → ∫ s in Ioc (t - ℓ) t, U s * U (s - 1) / R = (∫ s in t - ℓ..t, U s * U (s - 1)) / R :=
    fun ℓ t hℓ => by rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_div]
  have hprot : ∀ t, 0 ≤ t → (∫ u in Iio 0, fixedTime r (t - u) * wavePast U R r u) +
      ∫ s in 0..t, fixedTime r (t - s) * (U s / R * U (s - 1)) = 1 - U t / R := fun t ht => by
    simp only [hJF, fixedTime]
    rw [window hc le_rfl ht hJ, hioc r t (by linarith), hlast]
    field_simp
  have hbound : ∀ t, U t ≤ R := fun t => (hlt t).le
  have ht0 : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ x + 1 := fun h => by linarith
  exact {
    past := {
      measurable := hc.measurable.indicator measurableSet_Ioo
      nonneg := fun u _ => indicator_nonneg (fun u _ => (div_pos (H.prod_pos u) hR0).le) u
      bounded := ⟨R, fun u _ => by
        refine indicator_le' (fun u _ => ?_) (fun u _ => hR0.le) u
        rw [div_le_iff₀ hR0]
        exact mul_le_mul (hbound _) (hbound _) (H.pos _).le hR0.le⟩
      protected_le_one := by
        have h := hprot 0 le_rfl
        rw [intervalIntegral.integral_same, add_zero] at h
        simp only [zero_sub] at h
        rw [h]
        linarith [div_pos (H.pos 0) hR0] }
    past_eq_zero := fun u hu => indicator_of_notMem (fun h : u ∈ Ioo (-r) 0 => not_lt.2 hu h.1) _
    course := {
      S_continuous := (H.cont.div_const R).continuousOn
      F_measurable := (H.cont.comp (continuous_id.sub continuous_const)).measurable
      F_bounded := fun T => ⟨R, fun t _ => by rw [abs_of_pos (H.pos _)]; exact hbound _⟩
      S_eq := fun t ht => by linarith [hprot t ht]
      F_eq := fun t ht => by
        simp only [hJF, oneUnit]
        rw [window hc hr ht hJ, hioc 1 t zero_le_one, H.last_unit]
        field_simp }
    S_pos := fun t _ => div_pos (H.pos t) hR0
    S_lt_one := fun t _ => (div_lt_one hR0).2 (hlt t)
    F_pos := fun t _ => H.pos _
    period_pos := hp
    S_periodic := fun t _ => by simp only [H.periodic]
    F_periodic := fun t _ => by simp only [show t + p - 1 = t - 1 + p by ring, H.periodic]
    past_fits := fun u hu k _ => by
      have h1 : U (u + k * p) = U u := Function.Periodic.nat_mul H.periodic k u
      have h2 : U (u + k * p - 1) = U (u - 1) := by
        rw [show u + k * p - 1 = u - 1 + k * p by ring]
        exact Function.Periodic.nat_mul H.periodic k (u - 1)
      rw [hJ u hu.1 hu.2, h1, h2, hJF]
    S_swing := ⟨t₁, h₁, t₂, h₂, by rw [← mul_div_assoc]; gcongr⟩
    F_swing := ⟨t₁ + 1, ht0 h₁, t₂ + 1, ht0 h₂, by simpa using hq⟩
    S_no_limit := no_limit hp (fun t _ => by simp only [H.periodic]) h₁ h₂ fun h => hne ((div_left_inj₀ hR0.ne').1 h)
    F_no_limit := no_limit hp (fun t _ => by simp only [show t + p - 1 = t - 1 + p by ring, H.periodic])
      (ht0 h₁) (ht0 h₂) (by simpa using hne) }

/-- **Permanent waves**, with arbitrarily large swings and arbitrarily long protection. -/
theorem wavesExist : WavesExist := by
  intro n hn q
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨m, hm, φ, h2, h3, h4, h5⟩ := exists_large_swing (max q 2)
  have H := profile_waveEq hm.1.le hm.2 h2 h3 h4
  have hp := H.two_lt
  have hU := H.pos (period m φ / 2)
  have hq := (mul_le_mul_of_nonneg_right (le_max_left q 2) hU.le).trans h5
  have hne := (mul_le_mul_of_nonneg_right (le_max_right q 2) hU.le).trans h5
  obtain ⟨J₀, S, F, h⟩ : ∃ J₀ S F : ℝ → ℝ, IsWave (n * period m φ - 1) (n * total (profile m φ) (period m φ))
      (period m φ) q J₀ S F :=
    ⟨_, _, _, H.isWave hn (by norm_num) (by linarith) hq (by linarith : profile m φ (period m φ / 2) < _).ne'⟩
  have e : (n * period m φ - 1 + 1) / n = period m φ := by field_simp; ring
  refine ⟨n * period m φ - 1, ?_, _, H.one_lt_total hn, J₀, S, F, by rwa [e]⟩
  change _ < _
  nlinarith

/-- **A wave in numbers.** -/
theorem waveInNumbers : WaveInNumbers := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, h4, ⟨p1, p2⟩, hR, h5⟩ := numbers
  have h2 : 0 < Real.pi / 3 := by positivity
  have h3 : Real.pi / 3 < Real.pi / 2 := by linarith
  have H := profile_waveEq hm.1.le hm.2 h2 h3 h4
  have hU := H.pos (period m (Real.pi / 3) / 2)
  rw [← profile_total hm.1.le hm.2 h2 h3] at hR
  obtain ⟨J₀, S, F, h⟩ : ∃ J₀ S F : ℝ → ℝ, IsWave ((1 : ℕ) * period m (Real.pi / 3) - 1)
      ((1 : ℕ) * total (profile m (Real.pi / 3)) (period m (Real.pi / 3))) (period m (Real.pi / 3)) 1.5 J₀ S F :=
    ⟨_, _, _, H.isWave le_rfl (by norm_num) (by linarith) h5
      (by linarith : profile m (Real.pi / 3) (period m (Real.pi / 3) / 2) < _).ne'⟩
  rw [Nat.cast_one, one_mul, one_mul] at h
  exact ⟨period m (Real.pi / 3) - 1, ⟨by linarith, by linarith⟩, _, hR, J₀, S, F, by rwa [sub_add_cancel]⟩

end SIRS.FixedProtection
