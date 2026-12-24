module

public import SIRS.FatalNetwork.FastRecovery.Tools
public import SIRS.VaccinatedNetwork.Kernel
public import SIRS.VaccinatedNetwork.Reserve

@[expose] public section

/-!
# A pair of averages

Two averages over the past with the rates `m < l` appear as `ζ = 1 + k * (Yₘ - Yₗ) / (l - m)` and
`N = (l * Yₗ - m * Yₘ) / (l - m)`. `exists_storage`: a function of `(ζ, N)` whose derivative is bounded by
`log s + ζ / s - ζ`. The inequality behind it is the kernel inequality of the network without deaths.
-/

open Real Set Filter Topology

namespace SIRS.FatalNetwork.FastRecovery

open VaccinatedNetwork.Kernel

/-- Both cases of the kernel inequality. -/
theorem kernel {β s z M w : ℝ} (hβ : 0 < β) (hw : β ≤ 1 ∧ w = 1 ∨ 1 ≤ β ∧ w = β) (hs : 0 < s) (hz : 0 < z)
    (hsM : s ≤ M) : 0 ≤ hfun (z / s) - hfun z + (1 - chiSq z) / w * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) / w - (z - 1)) ∧
      (hfun (z / s) - hfun z + (1 - chiSq z) / w * (s - M + β * z)
        + ((1 + β) / M - 1) * ((s - M + β * z) / w - (z - 1)) = 0 → s = 1 ∧ z = 1) := by
  rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · simpa only [div_one] using noVacc_small hβ h1 hs hz hsM
  · exact noVacc_large h1 hs hz hsM

/-- The numbers `β` and `w`. -/
theorem exists_numbers {k l m : ℝ} (hk : 0 < k) (hm : 0 < m) (hl : m < l) :
    ∃ β w, 0 < β ∧ 0 < w ∧ l ≤ β * k ∧ (β ≤ 1 ∧ w = 1 ∨ 1 ≤ β ∧ w = β) ∧ l + m - β * k = l * m / k / w := by
  have hl0 : 0 < l := hm.trans hl
  rcases le_total k l with h | h
  · refine ⟨l / k, l / k, by positivity, by positivity, (div_mul_cancel₀ l hk.ne').ge,
      Or.inr ⟨(one_le_div hk).2 h, rfl⟩, ?_⟩
    field_simp; ring
  · have h1 : l * m / k ≤ m := by rw [div_le_iff₀ hk]; nlinarith
    refine ⟨(l + m - l * m / k) / k, 1, div_pos (by linarith) hk, one_pos, ?_, Or.inl ⟨?_, rfl⟩, ?_⟩
    · rw [div_mul_cancel₀ _ hk.ne']; linarith
    · rw [div_le_one hk]
      have : k - (l + m - l * m / k) = (k - l) * (k - m) / k := by field_simp; ring
      have h2 : 0 ≤ (k - l) * (k - m) / k := div_nonneg (mul_nonneg (by linarith) (by linarith)) hk.le
      linarith
    · field_simp; ring

/-- **The function of a pair.** -/
theorem exists_storage {k l m μ β w : ℝ} (hk : 0 < k) (hm : 0 < m) (hl : m < l) (hμ : 0 ≤ μ) (hβ : 0 < β) (hw0 : 0 < w)
    (hw : β ≤ 1 ∧ w = 1 ∨ 1 ≤ β ∧ w = β) (hβw : l + m - β * k = l * m / k / w) :
    ∃ S : ℝ × ℝ → ℝ, ContinuousOn S {p | 0 < p.1 ∧ 0 < p.2 + β * p.1} ∧ S (1, 1) = 0 ∧
      (∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 + β * p.1 → 0 ≤ S p) ∧
      ∀ (ζ N : ℝ → ℝ) (s t : ℝ), 0 < s → 0 < ζ t → s ≤ N t + β * ζ t →
        HasDerivWithinAt ζ (-k * (s - N t) - μ * (ζ t - 1)) (Iic t) t →
        HasDerivWithinAt N ((l + m) * (s - N t) - l * m / k * (ζ t - 1) - μ * (N t - 1)) (Iic t) t →
        ∃ d, HasDerivWithinAt (fun u => S (ζ u, N u)) d (Iic t) t ∧ d ≤ log s + ζ t / s - ζ t ∧
          (d = log s + ζ t / s - ζ t → s = 1) := by
  have hl0 : 0 < l := hm.trans hl
  have hω : ∀ z, 0 < z → 0 ≤ (1 - chiSq z) / w * (z - 1) := fun z hz => by
    rcases lt_trichotomy z 1 with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [one_lt_chiSq hz h]) hw0.le) (by linarith)
    · rw [h]; simp
    · exact mul_nonneg (div_nonneg (by linarith [chiSq_lt_one h]) hw0.le) (by linarith)
  obtain ⟨Ω, hΩ, hΩ1, hΩ0⟩ := VaccinatedNetwork.exists_primitive (g := fun z => (1 - chiSq z) / w) one_pos
    ((continuousOn_const.sub continuousOn_chiSq).div_const w)
    (fun z hz h => div_neg_of_neg_of_pos (by linarith [one_lt_chiSq hz h]) hw0)
    (fun z h => div_pos (by linarith [chiSq_lt_one h]) hw0)
  have hd0 : 0 < 1 + β := by linarith
  refine ⟨fun p => 1 / k * Ω p.1 + k / (l * m) * ((1 + β) * hfun ((p.2 + β * p.1) / (1 + β))), ?_, ?_, ?_, ?_⟩
  · have c1 : ContinuousOn (fun p : ℝ × ℝ => Ω p.1) {p | 0 < p.1 ∧ 0 < p.2 + β * p.1} := fun p hp =>
      ((hΩ p.1 hp.1).continuousAt.comp continuousAt_fst).continuousWithinAt
    have c2 : ContinuousOn (fun p : ℝ × ℝ => (p.2 + β * p.1) / (1 + β)) {p | 0 < p.1 ∧ 0 < p.2 + β * p.1} :=
      Continuous.continuousOn (by fun_prop)
    have c3 : ContinuousOn (fun p : ℝ × ℝ => hfun ((p.2 + β * p.1) / (1 + β))) {p | 0 < p.1 ∧ 0 < p.2 + β * p.1} :=
      (c2.sub continuousOn_const).sub (c2.log fun p hp => (div_pos hp.2 hd0).ne')
    exact (continuousOn_const.mul c1).add (continuousOn_const.mul (continuousOn_const.mul c3))
  · have : (1 + β * 1) / (1 + β) = 1 := by rw [mul_one, div_self hd0.ne']
    simp only [hΩ1, this, hfun]; simp
  · intro p h1 h2
    have h3 : 0 ≤ Ω p.1 := by
      by_cases h4 : p.1 = 1
      · rw [h4, hΩ1]
      · exact (hΩ0 _ h1 h4).le
    have h4 := hfun_nonneg (div_pos h2 hd0)
    have : 0 < l * m := mul_pos hl0 hm
    change 0 ≤ 1 / k * Ω p.1 + k / (l * m) * ((1 + β) * hfun ((p.2 + β * p.1) / (1 + β)))
    positivity
  · intro ζ N s t hs hζ hsM dζ dN
    obtain ⟨M, hM⟩ : ∃ M, M = N t + β * ζ t := ⟨_, rfl⟩
    rw [← hM] at hsM
    have hM0 : 0 < M := hs.trans_le hsM
    have hd1 : 0 < M / (1 + β) := by positivity
    have dM := (dN.add (dζ.const_mul β)).div_const (1 + β)
    have dh := (dM.sub_const 1).sub (dM.log (by
      change (N t + β * ζ t) / (1 + β) ≠ 0
      rw [← hM]; exact hd1.ne'))
    have d1 := (((hΩ _ hζ).comp_hasDerivWithinAt_of_eq t dζ rfl).const_mul (1 / k)).add
      ((dh.const_mul (1 + β)).const_mul (k / (l * m)))
    have hker := kernel hβ hw hs hζ hsM
    have hN : N t = M - β * ζ t := by linarith
    have e1 : hfun (ζ t / s) - hfun (ζ t) = log s + ζ t / s - ζ t := by
      unfold hfun; rw [log_div hζ.ne' hs.ne']; ring
    have h5 : 0 ≤ μ / k * ((1 - chiSq (ζ t)) / w * (ζ t - 1)) := mul_nonneg (by positivity) (hω _ hζ)
    have h6 : 0 ≤ k / (l * m) * μ * ((M - (1 + β)) ^ 2 / M) := by
      have : 0 < l * m := mul_pos hl0 hm
      positivity
    rw [e1] at hker
    obtain ⟨V, hV⟩ : ∃ V, V = (1 - chiSq (ζ t)) / w := ⟨_, rfl⟩
    rw [← hV] at hker h5
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = log s + ζ t / s - ζ t := ⟨_, rfl⟩
    rw [← hQ] at hker ⊢
    -- the derivative
    have key : 1 / k * (V * (-k * (s - N t) - μ * (ζ t - 1))) + k / (l * m) * ((1 + β)
        * (((l + m) * (s - N t) - l * m / k * (ζ t - 1) - μ * (N t - 1) + β * (-k * (s - N t) - μ * (ζ t - 1))) / (1 + β)
          - ((l + m) * (s - N t) - l * m / k * (ζ t - 1) - μ * (N t - 1) + β * (-k * (s - N t) - μ * (ζ t - 1))) / (1 + β)
            / (M / (1 + β))))
        = -(V * (s - M + β * ζ t) + ((1 + β) / M - 1) * ((s - M + β * ζ t) / w - (ζ t - 1)))
          - μ / k * (V * (ζ t - 1)) - k / (l * m) * μ * ((M - (1 + β)) ^ 2 / M) := by
      have e2 : (l + m) * (s - N t) - l * m / k * (ζ t - 1) - μ * (N t - 1) + β * (-k * (s - N t) - μ * (ζ t - 1))
          = l * m / k * ((s - M + β * ζ t) / w - (ζ t - 1)) - μ * (M - (1 + β)) := by
        rw [hN]
        linear_combination (s - M + β * ζ t) * hβw
      rw [e2, hN]
      field_simp
      ring
    refine ⟨_, d1.congr_deriv (g' := _) (Eq.trans ?_ key), ?_, fun h7 => ?_⟩
    · simp only [Pi.add_apply, ← hM, ← hV]
    · linarith [hker.1]
    · exact (hker.2 (by linarith [hker.1])).1

end SIRS.FatalNetwork.FastRecovery
