module

public import SIRS.MixedProtection.Kernel
public import SIRS.GammaProtection.Bridge

@[expose] public section

/-!
# The mixed protection as a `Law`

`Params.law`: the probability of being still protected is a `GammaProtection.Law` with the mean `duration`, so the results on courses in
`SIRS/GammaProtection` apply. Also the statements about the mean times and about the condition.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.MixedProtection

open SIRS.AgeStructure SIRS.InfectionAge SIRS.GammaProtection

namespace Params

variable {n : ℕ} (P : Params n)

/-- The probability of being still protected, as a sum of the two kernels. -/
noncomputable def still (u : ℝ) : ℝ := expo (P.c + P.m) u + ∑ i, P.c * P.w i * later (P.c + P.m) (P.γ i + P.m) u

/-- The density of the time of protection. -/
noncomputable def dens (u : ℝ) : ℝ :=
  (P.c + P.m) * expo (P.c + P.m) u +
    ∑ i, P.c * P.w i * ((P.γ i + P.m) * later (P.c + P.m) (P.γ i + P.m) u - expo (P.c + P.m) u)

variable {P}

theorem laterProtected_eq (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
    P.laterProtected i a = P.c * later (P.c + P.m) (P.γ i + P.m) a := by
  rw [laterProtected, later_eq ha, laterFun, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [show -((P.c + P.m) * s) = -P.m * s + -P.c * s by ring, show -((P.γ i + P.m) * (a - s)) = -P.m * (a - s) + -P.γ i * (a - s) by ring,
    Real.exp_add, Real.exp_add, show -P.m * a = -P.m * s + -P.m * (a - s) by ring, Real.exp_add]
  ring

theorem groupProtected_eq (i : Fin n) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-P.m * a) * P.groupProtected i a = expo (P.c + P.m) a + P.c * later (P.c + P.m) (P.γ i + P.m) a := by
  rw [← laterProtected_eq i ha, laterProtected, groupProtected, expo_eq ha, mul_add, ← Real.exp_add]
  congr 2; ring

theorem still_eq {a : ℝ} (ha : 0 ≤ a) : P.stillProtected a = P.still a := by
  have h1 : ∑ i, P.c * P.w i * later (P.c + P.m) (P.γ i + P.m) a =
      ∑ i, P.w i * (Real.exp (-P.m * a) * P.groupProtected i a) - (∑ i, P.w i) * expo (P.c + P.m) a := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [groupProtected_eq i ha]; ring
  have h2 : expo (P.c + P.m) a = Real.exp (-P.m * a) * Real.exp (-P.c * a) := by rw [expo_eq ha, ← Real.exp_add]; congr 1; ring
  rw [still, h1, h2, stillProtected, mul_add, Finset.mul_sum]
  have h3 : ∑ i, Real.exp (-P.m * a) * (P.w i * P.groupProtected i a) = ∑ i, P.w i * (Real.exp (-P.m * a) * P.groupProtected i a) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h3]; ring

theorem still_neg {u : ℝ} (hu : u < 0) : P.still u = 0 := by simp [still, expo_neg hu, later_neg hu]

theorem cut_still : cut P.stillProtected = P.still := by
  funext u
  rcases le_or_gt 0 u with hu | hu
  · rw [cut_eq hu, still_eq hu]
  · rw [cut_neg hu, still_neg hu]

namespace Valid

theorem rate_pos (h : P.Valid) : 0 < P.c + P.m := by linarith [h.c_pos, h.m_nonneg]

/-- A rate at which everything decays. -/
theorem exists_rate (h : P.Valid) : ∃ l > 0, 2 * l ≤ P.c + P.m ∧ ∀ i, 2 * l ≤ P.γ i + P.m := by
  have hk := h.rate_pos
  rcases isEmpty_or_nonempty (Fin n) with he | he
  · exact ⟨(P.c + P.m) / 2, by positivity, by linarith, fun i => he.elim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => P.γ i + P.m
    have h0 := h.ends i₀
    exact ⟨min (P.c + P.m) (P.γ i₀ + P.m) / 2, by positivity, by linarith [min_le_left (P.c + P.m) (P.γ i₀ + P.m)],
      fun i => by linarith [min_le_right (P.c + P.m) (P.γ i₀ + P.m), hi₀ i]⟩

theorem cw_nonneg (h : P.Valid) (i : Fin n) : 0 ≤ P.c * P.w i := mul_nonneg h.c_pos.le (h.w_nonneg i)

theorem later_int (h : P.Valid) (i : Fin n) : Integrable (later (P.c + P.m) (P.γ i + P.m)) :=
  (later_ker h.rate_pos (h.ends i)).K_int

theorem ker (h : P.Valid) : Ker P.still P.dens 1 := by
  have hE := expo_ker h.rate_pos
  have hL := fun i => later_ker h.rate_pos (h.ends i)
  refine ⟨fun u hu => still_neg hu, fun u hu => ?_, fun u hu => ?_, ?_, ?_, ?_⟩
  · rw [show P.dens = fun u => (P.c + P.m) * expo (P.c + P.m) u + ∑ i, P.c * P.w i *
      ((P.γ i + P.m) * later (P.c + P.m) (P.γ i + P.m) u - expo (P.c + P.m) u) from rfl,
      intervalIntegral.integral_add hE.k_int.intervalIntegrable
        (integrable_finsetSum _ fun i _ => (hL i).k_int.const_mul _).intervalIntegrable,
      intervalIntegral.integral_finsetSum fun i _ => ((hL i).k_int.const_mul _).intervalIntegrable, still, hE.K_eq u hu]
    simp only [intervalIntegral.integral_const_mul, (hL _).K_eq u hu]
    rw [show (1 : ℝ) - (P.c + P.m) * ∫ v in 0..u, expo (P.c + P.m) v = 1 - (P.c + P.m) * ∫ v in 0..u, expo (P.c + P.m) v from rfl,
      ← sub_sub, sub_eq_add_neg (1 - _), ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp [dens, expo_neg hu, later_neg hu]
  · exact hE.k_meas.add (Finset.measurable_fun_sum _ fun i _ => (hL i).k_meas.const_mul _)
  · exact hE.k_int.add (integrable_finsetSum _ fun i _ => (hL i).k_int.const_mul _)
  · exact hE.K_int.add (integrable_finsetSum _ fun i _ => (hL i).K_int.const_mul _)

/-- The density, written with coefficients that are not negative. -/
theorem dens_eq (P : Params n) (u : ℝ) : P.dens u = (P.m + P.c * (1 - ∑ i, P.w i)) * expo (P.c + P.m) u +
    ∑ i, P.c * P.w i * (P.γ i + P.m) * later (P.c + P.m) (P.γ i + P.m) u := by
  have h1 : ∑ i, P.c * P.w i * ((P.γ i + P.m) * later (P.c + P.m) (P.γ i + P.m) u - expo (P.c + P.m) u) =
      ∑ i, P.c * P.w i * (P.γ i + P.m) * later (P.c + P.m) (P.γ i + P.m) u - P.c * (∑ i, P.w i) * expo (P.c + P.m) u := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [dens, h1]; ring

theorem law (h : P.Valid) : ∃ C l, Law P.dens P.still P.duration C l := by
  obtain ⟨l, hl, h1, h2⟩ := h.exists_rate
  have K := h.ker
  have DE := expo_decays (κ := P.c + P.m) hl (by linarith)
  have DL := fun i => later_decays hl h1 (h2 i)
  have h0 : 0 ≤ P.m + P.c * (1 - ∑ i, P.w i) := add_nonneg h.m_nonneg (mul_nonneg h.c_pos.le (sub_nonneg.2 h.w_sum))
  have hcoef : ∀ i, 0 ≤ P.c * P.w i * (P.γ i + P.m) := fun i => mul_nonneg (h.cw_nonneg i) (h.ends i).le
  refine ⟨1 + ∑ i, P.c * P.w i * (1 / l), l, ?_, K.k_neg, K.k_int, ?_, ?_, K.K_neg, K.K_eq, ?_, ?_, hl, ?_⟩
  · intro u
    rw [dens_eq]
    exact add_nonneg (mul_nonneg h0 (DE.nonneg u)) (Finset.sum_nonneg fun i _ => mul_nonneg (hcoef i) ((DL i).nonneg u))
  · have hc : Continuous fun u => (P.c + P.m) * Real.exp (-((P.c + P.m) * u)) + ∑ i, P.c * P.w i *
        ((P.γ i + P.m) * laterFun (P.c + P.m) (P.γ i + P.m) u - Real.exp (-((P.c + P.m) * u))) := by
      refine (by fun_prop : Continuous fun u => (P.c + P.m) * Real.exp (-((P.c + P.m) * u))).add
        (continuous_finsetSum _ fun i _ => ?_)
      have := laterFun_cont (P.c + P.m) (P.γ i + P.m)
      fun_prop
    refine hc.continuousOn.congr fun u hu => ?_
    have hu' : 0 ≤ u := le_of_lt hu
    simp only [dens, expo_eq hu', later_eq hu']
  · intro u hu
    rw [dens_eq]
    have hp : 0 < expo (P.c + P.m) u := by rw [expo_eq hu.le]; positivity
    have hs : ∀ i ∈ Finset.univ, 0 ≤ P.c * P.w i * (P.γ i + P.m) * later (P.c + P.m) (P.γ i + P.m) u :=
      fun i _ => mul_nonneg (hcoef i) ((DL i).nonneg u)
    rcases h0.eq_or_lt with h3 | h3
    · rw [← h3, zero_mul, zero_add]
      refine Finset.sum_pos' hs ?_
      by_contra! hno
      have h4 : ∀ i, P.w i = 0 := fun i => by
        refine le_antisymm (not_lt.1 fun hw => ?_) (h.w_nonneg i)
        have h5 : 0 < later (P.c + P.m) (P.γ i + P.m) u := by rw [later_eq hu.le]; exact laterFun_pos _ _ hu
        exact absurd (mul_pos (mul_pos (mul_pos h.c_pos hw) (h.ends i)) h5) (not_lt.2 (hno i (Finset.mem_univ i)))
      simp only [h4, Finset.sum_const_zero, sub_zero, mul_one] at h3
      linarith [h.c_pos, h.m_nonneg]
    · exact add_pos_of_pos_of_nonneg (mul_pos h3 hp) (Finset.sum_nonneg hs)
  · intro u
    exact add_nonneg (DE.nonneg u) (Finset.sum_nonneg fun i _ => mul_nonneg (h.cw_nonneg i) ((DL i).nonneg u))
  · intro u hu
    rw [add_mul, Finset.sum_mul]
    refine add_le_add (DE.le_exp u hu) (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_assoc (P.c * P.w i)]
    exact mul_le_mul_of_nonneg_left ((DL i).le_exp u hu) (h.cw_nonneg i)
  · rw [show P.still = fun u => expo (P.c + P.m) u + ∑ i, P.c * P.w i * later (P.c + P.m) (P.γ i + P.m) u from rfl,
      integral_add DE.integrable (integrable_finsetSum _ fun i _ => (DL i).integrable.const_mul _),
      integral_finsetSum _ fun i _ => (DL i).integrable.const_mul _, duration, expo_integral h.rate_pos]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, later_integral h.rate_pos (h.ends i)]
    have := h.rate_pos.ne'
    have := (h.ends i).ne'
    field_simp

end Valid

end Params

/-! ## The mean times and the condition -/

theorem meanDurations : MeanDurations := by
  intro n P h
  obtain ⟨C, l, L⟩ := h.law
  have hio : ∀ {q : ℝ → ℝ}, (∀ u < 0, q u = 0) → ∫ u in Ioi 0, q u = ∫ u, q u := fun {q} hq => by
    rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, hq u (not_le.1 hu)]
  refine ⟨L.P_int.integrableOn.congr_fun (fun u hu => (Params.still_eq (le_of_lt hu)).symm) measurableSet_Ioi, ?_, ?_, ?_,
    fun i => ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => Params.still_eq (P := P) (le_of_lt hu), hio L.P_neg, L.P_integral]
  · rw [Params.still_eq le_rfl, L.P_zero]
  · intro a ha b hb hab
    rw [Params.still_eq ha, Params.still_eq hb]
    exact L.P_anti ha hab
  · rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => Params.groupProtected_eq (P := P) i (le_of_lt hu),
      hio (q := fun u => expo (P.c + P.m) u + P.c * later (P.c + P.m) (P.γ i + P.m) u)
        (fun u hu => by simp [expo_neg hu, later_neg hu]),
      integral_add (expo_ker h.rate_pos).K_int ((h.later_int i).const_mul _), integral_const_mul, expo_integral h.rate_pos,
      later_integral h.rate_pos (h.ends i)]
    have := h.rate_pos.ne'
    have := (h.ends i).ne'
    field_simp
  · simp only [Params.duration, Params.groupDuration, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring

end SIRS.MixedProtection
