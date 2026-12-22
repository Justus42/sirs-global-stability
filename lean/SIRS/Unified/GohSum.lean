module

public import SIRS.Demography.Fractions

@[expose] public section

/-!
# Convergence from a strictly decreasing sum of functions `G r = r - r* - r* * log (r / r*)`

The function is `∑ k, w k * G (q k s)` with finitely many linear functions `q k` of the state `s` and
weights `w k > 0`. As `SIRS/Demography/Fractions.lean`, but the states need not be bounded.

* `GohSum.tendsto`: if it strictly decreases except at `e`, solutions converge to `e`;
* `GohSum.stableIn`: and `e` is stable.
-/

open Set Filter Topology

namespace SIRS.Unified

/-- `G r = r - r* - r* * log (r / r*)` bounds `r` from above. -/
theorem goh_upper {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    r ≤ 2 * (r - a - a * Real.log (r / a) + a) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hr ha) two_pos)
  rw [Real.log_div (div_pos hr ha).ne' two_ne_zero] at h1
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := 2) two_pos]
  have h3 := mul_le_mul_of_nonneg_left (by linarith : Real.log (r / a) ≤ r / a / 2) ha.le
  have h4 : a * (r / a / 2) = r / 2 := by field_simp
  linarith

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

namespace GohSum

variable (q : κ → E →L[ℝ] ℝ) (w : κ → ℝ) (e : E)

/-- `∑ k, w k * G (q k s)`, where `r* = q k e`. -/
noncomputable def V (s : E) : ℝ :=
  ∑ k, w k * (q k s - q k e - q k e * Real.log (q k s / q k e))

/-- The derivative of `V` along the model `s' = F s`. -/
noncomputable def Vdot (F : E → E) (s : E) : ℝ :=
  ∑ k, w k * ((1 - q k e / q k s) * q k (F s))

variable {q w e} {F : E → E} {u : ℝ → E} {Adm : Set E}

theorem hasDerivWithinAt_V (hu : Solves F u) (he : ∀ k, 0 < q k e) {t : ℝ} (ht : 0 ≤ t)
    (hut : ∀ k, 0 < q k (u t)) :
    HasDerivWithinAt (fun τ => V q w e (u τ)) (Vdot q w e F (u t)) (Ici 0) t := by
  refine HasDerivWithinAt.fun_sum fun k _ => ?_
  have h1 := (q k).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
  have h2 := (h1.div_const (q k e)).log (div_pos (hut k) (he k)).ne'
  refine (((h1.sub_const _).sub (h2.const_mul (q k e))).const_mul (w k)).congr_deriv ?_
  have h3 := (he k).ne'
  have h4 := (hut k).ne'
  simp only [Function.comp_apply]
  field_simp

theorem V_self (he : ∀ k, 0 < q k e) : V q w e e = 0 :=
  Finset.sum_eq_zero fun k _ => by simp [div_self (he k).ne']

theorem Vdot_self (he : ∀ k, 0 < q k e) : Vdot q w e F e = 0 :=
  Finset.sum_eq_zero fun k _ => by simp [div_self (he k).ne']

omit [Fintype κ] in
theorem term_nonneg (hw : ∀ k, 0 < w k) (he : ∀ k, 0 < q k e) {s : E} (hs : ∀ k, 0 < q k s)
    (k : κ) : 0 ≤ w k * (q k s - q k e - q k e * Real.log (q k s / q k e)) :=
  mul_nonneg (hw k).le (goh_nonneg (he k) (hs k))

theorem V_pos (hw : ∀ k, 0 < w k) (he : ∀ k, 0 < q k e) (inj : ∀ s, (∀ k, q k s = q k e) → s = e)
    {s : E} (hs : ∀ k, 0 < q k s) (hne : s ≠ e) : 0 < V q w e s := by
  obtain ⟨k, hk⟩ : ∃ k, q k s ≠ q k e := by
    by_contra! h
    exact hne (inj s h)
  exact Finset.sum_pos' (fun k _ => term_nonneg hw he hs k)
    ⟨k, Finset.mem_univ k, mul_pos (hw k) (goh_pos (he k) (hs k) hk)⟩

theorem continuousOn_V (he : ∀ k, 0 < q k e) : ContinuousOn (V q w e) {s | ∀ k, 0 < q k s} := by
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hq := (q k).continuous.continuousOn (s := {s | ∀ k, 0 < q k s})
  exact continuousOn_const.mul ((hq.sub continuousOn_const).sub (continuousOn_const.mul
    ((hq.div_const _).log fun s hs => (div_pos (hs k) (he k)).ne')))

theorem continuousOn_Vdot (hF : Continuous F) :
    ContinuousOn (Vdot q w e F) {s | ∀ k, 0 < q k s} := by
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hq := (q k).continuous.continuousOn (s := {s | ∀ k, 0 < q k s})
  exact continuousOn_const.mul ((continuousOn_const.sub
    (continuousOn_const.div hq fun s hs => (hs k).ne')).mul
    ((q k).continuous.comp hF).continuousOn)

/-- **Convergence** to `e`, if `V` strictly decreases at all admissible states with `q k s > 0`
except `e`. -/
theorem tendsto (hF : Continuous F) (hw : ∀ k, 0 < w k) (he : ∀ k, 0 < q k e)
    (inj : ∀ s, (∀ k, q k s = q k e) → s = e)
    (hK : ∀ b, IsCompact {s ∈ Adm | ∀ k, 0 ≤ q k s ∧ q k s ≤ b})
    (hlt : ∀ s ∈ Adm, (∀ k, 0 < q k s) → s ≠ e → Vdot q w e F s < 0) (hu : Solves F u)
    (hadm : ∀ t, 0 ≤ t → u t ∈ Adm) (hin : ∀ t, 0 < t → ∀ k, 0 < q k (u t)) :
    Tendsto u atTop (𝓝 e) := by
  refine tendsto_of_strictLyapunov (t₀ := 1) (G := {s ∈ Adm | ∀ k, 0 < q k s})
    ((continuousOn_V (w := w) he).mono fun s hs => hs.2)
    ((continuousOn_Vdot (w := w) (e := e) hF).mono fun s hs => hs.2)
    (fun s hs hne => by rw [V_self he]; exact V_pos hw he inj hs.2 hne)
    (fun c => ?_) (fun s hs => ?_) (fun s hs hne => hlt s hs.1 hs.2 hne)
    (fun t ht => ⟨hadm t (by linarith), hin t (by linarith)⟩)
    fun t ht => (hasDerivWithinAt_V hu he (by linarith) (hin t (by linarith))).mono
      (Ici_subset_Ici.2 zero_le_one)
  · -- the sets `V ≤ c` are bounded and keep away from the boundary
    let ε : κ → ℝ := fun k => q k e * Real.exp (-(c / w k / q k e + 1))
    let b : κ → ℝ := fun k => 2 * (c / w k + q k e)
    have hε : ∀ k, 0 < ε k := fun k => mul_pos (he k) (Real.exp_pos _)
    refine ⟨{s ∈ Adm | ∀ k, 0 ≤ q k s ∧ q k s ≤ ∑ k, |b k|} ∩ ⋂ k, {s | ε k ≤ q k s},
      fun s hs => ⟨hs.1.1, fun k => (hε k).trans_le (mem_iInter.1 hs.2 k)⟩,
      (hK _).inter_right (isClosed_iInter fun k =>
        isClosed_le continuous_const (q k).continuous), fun s hs hc => ?_⟩
    have h1 : ∀ k, q k s - q k e - q k e * Real.log (q k s / q k e) ≤ c / w k := fun k => by
      rw [le_div_iff₀' (hw k)]
      exact (Finset.single_le_sum (fun k _ => term_nonneg hw he hs.2 k)
        (Finset.mem_univ k)).trans hc
    refine ⟨⟨hs.1, fun k => ⟨(hs.2 k).le, ?_⟩⟩, mem_iInter.2 fun k =>
      goh_lower (he k) (hs.2 k) (h1 k)⟩
    have h2 := goh_upper (he k) (hs.2 k)
    have h3 := Finset.single_le_sum (f := fun k => |b k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ k)
    have h4 : 2 * (c / w k + q k e) ≤ |b k| := le_abs_self _
    linarith [h1 k]
  · rcases eq_or_ne s e with rfl | hne
    · exact (Vdot_self he).le
    · exact (hlt s hs.1 hs.2 hne).le

/-- **Stability** of `e` under the same condition. -/
theorem stableIn [FiniteDimensional ℝ E] (hw : ∀ k, 0 < w k) (he : ∀ k, 0 < q k e)
    (inj : ∀ s, (∀ k, q k s = q k e) → s = e)
    (hlt : ∀ s ∈ Adm, (∀ k, 0 < q k s) → s ≠ e → Vdot q w e F s < 0)
    (hadm : ∀ u, Solves F u → u 0 ∈ Adm → ∀ t, 0 ≤ t → u t ∈ Adm)
    (hin : ∀ u, Solves F u → u 0 ∈ Adm → (∀ k, 0 < q k (u 0)) →
      ∀ t, 0 ≤ t → ∀ k, 0 < q k (u t)) : StableIn F Adm e := by
  intro ε hε
  have := FiniteDimensional.proper ℝ E
  have hG : {s | ∀ k, 0 < q k s} ∈ 𝓝 e := by
    refine IsOpen.mem_nhds ?_ he
    have : {s | ∀ k, 0 < q k s} = ⋂ k, {s | 0 < q k s} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (q k).continuous
  obtain ⟨η, hη, hstab⟩ := stable_of_antitone hG (continuousOn_V (w := w) he)
    (fun s hs hne => by rw [V_self he]; exact V_pos hw he inj hs hne) hε
  obtain ⟨η', hη', hball⟩ := Metric.mem_nhds_iff.1 hG
  refine ⟨min η η', lt_min hη hη', fun u hu h0 hd => ?_⟩
  have hu' := hin u hu h0 (hball (hd.trans_le (min_le_right _ _)))
  refine hstab u hu.continuousOn ?_ (hd.trans_le (min_le_left _ _))
  have hder := fun τ (hτ : 0 ≤ τ) => hasDerivWithinAt_V (w := w) hu he hτ (hu' τ hτ)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun τ hτ => (hder τ hτ).continuousWithinAt)
    (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
  rcases eq_or_ne (u τ) e with h | hne
  · rw [h, Vdot_self he]
  · exact (hlt _ (hadm u hu h0 τ (interior_subset hτ)) (hu' τ (interior_subset hτ)) hne).le

end GohSum

end SIRS.Unified
