module

public import SIRS.Stages.Decay
public import SIRS.Stages.Dynamics

@[expose] public section

/-!
# Everything follows the new infections

Let `e` be an equilibrium. If the rates of new infections `J i` tend to their values at `e`, then the
whole state tends to `e` (`tendsto_of_newInf`), and if they stay close to them, the state stays close
to `e` (`close_of_newInf`). So the main proof only has to control `J`, and stages from which nobody
gets infected any more need no separate treatment.

The reason: for given `J i` the stages follow a linear system. The sum
`∑ q, (I i q - I* i q) ^ 2 / total i q` decreases, up to an error `(J i - J* i) ^ 2`; the weights
`total i q = ∑ p, time i p q` are chosen for this purpose.
-/

open Set Filter Topology

namespace SIRS.Stages

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {P : Params κ}

/-- The weights of the quadratic function. -/
noncomputable def Params.total (P : Params κ) (i : ι) (q : κ i) : ℝ := ∑ p, P.time i p q

theorem Params.Valid.total_pos (hP : P.Valid) (i : ι) (q : κ i) : 0 < P.total i q :=
  (hP.time_self_pos i q).trans_le
    (Finset.single_le_sum (f := fun p => P.time i p q) (fun p _ => hP.time_nonneg i p q)
      (Finset.mem_univ q))

theorem Params.Valid.outRate_mul_total (hP : P.Valid) (i : ι) (q : κ i) :
    P.outRate i q * P.total i q = 1 + ∑ k, P.T i k q * P.total i k := by
  simpa [Params.total] using hP.time_mul_left (fun _ => 1) q

/-- The decrease of the quadratic function; `d` is the deviation of the stages and `Δ` the one of the
new infections. -/
theorem Params.Valid.quadratic_le (hP : P.Valid) (i : ι) (d : κ i → ℝ) (Δ : ℝ) :
    ∑ q, 2 * d q / P.total i q * (P.b i q * Δ + ∑ k, P.T i k q * d k - P.outRate i q * d q)
      ≤ -(P.r i + P.μ i) * ∑ q, d q ^ 2 / P.total i q + Δ ^ 2 := by
  have hm := hP.total_pos i
  obtain ⟨a, ha⟩ : ∃ a : κ i → ℝ, ∀ q, d q = P.total i q * a q :=
    ⟨fun q => d q / P.total i q, fun q => (mul_div_cancel₀ _ (hm q).ne').symm⟩
  have h1 : ∀ q, 2 * d q / P.total i q
        * (P.b i q * Δ + ∑ k, P.T i k q * d k - P.outRate i q * d q)
      ≤ P.b i q * Δ ^ 2 + ∑ k, P.T i k q * (P.total i k * a k ^ 2)
        - P.outRate i q * (P.total i q * a q ^ 2) := fun q => by
    have h2 : 2 * d q / P.total i q = 2 * a q := by
      rw [ha q]
      have := (hm q).ne'
      field_simp
    have h3 : 2 * a q * ∑ k, P.T i k q * d k
        ≤ ∑ k, P.T i k q * (P.total i k * a k ^ 2) + (∑ k, P.T i k q * P.total i k) * a q ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [ha k]
      have := mul_nonneg (mul_nonneg (hP.T_nonneg i k q) (hm k).le) (sq_nonneg (a k - a q))
      linarith
    have hb1 : P.b i q ≤ 1 := (hP.b_sum i) ▸
      Finset.single_le_sum (f := P.b i) (fun q _ => hP.b_nonneg i q) (Finset.mem_univ q)
    have h4 : 2 * a q * (P.b i q * Δ) ≤ a q ^ 2 + P.b i q * Δ ^ 2 := by
      have h5 := sq_nonneg (a q - P.b i q * Δ)
      have h6 := mul_nonneg (mul_nonneg (hP.b_nonneg i q) (sub_nonneg.2 hb1)) (sq_nonneg Δ)
      linarith
    have h5 := hP.outRate_mul_total i q
    rw [h2, ha q]
    linear_combination h3 + h4 - a q ^ 2 * h5
  refine (Finset.sum_le_sum fun q _ => h1 q).trans (le_of_eq ?_)
  have h2 : ∀ q, d q ^ 2 / P.total i q = P.total i q * a q ^ 2 := fun q => by
    rw [ha q]
    have := (hm q).ne'
    field_simp
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hP.b_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Params.outRate, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The quadratic function of the stages of city `i`. -/
noncomputable def Params.quad (P : Params κ) (e s : State κ) (i : ι) : ℝ :=
  ∑ q, (s.I i q - e.I i q) ^ 2 / P.total i q

theorem Params.Valid.quad_nonneg (hP : P.Valid) (e s : State κ) (i : ι) : 0 ≤ P.quad e s i :=
  Finset.sum_nonneg fun q _ => div_nonneg (sq_nonneg _) (hP.total_pos i q).le

theorem Params.Valid.sq_le_quad (hP : P.Valid) (e s : State κ) (i : ι) (q : κ i) :
    (s.I i q - e.I i q) ^ 2 ≤ P.total i q * P.quad e s i := by
  rw [← div_le_iff₀' (hP.total_pos i q)]
  exact Finset.single_le_sum (f := fun q => (s.I i q - e.I i q) ^ 2 / P.total i q)
    (fun q _ => div_nonneg (sq_nonneg _) (hP.total_pos i q).le) (Finset.mem_univ q)

theorem Params.Valid.sq_N_le_quad (hP : P.Valid) (e s : State κ) (i : ι) :
    (s.N i - e.N i) ^ 2 ≤ (∑ q, P.total i q) * P.quad e s i := by
  rw [State.N, State.N, ← Finset.sum_sub_distrib]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun q _ => (hP.total_pos i q).le)
    (fun q _ => div_nonneg (sq_nonneg _) (hP.total_pos i q).le)
    fun q _ => (mul_div_cancel₀ _ (hP.total_pos i q).ne').ge

variable [Fintype ι] {u : ℝ → State κ} {e : State κ}

theorem quad_deriv (hP : P.Valid) (hF : P.field e = 0) (hu : Solves P.field u) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) : ∃ d, HasDerivWithinAt (fun τ => P.quad e (u τ) i) d (Ici 0) t ∧
      d ≤ -(P.r i + P.μ i) * P.quad e (u t) i + (P.newInf (u t) i - P.newInf e i) ^ 2 := by
  refine ⟨∑ q, 2 * ((u t).I i q - e.I i q) / P.total i q * P.dI (u t) i q,
    HasDerivWithinAt.fun_sum fun q _ => ?_, ?_⟩
  · refine (((State.hasDerivWithinAt_I (hu t ht) i q).sub_const (e.I i q)).pow 2
      |>.div_const (P.total i q)).congr_deriv ?_
    change _ = 2 * ((u t).I i q - e.I i q) / P.total i q * (P.field (u t)).I i q
    push_cast
    ring
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
      (hP.quadratic_le i (fun q => (u t).I i q - e.I i q) (P.newInf (u t) i - P.newInf e i))
    have h1 : P.dI e i q = 0 := congrFun (congrFun (congrArg Prod.fst hF) i) q
    have h2 : P.dI (u t) i q = P.dI (u t) i q - P.dI e i q := by rw [h1, sub_zero]
    rw [h2]
    simp only [Params.dI, mul_sub (P.T i _ q), Finset.sum_sub_distrib]
    ring

theorem z_deriv (hP : P.Valid) (hF : P.field e = 0) (hu : Solves P.field u) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) : ∃ d, HasDerivWithinAt (fun τ => ((u τ).z i - e.z i) ^ 2) d (Ici 0) t ∧
      d ≤ -(P.δ i + P.μ i) * ((u t).z i - e.z i) ^ 2
        + P.r i ^ 2 / (P.δ i + P.μ i) * (∑ q, P.total i q) * P.quad e (u t) i := by
  refine ⟨2 * ((u t).z i - e.z i) * P.dz (u t) i,
    (((State.hasDerivWithinAt_z (hu t ht) i).sub_const (e.z i)).pow 2).congr_deriv ?_, ?_⟩
  · change _ = 2 * ((u t).z i - e.z i) * (P.field (u t)).z i
    push_cast
    ring
  · have h1 : P.dz e i = 0 := congrFun (congrArg Prod.snd hF) i
    have h2 : P.dz (u t) i = P.dz (u t) i - P.dz e i := by rw [h1, sub_zero]
    have hd := hP.δμ_pos i
    have h3 := mul_le_mul_of_nonneg_left (hP.sq_N_le_quad e (u t) i)
      (div_nonneg (sq_nonneg (P.r i)) hd.le)
    have h4 : 0 ≤ (P.δ i + P.μ i) * (((u t).z i - e.z i)
        - P.r i / (P.δ i + P.μ i) * ((u t).N i - e.N i)) ^ 2 := mul_nonneg hd.le (sq_nonneg _)
    have h5 : (P.δ i + P.μ i) * (((u t).z i - e.z i)
        - P.r i / (P.δ i + P.μ i) * ((u t).N i - e.N i)) ^ 2
        = (P.δ i + P.μ i) * ((u t).z i - e.z i) ^ 2
          - 2 * ((u t).z i - e.z i) * (P.r i * ((u t).N i - e.N i))
          + P.r i ^ 2 / (P.δ i + P.μ i) * ((u t).N i - e.N i) ^ 2 := by
      field_simp
      ring
    rw [h2]
    simp only [Params.dz]
    linarith

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype ι] in
/-- Convergence of states, fraction by fraction. -/
theorem tendsto_iff {l : Filter ℝ} : Tendsto u l (𝓝 e) ↔
    (∀ i q, Tendsto (fun t => (u t).I i q) l (𝓝 (e.I i q))) ∧
      ∀ i, Tendsto (fun t => (u t).z i) l (𝓝 (e.z i)) := by
  rw [Prod.tendsto_iff]
  simp only [tendsto_pi_nhds]
  exact Iff.rfl

/-- `f → a` if `(f - a) ^ 2 → 0`. -/
theorem tendsto_of_sq {f : ℝ → ℝ} {a : ℝ} (h : Tendsto (fun t => (f t - a) ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 a) := by
  have h1 := h.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h1
  simpa using ((tendsto_zero_iff_abs_tendsto_zero _).2 h1).add_const a

/-- **If the new infections converge, everything does.** -/
theorem tendsto_of_newInf (hP : P.Valid) (hF : P.field e = 0) (hu : Solves P.field u)
    (hJ : ∀ i, Tendsto (fun t => P.newInf (u t) i) atTop (𝓝 (P.newInf e i))) :
    Tendsto u atTop (𝓝 e) := by
  have hquad : ∀ i, Tendsto (fun t => P.quad e (u t) i) atTop (𝓝 0) := fun i => by
    choose! d hd hle using fun t (ht : 0 ≤ t) => quad_deriv hP hF hu i ht
    refine tendsto_zero_of_deriv_le (hP.rμ_pos i) hd (fun t _ => hP.quad_nonneg e _ i) hle ?_
    simpa using ((hJ i).sub_const (P.newInf e i)).pow 2
  refine tendsto_iff.2 ⟨fun i q => tendsto_of_sq ?_, fun i => tendsto_of_sq ?_⟩
  · refine squeeze_zero (fun t => sq_nonneg _) (fun t => hP.sq_le_quad e (u t) i q) ?_
    simpa using (hquad i).const_mul (P.total i q)
  · choose! d hd hle using fun t (ht : 0 ≤ t) => z_deriv hP hF hu i ht
    refine tendsto_zero_of_deriv_le (hP.δμ_pos i) hd (fun t _ => sq_nonneg _) hle ?_
    simpa using (hquad i).const_mul (P.r i ^ 2 / (P.δ i + P.μ i) * ∑ q, P.total i q)

omit [∀ i, DecidableEq (κ i)] in
theorem dist_lt_iff {s : State κ} {ε : ℝ} (hε : 0 < ε) : dist s e < ε ↔
    ∀ i, (∀ q, |s.I i q - e.I i q| < ε) ∧ |s.z i - e.z i| < ε := by
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε, forall_and]
  simp only [dist_pi_lt_iff hε, Real.dist_eq]
  exact Iff.rfl

/-- **If the new infections stay close to those of `e`, everything stays close to `e`.** -/
theorem close_of_newInf (hP : P.Valid) (hF : P.field e = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u, Solves P.field u → dist (u 0) e < η →
      (∀ t, 0 ≤ t → ∀ i, |P.newInf (u t) i - P.newInf e i| < η) → ∀ t, 0 ≤ t → dist (u t) e < ε := by
  -- one city; "for all small `η`", so that finitely many cities can be treated one by one
  have hcity : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ u, Solves P.field u → dist (u 0) e < η →
      (∀ t, 0 ≤ t → |P.newInf (u t) i - P.newInf e i| < η) → ∀ t, 0 ≤ t →
        (∀ q, |(u t).I i q - e.I i q| < ε) ∧ |(u t).z i - e.z i| < ε := by
    intro i
    have hr := hP.rμ_pos i
    have hd := hP.δμ_pos i
    have hS : 0 ≤ ∑ q, P.total i q := Finset.sum_nonneg fun q _ => (hP.total_pos i q).le
    -- the bound `a` for the quadratic function
    let C : ℝ := 1 + ∑ q, P.total i q + P.r i ^ 2 / (P.δ i + P.μ i) * (∑ q, P.total i q)
      / (P.δ i + P.μ i)
    have hC2 : 0 ≤ P.r i ^ 2 / (P.δ i + P.μ i) * (∑ q, P.total i q) / (P.δ i + P.μ i) :=
      div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hd.le) hS) hd.le
    have hC : 0 < C := by simp only [C]; linarith
    let a : ℝ := ε ^ 2 / 2 / C
    have ha : 0 < a := by positivity
    have haC : a * C = ε ^ 2 / 2 := div_mul_cancel₀ _ hC.ne'
    have hε2 : 0 < ε ^ 2 := by positivity
    have hsmall : ∀ c b : ℝ, 0 < b → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ^ 2 * c < b := fun c b hb => by
      have h1 : Tendsto (fun η : ℝ => η ^ 2 * c) (𝓝 0) (𝓝 (0 ^ 2 * c)) :=
        ((continuous_id.pow 2).mul continuous_const).tendsto 0
      exact (h1.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using hb)
    filter_upwards [hsmall (∑ q, 1 / P.total i q) a ha, hsmall 1 ((P.r i + P.μ i) * a)
      (mul_pos hr ha), hsmall 1 (ε ^ 2 / 2) (by positivity), self_mem_nhdsWithin]
      with η h1 h2 h3 hη u hu h0 hJ
    have hη0 : 0 < η := hη
    rw [mul_one] at h2 h3
    have h0' := (dist_lt_iff hη0).1 h0 i
    have hquad : ∀ t, 0 ≤ t → P.quad e (u t) i ≤ a := fun t ht => by
      choose! d hd hle using fun t (ht : 0 ≤ t) => quad_deriv hP hF hu i ht
      refine le_of_deriv_le (c := P.r i + P.μ i) hd (fun τ hτ => (hle τ hτ).trans ?_) ?_ ht
      · have := sq_lt_sq' (abs_lt.1 (hJ τ hτ)).1 (abs_lt.1 (hJ τ hτ)).2
        linarith
      · refine le_trans ?_ h1.le
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [mul_one_div]
        have := sq_lt_sq' (abs_lt.1 (h0'.1 q)).1 (abs_lt.1 (h0'.1 q)).2
        exact div_le_div_of_nonneg_right this.le (hP.total_pos i q).le
    have hz : ∀ t, 0 ≤ t → ((u t).z i - e.z i) ^ 2 ≤ ε ^ 2 / 2 := fun t ht => by
      choose! d hd' hle using fun t (ht : 0 ≤ t) => z_deriv hP hF hu i ht
      refine le_of_deriv_le (c := P.δ i + P.μ i) hd' (fun τ hτ => (hle τ hτ).trans ?_) ?_ ht
      · have h4 := mul_le_mul_of_nonneg_left (hquad τ hτ)
          (mul_nonneg (div_nonneg (sq_nonneg (P.r i)) hd.le) hS)
        have h5 : P.r i ^ 2 / (P.δ i + P.μ i) * (∑ q, P.total i q) * a
            = (P.δ i + P.μ i) * (a * (P.r i ^ 2 / (P.δ i + P.μ i) * (∑ q, P.total i q)
              / (P.δ i + P.μ i))) := by
          field_simp
        have h6 : a * (P.r i ^ 2 / (P.δ i + P.μ i) * (∑ q, P.total i q) / (P.δ i + P.μ i))
            ≤ a * C := mul_le_mul_of_nonneg_left (by simp only [C]; linarith) ha.le
        have h7 := mul_le_mul_of_nonneg_left h6 hd.le
        rw [haC] at h7
        linarith
      · exact (sq_lt_sq' (abs_lt.1 h0'.2).1 (abs_lt.1 h0'.2).2).le.trans h3.le
    refine fun t ht => ⟨fun q => abs_lt_of_sq_lt_sq ?_ hε.le,
      abs_lt_of_sq_lt_sq ((hz t ht).trans_lt (by linarith)) hε.le⟩
    refine (hP.sq_le_quad e (u t) i q).trans_lt ?_
    have h4 : P.total i q ≤ ∑ q, P.total i q := Finset.single_le_sum
      (f := P.total i) (fun q _ => (hP.total_pos i q).le) (Finset.mem_univ q)
    have h5 : P.total i q * P.quad e (u t) i ≤ C * a :=
      mul_le_mul (by simp only [C]; linarith) (hquad t ht) (hP.quad_nonneg e _ i) hC.le
    linarith
  obtain ⟨η, h1, hη⟩ := ((eventually_all.2 hcity).and self_mem_nhdsWithin).exists
  exact ⟨η, hη, fun u hu h0 hJ t ht => (dist_lt_iff hε).2 fun i =>
    h1 i u hu h0 (fun t ht => hJ t ht i) t ht⟩

end SIRS.Stages
