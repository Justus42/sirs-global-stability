module

public import SIRS.TwoStage.LyapunovV
public import SIRS.Global.Weights

@[expose] public section

/-!
# The threshold theorem with two infectious stages

`TwoStage.thresholdTheorem`: a proof of `TwoStage.ThresholdTheorem` as stated in
`SIRS/TwoStage/Statement.lean`. `TwoStage.exists_lyapunov_function`: the function `V` written out.

For `R0 ≤ 1`: there are `v i > 0` that the infection does not enlarge. With
`w i = α i * v i / (γ i + μ i)` the largest of the numbers `a i * (1 + a i) / v i`, `y i / w i` and
`b i * z i` decreases, for suitable `b i > 0`. The condition `κ i ≤ γ i` is not needed there. -/

open Set Filter Topology

namespace SIRS.TwoStage

open Latency (admissible fractions adm_eq mem_inner)

variable {ι : Type*} [Fintype ι] {P : Params ι} {c : ι → ℝ} {e s : State ι}

/-! ### Properties of `V` -/

theorem mix_pos (hP : P.Valid) (he : e ∈ (fractions ι).inner) (hs : s ∈ (fractions ι).inner)
    (i : ι) : 0 < (1 - P.θ i) * (s.y i / e.y i) + P.θ i * (s.a i / e.a i) := by
  obtain ⟨-, A0, Y0, -⟩ := mem_inner.1 he i
  obtain ⟨-, a0, y0, -⟩ := mem_inner.1 hs i
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 (hP.θ_lt_one i)) (div_pos y0 Y0))
    (mul_nonneg (hP.θ_nonneg i) (div_pos a0 A0).le)

/-- The logarithm is concave. -/
theorem mixLog_nonneg (hP : P.Valid) (he : e ∈ (fractions ι).inner)
    (hs : s ∈ (fractions ι).inner) (i : ι) : 0 ≤ mixLog P e s i := by
  obtain ⟨-, A0, Y0, -⟩ := mem_inner.1 he i
  obtain ⟨-, a0, y0, -⟩ := mem_inner.1 hs i
  have hm := mix_pos hP he hs i
  have hv := div_pos y0 Y0
  have hε := div_pos a0 A0
  unfold mixLog
  generalize s.y i / e.y i = v at hm hv ⊢
  generalize s.a i / e.a i = ε at hm hε ⊢
  set m := (1 - P.θ i) * v + P.θ i * ε with hmdef
  have h1 := Real.log_le_sub_one_of_pos (div_pos hv hm)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hε hm)
  rw [Real.log_div hv.ne' hm.ne'] at h1
  rw [Real.log_div hε.ne' hm.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_pos.2 (hP.θ_lt_one i)).le
  have h4 := mul_le_mul_of_nonneg_left h2 (hP.θ_nonneg i)
  have h5 : (1 - P.θ i) * (v / m) + P.θ i * (ε / m) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← hmdef, div_self hm.ne']
  linarith

theorem mixLog_coeff_pos (hP : P.Valid) (hc : ∀ i, 0 < c i) (he : e ∈ (fractions ι).inner)
    (i : ι) : 0 < c i * e.a i / (1 - P.θ i) :=
  div_pos (mul_pos (hc i) (mem_inner.1 he i).2.1) (sub_pos.2 (hP.θ_lt_one i))

theorem mixLog_sum_nonneg (hP : P.Valid) (hc : ∀ i, 0 < c i) (he : e ∈ (fractions ι).inner)
    (hs : s ∈ (fractions ι).inner) : 0 ≤ ∑ i, c i * e.a i / (1 - P.θ i) * mixLog P e s i :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (mixLog_coeff_pos hP hc he i).le (mixLog_nonneg hP he hs i)

theorem V_self (he : e ∈ (fractions ι).inner) : V P c e e = 0 := by
  rw [V, Fractions.V_self he, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨-, A0, Y0, -⟩ := mem_inner.1 he i
  simp [mixLog, div_self A0.ne', div_self Y0.ne']

theorem Vdot_self (hF : P.field e = 0) (he : e ∈ (fractions ι).inner) : Vdot P c e e = 0 := by
  rw [Vdot, Fractions.Vdot_self he, zero_add]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : P.da e i = 0 := congrFun (congrArg Prod.fst hF) i
    have h2 : P.dy e i = 0 := congrFun (congrArg (fun p => p.2.1) hF) i
    simp [mixLogDot, h1, h2]

theorem V_pos (hP : P.Valid) (hc : ∀ i, 0 < c i) (he : e ∈ (fractions ι).inner)
    (hs : s ∈ (fractions ι).inner) (hne : s ≠ e) : 0 < V P c e s :=
  add_pos_of_pos_of_nonneg (Fractions.V_pos (weight_pos hP hc he) he hs hne)
    (mixLog_sum_nonneg hP hc he hs)

theorem continuousOn_V (hP : P.Valid) (he : e ∈ (fractions ι).inner) :
    ContinuousOn (V P c e) (fractions ι).inner := by
  refine (Fractions.continuousOn_V he).add (continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul ?_)
  have hy := ((Latency.State.continuous_y i).div_const (e.y i)).continuousOn
    (s := (fractions ι).inner)
  have ha := ((Latency.State.continuous_a i).div_const (e.a i)).continuousOn
    (s := (fractions ι).inner)
  obtain ⟨-, A0, Y0, -⟩ := mem_inner.1 he i
  exact (((((continuousOn_const.mul hy).add (continuousOn_const.mul ha)).log
      fun s hs => (mix_pos hP he hs i).ne').sub
    (continuousOn_const.mul (hy.log fun s hs => (div_pos (mem_inner.1 hs i).2.2.1 Y0).ne'))).sub
    (continuousOn_const.mul (ha.log fun s hs => (div_pos (mem_inner.1 hs i).2.1 A0).ne')))

theorem continuousOn_Vdot (hP : P.Valid) (he : e ∈ (fractions ι).inner) :
    ContinuousOn (Vdot P c e) (fractions ι).inner := by
  have hF := P.contDiff_field.continuous
  refine (Fractions.continuousOn_Vdot hF).add (continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul ?_)
  have hy := ((Latency.State.continuous_y i).div_const (e.y i)).continuousOn
    (s := (fractions ι).inner)
  have ha := ((Latency.State.continuous_a i).div_const (e.a i)).continuousOn
    (s := (fractions ι).inner)
  have hdy : ContinuousOn (fun s => P.dy s i / e.y i) (fractions ι).inner :=
    (((Latency.State.continuous_y i).comp hF).div_const _).continuousOn
  have hda : ContinuousOn (fun s => P.da s i / e.a i) (fractions ι).inner :=
    (((Latency.State.continuous_a i).comp hF).div_const _).continuousOn
  obtain ⟨-, A0, Y0, -⟩ := mem_inner.1 he i
  exact (((((continuousOn_const.mul hdy).add (continuousOn_const.mul hda)).div
      ((continuousOn_const.mul hy).add (continuousOn_const.mul ha))
      fun s hs => (mix_pos hP he hs i).ne').sub
    (continuousOn_const.mul (hdy.div hy fun s hs =>
      (div_pos (mem_inner.1 hs i).2.2.1 Y0).ne'))).sub
    (continuousOn_const.mul (hda.div ha fun s hs => (div_pos (mem_inner.1 hs i).2.1 A0).ne')))

/-- `Vdot` is the derivative of `V` along solutions. -/
theorem hasDerivWithinAt_V (hP : P.Valid) {u : ℝ → State ι} (hu : Solves P.field u)
    (he : e ∈ (fractions ι).inner) {t : ℝ} (ht : 0 ≤ t) (hut : u t ∈ (fractions ι).inner) :
    HasDerivWithinAt (fun τ => V P c e (u τ)) (Vdot P c e (u t)) (Ici 0) t := by
  refine (Fractions.hasDerivWithinAt_V hu he ht hut).add
    (HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.const_mul _ ?_)
  obtain ⟨-, A0, Y0, -⟩ := mem_inner.1 he i
  obtain ⟨-, a0, y0, -⟩ := mem_inner.1 hut i
  have hy := (Latency.State.hasDerivWithinAt_y (hu t ht) i).div_const (e.y i)
  have ha := (Latency.State.hasDerivWithinAt_a (hu t ht) i).div_const (e.a i)
  exact ((((hy.const_mul (1 - P.θ i)).add (ha.const_mul (P.θ i))).log
      (mix_pos hP he hut i).ne').sub
    ((hy.log (div_pos y0 Y0).ne').const_mul (1 - P.θ i))).sub
    ((ha.log (div_pos a0 A0).ne').const_mul (P.θ i))

/-! ### `1 < R0` -/

/-- An admissible equilibrium with infection has positive fractions in every city. -/
theorem inner_of_equilibrium (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ P.infected)
    (hF : P.field e = 0) : e ∈ (fractions ι).inner :=
  inner_of_infected hP (solves_const hF) he hI one_pos

/-- States with positive fractions in every city are states with infection. -/
theorem infected_of_inner [Nonempty ι] (hs : s ∈ (fractions ι).inner) : s ∈ P.infected :=
  ⟨Classical.arbitrary ι, Or.inl (mem_inner.1 hs _).2.1.ne'⟩

/-- The weights `c i` of `V`. -/
theorem exists_weights (hP : P.Valid) (hI : e ∈ P.infected) (he : e ∈ (fractions ι).inner) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
        = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i)) := by
  have : Nonempty ι := ⟨hI.choose⟩
  have he' := mem_inner.1 he
  have h1 := fun i j => mul_nonneg (hP.WA_nonneg i j) (he' j).2.1.le
  have h2 := fun i j => mul_nonneg (hP.WI_nonneg i j) (he' j).2.2.1.le
  refine exists_balancing_weights (A := fun i j => e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
    hP.W_isIrreducible (fun i j => mul_nonneg (he' i).1.le (add_nonneg (h1 i j) (h2 i j)))
    fun i j h => mul_pos (he' i).1 ?_
  rcases (hP.W_pos_iff i j).1 h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h (he' j).2.1) (h2 i j)
  · exact add_pos_of_nonneg_of_pos (h1 i j) (mul_pos h (he' j).2.2.1)

/-- **The function `V`.** Let `e = (x*, a*, y*, z*)` be an admissible equilibrium with infection.
There are `c i > 0` such that the matrix `c i * x* i * (WA i j * a* j + WI i j * y* j)` has equal
row and column sums, and for all such `c` the function `V` written out below has the following
properties on the states with positive fractions in every city: `V ≥ 0`, and `V = 0` only at `e`;
the derivative `V'` of `V` along the model is `≤ 0`, and `V' = 0` only at `e`. Every admissible
solution with infection at time `0` consists of such states for `t > 0`.

The number `θ i` (`Params.θ`) depends only on the rates; `0 ≤ θ i < 1`, and `θ i = 0` if
`κ i = γ i`. The number `extra i` is `0` whenever `κ i < γ i` or the second stage of city `i`
infects somebody, and `a* i * (a* i + y* i) / 64` otherwise. An explicit formula for `V'` is
`TwoStage.Vdot_eq`. -/
theorem exists_lyapunov_function (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ P.infected)
    (hF : P.field e = 0) :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
        = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i))) ∧
    ∀ c : ι → ℝ, (∀ i, 0 < c i) →
      (∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
        = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i))) →
      ∃ V V' : State ι → ℝ,
        (∀ s, V s = ∑ i, (c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
              + (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i)))
            + (∑ j, c j * (e.x j * P.WI j i * e.y i)
                + c i * (P.δ i * e.z i) * (P.θ i * (e.a i + e.y i) + extra P e i))
                  / (P.α i * e.a i)
              * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
            + c i * P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i)
              * (s.z i - e.z i - e.z i * Real.log (s.z i / e.z i))
            + c i * e.a i / (1 - P.θ i)
              * (Real.log ((1 - P.θ i) * (s.y i / e.y i) + P.θ i * (s.a i / e.a i))
                - (1 - P.θ i) * Real.log (s.y i / e.y i)
                - P.θ i * Real.log (s.a i / e.a i)))) ∧
        (∀ s : State ι, (∀ i, 0 < s.x i ∧ 0 < s.a i ∧ 0 < s.y i ∧ 0 < s.z i) →
          0 ≤ V s ∧ (V s = 0 ↔ s = e) ∧ V' s ≤ 0 ∧ (V' s = 0 ↔ s = e)) ∧
        ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ P.infected → ∀ t, 0 < t →
          (∀ i, 0 < (u t).x i ∧ 0 < (u t).a i ∧ 0 < (u t).y i ∧ 0 < (u t).z i) ∧
          HasDerivAt (fun τ => V (u τ)) (V' (u t)) t := by
  have hin := inner_of_equilibrium hP he hI hF
  refine ⟨exists_weights hP hI hin, fun c hc0 hc => ⟨V P c e, Vdot P c e, V_eq P c e,
    fun s hs => ?_, fun u hu h0 hI t ht => ?_⟩⟩
  · have hs' := mem_inner.2 hs
    rcases eq_or_ne s e with rfl | hne
    · simp [V_self hs', Vdot_self hF hs']
    · have h1 := V_pos hP hc0 hin hs' hne
      have h2 := Vdot_neg hP hc0 hF hc hin hs' hne
      exact ⟨h1.le, iff_of_false h1.ne' hne, h2.le, iff_of_false h2.ne hne⟩
  · have hut := inner_of_infected hP hu h0 hI ht
    exact ⟨mem_inner.1 hut, (hasDerivWithinAt_V hP hu hin ht.le hut).hasDerivAt (Ici_mem_nhds ht)⟩

/-- **The endemic equilibrium** is stable and attracts every admissible solution with infection. -/
theorem stable_and_tendsto (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ P.infected)
    (hF : P.field e = 0) : StableIn P.field (admissible ι) e ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ P.infected →
        Tendsto u atTop (𝓝 e) := by
  have : Nonempty ι := ⟨hI.choose⟩
  have hin := inner_of_equilibrium hP he hI hF
  obtain ⟨c, hc0, hc⟩ := exists_weights hP hI hin
  have hmin : ∀ s ∈ (fractions ι).inner, s ≠ e → V P c e e < V P c e s := fun s hs hne => by
    rw [V_self hin]; exact V_pos hP hc0 hin hs hne
  have hneg : ∀ s ∈ (fractions ι).inner, s ≠ e → Vdot P c e s < 0 := fun s hs hne =>
    Vdot_neg hP hc0 hF hc hin hs hne
  have hle : ∀ s ∈ (fractions ι).inner, Vdot P c e s ≤ 0 := fun s hs => by
    rcases eq_or_ne s e with rfl | hne
    · exact (Vdot_self hF hin).le
    · exact (hneg s hs hne).le
  constructor
  · intro ε hε
    have hG : (fractions ι).inner ∈ 𝓝 e := (fractions ι).isOpen_inner.mem_nhds hin
    obtain ⟨η, hη, hstab⟩ := stable_of_antitone hG (continuousOn_V (c := c) hP hin) hmin hε
    obtain ⟨η', hη', hball⟩ := Metric.mem_nhds_iff.1 hG
    refine ⟨min η η', lt_min hη hη', fun u hu h0 hd => ?_⟩
    have h1 : u 0 ∈ (fractions ι).inner := hball (hd.trans_le (min_le_right _ _))
    have hu' : ∀ t, 0 ≤ t → u t ∈ (fractions ι).inner := fun t ht => by
      rcases ht.eq_or_lt with rfl | ht
      · exact h1
      · exact inner_of_infected hP hu h0 (infected_of_inner h1) ht
    refine hstab u hu.continuousOn ?_ (hd.trans_le (min_le_left _ _))
    have hder := fun τ (hτ : 0 ≤ τ) => hasDerivWithinAt_V (c := c) hP hu hin hτ (hu' τ hτ)
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun τ hτ => (hder τ hτ).continuousWithinAt)
      (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset)
      fun τ hτ => hle _ (hu' τ (interior_subset hτ))
  · intro u hu h0 h1
    have hu' := fun t (ht : 0 < t) => inner_of_infected hP hu h0 h1 ht
    refine tendsto_of_strictLyapunov (t₀ := 1) (G := (fractions ι).inner)
      (continuousOn_V (c := c) hP hin) (continuousOn_Vdot (c := c) hP hin) hmin (fun C => ?_) hle
      hneg (fun t ht => hu' t (by linarith))
      fun t ht => (hasDerivWithinAt_V hP hu hin (by linarith) (hu' t (by linarith))).mono
        (Ici_subset_Ici.2 zero_le_one)
    obtain ⟨K, hK, hKc, h⟩ := Fractions.exists_compact_sublevel (weight_pos hP hc0 hin) hin C
    exact ⟨K, hK, hKc, fun s hs hsC => h s hs
      ((le_add_of_nonneg_right (mixLog_sum_nonneg hP hc0 hin hs)).trans hsC)⟩

/-! ### `R0 ≤ 1` -/

/-- **Extinction if `R0 ≤ 1`**: the disease-free state is stable and attracts every admissible
solution. -/
theorem extinction_of_R0_le_one [DecidableEq ι] (hP : P.Valid) (hR : P.R0 ≤ 1) :
    StableIn P.field (admissible ι) (Latency.diseaseFree ι) ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι →
        Tendsto u atTop (𝓝 (Latency.diseaseFree ι)) := by
  obtain ⟨v, hv, hvW⟩ := exists_subinvariant_vector hP.reduced (hP.R0_eq ▸ hR)
  replace hvW : ∀ i, ∑ j, P.W i j * v j ≤ (P.α i + P.κ i + P.μ i) * v i := hvW
  let w : ι → ℝ := fun i => P.α i / (P.γ i + P.μ i) * v i
  have hw : ∀ i, 0 < w i := fun i => mul_pos (hP.quot_pos i) (hv i)
  have hgw : ∀ i, (P.γ i + P.μ i) * w i = P.α i * v i := fun i => by
    have := (hP.γμ_pos i).ne'
    simp only [w]
    field_simp
  let k : ι → ℝ := fun i => P.κ i * v i + P.γ i * w i
  have hk : ∀ i, 0 < k i := fun i =>
    add_pos_of_nonneg_of_pos (mul_nonneg (hP.κ_nonneg i) (hv i).le) (mul_pos (hP.γ_pos i) (hw i))
  let b : ι → ℝ := fun i => (P.δ i + P.μ i) / (2 * k i)
  have hb : ∀ i, 0 < b i := fun i => div_pos (hP.δμ_pos i) (mul_pos two_pos (hk i))
  have hF := P.contDiff_field.continuous
  have hda : ∀ i, Continuous fun s => P.da s i := fun i =>
    (Latency.State.continuous_a i).comp hF
  have hdy : ∀ i, Continuous fun s => P.dy s i := fun i =>
    (Latency.State.continuous_y i).comp hF
  have hdz : ∀ i, Continuous fun s => P.dz s i := fun i =>
    (Latency.State.continuous_z i).comp hF
  refine extinction (κ := ι ⊕ ι ⊕ ι) (K := admissible ι)
    (f := Sum.elim (fun i s => s.a i * (1 + s.a i) / v i)
      (Sum.elim (fun i s => s.y i / w i) fun i s => b i * s.z i))
    (d := Sum.elim (fun i s => (P.da s i * (1 + s.a i) + s.a i * P.da s i) / v i)
      (Sum.elim (fun i s => P.dy s i / w i) fun i s => b i * P.dz s i))
    Latency.isCompact_admissible ?_ ?_ ?_ ?_ ?_ ?_ fun u hu h0 t ht => stays_admissible hP hu h0 ht
  · rintro (i | i | i)
    · exact ((Latency.State.continuous_a i).mul
        (continuous_const.add (Latency.State.continuous_a i))).div_const _
    · exact (Latency.State.continuous_y i).div_const _
    · exact continuous_const.mul (Latency.State.continuous_z i)
  · rintro (i | i | i)
    · exact (((hda i).mul (continuous_const.add (Latency.State.continuous_a i))).add
        ((Latency.State.continuous_a i).mul (hda i))).div_const _
    · exact (hdy i).div_const _
    · exact continuous_const.mul (hdz i)
  · rintro u hu (i | i | i) t ht
    · have h1 := Latency.State.hasDerivWithinAt_a (hu t ht) i
      exact (h1.mul (h1.const_add 1)).div_const _
    · exact (Latency.State.hasDerivWithinAt_y (hu t ht) i).div_const _
    · exact (Latency.State.hasDerivWithinAt_z (hu t ht) i).const_mul _
  · rintro s hs (i | i | i) hpos hmax
    · -- the first stage
      replace hpos : 0 < s.a i * (1 + s.a i) / v i := hpos
      have hmaxa : ∀ j, s.a j * (1 + s.a j) / v j ≤ s.a i * (1 + s.a i) / v i := fun j =>
        hmax (Sum.inl j)
      have hmaxy : ∀ j, s.y j / w j ≤ s.a i * (1 + s.a i) / v i := fun j =>
        hmax (Sum.inr (Sum.inl j))
      change (P.da s i * (1 + s.a i) + s.a i * P.da s i) / v i < 0
      have h0 := (hs i).2.1
      have ha : 0 < s.a i := h0.lt_of_ne' fun h => by simp [h] at hpos
      have h1 : P.force s i ≤ (P.α i + P.κ i + P.μ i) * (s.a i * (1 + s.a i)) := by
        calc P.force s i ≤ ∑ j, s.a i * (1 + s.a i) / v i * (P.W i j * v j) :=
              Finset.sum_le_sum fun j _ => by
                have h2 := (div_le_iff₀ (hv j)).1 (hmaxa j)
                have h3 : s.a j ≤ s.a j * (1 + s.a j) := by
                  linarith [mul_nonneg (hs j).2.1 (hs j).2.1]
                have h4 := mul_le_mul_of_nonneg_left (h3.trans h2) (hP.WA_nonneg i j)
                have h5 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hw j)).1 (hmaxy j))
                  (hP.WI_nonneg i j)
                refine (add_le_add h4 h5).trans (le_of_eq ?_)
                simp only [Params.W, Matrix.of_apply, w]
                ring
          _ = s.a i * (1 + s.a i) / v i * ∑ j, P.W i j * v j := (Finset.mul_sum _ _ _).symm
          _ ≤ s.a i * (1 + s.a i) / v i * ((P.α i + P.κ i + P.μ i) * v i) :=
              mul_le_mul_of_nonneg_left (hvW i) hpos.le
          _ = _ := by have := (hv i).ne'; field_simp
      have h2 := mul_le_mul_of_nonneg_left h1 (hs i).1
      have h3 : s.x i ≤ 1 - s.a i := by linarith [s.sum_eq_one i, (hs i).2.2.1, (hs i).2.2.2]
      have h4 := mul_le_mul_of_nonneg_right h3
        (mul_nonneg (hP.r_pos i).le (mul_nonneg h0 (by linarith : 0 ≤ 1 + s.a i)))
      have h5 := mul_pos (hP.r_pos i) (pow_pos ha 3)
      have h6 : P.da s i < 0 := by
        simp only [Params.da]
        linarith
      have h7 := mul_neg_of_neg_of_pos h6 (by linarith : 0 < 1 + s.a i)
      have h8 := mul_neg_of_pos_of_neg ha h6
      exact div_neg_of_neg_of_pos (by linarith) (hv i)
    · -- the second stage
      replace hpos : 0 < s.y i / w i := hpos
      have h1 : s.a i * (1 + s.a i) / v i ≤ s.y i / w i := hmax (Sum.inl i)
      change P.dy s i / w i < 0
      have hy : 0 < s.y i := (div_pos_iff_of_pos_right (hw i)).1 hpos
      have h2 : P.α i * (s.a i * (1 + s.a i)) ≤ (P.γ i + P.μ i) * s.y i := by
        have h3 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv i)).1 h1) (hP.α_pos i).le
        refine h3.trans (le_of_eq ?_)
        have := (hw i).ne'
        calc P.α i * (s.y i / w i * v i) = s.y i / w i * (P.α i * v i) := by ring
          _ = _ := by rw [← hgw]; field_simp
      refine div_neg_of_neg_of_pos ?_ (hw i)
      simp only [Params.dy]
      rcases (hs i).2.1.eq_or_lt with h0 | h0
      · have := mul_pos (hP.γμ_pos i) hy
        rw [← h0]
        linarith
      · have := mul_pos (hP.α_pos i) (pow_pos h0 2)
        linarith
    · -- the immune fraction
      replace hpos : 0 < b i * s.z i := hpos
      have h1 : s.a i * (1 + s.a i) / v i ≤ b i * s.z i := hmax (Sum.inl i)
      have h1' : s.y i / w i ≤ b i * s.z i := hmax (Sum.inr (Sum.inl i))
      change b i * P.dz s i < 0
      have hz : 0 < s.z i := pos_of_mul_pos_right hpos (hb i).le
      refine mul_neg_of_pos_of_neg (hb i) ?_
      have h2 : P.κ i * s.a i + P.γ i * s.y i ≤ (P.δ i + P.μ i) * s.z i / 2 := by
        have h3 : s.a i ≤ s.a i * (1 + s.a i) := by
          linarith [mul_nonneg (hs i).2.1 (hs i).2.1]
        have h4 := mul_le_mul_of_nonneg_left (h3.trans ((div_le_iff₀ (hv i)).1 h1))
          (hP.κ_nonneg i)
        have h5 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hw i)).1 h1') (hP.γ_pos i).le
        refine (add_le_add h4 h5).trans (le_of_eq ?_)
        have h6 : b i * k i = (P.δ i + P.μ i) / 2 := by
          have := (hk i).ne'
          simp only [b]
          field_simp
        calc _ = b i * k i * s.z i := by simp only [k]; ring
          _ = _ := by rw [h6]; ring
      have h4 := mul_pos (hP.δμ_pos i) hz
      simp only [Params.dz]
      linarith
  · rintro (i | i | i)
    · simp [Latency.diseaseFree, Latency.State.a]
    · simp [Latency.diseaseFree, Latency.State.y]
    · simp [Latency.diseaseFree, Latency.State.z]
  · intro s hs h
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · have h1 : s.a i * (1 + s.a i) / v i ≤ 0 := h (Sum.inl i)
      rw [div_le_iff₀ (hv i), zero_mul] at h1
      have h0 := (hs i).2.1
      exact le_antisymm (nonpos_of_mul_nonpos_left h1 (by linarith)) h0
    · have h1 : s.y i / w i ≤ 0 := h (Sum.inr (Sum.inl i))
      rw [div_le_iff₀ (hw i), zero_mul] at h1
      exact le_antisymm h1 (hs i).2.2.1
    · have h1 : b i * s.z i ≤ 0 := h (Sum.inr (Sum.inr i))
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hb i)) (hs i).2.2.2

/-! ### Starts without infection -/

/-- **If nobody can infect others at time `0`**, the solution converges to the disease-free state,
also if `1 < R0`. -/
theorem tendsto_of_not_infected (hP : P.Valid) {u : ℝ → State ι} (hu : Solves P.field u)
    (h0 : u 0 ∈ admissible ι) (hI : u 0 ∉ P.infected) :
    Tendsto u atTop (𝓝 (Latency.diseaseFree ι)) := by
  let q : ι → ℝ := fun i => ∑ k, P.WI k i
  have hK : IsCompact {s : State ι | s ∈ admissible ι ∧ ∀ i, s.a i = 0 ∧ q i * s.y i = 0} := by
    have h1 : {s : State ι | s ∈ admissible ι ∧ ∀ i, s.a i = 0 ∧ q i * s.y i = 0}
        = admissible ι ∩ ⋂ i, ({s | s.a i = 0} ∩ {s | q i * s.y i = 0}) := by
      ext
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [h1]
    exact Latency.isCompact_admissible.inter_right (isClosed_iInter fun i =>
      (isClosed_eq (f := fun s : State ι => s.a i) (Latency.State.continuous_a i)
        continuous_const).inter (isClosed_eq (f := fun s : State ι => q i * s.y i)
          (continuous_const.mul (Latency.State.continuous_y i)) continuous_const))
  have hnot : ∀ s : State ι, s ∈ admissible ι → (∀ i, s.a i = 0 ∧ q i * s.y i = 0) →
      s ∉ P.infected := by
    rintro s - h ⟨i, hi | ⟨hi, k, hk⟩⟩
    · exact hi (h i).1
    · have : 0 < q i := Finset.sum_pos' (fun k _ => hP.WI_nonneg k i) ⟨k, Finset.mem_univ k, hk⟩
      exact hi ((mul_eq_zero.1 (h i).2).resolve_left this.ne')
  let b : ι → ℝ := fun i => (P.δ i + P.μ i) / (2 * P.γ i)
  have hb : ∀ i, 0 < b i := fun i => div_pos (hP.δμ_pos i) (mul_pos two_pos (hP.γ_pos i))
  have hF := P.contDiff_field.continuous
  refine (extinction (F := P.field) (e := Latency.diseaseFree ι) hK (κ := ι ⊕ ι)
    (f := Sum.elim (fun i s => s.y i) fun i s => b i * s.z i)
    (d := Sum.elim (fun i s => P.dy s i) fun i s => b i * P.dz s i) ?_ ?_ ?_ ?_ ?_ ?_
    fun u hu h0 t ht => ⟨stays_admissible hP hu h0.1 ht,
      no_infection hP hu h0.1 (hnot _ h0.1 h0.2) ht⟩).2 u hu
    ⟨h0, no_infection hP hu h0 hI le_rfl⟩
  · rintro (i | i)
    · exact Latency.State.continuous_y i
    · exact continuous_const.mul (Latency.State.continuous_z i)
  · rintro (i | i)
    · exact (Latency.State.continuous_y i).comp hF
    · exact continuous_const.mul ((Latency.State.continuous_z i).comp hF)
  · rintro u hu (i | i) t ht
    · exact Latency.State.hasDerivWithinAt_y (hu t ht) i
    · exact (Latency.State.hasDerivWithinAt_z (hu t ht) i).const_mul _
  · rintro s hs (i | i) hpos hmax
    · replace hpos : 0 < s.y i := hpos
      change P.dy s i < 0
      have h1 := mul_pos (hP.γμ_pos i) hpos
      simp only [Params.dy, (hs.2 i).1, mul_zero, zero_sub]
      linarith
    · replace hpos : 0 < b i * s.z i := hpos
      have h1 : s.y i ≤ b i * s.z i := hmax (Sum.inl i)
      change b i * P.dz s i < 0
      have hz : 0 < s.z i := pos_of_mul_pos_right hpos (hb i).le
      refine mul_neg_of_pos_of_neg (hb i) ?_
      have h2 := mul_le_mul_of_nonneg_left h1 (hP.γ_pos i).le
      have h3 : P.γ i * (b i * s.z i) = (P.δ i + P.μ i) * s.z i / 2 := by
        have := (hP.γ_pos i).ne'
        simp only [b]
        field_simp
      have h4 := mul_pos (hP.δμ_pos i) hz
      simp only [Params.dz, (hs.2 i).1, mul_zero, zero_add]
      linarith
  · rintro (i | i)
    · simp [Latency.diseaseFree, Latency.State.y]
    · simp [Latency.diseaseFree, Latency.State.z]
  · intro s hs h
    refine Prod.ext (funext fun i => (hs.2 i).1) (Prod.ext (funext fun i => ?_)
      (funext fun i => ?_))
    · exact le_antisymm (h (Sum.inl i)) (hs.1 i).2.2.1
    · have h1 : b i * s.z i ≤ 0 := h (Sum.inr i)
      exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hb i)) (hs.1 i).2.2.2

/-- If there is an equilibrium with infection, the disease-free state is not stable. -/
theorem not_stable_diseaseFree (hP : P.Valid) (he : e ∈ admissible ι) (hI : e ∈ P.infected)
    (hF : P.field e = 0) : ¬ StableIn P.field (admissible ι) (Latency.diseaseFree ι) := by
  obtain ⟨i₀, hi₀⟩ := id hI
  refine not_stableIn (e := e) (fun h => ?_) fun η hη => ?_
  · rw [h] at hi₀
    exact hi₀.elim (fun h => h rfl) fun h => h.1 rfl
  -- the same small fraction `r` in the first stage in every city
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hη one_pos)
  let s : State ι := (fun _ => r, 0, 0)
  have hs : s ∈ admissible ι := fun i => by
    refine ⟨?_, hr0.le, le_rfl, le_rfl⟩
    have h1 : s.x i = 1 - r - 0 - 0 := rfl
    linarith [hr.trans_le (min_le_right _ _)]
  obtain ⟨u, hu0, hu, -⟩ := exists_unique_solution hP hs
  refine ⟨u, hu, hu0 ▸ hs, ?_, (stable_and_tendsto hP he hI hF).2 u hu (hu0 ▸ hs)
    (hu0 ▸ ⟨i₀, Or.inl hr0.ne'⟩)⟩
  rw [hu0, Prod.dist_eq]
  refine max_lt ((dist_pi_lt_iff hη).2 fun i => ?_) (by simpa [s, Latency.diseaseFree] using hη)
  simpa [s, Latency.diseaseFree, abs_of_pos hr0] using hr.trans_le (min_le_left _ _)

/-! ### The theorem -/

/-- **The full threshold behaviour**, for any finite set of cities and all valid rates. -/
theorem thresholdLaw [DecidableEq ι] (hP : P.Valid) :
    ThresholdLaw P.field (admissible ι) P.infected (Latency.diseaseFree ι) P.R0 := by
  refine ⟨fun s hs => exists_unique_solution hP hs, fun hR => ⟨fun e he hI hF => ?_,
    extinction_of_R0_le_one hP hR⟩, fun hR => ?_⟩
  · exact not_isEndemic hP.reduced (hP.R0_eq ▸ hR) _ (hP.isEndemic_reduced he hI hF)
  · obtain ⟨e, he, hI, hF⟩ := hP.exists_equilibrium hR
    obtain ⟨hstab, hconv⟩ := stable_and_tendsto hP he hI hF
    exact ⟨not_stable_diseaseFree hP he hI hF,
      fun u hu h0 h1 => tendsto_of_not_infected hP hu h0 h1,
      e, he, hI, hF, fun e' he' hI' hF' => tendsto_nhds_unique tendsto_const_nhds
        (hconv _ (solves_const hF') he' hI'), hstab, hconv⟩

/-- **The threshold theorem with two infectious stages**, exactly as stated in
`SIRS/TwoStage/Statement.lean`. -/
theorem thresholdTheorem : ThresholdTheorem := fun _ _ hP => thresholdLaw hP

end SIRS.TwoStage
