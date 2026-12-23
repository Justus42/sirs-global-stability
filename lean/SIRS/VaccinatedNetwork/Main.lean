module

public import SIRS.VaccinatedNetwork.Example
public import SIRS.VaccinatedNetwork.LyapunovV

@[expose] public section

/-!
# Cities with two infectious stages and vaccination: the theorem

`networkTheorem` and `ratesTheorem` prove the two statements of `SIRS/VaccinatedNetwork/Statement.lean`:
if `1 < R0` and every city satisfies (d) or (e), there is exactly one equilibrium with infection, it is
stable, and every solution with infection converges to it.

The function `V` of `SIRS/VaccinatedNetwork/LyapunovV.lean` decreases at all states with
`x i ≤ 2 * x₀ i - x* i` (`Params.Valid.Vdot_neg`). Every solution ends up in this region and stays there
(`SIRS/VaccinatedNetwork/Dynamics.lean`). The sets `V ≤ C` keep away from the boundary
(`exists_compact_sublevel`).
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

variable {ι : Type*}

/-! ### Every city has a storage function -/

/-- City `i` in the units of `SIRS/VaccinatedNetwork/Fast.lean`. -/
theorem Params.Valid.units_fast {P : Params ι} (hP : P.Valid) (i : ι) (hν : P.Γ i < P.ν i + P.μ i)
    (hD : P.CondD i) {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) : (P.units i ξ).Fast := by
  obtain ⟨hκ, hΛ, hδ⟩ := hD
  have hg := hP.γμ_pos i
  have hr := hP.r_pos i
  have hm := hP.m_pos i
  have hΓ := hP.Γ_pos i
  have hα := hP.α_pos i
  have hμ := hP.μ_nonneg i
  refine ⟨div_pos (hP.δ_pos i) hΓ, (div_le_one hΓ).2 (hδ hν), (one_lt_div hΓ).2 hν,
    div_nonneg (add_nonneg (hP.κ_nonneg i) hμ) hΓ.le, (div_le_one hΓ).2 ?_,
    div_pos hg hm, div_pos hα hm, div_pos (by linarith) h0, ?_, ?_, ?_, min_le_left _ _, ?_⟩
  · unfold Params.Γ
    rw [le_div_iff₀ hm]
    have := mul_nonneg hα.le (sub_nonneg.2 hκ)
    linarith
  · simp only [Params.units]; field_simp; ring
  · simp only [Params.units, Params.Γ]; field_simp; ring
  · refine le_min ((div_le_one hm).2 (by linarith)) ?_
    exact div_le_div_of_nonneg_left hg.le hr (by linarith)
  · have h2 : (P.γ i + P.μ i) / P.Γ i - 1 = (P.γ i - P.κ i) / (P.α i + P.κ i + P.μ i) := by
      unfold Params.Γ; field_simp; ring
    have h3 : min 1 ((P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i))
        = min (P.α i + P.κ i + P.μ i) (P.γ i + P.μ i) / (P.α i + P.κ i + P.μ i) := by
      rw [← min_div_div_right hr.le, div_self hr.ne']
    simp only [Params.units]
    rw [h2, h3, div_mul_div_comm, div_le_div_iff₀ (mul_pos hΓ hr) hr]
    have := mul_le_mul_of_nonneg_right hΛ hr.le
    linarith

theorem Params.Valid.hasStore {P : Params ι} (hP : P.Valid) (i : ι) {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1)
    (hC : P.CondD i ∨ P.CondE i ξ) : (P.units i ξ).HasStore := by
  rcases le_or_gt (P.ν i + P.μ i) (P.Γ i) with hν | hν
  · obtain ⟨hκ, -, hE⟩ := (hP.condE_iff i h0 h1).1 (hC.elim (hP.condE_of_condD i h0 h1 hν) id)
    exact (hP.units_valid i hκ hν h0 h1).hasStore hE
  · rcases hC with hD | hE
    · exact (hP.units_fast i hν hD h0 h1).hasStore
    · exact absurd hE.2.1 (not_le.2 hν)

/-! ### Properties of `V` -/

variable [Fintype ι] {P : Params ι} {S : Stores ι} {c : ι → ℝ} {e s : State ι}

theorem Params.isEndemic_ratio (hP : P.Basic) (he : P.IsEndemic e) (i : ι) :
    0 < e.x i / P.x₀ i ∧ e.x i / P.x₀ i < 1 :=
  ⟨div_pos (hP.endemic_mem_domain he i).1 (hP.x₀_pos i),
    (div_lt_one (hP.x₀_pos i)).2 (hP.x_lt_x₀ he i)⟩

theorem Params.zt_pos (hP : P.Basic) (he : P.IsEndemic e) {i : ι} (hδ : 0 < P.δ i)
    (hs : s ∈ P.domain) :
    0 < P.zt e s i := by
  have h : s.z i + P.μ i / P.δ i = (P.δ i * s.z i + P.μ i) / P.δ i := by field_simp
  unfold Params.zt
  rw [h]
  exact div_pos (div_pos (hs i).2.2.2 hδ) (Params.size_pos hP he i)

theorem Params.zs_pos (hP : P.Basic) (he : P.IsEndemic e) {i : ι} (hδ : 0 < P.δ i) 
    : 0 < (P.unitsAt e i).zs := by
  rw [Params.zs_units hP he hδ]
  exact Params.zt_pos hP he hδ (hP.endemic_mem_domain he)

omit [Fintype ι] in
theorem Params.θ_pos (hP : P.Valid) (i : ι) : 0 < (P.unitsAt e i).θ :=
  lt_min one_pos (div_pos (hP.γμ_pos i) (hP.r_pos i))

omit [Fintype ι] in
theorem Params.θ_le_one (i : ι) : (P.unitsAt e i).θ ≤ 1 := min_le_left _ _

theorem yWeight_nonneg (hP : P.Basic) (he : P.IsEndemic e) (hc : ∀ i, 0 < c i) (i : ι) :
    0 ≤ TwoStage.secondStage P.toParams c e i / (P.α i * e.a i) := by
  have hd := hP.endemic_mem_domain he
  exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le
    (mul_nonneg (mul_nonneg (hd j).1.le (hP.WI_nonneg j i)) (hd i).2.2.1.le))
    (mul_pos (hP.α_pos i) (hd i).2.1).le

/-- Every part of `V` is nonnegative and at most `V`. -/
theorem parts_le (hP : P.Valid) (he : P.IsEndemic e) (hc : ∀ i, 0 < c i) (hS : S.Good P e)
    (hs : s ∈ P.domain) (i : ι) :
    c i * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i)) ≤ V P S c e s ∧
    c i * (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i)) ≤ V P S c e s ∧
    c i * e.a i * mix (P.unitsAt e i).θ (s.y i / e.y i) (s.a i / e.a i) ≤ V P S c e s ∧
    c i * Params.size e i * storage (S.w₀ i) (S.w₁ i) (S.ρ i) (P.unitsAt e i).zs (S.m₁ i)
      (P.zt e s i) ≤ V P S c e s := by
  have hd := hP.endemic_mem_domain he
  have h : ∀ i, 0 ≤ c i * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i)) ∧
      0 ≤ c i * (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i)) ∧
      0 ≤ TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
        * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i)) ∧
      0 ≤ c i * e.a i * mix (P.unitsAt e i).θ (s.y i / e.y i) (s.a i / e.a i) ∧
      0 ≤ c i * Params.size e i * storage (S.w₀ i) (S.w₁ i) (S.ρ i) (P.unitsAt e i).zs (S.m₁ i)
        (P.zt e s i) := fun i => by
    obtain ⟨X0, A0, Y0, -⟩ := hd i
    obtain ⟨x0, a0, y0, -⟩ := hs i
    obtain ⟨g0, g1, g2, g3, -⟩ := hS i
    exact ⟨mul_nonneg (hc i).le (goh_nonneg X0 x0), mul_nonneg (hc i).le (goh_nonneg A0 a0),
      mul_nonneg (yWeight_nonneg hP.toBasic he hc i) (goh_nonneg Y0 y0),
      mul_nonneg (mul_pos (hc i) A0).le (mix_nonneg (Params.θ_pos hP i) (Params.θ_le_one i)
        (div_pos y0 Y0) (div_pos a0 A0)),
      mul_nonneg (mul_pos (hc i) (Params.size_pos hP.toBasic he i)).le (storage_nonneg (Params.zs_pos hP.toBasic he (hP.δ_pos i))
        g3 g0.le g1 g2.le (Params.zt_pos hP.toBasic he (hP.δ_pos i) hs))⟩
  have h1 := Finset.single_le_sum (f := fun i =>
      c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
        + (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i)))
      + TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
        * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
      + c i * e.a i * mix (P.unitsAt e i).θ (s.y i / e.y i) (s.a i / e.a i)
      + c i * Params.size e i
        * storage (S.w₀ i) (S.w₁ i) (S.ρ i) (P.unitsAt e i).zs (S.m₁ i) (P.zt e s i))
    (fun i _ => by
      obtain ⟨k1, k2, k3, k4, k5⟩ := h i
      rw [mul_add]; positivity) (Finset.mem_univ i)
  obtain ⟨k1, k2, k3, k4, k5⟩ := h i
  change _ ≤ V P S c e s at h1
  simp only [mul_add] at h1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem V_self (hP : P.Valid) (he : P.IsEndemic e) (hS : S.Good P e) : V P S c e e = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  obtain ⟨-, -, -, g3, g4, -⟩ := hS i
  rw [← Params.zs_units hP.toBasic he (hP.δ_pos i), storage_self (Params.zs_pos hP.toBasic he (hP.δ_pos i)) g3 g4]
  simp [div_self X0.ne', div_self A0.ne', div_self Y0.ne', mix_self]

omit [Fintype ι] in
/-- States that agree in `x`, `a` and `z` agree. -/
theorem state_ext {s s' : State ι} (h : ∀ i, s.x i = s'.x i ∧ s.a i = s'.a i ∧ s.z i = s'.z i) :
    s = s' := by
  refine Prod.ext (funext fun i => (h i).2.1) (Prod.ext (funext fun i => ?_)
    (funext fun i => (h i).2.2))
  change s.y i = s'.y i
  linarith [s.sum_eq_one i, s'.sum_eq_one i, (h i).1, (h i).2.1, (h i).2.2]

theorem Params.zt_eq_iff (hP : P.Basic) (he : P.IsEndemic e) {i : ι} (hδ : 0 < P.δ i) :
    P.zt e s i = (P.unitsAt e i).zs ↔ s.z i = e.z i := by
  rw [Params.zs_units hP he hδ, Params.zt, Params.zt, div_left_inj₀ (Params.size_pos hP he i).ne',
    add_left_inj]

theorem V_pos (hP : P.Valid) (he : P.IsEndemic e) (hc : ∀ i, 0 < c i) (hS : S.Good P e)
    (hs : s ∈ P.domain) (hne : s ≠ e) : 0 < V P S c e s := by
  obtain ⟨i, hi⟩ : ∃ i, ¬(s.x i = e.x i ∧ s.a i = e.a i ∧ s.z i = e.z i) := by
    by_contra! h
    exact hne (state_ext h)
  obtain ⟨X0, A0, -, -⟩ := hP.endemic_mem_domain he i
  obtain ⟨x0, a0, -, -⟩ := hs i
  obtain ⟨g0, g1, g2, g3, -⟩ := hS i
  obtain ⟨h1, h2, -, h4⟩ := parts_le hP he hc hS hs i
  by_cases hx : s.x i = e.x i
  · by_cases ha : s.a i = e.a i
    · refine (mul_pos (mul_pos (hc i) (Params.size_pos hP.toBasic he i)) (storage_pos (Params.zs_pos hP.toBasic he (hP.δ_pos i))
        g3 g0 g1 g2 (Params.zt_pos hP.toBasic he (hP.δ_pos i) hs) fun h => ?_)).trans_le h4
      exact hi ⟨hx, ha, (Params.zt_eq_iff hP.toBasic he (hP.δ_pos i)).1 h⟩
    · exact (mul_pos (hc i) (goh_pos A0 a0 ha)).trans_le h2
  · exact (mul_pos (hc i) (goh_pos X0 x0 hx)).trans_le h1

section Continuity

variable (hP : P.Valid) (he : P.IsEndemic e)

include hP he

omit [Fintype ι] hP he in
theorem continuous_zt (i : ι) : Continuous fun s => P.zt e s i :=
  ((Latency.State.continuous_z i).add continuous_const).div_const _

theorem continuousOn_V (hS : S.Good P e) : ContinuousOn (V P S c e) P.domain := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  obtain ⟨-, -, -, g3, -⟩ := hS i
  have hx := (Latency.State.continuous_x i).continuousOn (s := P.domain)
  have ha := (Latency.State.continuous_a i).continuousOn (s := P.domain)
  have hy := (Latency.State.continuous_y i).continuousOn (s := P.domain)
  have hG : ∀ {f : State ι → ℝ} {r : ℝ}, 0 < r → ContinuousOn f P.domain →
      (∀ s ∈ P.domain, 0 < f s) →
      ContinuousOn (fun s => f s - r - r * Real.log (f s / r)) P.domain := fun hr hf h0 =>
    (hf.sub continuousOn_const).sub (continuousOn_const.mul
      ((hf.div_const _).log fun s hs => (div_pos (h0 s hs) hr).ne'))
  refine (((continuousOn_const.mul ((hG X0 hx fun s hs => (hs i).1).add
    (hG A0 ha fun s hs => (hs i).2.1))).add (continuousOn_const.mul
    (hG Y0 hy fun s hs => (hs i).2.2.1))).add (continuousOn_const.mul
    (continuousOn_mix (Params.θ_pos hP i) (Params.θ_le_one i) (hy.div_const _) (ha.div_const _)
      (fun s hs => div_pos (hs i).2.2.1 Y0) fun s hs => div_pos (hs i).2.1 A0))).add
    (continuousOn_const.mul ?_)
  exact (continuousOn_storage (Params.zs_pos hP.toBasic he (hP.δ_pos i)) g3).comp
    (continuous_zt i).continuousOn fun s hs => Params.zt_pos hP.toBasic he (hP.δ_pos i) hs

theorem continuousOn_Vdot (hS : S.Good P e) : ContinuousOn (Vdot P S c e) P.domain := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  obtain ⟨-, -, -, g3, -⟩ := hS i
  have hF := P.contDiff_field.continuous
  have hx := (Latency.State.continuous_x i).continuousOn (s := P.domain)
  have ha := (Latency.State.continuous_a i).continuousOn (s := P.domain)
  have hy := (Latency.State.continuous_y i).continuousOn (s := P.domain)
  have hda : ContinuousOn (fun s => P.toParams.da s i) P.domain :=
    ((Latency.State.continuous_a i).comp hF).continuousOn
  have hdy : ContinuousOn (fun s => P.toParams.dy s i) P.domain :=
    ((Latency.State.continuous_y i).comp hF).continuousOn
  have hdz : ContinuousOn (fun s => P.dz s i) P.domain :=
    ((Latency.State.continuous_z i).comp hF).continuousOn
  have hra : ∀ s ∈ P.domain, 0 < s.a i / e.a i := fun s hs => div_pos (hs i).2.1 A0
  have hry : ∀ s ∈ P.domain, 0 < s.y i / e.y i := fun s hs => div_pos (hs i).2.2.1 Y0
  have hq : ContinuousOn (fun s : State ι => s.a i / e.a i / (s.y i / e.y i)) P.domain :=
    (ha.div_const _).div (hy.div_const _) fun s hs => (hry s hs).ne'
  have hslope : ContinuousOn (fun s => S.slopeAt P e s i) P.domain :=
    (continuousOn_slope (Params.zs_pos hP.toBasic he (hP.δ_pos i)) g3).comp (continuous_zt i).continuousOn
      fun s hs => Params.zt_pos hP.toBasic he (hP.δ_pos i) hs
  have hθ := Params.θ_pos (e := e) hP i
  have hθ1 := Params.θ_le_one (P := P) (e := e) i
  have hden : ContinuousOn (fun s : State ι =>
      1 / (1 + (P.unitsAt e i).θ * (s.a i / e.a i / (s.y i / e.y i) - 1))) P.domain := by
    refine continuousOn_const.div (continuousOn_const.add
      (continuousOn_const.mul (hq.sub continuousOn_const))) fun s hs => ne_of_gt ?_
    have := mul_pos hθ (div_pos (hra s hs) (hry s hs))
    change 0 < 1 + (P.unitsAt e i).θ * (s.a i / e.a i / (s.y i / e.y i) - 1)
    linarith
  exact (((continuousOn_const.mul (((continuousOn_const.sub (continuousOn_const.div hx
      fun s hs => (hs i).1.ne')).mul ((hda.add hdy).add hdz).neg).add
      ((continuousOn_const.sub (continuousOn_const.div ha fun s hs => (hs i).2.1.ne')).mul
        hda))).add
    (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.div hy
      fun s hs => (hs i).2.2.1.ne')).mul hdy))).add
    (continuousOn_const.mul ((continuousOn_const.sub hden).mul
      (((hda.div_const _).div (ha.div_const _) fun s hs => (hra s hs).ne').sub
        ((hdy.div_const _).div (hy.div_const _) fun s hs => (hry s hs).ne'))))).add
    (continuousOn_const.mul (hslope.mul hdz))

/-- `Vdot` is the derivative of `V` along solutions. -/
theorem hasDerivWithinAt_V (hS : S.Good P e) {u : ℝ → State ι} (hu : Solves P.field u) {t : ℝ}
    (ht : 0 ≤ t) (hut : u t ∈ P.domain) :
    HasDerivWithinAt (fun τ => V P S c e (u τ)) (Vdot P S c e (u t)) (Ici 0) t := by
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  obtain ⟨x0, a0, y0, -⟩ := hut i
  obtain ⟨-, -, -, g3, -⟩ := hS i
  have hM := Params.size_pos hP.toBasic he i
  have hx := Latency.State.hasDerivWithinAt_x (hu t ht) i
  have ha := Latency.State.hasDerivWithinAt_a (hu t ht) i
  have hy := Latency.State.hasDerivWithinAt_y (hu t ht) i
  have hz := ((Latency.State.hasDerivWithinAt_z (hu t ht) i).add_const (P.μ i / P.δ i)).div_const
    (Params.size e i)
  have hG : ∀ {f : ℝ → ℝ} {f' r : ℝ}, 0 < r → HasDerivWithinAt f f' (Ici 0) t → 0 < f t →
      HasDerivWithinAt (fun τ => f τ - r - r * Real.log (f τ / r)) ((1 - r / f t) * f') (Ici 0) t :=
    fun {f f' r} hr hf h0 => by
      refine ((hf.sub_const r).sub (((hf.div_const r).log (div_pos h0 hr).ne').const_mul r)).congr_deriv ?_
      field_simp
  have h1 := (((hG X0 hx x0).add (hG A0 ha a0)).const_mul (c i)).add ((hG Y0 hy y0).const_mul
    (TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)))
  have h2 := (hasDerivWithinAt_mix (Params.θ_pos (e := e) hP i) (Params.θ_le_one i)
    (hy.div_const (e.y i)) (ha.div_const (e.a i)) (div_pos y0 Y0) (div_pos a0 A0)).const_mul
    (c i * e.a i)
  have h3 := ((hasDerivAt_storage (w₀ := S.w₀ i) (w₁ := S.w₁ i) (ρ := S.ρ i) (Params.zs_pos hP.toBasic he (hP.δ_pos i)) g3
    (Params.zt_pos hP.toBasic he (hP.δ_pos i) hut)).comp_hasDerivWithinAt t hz).const_mul (c i * Params.size e i)
  refine ((h1.add h2).add h3).congr_deriv ?_
  unfold cityDot Stores.slopeAt
  have h4 : ∀ g d : ℝ, c i * Params.size e i * (g * (d / Params.size e i)) = c i * (g * d) :=
    fun g d => by field_simp
  rw [h4]
  rfl

end Continuity

/-- **The sets `V ≤ C` keep away from the boundary.** -/
theorem exists_compact_sublevel (hP : P.Valid) (he : P.IsEndemic e) (hc : ∀ i, 0 < c i)
    (hS : S.Good P e) (b : ι → ℝ) (C : ℝ) :
    ∃ K ⊆ {s | s ∈ admissible ι ∧ s ∈ P.domain ∧ ∀ i, s.x i ≤ b i}, IsCompact K ∧
      ∀ s ∈ {s | s ∈ admissible ι ∧ s ∈ P.domain ∧ ∀ i, s.x i ≤ b i}, V P S c e s ≤ C → s ∈ K := by
  have hd := hP.endemic_mem_domain he
  -- lower bounds for the four numbers of a city
  have key : ∀ i, ∃ η > 0, ∀ s ∈ admissible ι, s ∈ P.domain → V P S c e s ≤ C →
      η ≤ s.x i ∧ η ≤ s.a i ∧ η ≤ s.y i ∧ η ≤ P.zt e s i := fun i => by
    obtain ⟨X0, A0, Y0, -⟩ := hd i
    obtain ⟨g0, g1, g2, g3, -⟩ := hS i
    have hM := Params.size_pos hP.toBasic he i
    have hca := mul_pos (hc i) A0
    have hcM := mul_pos (hc i) hM
    obtain ⟨η₄, h₄, hz⟩ := storage_lower (Params.zs_pos hP.toBasic he (hP.δ_pos i)) g3 g0 g1 g2.le
      (C / (c i * Params.size e i))
    obtain ⟨η₁, hη₁⟩ : ∃ η, η = e.x i * Real.exp (-(C / c i / e.x i + 1)) := ⟨_, rfl⟩
    obtain ⟨η₂, hη₂⟩ : ∃ η, η = e.a i * Real.exp (-(C / c i / e.a i + 1)) := ⟨_, rfl⟩
    have h₁ : 0 < η₁ := by rw [hη₁]; positivity
    have h₂ : 0 < η₂ := by rw [hη₂]; positivity
    obtain ⟨η₃, h₃, hy⟩ := mix_lower (Params.θ_pos (e := e) hP i) (Params.θ_le_one i) (b := 1 / e.a i)
      (div_pos h₂ A0) (C / (c i * e.a i))
    refine ⟨min (min η₁ η₂) (min (η₃ * e.y i) η₄),
      lt_min (lt_min h₁ h₂) (lt_min (mul_pos h₃ Y0) h₄), fun s hadm hs hV => ?_⟩
    obtain ⟨x0, a0, y0, -⟩ := hs i
    obtain ⟨k1, k2, k3, k4⟩ := parts_le hP he hc hS hs i
    have ha : η₂ ≤ s.a i := by
      rw [hη₂]
      exact goh_lower A0 a0 ((le_div_iff₀' (hc i)).2 (k2.trans hV))
    have ha1 : s.a i ≤ 1 := by
      linarith [s.sum_eq_one i, (hadm i).1, (hadm i).2.2.1, (hadm i).2.2.2]
    refine ⟨(min_le_left _ _).trans ((min_le_left _ _).trans ?_),
      (min_le_left _ _).trans ((min_le_right _ _).trans ha),
      (min_le_right _ _).trans ((min_le_left _ _).trans ?_),
      (min_le_right _ _).trans ((min_le_right _ _).trans ?_)⟩
    · rw [hη₁]
      exact goh_lower X0 x0 ((le_div_iff₀' (hc i)).2 (k1.trans hV))
    · rw [← le_div_iff₀ Y0]
      exact hy _ (s.a i / e.a i) (div_pos y0 Y0) (div_le_div_of_nonneg_right ha A0.le)
        (div_le_div_of_nonneg_right ha1 A0.le) ((le_div_iff₀' hca).2 (k3.trans hV))
    · exact hz _ (Params.zt_pos hP.toBasic he (hP.δ_pos i) hs) ((le_div_iff₀' hcM).2 (k4.trans hV))
  choose η hη hlow using key
  refine ⟨admissible ι ∩ ⋂ i, ({s | η i ≤ s.x i} ∩ ({s | η i ≤ s.a i} ∩ ({s | η i ≤ s.y i}
      ∩ ({s | η i ≤ P.zt e s i} ∩ {s | s.x i ≤ b i})))), ?_, ?_, ?_⟩
  · rintro s ⟨hadm, hs⟩
    rw [mem_iInter] at hs
    refine ⟨hadm, fun i => ?_, fun i => (hs i).2.2.2.2⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := hs i
    refine ⟨(hη i).trans_le h1, (hη i).trans_le h2, (hη i).trans_le h3, ?_⟩
    have h5 : 0 < P.zt e s i := (hη i).trans_le h4
    have h6 := (div_pos_iff_of_pos_right (Params.size_pos hP.toBasic he i)).1 h5
    have h7 := hP.δ_pos i
    calc 0 < P.δ i * (s.z i + P.μ i / P.δ i) := mul_pos h7 h6
      _ = _ := by field_simp
  · exact Latency.isCompact_admissible.inter_right (isClosed_iInter fun i =>
      (isClosed_le continuous_const (Latency.State.continuous_x i)).inter
      ((isClosed_le continuous_const (Latency.State.continuous_a i)).inter
      ((isClosed_le continuous_const (Latency.State.continuous_y i)).inter
      ((isClosed_le continuous_const (continuous_zt i)).inter
      (isClosed_le (Latency.State.continuous_x i) continuous_const)))))
  · rintro s ⟨hadm, hs, hb⟩ hV
    refine ⟨hadm, mem_iInter.2 fun i => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hlow i s hadm hs hV
    exact ⟨h1, h2, h3, h4, hb i⟩

/-! ### `V` decreases -/

theorem Vdot_self (he : P.IsEndemic e) : Vdot P S c e e = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : P.toParams.da e i = 0 := congrFun (congrArg Prod.fst he.2.2) i
  have h2 : P.toParams.dy e i = 0 := congrFun (congrArg (fun p => p.2.1) he.2.2) i
  have h3 : P.dz e i = 0 := congrFun (congrArg (fun p => p.2.2) he.2.2) i
  simp [cityDot, h1, h2, h3]

/-- **`V` strictly decreases** at every state of its domain with `x i ≤ 2 * x₀ i - x* i`, except the
equilibrium. -/
theorem Vdot_neg (hP : P.Valid) (he : P.IsEndemic e) (hc0 : ∀ i, 0 < c i)
    (hc : ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
      = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i))) (hS : S.Good P e)
    (hs : s ∈ P.domain) (hx : ∀ i, s.x i ≤ 2 * P.x₀ i - e.x i) (hne : s ≠ e) :
    Vdot P S c e s < 0 := by
  have hd := hP.endemic_mem_domain he
  -- one city
  have hcity : ∀ i, ¬(s.x i / e.x i = 1 ∧ s.a i / e.a i = 1 ∧ s.y i / e.y i = 1 ∧
      P.zt e s i = (P.unitsAt e i).zs) → 0 < (P.unitsAt e i).lossW (S.slopeAt P e s i)
        (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i) (P.zt e s i) := fun i hi => by
    obtain ⟨X0, A0, Y0, -⟩ := hd i
    obtain ⟨x0, a0, y0, -⟩ := hs i
    obtain ⟨-, -, -, -, -, h⟩ := hS i
    have hξ := Params.isEndemic_ratio hP.toBasic he i
    refine h _ _ _ _ (div_pos x0 X0) (div_pos a0 A0) (div_pos y0 Y0) (Params.zt_pos hP.toBasic he (hP.δ_pos i) hs) ?_
      (Params.sum_units hP.toBasic he (hP.δ_pos i) s) hi
    have h1 : (P.unitsAt e i).R = P.x₀ i / e.x i := by
      rw [Params.unitsAt, Params.Valid.units_R i hξ.1, one_div_div]
    have h2 : 2 * (P.x₀ i / e.x i) - 1 = (2 * P.x₀ i - e.x i) / e.x i := by field_simp
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (hx i) X0.le
  have hnn : ∀ i, 0 ≤ (P.unitsAt e i).lossW (S.slopeAt P e s i)
        (s.x i / e.x i) (s.a i / e.a i) (s.y i / e.y i) (P.zt e s i) := fun i => by
    by_cases hi : s.x i / e.x i = 1 ∧ s.a i / e.a i = 1 ∧ s.y i / e.y i = 1 ∧
      P.zt e s i = (P.unitsAt e i).zs
    · obtain ⟨-, -, -, g3, g4, -⟩ := hS i
      have h1 : S.slopeAt P e s i = 0 := by
        rw [Stores.slopeAt, hi.2.2.2, slope, min_self, min_eq_right g4,
          div_self (Params.zs_pos hP.toBasic he (hP.δ_pos i)).ne', div_self g3.ne']
        simp
      rw [h1, hi.1, hi.2.1, hi.2.2.1]
      simp [Units.lossW, hfun]
    · exact (hcity i hi).le
  obtain ⟨i, hi⟩ : ∃ i, ¬(s.x i / e.x i = 1 ∧ s.a i / e.a i = 1 ∧ s.y i / e.y i = 1 ∧
      P.zt e s i = (P.unitsAt e i).zs) := by
    by_contra! h
    refine hne (state_ext fun i => ?_)
    obtain ⟨h1, h2, -, h4⟩ := h i
    exact ⟨(div_eq_one_iff_eq (hd i).1.ne').1 h1, (div_eq_one_iff_eq (hd i).2.1.ne').1 h2,
      (Params.zt_eq_iff hP.toBasic he (hP.δ_pos i)).1 h4⟩
  have hw : ∀ i, 0 < P.Γ i * Params.size e i := fun i =>
    mul_pos (hP.Γ_pos i) (Params.size_pos hP.toBasic he i)
  refine (Vdot_le hP he hc0 hc hs).trans_lt (neg_neg_of_pos ?_)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hc0 i).le (mul_nonneg (hw i).le (hnn i)))
    ⟨i, Finset.mem_univ i, mul_pos (hc0 i) (mul_pos (hw i) (hcity i hi))⟩

/-- The weights `c i` of `V`. -/
theorem exists_weights (hP : P.Basic) (he : P.IsEndemic e) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
        = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i)) := by
  have : Nonempty ι := ⟨he.2.1.choose⟩
  have hd := hP.endemic_mem_domain he
  have h1 := fun i j => mul_nonneg (hP.WA_nonneg i j) (hd j).2.1.le
  have h2 := fun i j => mul_nonneg (hP.WI_nonneg i j) (hd j).2.2.1.le
  refine exists_balancing_weights (A := fun i j => e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
    hP.irreducible (fun i j => mul_nonneg (hd i).1.le (add_nonneg (h1 i j) (h2 i j)))
    fun i j h => mul_pos (hd i).1 ?_
  have h' : 0 < P.WA i j + P.WI i j := h
  rcases (hP.WA_nonneg i j).eq_or_lt with h | h
  · exact add_pos_of_nonneg_of_pos (h1 i j) (mul_pos (by linarith) (hd j).2.2.1)
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hd j).2.1) (h2 i j)

/-! ### The theorem -/

/-- **The equilibrium with infection** is unique, stable, and attracts every solution with infection, if
every city satisfies (d) or (e). -/
theorem globallyStable (hP : P.Valid) (he : P.IsEndemic e)
    (hC : ∀ i, P.CondD i ∨ P.CondE i (e.x i / P.x₀ i)) : P.GloballyStable e := by
  have : Nonempty ι := ⟨he.2.1.choose⟩
  have hd := hP.endemic_mem_domain he
  obtain ⟨S, hS⟩ := exists_stores (P := P) (e := e) fun i =>
    hP.hasStore i (Params.isEndemic_ratio hP.toBasic he i).1 (Params.isEndemic_ratio hP.toBasic he i).2 (hC i)
  obtain ⟨c, hc0, hc⟩ := exists_weights hP.toBasic he
  obtain ⟨b, hb⟩ : ∃ b : ι → ℝ, b = fun i => 2 * P.x₀ i - e.x i := ⟨_, rfl⟩
  have hbx : ∀ i, P.x₀ i < b i := fun i => by
    rw [hb]; linarith [hP.x_lt_x₀ he i]
  have hmin : ∀ s ∈ P.domain, s ≠ e → V P S c e e < V P S c e s := fun s hs hne => by
    rw [V_self hP he hS]; exact V_pos hP he hc0 hS hs hne
  have hneg : ∀ s ∈ P.domain, (∀ i, s.x i ≤ b i) → s ≠ e → Vdot P S c e s < 0 := fun s hs hx hne =>
    Vdot_neg hP he hc0 hc hS hs (fun i => by have := hx i; rwa [hb] at this) hne
  have hle : ∀ s ∈ P.domain, (∀ i, s.x i ≤ b i) → Vdot P S c e s ≤ 0 := fun s hs hx => by
    rcases eq_or_ne s e with rfl | hne
    · exact (Vdot_self he).le
    · exact (hneg s hs hx hne).le
  have hconv : ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι →
      u 0 ∈ P.toParams.infected → Tendsto u atTop (𝓝 e) := by
    intro u hu h0 h1
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_all.2 fun i =>
      hP.eventually_x_lt hu h0 (hbx i)).and (eventually_gt_atTop (0 : ℝ)))
    have hT0 : 0 < T := (hT T le_rfl).2
    have hdom := fun t (ht : T ≤ t) => hP.domain_of_infected hu h0 h1 (hT0.trans_le ht)
    refine tendsto_of_strictLyapunov (t₀ := T)
      (G := {s | s ∈ admissible ι ∧ s ∈ P.domain ∧ ∀ i, s.x i ≤ b i})
      ((continuousOn_V (c := c) hP he hS).mono fun s hs => hs.2.1)
      ((continuousOn_Vdot (c := c) hP he hS).mono fun s hs => hs.2.1)
      (fun s hs => hmin s hs.2.1) (exists_compact_sublevel hP he hc0 hS b)
      (fun s hs => hle s hs.2.1 hs.2.2) (fun s hs => hneg s hs.2.1 hs.2.2)
      (fun t ht => ⟨hP.stays_admissible hu h0 (hT0.le.trans ht), hdom t ht,
        fun i => ((hT t ht).1 i).le⟩)
      fun t ht => (hasDerivWithinAt_V hP he hS hu (hT0.le.trans ht) (hdom t ht)).mono
        (Ici_subset_Ici.2 hT0.le)
  refine ⟨fun e' he' => tendsto_nhds_unique tendsto_const_nhds
    (hconv _ (solves_const he'.2.2) he'.1 he'.2.1), fun ε hε => ?_, hconv⟩
  -- stability
  obtain ⟨η, hη, hstab⟩ := stable_of_antitone (P.isOpen_domain.mem_nhds hd)
    (continuousOn_V (c := c) hP he hS) hmin hε
  have hG : P.domain ∩ ⋂ i, {s | s.x i < b i} ∈ 𝓝 e :=
    (P.isOpen_domain.inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt (Latency.State.continuous_x i) continuous_const)).mem_nhds
      ⟨hd, mem_iInter.2 fun i => (hP.x_lt_x₀ he i).trans (hbx i)⟩
  obtain ⟨η', hη', hball⟩ := Metric.mem_nhds_iff.1 hG
  refine ⟨min η η', lt_min hη hη', fun u hu h0 hdist => ?_⟩
  obtain ⟨h1, h2⟩ := hball (hdist.trans_le (min_le_right _ _))
  rw [mem_iInter] at h2
  have hI : u 0 ∈ P.toParams.infected :=
    ⟨Classical.arbitrary ι, Or.inl (h1 _).2.1.ne'⟩
  have hdom : ∀ t, 0 ≤ t → u t ∈ P.domain := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact h1
    · exact hP.domain_of_infected hu h0 hI ht
  refine hstab u hu.continuousOn ?_ (hdist.trans_le (min_le_left _ _))
  have hder := fun τ (hτ : 0 ≤ τ) => hasDerivWithinAt_V (c := c) hP he hS hu hτ (hdom τ hτ)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun τ hτ => (hder τ hτ).continuousWithinAt)
    (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset)
    fun τ hτ => hle _ (hdom τ (interior_subset hτ)) fun i =>
      (hP.x_lt_of_lt hu h0 (hbx i).le (h2 i) (interior_subset hτ)).le

/-- **The theorem**, exactly as stated in `SIRS/VaccinatedNetwork/Statement.lean`. -/
theorem networkTheorem : NetworkTheorem := fun _ _ hP =>
  ⟨hP.hasSolutions, fun hR => ⟨hP.exists_isEndemic hR, fun _ he hC => globallyStable hP he hC⟩⟩

/-- **The theorem with conditions on the rates alone.** -/
theorem ratesTheorem : RatesTheorem := fun _ P hP hC hR => by
  obtain ⟨e, he⟩ := hP.exists_isEndemic hR
  refine ⟨e, he, globallyStable hP he fun i => (hC i).imp_right fun h => ?_⟩
  exact hP.condE_of_condE' i (Params.isEndemic_ratio hP.toBasic he i).1 (Params.isEndemic_ratio hP.toBasic he i).2 h

/-- The hypotheses can be satisfied: the ring of three cities of `SIRS/VaccinatedNetwork/Example.lean`
has a globally stable equilibrium with infection. -/
theorem Examples.ringSlow_globallyStable :
    ∃ e, ringSlow.IsEndemic e ∧ ringSlow.GloballyStable e :=
  ratesTheorem 3 ringSlow ringSlow_valid (fun i => Or.inl (ringSlow_condD i)) ringSlow_R0

end SIRS.VaccinatedNetwork
