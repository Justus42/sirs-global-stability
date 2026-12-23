module

public import SIRS.VaccinatedNetwork.Clock
public import SIRS.VaccinatedNetwork.Main

@[expose] public section

/-!
# One function per city is enough

`Cert` lists what a function `E` of the state (and of the two additional variables of
`SIRS/VaccinatedNetwork/Clock.lean`) has to satisfy in city `i`. The point is `Cert.le`: together with the
usual function `c i * (G (x i) + G (a i)) + q i / (α i * a* i) * G (y i)` its derivative is at most
`flow i`, and the `flow i` add up to zero over all cities (`sum_flow`).

`globallyStable_of_cert`: if every city has such a function, the equilibrium with infection is globally
stable. Nothing is assumed about how the functions look, so different cities may use different ones.
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

variable {ι : Type*} [Fintype ι]

/-- The contribution of city `i` to the derivative of the usual function. -/
noncomputable def base (P : Params ι) (c : ι → ℝ) (e s : State ι) (i : ι) : ℝ :=
  c i * ((1 - e.x i / s.x i) * -(P.toParams.da s i + P.toParams.dy s i + P.dz s i)
      + (1 - e.a i / s.a i) * P.toParams.da s i)
    + TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
      * ((1 - e.y i / s.y i) * P.toParams.dy s i)

/-- The terms that cancel when all cities are added. -/
noncomputable def flow (P : Params ι) (c : ι → ℝ) (e s : State ι) (i : ι) : ℝ :=
  c i * ∑ j, (e.x i * P.WA i j * e.a j * (s.a j / e.a j - Real.log (s.a j / e.a j))
            + e.x i * P.WI i j * e.y j * (s.y j / e.y j - Real.log (s.y j / e.y j)))
        - c i * (e.x i * P.toParams.force e i * (s.a i / e.a i - Real.log (s.a i / e.a i)))
        + TwoStage.secondStage P.toParams c e i * ((s.a i / e.a i - Real.log (s.a i / e.a i))
          - (s.y i / e.y i - Real.log (s.y i / e.y i)))

theorem sum_flow {P : Params ι} {c : ι → ℝ} {e : State ι}
    (hc : ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
      = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i))) (s : State ι) :
    ∑ i, flow P c e s i = 0 := by
  unfold flow
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : c i * (e.x i * P.toParams.force e i)
      = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i)) := by
    rw [← hc i, TwoStage.Params.force, Finset.mul_sum, Finset.mul_sum]
  have h2 : c i * (e.x i * P.toParams.force e i * (s.a i / e.a i - Real.log (s.a i / e.a i)))
      = c i * (e.x i * P.toParams.force e i) * (s.a i / e.a i - Real.log (s.a i / e.a i)) := by ring
  rw [h2, h1, TwoStage.secondStage, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  ring

/-- City `i` is at the equilibrium. -/
def AtRest (e : State ι) (q : Ext ι) (i : ι) : Prop :=
  q.1.x i = e.x i ∧ q.1.a i = e.a i ∧ q.1.z i = e.z i ∧ q.2.1 i = 1 ∧ q.2.2 i = 1

/-- What the function `E` of city `i`, with derivative `D`, has to satisfy. -/
structure Cert (K : Clock ι) (P : Params ι) (c : ι → ℝ) (e : State ι) (ξ : ℝ) (i : ι)
    (E D : Ext ι → ℝ) : Prop where
  cont : ContinuousOn E (K.region P e ξ)
  contD : ContinuousOn D (K.region P e ξ)
  deriv : ∀ v : ℝ → Ext ι, Solves (K.field P e) v → ∀ t, 0 ≤ t → v t ∈ K.region P e ξ →
    HasDerivWithinAt (fun τ => E (v τ)) (D (v t)) (Ici 0) t
  nonneg : ∀ q ∈ K.region P e ξ, 0 ≤ E q
  self : E (Clock.rest e) = 0
  eq_rest : ∀ q ∈ K.region P e ξ, q.1.x i = e.x i → q.1.a i = e.a i → E q = 0 → AtRest e q i
  le : ∀ q ∈ K.region P e ξ, base P c e q.1 i + D q ≤ flow P c e q.1 i
  eq : ∀ q ∈ K.region P e ξ, base P c e q.1 i + D q = flow P c e q.1 i → AtRest e q i

/-- The usual function of city `i`. -/
noncomputable def goh (P : Params ι) (c : ι → ℝ) (e s : State ι) (i : ι) : ℝ :=
  c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
        + (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i)))
      + TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)
        * (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))

variable {P : Params ι} {K : Clock ι} {c : ι → ℝ} {e : State ι} {ξ : ℝ}

omit [Fintype ι] in
theorem eq_rest_of_atRest {q : Ext ι} (h : ∀ i, AtRest e q i) : q = Clock.rest e :=
  Prod.ext (state_ext fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩)
    (Prod.ext (funext fun i => (h i).2.2.2.1) (funext fun i => (h i).2.2.2.2))

section Goh

variable (hP : P.Valid) (he : P.IsEndemic e) (hc0 : ∀ i, 0 < c i)

include hP he hc0

theorem goh_parts {s : State ι} (hs : s ∈ P.domain) (i : ι) :
    0 ≤ c i * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i)) ∧
    0 ≤ c i * (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i)) ∧
    c i * (s.x i - e.x i - e.x i * Real.log (s.x i / e.x i)) ≤ goh P c e s i ∧
    c i * (s.a i - e.a i - e.a i * Real.log (s.a i / e.a i)) ≤ goh P c e s i := by
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  obtain ⟨x0, a0, y0, -⟩ := hs i
  have h1 := mul_nonneg (hc0 i).le (goh_nonneg X0 x0)
  have h2 := mul_nonneg (hc0 i).le (goh_nonneg A0 a0)
  have h3 := mul_nonneg (yWeight_nonneg hP he hc0 i) (goh_nonneg Y0 y0)
  unfold goh
  exact ⟨h1, h2, by linarith, by linarith⟩

omit hc0 in
theorem continuousOn_goh (i : ι) : ContinuousOn (fun s => goh P c e s i) P.domain := by
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  have hx := (Latency.State.continuous_x i).continuousOn (s := P.domain)
  have ha := (Latency.State.continuous_a i).continuousOn (s := P.domain)
  have hy := (Latency.State.continuous_y i).continuousOn (s := P.domain)
  have hG : ∀ {f : State ι → ℝ} {r : ℝ}, 0 < r → ContinuousOn f P.domain →
      (∀ s ∈ P.domain, 0 < f s) →
      ContinuousOn (fun s => f s - r - r * Real.log (f s / r)) P.domain := fun hr hf h0 =>
    (hf.sub continuousOn_const).sub (continuousOn_const.mul
      ((hf.div_const _).log fun s hs => (div_pos (h0 s hs) hr).ne'))
  exact (continuousOn_const.mul ((hG X0 hx fun s hs => (hs i).1).add
    (hG A0 ha fun s hs => (hs i).2.1))).add (continuousOn_const.mul
    (hG Y0 hy fun s hs => (hs i).2.2.1))

omit hP he hc0 in
theorem continuousOn_base (i : ι) : ContinuousOn (fun s => base P c e s i) P.domain := by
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
  exact (continuousOn_const.mul (((continuousOn_const.sub (continuousOn_const.div hx
      fun s hs => (hs i).1.ne')).mul ((hda.add hdy).add hdz).neg).add
      ((continuousOn_const.sub (continuousOn_const.div ha fun s hs => (hs i).2.1.ne')).mul
        hda))).add
    (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.div hy
      fun s hs => (hs i).2.2.1.ne')).mul hdy))

omit hc0 in
theorem hasDerivWithinAt_goh {u : ℝ → State ι} {t : ℝ}
    (hu : HasDerivWithinAt u (P.field (u t)) (Ici 0) t) (hut : u t ∈ P.domain) (i : ι) :
    HasDerivWithinAt (fun τ => goh P c e (u τ) i) (base P c e (u t) i) (Ici 0) t := by
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  obtain ⟨x0, a0, y0, -⟩ := hut i
  have hx := Latency.State.hasDerivWithinAt_x hu i
  have ha := Latency.State.hasDerivWithinAt_a hu i
  have hy := Latency.State.hasDerivWithinAt_y hu i
  have hG : ∀ {f : ℝ → ℝ} {f' r : ℝ}, 0 < r → HasDerivWithinAt f f' (Ici 0) t → 0 < f t →
      HasDerivWithinAt (fun τ => f τ - r - r * Real.log (f τ / r)) ((1 - r / f t) * f') (Ici 0) t :=
    fun {f f' r} hr hf h0 => by
      refine ((hf.sub_const r).sub (((hf.div_const r).log (div_pos h0 hr).ne').const_mul r)).congr_deriv ?_
      field_simp
  exact (((hG X0 hx x0).add (hG A0 ha a0)).const_mul (c i)).add ((hG Y0 hy y0).const_mul
    (TwoStage.secondStage P.toParams c e i / (P.α i * e.a i)))

end Goh

/-! ### The function of the whole network -/

/-- The function of the network. -/
noncomputable def total (P : Params ι) (c : ι → ℝ) (e : State ι) (E : ι → Ext ι → ℝ) (q : Ext ι) : ℝ :=
  ∑ i, (goh P c e q.1 i + E i q)

/-- Its derivative. -/
noncomputable def totalDot (P : Params ι) (c : ι → ℝ) (e : State ι) (D : ι → Ext ι → ℝ) (q : Ext ι) : ℝ :=
  ∑ i, (base P c e q.1 i + D i q)

section Total

variable {E D : ι → Ext ι → ℝ} (hP : P.Valid) (he : P.IsEndemic e) (hc0 : ∀ i, 0 < c i)
  (hE : ∀ i, Cert K P c e ξ i (E i) (D i))

include hP he hE

theorem continuousOn_total : ContinuousOn (total P c e E) (K.region P e ξ) :=
  continuousOn_finsetSum _ fun i _ =>
    ((continuousOn_goh hP he i).comp continuousOn_fst fun q (h : q ∈ K.region P e ξ) => h.1).add (hE i).cont

omit hP he in
theorem continuousOn_totalDot : ContinuousOn (totalDot P c e D) (K.region P e ξ) :=
  continuousOn_finsetSum _ fun i _ =>
    ((continuousOn_base i).comp continuousOn_fst fun q (h : q ∈ K.region P e ξ) => h.1).add (hE i).contD

theorem hasDerivWithinAt_total {v : ℝ → Ext ι} (hv : Solves (K.field P e) v) {t : ℝ} (ht : 0 ≤ t)
    (hvt : v t ∈ K.region P e ξ) :
    HasDerivWithinAt (fun τ => total P c e E (v τ)) (totalDot P c e D (v t)) (Ici 0) t :=
  HasDerivWithinAt.fun_sum fun i _ =>
    (hasDerivWithinAt_goh hP he (Clock.hasDeriv_state hv ht) hvt.1 i).add ((hE i).deriv v hv t ht hvt)

theorem total_self : total P c e E (Clock.rest e) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨X0, A0, Y0, -⟩ := hP.endemic_mem_domain he i
  rw [(hE i).self]
  simp [goh, Clock.rest, div_self X0.ne', div_self A0.ne', div_self Y0.ne']

include hc0

theorem part_le_total {q : Ext ι} (hq : q ∈ K.region P e ξ) (i : ι) :
    0 ≤ goh P c e q.1 i + E i q ∧ goh P c e q.1 i + E i q ≤ total P c e E q := by
  have h : ∀ i, 0 ≤ goh P c e q.1 i + E i q := fun i => by
    obtain ⟨h1, -, h3, -⟩ := goh_parts hP he hc0 hq.1 i
    exact add_nonneg (h1.trans h3) ((hE i).nonneg q hq)
  exact ⟨h i, Finset.single_le_sum (f := fun i => goh P c e q.1 i + E i q) (fun i _ => h i)
    (Finset.mem_univ i)⟩

theorem total_pos {q : Ext ι} (hq : q ∈ K.region P e ξ) (hne : q ≠ Clock.rest e) :
    0 < total P c e E q := by
  obtain ⟨i, hi⟩ : ∃ i, ¬AtRest e q i := by
    by_contra! h
    exact hne (eq_rest_of_atRest h)
  obtain ⟨X0, A0, -, -⟩ := hP.endemic_mem_domain he i
  obtain ⟨x0, a0, -, -⟩ := hq.1 i
  obtain ⟨h1, h2, h3, h4⟩ := goh_parts hP he hc0 hq.1 i
  have h5 := (hE i).nonneg q hq
  refine lt_of_lt_of_le ?_ (part_le_total hP he hc0 hE hq i).2
  by_cases hx : q.1.x i = e.x i
  · by_cases ha : q.1.a i = e.a i
    · have : E i q ≠ 0 := fun h => hi ((hE i).eq_rest q hq hx ha h)
      have := h5.lt_of_ne' this
      linarith
    · have := mul_pos (hc0 i) (goh_pos A0 a0 ha)
      linarith
  · have := mul_pos (hc0 i) (goh_pos X0 x0 hx)
    linarith

omit hP he hc0 in
theorem totalDot_neg
    (hc : ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
      = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i)))
    {q : Ext ι} (hq : q ∈ K.region P e ξ) :
    totalDot P c e D q ≤ 0 ∧ (q ≠ Clock.rest e → totalDot P c e D q < 0) := by
  rw [← sum_flow hc q.1]
  refine ⟨Finset.sum_le_sum fun i _ => (hE i).le q hq, fun hne => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, ¬AtRest e q i := by
    by_contra! h
    exact hne (eq_rest_of_atRest h)
  exact Finset.sum_lt_sum (fun i _ => (hE i).le q hq)
    ⟨i, Finset.mem_univ i, ((hE i).le q hq).lt_of_ne fun h => hi ((hE i).eq q hq h)⟩

end Total

end SIRS.VaccinatedNetwork
