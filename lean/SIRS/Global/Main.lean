module

public import SIRS.Global.EntropyV
public import SIRS.Global.Weights
public import SIRS.Dynamics.ClassicalV
public import SIRS.FastWaning.Barrier

@[expose] public section

/-!
# Global stability for all rates and any number of cities

`globalStabilityConjecture`: a proof of `GlobalStabilityConjecture` as stated in `SIRS/Model.lean`.

* `Params.IsSolution.z_pos`, `x_pos`: from any time `t > 0` on, all fractions are positive.
* `y_lower_bound`: a bound on `V` keeps every `y i` away from zero (likewise `x i`).
* `V` stays finite as `z i → 0`, so the lower bound for `z i` comes from `z' = γ y - δ z` instead.
* `tendsto_of_isEndemic`: `V` strictly decreases, so every solution converges.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι} {u : ℝ → State ι}

/-- After any positive time there are immune people in every city. -/
theorem Params.IsSolution.z_pos (hP : P.Valid) (hu : P.IsSolution u) (h0 : (u 0).Admissible)
    (hy : (u 0).y ≠ 0) {t : ℝ} (ht : 0 < t) (i : ι) : 0 < (u t).z i := by
  refine ((hu.admissible hP.nonneg h0 ht.le).z_nonneg i).lt_of_ne' fun hz => ?_
  have h1 : HasDerivAt (fun τ => (u τ).z i) (P.dz (u t) i) t :=
    (State.hasDerivWithinAt_z (hu t ht.le) i).hasDerivAt (Ici_mem_nhds ht)
  have h2 : IsLocalMin (fun τ => (u τ).z i) t := by
    filter_upwards [Ici_mem_nhds ht] with τ hτ
    rw [hz]
    exact (hu.admissible hP.nonneg h0 hτ).z_nonneg i
  have h3 := h2.hasDerivAt_eq_zero h1
  have h4 := mul_pos (hP.γ_pos i) (hu.y_pos hP h0 hy ht i)
  simp only [Params.dz, hz, mul_zero, sub_zero] at h3
  exact h4.ne' h3

/-- After any positive time there are susceptible people in every city. -/
theorem Params.IsSolution.x_pos (hP : P.Valid) (hu : P.IsSolution u) (h0 : (u 0).Admissible)
    (hy : (u 0).y ≠ 0) {t : ℝ} (ht : 0 < t) (i : ι) : 0 < (u t).x i := by
  refine ((hu.admissible hP.nonneg h0 ht.le).x_nonneg i).lt_of_ne' fun hx => ?_
  have h1 : HasDerivAt (fun τ => (u τ).x i) (-(P.dy (u t) i + P.dz (u t) i)) t :=
    (State.hasDerivWithinAt_x (hu t ht.le) i).hasDerivAt (Ici_mem_nhds ht)
  have h2 : IsLocalMin (fun τ => (u τ).x i) t := by
    filter_upwards [Ici_mem_nhds ht] with τ hτ
    rw [hx]
    exact (hu.admissible hP.nonneg h0 hτ).x_nonneg i
  have h3 := h2.hasDerivAt_eq_zero h1
  have h4 := mul_pos (hP.δ_pos i) (hu.z_pos hP h0 hy ht i)
  simp only [Params.dy, Params.dz, hx, zero_mul] at h3
  linarith

/-! ### Scalar facts about the terms of `V` -/

theorem goh_nonneg {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : 0 ≤ r - a - a * Real.log (r / a) := by
  have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr ha)) ha.le
  rw [mul_sub, mul_div_cancel₀ _ ha.ne'] at this
  linarith

theorem goh_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hne : r ≠ a) :
    0 < r - a - a * Real.log (r / a) := by
  have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hr ha)
    fun h => hne ((div_eq_one_iff_eq ha.ne').1 h)) ha
  rw [mul_sub, mul_div_cancel₀ _ ha.ne'] at this
  linarith

/-- A bound on this term keeps `r` away from zero. -/
theorem goh_lower {a r C : ℝ} (ha : 0 < a) (hr : 0 < r) (h : r - a - a * Real.log (r / a) ≤ C) :
    a * Real.exp (-(C / a + 1)) ≤ r := by
  have h1 : -(C / a + 1) ≤ Real.log (r / a) := by
    have : -Real.log (r / a) - 1 ≤ C / a := by
      rw [le_div_iff₀ ha]
      linarith
    linarith
  have h2 := (Real.le_log_iff_exp_le (div_pos hr ha)).1 h1
  rw [le_div_iff₀ ha] at h2
  linarith

theorem zterm_eq {a r : ℝ} (ha : 0 < a) :
    r * Real.log (r / a) - r + a = a * entfun (r / a) := by
  unfold entfun
  field_simp

/-! ### The function `V` -/

/-- States with positive `x`, `y`, `z` in every city. -/
def Inner (ι : Type*) : Set (State ι) :=
  {s | (∀ i, 0 < s.x i) ∧ (∀ i, 0 < s.y i) ∧ ∀ i, 0 < s.z i}

/-- An endemic equilibrium has positive fractions everywhere. -/
theorem Params.IsEndemic.inner (hP : P.Valid) (he : P.IsEndemic e) : e ∈ Inner ι :=
  ⟨he.x_pos hP, he.y_pos hP, he.z_pos hP⟩

theorem continuousOn_entropyV (c : ι → ℝ) (he : e ∈ Inner ι) :
    ContinuousOn (entropyV c e) (Inner ι) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hx := (State.continuous_x (ι := ι) i).continuousOn (s := Inner ι)
  have hy := (State.continuous_y (ι := ι) i).continuousOn (s := Inner ι)
  have hz := (State.continuous_z (ι := ι) i).continuousOn (s := Inner ι)
  have hlx : ContinuousOn (fun s : State ι => Real.log (s.x i / e.x i)) (Inner ι) :=
    (hx.div_const _).log fun s hs => (div_pos (hs.1 i) (he.1 i)).ne'
  have hly : ContinuousOn (fun s : State ι => Real.log (s.y i / e.y i)) (Inner ι) :=
    (hy.div_const _).log fun s hs => (div_pos (hs.2.1 i) (he.2.1 i)).ne'
  have hlz : ContinuousOn (fun s : State ι => Real.log (s.z i / e.z i)) (Inner ι) :=
    (hz.div_const _).log fun s hs => (div_pos (hs.2.2 i) (he.2.2 i)).ne'
  exact continuousOn_const.mul
    ((((hx.sub continuousOn_const).sub (continuousOn_const.mul hlx)).add
      ((hy.sub continuousOn_const).sub (continuousOn_const.mul hly))).add
      (continuousOn_const.mul (((hz.mul hlz).sub hz).add continuousOn_const)))

theorem continuousOn_entropyVdot (P : Params ι) (c : ι → ℝ) (he : e ∈ Inner ι) :
    ContinuousOn (entropyVdot P c e) (Inner ι) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hx := (State.continuous_x (ι := ι) i).continuousOn (s := Inner ι)
  have hy := (State.continuous_y (ι := ι) i).continuousOn (s := Inner ι)
  have hz := (State.continuous_z (ι := ι) i).continuousOn (s := Inner ι)
  have hf := P.contDiff_field.continuous
  have hdy : ContinuousOn (fun s => P.dy s i) (Inner ι) :=
    ((continuous_apply i).comp (continuous_fst.comp hf)).continuousOn
  have hdz : ContinuousOn (fun s => P.dz s i) (Inner ι) :=
    ((continuous_apply i).comp (continuous_snd.comp hf)).continuousOn
  have hlz : ContinuousOn (fun s : State ι => Real.log (s.z i / e.z i)) (Inner ι) :=
    (hz.div_const _).log fun s hs => (div_pos (hs.2.2 i) (he.2.2 i)).ne'
  exact continuousOn_const.mul
    ((((continuousOn_const.sub (continuousOn_const.div hx fun s hs => (hs.1 i).ne')).mul
      (hdy.add hdz).neg).add
      ((continuousOn_const.sub (continuousOn_const.div hy fun s hs => (hs.2.1 i).ne')).mul
        hdy)).add ((continuousOn_const.mul hlz).mul hdz))

theorem entropyV_self (c : ι → ℝ) (he : e ∈ Inner ι) : entropyV c e e = 0 :=
  Finset.sum_eq_zero fun i _ => by
    simp [div_self (he.1 i).ne', div_self (he.2.1 i).ne', div_self (he.2.2 i).ne']

omit [Fintype ι] in
/-- The three terms of one city are nonnegative. -/
theorem entropy_terms_nonneg {s : State ι} (he : e ∈ Inner ι) (hs : s ∈ Inner ι) (i : ι) :
    0 ≤ s.x i - e.x i - e.x i * Real.log (s.x i / e.x i) ∧
    0 ≤ s.y i - e.y i - e.y i * Real.log (s.y i / e.y i) ∧
    0 ≤ e.y i * (s.z i * Real.log (s.z i / e.z i) - s.z i + e.z i) := by
  refine ⟨goh_nonneg (he.1 i) (hs.1 i), goh_nonneg (he.2.1 i) (hs.2.1 i),
    mul_nonneg (he.2.1 i).le ?_⟩
  rw [zterm_eq (he.2.2 i)]
  exact mul_nonneg (he.2.2 i).le (entfun_nonneg (div_pos (hs.2.2 i) (he.2.2 i)))

theorem entropyV_pos {c : ι → ℝ} (hc : ∀ i, 0 < c i) {s : State ι} (he : e ∈ Inner ι)
    (hs : s ∈ Inner ι) (hne : s ≠ e) : 0 < entropyV c e s := by
  obtain ⟨i, hi⟩ : ∃ i, s.x i ≠ e.x i ∨ s.y i ≠ e.y i := by
    by_contra! hall
    refine hne (Prod.ext (funext fun i => (hall i).2) (funext fun i => ?_))
    have := s.x_add_y_add_z i
    have := e.x_add_y_add_z i
    have := hall i
    change s.z i = e.z i
    linarith
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i, Finset.mem_univ i, mul_pos (hc i) ?_⟩
  · obtain ⟨h1, h2, h3⟩ := entropy_terms_nonneg he hs i
    exact mul_nonneg (hc i).le (add_nonneg (add_nonneg h1 h2) h3)
  · obtain ⟨h1, h2, h3⟩ := entropy_terms_nonneg he hs i
    rcases hi with h | h
    · linarith [goh_pos (he.1 i) (hs.1 i) h]
    · linarith [goh_pos (he.2.1 i) (hs.2.1 i) h]

/-- A bound on `V` keeps every `x i` and `y i` away from zero. There is no such bound for `z i`. -/
theorem exists_lower_bound_xy {c : ι → ℝ} (hc : ∀ i, 0 < c i) (he : e ∈ Inner ι) (C : ℝ) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧
      ∀ s ∈ Inner ι, entropyV c e s ≤ C → ∀ i, ε i ≤ s.x i ∧ ε i ≤ s.y i := by
  refine ⟨fun i => min (e.x i * Real.exp (-(C / c i / e.x i + 1)))
      (e.y i * Real.exp (-(C / c i / e.y i + 1))),
    fun i => lt_min (mul_pos (he.1 i) (Real.exp_pos _)) (mul_pos (he.2.1 i) (Real.exp_pos _)),
    fun s hs hV i => ?_⟩
  obtain ⟨h1, h2, h3⟩ := entropy_terms_nonneg he hs i
  have h4 := (Finset.single_le_sum (f := fun i => c i *
      ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
        + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
        + e.y i * (s.z i * Real.log (s.z i / e.z i) - s.z i + e.z i)))
    (fun j _ => by
      obtain ⟨h1, h2, h3⟩ := entropy_terms_nonneg he hs j
      exact mul_nonneg (hc j).le (add_nonneg (add_nonneg h1 h2) h3)) (Finset.mem_univ i)).trans hV
  rw [← le_div_iff₀' (hc i)] at h4
  exact ⟨(min_le_left _ _).trans (goh_lower (he.1 i) (hs.1 i) (by linarith)),
    (min_le_right _ _).trans (goh_lower (he.2.1 i) (hs.2.1 i) (by linarith))⟩

/-- **Convergence to a given endemic equilibrium**, for any number of cities and all rates. -/
theorem tendsto_of_isEndemic (hP : P.Valid) (he : P.IsEndemic e) (hu : P.IsSolution u)
    (h0 : (u 0).Admissible) (hy : (u 0).y ≠ 0) : Tendsto u atTop (𝓝 e) := by
  have heI : e ∈ Inner ι := he.inner hP
  obtain ⟨hex, hey, hez⟩ := id heI
  have : Nonempty ι := by
    by_contra h
    exact hy (funext fun i => (h ⟨i⟩).elim)
  obtain ⟨c, hc0, hc⟩ := exists_balancing_weights (A := fun i j => e.x i * P.W i j * e.y j)
    hP.irreducible
    (fun i j => mul_nonneg (mul_nonneg (hex i).le (hP.irreducible.nonneg i j)) (hey j).le)
    fun i j h => mul_pos (mul_pos (hex i) h) (hey j)
  have hneg : ∀ s ∈ Inner ι, s ≠ e → entropyVdot P c e s < 0 := fun s hs hne =>
    entropyVdot_neg hP he.stationary hc0 hc hex hey hez hs.1 hs.2.1 hs.2.2 hne
  have hle : ∀ s ∈ Inner ι, entropyVdot P c e s ≤ 0 := fun s hs => by
    rcases eq_or_ne s e with rfl | hne
    · exact (Finset.sum_eq_zero fun i _ => by
        simp [he.dy_eq_zero i, he.dz_eq_zero i] : entropyVdot P c s s = 0).le
    · exact (hneg s hs hne).le
  -- from time `1` on the solution is in the inner region, and `V` decreases
  have hin : ∀ t, 1 ≤ t → u t ∈ Inner ι := fun t ht =>
    have ht' : (0 : ℝ) < t := one_pos.trans_le ht
    ⟨hu.x_pos hP h0 hy ht', hu.y_pos hP h0 hy ht', hu.z_pos hP h0 hy ht'⟩
  have hder : ∀ t, 1 ≤ t →
      HasDerivWithinAt (fun τ => entropyV c e (u τ)) (entropyVdot P c e (u t)) (Ici 1) t :=
    fun t ht => (hasDerivWithinAt_entropyV hu hex hey hez (zero_le_one.trans ht) (hin t ht).1
      (hin t ht).2.1 (hin t ht).2.2).mono (Ici_subset_Ici.2 zero_le_one)
  have hanti : AntitoneOn (fun τ => entropyV c e (u τ)) (Ici 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (fun τ hτ => (hder τ hτ).continuousWithinAt)
      (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset)
      fun τ hτ => hle _ (hin τ (interior_subset hτ))
  -- so `y` stays away from zero, and hence so does `z`
  obtain ⟨ε, hε0, hε⟩ := exists_lower_bound_xy hc0 heI (entropyV c e (u 1))
  have hyε : ∀ t, 1 ≤ t → ∀ i, ε i ≤ (u t).y i := fun t ht i =>
    (hε _ (hin t ht) (hanti self_mem_Ici ht ht) i).2
  let m : ι → ℝ := fun i => min ((u 1).z i) (P.γ i * ε i / (2 * P.δ i))
  have hm0 : ∀ i, 0 < m i := fun i =>
    lt_min ((hin 1 le_rfl).2.2 i)
      (div_pos (mul_pos (hP.γ_pos i) (hε0 i)) (mul_pos two_pos (hP.δ_pos i)))
  have hzm : ∀ t, 1 ≤ t → ∀ i, m i ≤ (u t).z i := fun t ht i => by
    have h := le_of_faces_neg (f := fun i (s : State ι) => m i - s.z i)
      (d := fun i s => -P.dz s i) (u := u) (t₀ := 1) (c := 0)
      (fun k t ht => ((State.hasDerivWithinAt_z (hu t (zero_le_one.trans ht)) k).const_sub _).mono
        (Ici_subset_Ici.2 zero_le_one))
      (fun t ht _ k hk => by
        have h1 : (u t).z k ≤ P.γ k * ε k / (2 * P.δ k) := by
          rw [← sub_eq_zero.1 hk]; exact min_le_right _ _
        rw [le_div_iff₀ (mul_pos two_pos (hP.δ_pos k))] at h1
        have h2 := mul_le_mul_of_nonneg_left (hyε t ht k) (hP.γ_pos k).le
        have h3 := mul_pos (hP.γ_pos k) (hε0 k)
        simp only [Params.dz]
        linarith)
      (fun k => sub_nonpos.2 (min_le_left _ _)) ht i
    exact sub_nonpos.1 h
  -- the general theorem on the region `z ≥ min m z*`
  let m' : ι → ℝ := fun i => min (m i) (e.z i)
  have hm' : ∀ i, 0 < m' i := fun i => lt_min (hm0 i) (hez i)
  let G : Set (State ι) := {s | s.Admissible ∧ s ∈ Inner ι ∧ ∀ i, m' i ≤ s.z i}
  have hGI : G ⊆ Inner ι := fun s hs => hs.2.1
  refine SIRS.tendsto_of_strictLyapunov (t₀ := 1) (G := G) (L := entropyV c e)
    (D := entropyVdot P c e) ((continuousOn_entropyV c heI).mono hGI)
    ((continuousOn_entropyVdot P c heI).mono hGI)
    (fun s hs hne => by rw [entropyV_self c heI]; exact entropyV_pos hc0 heI (hGI hs) hne)
    (fun C => ?_) (fun s hs => hle s (hGI hs)) (fun s hs => hneg s (hGI hs))
    (fun t ht => ⟨hu.admissible hP.nonneg h0 (zero_le_one.trans ht), hin t ht,
      fun i => (min_le_left _ _).trans (hzm t ht i)⟩) hder
  obtain ⟨η, hη0, hη⟩ := exists_lower_bound_xy hc0 heI C
  refine ⟨{s | s.Admissible} ∩ ((⋂ i, {s | η i ≤ s.x i}) ∩ ((⋂ i, {s | η i ≤ s.y i})
      ∩ ⋂ i, {s | m' i ≤ s.z i})), fun s hs => ?_, isCompact_admissible.inter_right ?_,
    fun s hs hC => ⟨hs.1, mem_iInter.2 fun i => (hη s hs.2.1 hC i).1,
      mem_iInter.2 fun i => (hη s hs.2.1 hC i).2, mem_iInter.2 hs.2.2⟩⟩
  · obtain ⟨ha, hx, hy, hz⟩ := hs
    rw [mem_iInter] at hx hy hz
    exact ⟨ha, ⟨fun i => (hη0 i).trans_le (hx i), fun i => (hη0 i).trans_le (hy i),
      fun i => (hm' i).trans_le (hz i)⟩, hz⟩
  · exact (isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_x i)).inter
      ((isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_y i)).inter
        (isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_z i)))

/-- **Global stability**: valid rates and `1 < R0`, nothing else. -/
theorem globallyStable [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) : GloballyStable P := by
  obtain ⟨e, he⟩ := exists_isEndemic hP hR
  exact globallyStable_of_tendsto he fun _ hu h0 hy => tendsto_of_isEndemic hP he hu h0 hy

/-- **The conjecture of Gatti and Como**, exactly as stated in `SIRS/Model.lean`. -/
theorem globalStabilityConjecture : GlobalStabilityConjecture :=
  fun _ _ hP hR => globallyStable hP hR

/-- `GloballyStable` speaks about given solutions. Together with their existence: every admissible
start with `y ≠ 0` has exactly one solution for `t ≥ 0`, and it converges to the one endemic
equilibrium `e`. -/
theorem exists_solution_tendsto [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0) :
    ∃ e : State ι, P.IsEndemic e ∧ (∀ e', P.IsEndemic e' → e' = e) ∧
      ∀ s : State ι, s.Admissible → s.y ≠ 0 →
        ∃ u : ℝ → State ι, u 0 = s ∧ P.IsSolution u ∧ Tendsto u atTop (𝓝 e) ∧
          ∀ v : ℝ → State ι, v 0 = s → P.IsSolution v → ∀ t, 0 ≤ t → v t = u t := by
  obtain ⟨e, he, huniq, hconv⟩ := globallyStable hP hR
  refine ⟨e, he, huniq, fun s hs hy => ?_⟩
  obtain ⟨u, hu0, hu, -⟩ := Params.globalExistence hP.nonneg s hs
  exact ⟨u, hu0, hu, hconv u hu (hu0 ▸ hs) (hu0 ▸ hy),
    fun v hv0 hv t ht => hv.eq_of_eq hu (hv0.trans hu0.symm) ht⟩

end SIRS
