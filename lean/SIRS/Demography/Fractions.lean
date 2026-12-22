module

public import SIRS.Demography.Statement
public import SIRS.Dynamics.Existence
public import SIRS.Global.Main
public import SIRS.Threshold.Stability

@[expose] public section

/-!
# Tools for models whose states are described by finitely many fractions

A `Fractions` structure lists the fractions `q k s` of a state `s` (for the SIRS model: `x i`,
`y i`, `z i` for every city `i`). For a model `s' = F s` this file proves, without reference to a
particular model:

* `Fractions.exists_solution`: if a fraction that is zero never has a negative derivative, solutions
  exist for all times and all fractions stay nonnegative;
* `Fractions.dq_eq_zero`, `Fractions.pos_of_pos`: what happens at a zero of a fraction, and when a
  fraction stays positive;
* `Fractions.tendsto`, `Fractions.stableIn`: consequences of a strictly decreasing function
  `∑ k, w k * G (q k s)` with `G r = r - r* - r* log (r / r*)`;
* `extinction`: consequences of a finite family of functions the largest of which decreases.
-/

open Set Filter Topology

namespace SIRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

/-- Two solutions with the same start agree for all `t ≥ 0`. -/
theorem Solves.eq_of_eq (hF : LocallyLipschitz F) {u v : ℝ → E} (hu : Solves F u)
    (hv : Solves F v) (h0 : u 0 = v 0) {t : ℝ} (ht : 0 ≤ t) : u t = v t :=
  eqOn_of_solutions hF (fun τ hτ => (hu τ hτ.1).mono Icc_subset_Ici_self)
    (fun τ hτ => (hv τ hτ.1).mono Icc_subset_Ici_self) h0 (right_mem_Icc.2 ht)

theorem Solves.continuousOn {u : ℝ → E} (hu : Solves F u) : ContinuousOn u (Ici 0) :=
  fun t ht => (hu t ht).continuousWithinAt

/-- An equilibrium is a constant solution. -/
theorem solves_const {e : E} (h : F e = 0) : Solves F fun _ => e := fun t _ => by
  simpa only [h] using hasDerivWithinAt_const t (Ici (0 : ℝ)) e

/-- The fractions `q k s` that describe a state `s`, and their derivatives `dq k` along a curve. -/
structure Fractions (E κ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  q : κ → E → ℝ
  dq : κ → E → ℝ
  hasDeriv : ∀ (k : κ) {u : ℝ → E} {u' : E} {S : Set ℝ} {t : ℝ}, HasDerivWithinAt u u' S t →
    HasDerivWithinAt (fun τ => q k (u τ)) (dq k u') S t
  smooth : ∀ k, ContDiff ℝ 1 (q k)
  continuous_dq : ∀ k, Continuous (dq k)
  inj : ∀ s s', (∀ k, q k s = q k s') → s = s'
  compact : IsCompact {s | ∀ k, 0 ≤ q k s}
  le_one : ∀ s, (∀ k, 0 ≤ q k s) → ∀ k, q k s ≤ 1

namespace Fractions

variable {κ : Type*} (C : Fractions E κ)

/-- All fractions are nonnegative. -/
def adm : Set E := {s | ∀ k, 0 ≤ C.q k s}

/-- All fractions are positive. -/
def inner : Set E := {s | ∀ k, 0 < C.q k s}

theorem inner_subset : C.inner ⊆ C.adm := fun _ hs k => (hs k).le

theorem isOpen_inner [Finite κ] : IsOpen C.inner := by
  have : C.inner = ⋂ k, {s | 0 < C.q k s} := by ext; simp [inner]
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (C.smooth k).continuous

/-- **Existence for all times.** Let `F s = G (q s)`. If at every point `p` of the unit cube with
`p k = 0` the fraction `k` does not decrease, then every start with nonnegative fractions has a
solution for all `t ≥ 0`, and the fractions stay nonnegative. -/
theorem exists_solution [Fintype κ] [FiniteDimensional ℝ E] {G : (κ → ℝ) → E}
    (hG : ContDiff ℝ 1 G) (hF : ∀ s, F s = G fun k => C.q k s)
    (hin : ∀ p : κ → ℝ, (∀ k, 0 ≤ p k) → ∀ k, p k = 0 → 0 ≤ C.dq k (G p)) {s : E}
    (hs : s ∈ C.adm) : ∃ u : ℝ → E, u 0 = s ∧ Solves F u ∧ ∀ t, 0 ≤ t → u t ∈ C.adm := by
  -- the right-hand side with fractions cut off to `[0, 1]`
  let c : (κ → ℝ) → κ → ℝ := fun p k => cut (p k)
  have hc : LipschitzWith 1 c := LipschitzWith.of_dist_le_mul fun p p' => by
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun k => ?_
    refine (lipschitzWith_cut.dist_le_mul (p k) (p' k)).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_le_pi_dist p p' k
  have hq : ContDiff ℝ 1 fun s => fun k => C.q k s := contDiff_pi.2 C.smooth
  have hlip : LocallyLipschitz fun s => G (c fun k => C.q k s) :=
    hG.locallyLipschitz.comp (hc.locallyLipschitz.comp hq.locallyLipschitz)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : κ → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  obtain ⟨u, hu0, hu⟩ := exists_solution_of_bounded hlip (L := L.toNNReal)
    (fun s => (hL _ ⟨fun k => cut_nonneg _, fun k => cut_le_one _⟩).trans
      (Real.le_coe_toNNReal L)) s
  have hadm : ∀ t, 0 ≤ t → u t ∈ C.adm := fun t ht k =>
    nonneg_of_quasipositive (C := 0) (f := fun k t => C.q k (u t)) le_rfl
      (fun k t ht => C.hasDeriv k (hu t ht)) (fun k => by rw [hu0]; exact hs k)
      (fun k t _ hneg => by
        rw [zero_mul, neg_zero]
        exact hin _ (fun k => cut_nonneg _) k (cut_of_neg hneg)) k ht
  refine ⟨u, hu0, fun t ht => ?_, hadm⟩
  have h1 : (c fun k => C.q k (u t)) = fun k => C.q k (u t) :=
    funext fun k => cut_of_mem (hadm t ht k) (C.le_one _ (hadm t ht) k)
  have h2 := hu t ht
  simp only [h1] at h2
  rwa [hF]

variable {C} {u : ℝ → E}

/-- A fraction that vanishes at a time `t > 0` has derivative zero there. -/
theorem dq_eq_zero (hu : Solves F u) (hadm : ∀ t, 0 ≤ t → u t ∈ C.adm) {t : ℝ} (ht : 0 < t) {k : κ}
    (hk : C.q k (u t) = 0) : C.dq k (F (u t)) = 0 := by
  have h1 : HasDerivAt (fun τ => C.q k (u τ)) (C.dq k (F (u t))) t :=
    (C.hasDeriv k (hu t ht.le)).hasDerivAt (Ici_mem_nhds ht)
  have h2 : IsLocalMin (fun τ => C.q k (u τ)) t := by
    filter_upwards [Ici_mem_nhds ht] with τ hτ
    rw [hk]
    exact hadm τ hτ k
  exact h2.hasDerivAt_eq_zero h1

/-- A fraction that decreases at most at the rate `c` stays positive. -/
theorem pos_of_pos (hu : Solves F u) (hadm : ∀ t, 0 ≤ t → u t ∈ C.adm) {k : κ} {c : ℝ}
    (hc : ∀ s ∈ C.adm, -(c * C.q k s) ≤ C.dq k (F s)) (h0 : 0 < C.q k (u 0)) {t : ℝ} (ht : 0 ≤ t) :
    0 < C.q k (u t) := by
  have hd : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun τ => C.q k (u τ) * Real.exp (c * τ))
      (C.dq k (F (u τ)) * Real.exp (c * τ) + C.q k (u τ) * (Real.exp (c * τ) * c)) (Ici 0) τ :=
    fun τ hτ => by
      have he : HasDerivAt (fun τ => Real.exp (c * τ)) (Real.exp (c * τ) * c) τ := by
        simpa using ((hasDerivAt_id τ).const_mul c).exp
      exact (C.hasDeriv k (hu τ hτ)).mul he.hasDerivWithinAt
  have hmono : MonotoneOn (fun τ => C.q k (u τ) * Real.exp (c * τ)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun τ hτ => (hd τ hτ).continuousWithinAt)
      (fun τ hτ => (hd τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
    have h1 := mul_le_mul_of_nonneg_right (hc _ (hadm τ (interior_subset hτ)))
      (Real.exp_pos (c * τ)).le
    linarith
  have h1 := hmono self_mem_Ici ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  exact pos_of_mul_pos_left (h0.trans_le h1) (Real.exp_pos _).le

/-! ### The function `V` -/

variable [Fintype κ]

variable (C) in
/-- `∑ k, w k * G (q k s)` with `G r = r - r* - r* log (r / r*)`, where `r*` is the value at `e`. -/
noncomputable def V (w : κ → ℝ) (e s : E) : ℝ :=
  ∑ k, w k * (C.q k s - C.q k e - C.q k e * Real.log (C.q k s / C.q k e))

variable (C) in
/-- The derivative of `V` along the model `s' = F s`. -/
noncomputable def Vdot (F : E → E) (w : κ → ℝ) (e s : E) : ℝ :=
  ∑ k, w k * ((1 - C.q k e / C.q k s) * C.dq k (F s))

variable {w : κ → ℝ} {e : E}

theorem hasDerivWithinAt_V (hu : Solves F u) (he : e ∈ C.inner) {t : ℝ} (ht : 0 ≤ t)
    (hut : u t ∈ C.inner) :
    HasDerivWithinAt (fun τ => C.V w e (u τ)) (C.Vdot F w e (u t)) (Ici 0) t := by
  refine HasDerivWithinAt.fun_sum fun k _ => ?_
  have h1 := C.hasDeriv k (hu t ht)
  have h2 := (h1.div_const (C.q k e)).log (div_pos (hut k) (he k)).ne'
  refine (((h1.sub_const _).sub (h2.const_mul (C.q k e))).const_mul (w k)).congr_deriv ?_
  have h3 := (he k).ne'
  have h4 := (hut k).ne'
  field_simp

theorem Vdot_self (he : e ∈ C.inner) : C.Vdot F w e e = 0 :=
  Finset.sum_eq_zero fun k _ => by simp [div_self (he k).ne']

theorem V_self (he : e ∈ C.inner) : C.V w e e = 0 :=
  Finset.sum_eq_zero fun k _ => by simp [div_self (he k).ne']

omit [Fintype κ] in
theorem V_term_nonneg (hw : ∀ k, 0 < w k) (he : e ∈ C.inner) {s : E} (hs : s ∈ C.inner) (k : κ) :
    0 ≤ w k * (C.q k s - C.q k e - C.q k e * Real.log (C.q k s / C.q k e)) :=
  mul_nonneg (hw k).le (goh_nonneg (he k) (hs k))

theorem V_pos (hw : ∀ k, 0 < w k) (he : e ∈ C.inner) {s : E} (hs : s ∈ C.inner) (hne : s ≠ e) :
    0 < C.V w e s := by
  obtain ⟨k, hk⟩ : ∃ k, C.q k s ≠ C.q k e := by
    by_contra! h
    exact hne (C.inj _ _ h)
  exact Finset.sum_pos' (fun k _ => V_term_nonneg hw he hs k)
    ⟨k, Finset.mem_univ k, mul_pos (hw k) (goh_pos (he k) (hs k) hk)⟩

theorem continuousOn_V (he : e ∈ C.inner) : ContinuousOn (C.V w e) C.inner := by
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hq := (C.smooth k).continuous.continuousOn (s := C.inner)
  exact continuousOn_const.mul ((hq.sub continuousOn_const).sub (continuousOn_const.mul
    ((hq.div_const _).log fun s hs => (div_pos (hs k) (he k)).ne')))

theorem continuousOn_Vdot (hF : Continuous F) : ContinuousOn (C.Vdot F w e) C.inner := by
  refine continuousOn_finsetSum _ fun k _ => ?_
  have hq := (C.smooth k).continuous.continuousOn (s := C.inner)
  exact continuousOn_const.mul ((continuousOn_const.sub
    (continuousOn_const.div hq fun s hs => (hs k).ne')).mul
    ((C.continuous_dq k).comp hF).continuousOn)

/-- The sets `V ≤ c` keep away from the boundary. -/
theorem exists_compact_sublevel (hw : ∀ k, 0 < w k) (he : e ∈ C.inner) (c : ℝ) :
    ∃ K ⊆ C.inner, IsCompact K ∧ ∀ s ∈ C.inner, C.V w e s ≤ c → s ∈ K := by
  let ε : κ → ℝ := fun k => C.q k e * Real.exp (-(c / w k / C.q k e + 1))
  have hε : ∀ k, 0 < ε k := fun k => mul_pos (he k) (Real.exp_pos _)
  refine ⟨C.adm ∩ ⋂ k, {s | ε k ≤ C.q k s}, fun s hs k => (hε k).trans_le (mem_iInter.1 hs.2 k),
    C.compact.inter_right (isClosed_iInter fun k =>
      isClosed_le continuous_const (C.smooth k).continuous),
    fun s hs hc => ⟨C.inner_subset hs, mem_iInter.2 fun k => goh_lower (he k) (hs k) ?_⟩⟩
  rw [le_div_iff₀' (hw k)]
  exact (Finset.single_le_sum (fun k _ => V_term_nonneg hw he hs k) (Finset.mem_univ k)).trans hc

/-- **Convergence.** If `V` strictly decreases at all states with positive fractions except `e`,
then every solution that has positive fractions for `t > 0` converges to `e`. -/
theorem tendsto (hF : Continuous F) (hw : ∀ k, 0 < w k) (he : e ∈ C.inner)
    (hlt : ∀ s ∈ C.inner, s ≠ e → C.Vdot F w e s < 0) (hu : Solves F u)
    (hin : ∀ t, 0 < t → u t ∈ C.inner) : Tendsto u atTop (𝓝 e) := by
  refine tendsto_of_strictLyapunov (t₀ := 1) (G := C.inner) (continuousOn_V (w := w) he)
    (continuousOn_Vdot hF) (fun s hs hne => by rw [V_self he]; exact V_pos hw he hs hne)
    (exists_compact_sublevel hw he) (fun s hs => ?_) hlt (fun t ht => hin t (by linarith))
    fun t ht => (hasDerivWithinAt_V hu he (by linarith) (hin t (by linarith))).mono
      (Ici_subset_Ici.2 zero_le_one)
  rcases eq_or_ne s e with rfl | hne
  · exact (Vdot_self he).le
  · exact (hlt s hs hne).le

/-- **Stability.** Under the same condition `e` is stable, if solutions that start with positive
fractions keep them. -/
theorem stableIn [FiniteDimensional ℝ E] (hw : ∀ k, 0 < w k) (he : e ∈ C.inner)
    (hlt : ∀ s ∈ C.inner, s ≠ e → C.Vdot F w e s < 0) {Adm : Set E}
    (hin : ∀ u, Solves F u → u 0 ∈ Adm → u 0 ∈ C.inner → ∀ t, 0 ≤ t → u t ∈ C.inner) :
    StableIn F Adm e := by
  intro ε hε
  have := FiniteDimensional.proper ℝ E
  have hG : C.inner ∈ 𝓝 e := C.isOpen_inner.mem_nhds he
  obtain ⟨η, hη, hstab⟩ := stable_of_antitone hG (continuousOn_V (w := w) he)
    (fun s hs hne => by rw [V_self he]; exact V_pos hw he hs hne) hε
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
  · exact (hlt _ (hu' τ (interior_subset hτ)) hne).le

end Fractions

/-! ### Extinction, and the lack of stability -/

/-- **Extinction.** Let `K` be compact and invariant, and let `f k` be finitely many functions that
are all `≤ 0` only at the state `e` of `K`. If the largest `f k` decreases wherever it is positive,
then `e` is stable in `K` and attracts all solutions in `K`. -/
theorem extinction {κ : Type*} [Fintype κ] {K : Set E} (hK : IsCompact K) {f d : κ → E → ℝ}
    (hf : ∀ k, Continuous (f k)) (hd : ∀ k, Continuous (d k))
    (hder : ∀ u, Solves F u → ∀ k t, 0 ≤ t →
      HasDerivWithinAt (fun τ => f k (u τ)) (d k (u t)) (Ici 0) t)
    (hneg : ∀ s ∈ K, ∀ k, 0 < f k s → (∀ j, f j s ≤ f k s) → d k s < 0) {e : E}
    (hfe : ∀ k, f k e ≤ 0) (he : ∀ s ∈ K, (∀ k, f k s ≤ 0) → s = e)
    (hinv : ∀ u, Solves F u → u 0 ∈ K → ∀ t, 0 ≤ t → u t ∈ K) :
    StableIn F K e ∧ ∀ u, Solves F u → u 0 ∈ K → Tendsto u atTop (𝓝 e) := by
  -- if all `f k` are small, the state is close to `e`
  have hclose : ∀ ε > 0, ∃ a > 0, ∀ s ∈ K, (∀ k, f k s ≤ a) → dist s e < ε := by
    intro ε hε
    by_contra! h
    let S : ℕ → Set E := fun n =>
      K ∩ ({s | ε ≤ dist s e} ∩ ⋂ k, {s | f k s ≤ 1 / ((n : ℝ) + 1)})
    have hS : ∀ n, IsCompact (S n) := fun n => hK.inter_right
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_iInter fun k => isClosed_le (hf k) continuous_const))
    obtain ⟨s, hs⟩ : (⋂ n, S n).Nonempty := by
      refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S (fun n s hs => ?_)
        (fun n => ?_) (hS 0) fun n => (hS n).isClosed
      · refine ⟨hs.1, hs.2.1, mem_iInter.2 fun k => ?_⟩
        have h1 : f k s ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) := mem_iInter.1 hs.2.2 k
        exact h1.trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
      · obtain ⟨s, h1, h2, h3⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨s, h1, h3, mem_iInter.2 h2⟩
    have hs' := fun n => mem_iInter.1 hs n
    have h1 : s = e := he s (hs' 0).1 fun k =>
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => mem_iInter.1 (hs' n).2.2 k
    have h2 : ε ≤ dist s e := (hs' 0).2.1
    rw [h1, dist_self] at h2
    linarith
  have hder' : ∀ u, Solves F u → ∀ t₀, 0 ≤ t₀ → ∀ k t, t₀ ≤ t →
      HasDerivWithinAt (fun τ => f k (u τ)) (d k (u t)) (Ici t₀) t := fun u hu t₀ h0 k t ht =>
    (hder u hu k t (h0.trans ht)).mono (Ici_subset_Ici.2 h0)
  -- a bound for all `f k` stays true
  have hstay : ∀ a > 0, ∀ u, Solves F u → u 0 ∈ K → ∀ t₀, 0 ≤ t₀ → (∀ k, f k (u t₀) ≤ a) →
      ∀ t, t₀ ≤ t → ∀ k, f k (u t) ≤ a := fun a ha u hu h0 t₀ ht₀ hstart t ht k =>
    le_of_faces_neg (hder' u hu t₀ ht₀) (fun τ hτ hle k hk =>
      hneg _ (hinv u hu h0 τ (ht₀.trans hτ)) k (by rw [hk]; exact ha) fun j => (hle j).trans hk.ge)
      hstart ht k
  refine ⟨fun ε hε => ?_, fun u hu h0 => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  · obtain ⟨a, ha, hsmall⟩ := hclose ε hε
    have h1 : ∀ᶠ s in 𝓝 e, ∀ k, f k s < a := eventually_all.2 fun k =>
      ((hf k).tendsto e).eventually_lt_const ((hfe k).trans_lt ha)
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨η, hη, fun u hu h0 hd t ht => hsmall _ (hinv u hu h0 t ht)
      (hstay a ha u hu h0 0 le_rfl (fun k => (h2 hd k).le) t ht)⟩
  · obtain ⟨a, ha, hsmall⟩ := hclose ε hε
    obtain ⟨T, hT, hlt⟩ := exists_lt_of_faces_neg (t₀ := 0) (c := a) hK hf hd
      (fun s hs k hk hmax => hneg s hs k (ha.trans_le hk) hmax) (hinv u hu h0)
      (hder' u hu 0 le_rfl)
    exact ⟨T, fun t ht => hsmall _ (hinv u hu h0 t (hT.trans ht))
      (hstay a ha u hu h0 T hT (fun k => (hlt k).le) t ht)⟩

/-- A state is not stable if solutions that start arbitrarily close to it converge to another one.
-/
theorem not_stableIn {Adm : Set E} {free e : E} (hne : e ≠ free)
    (h : ∀ η > 0, ∃ u, Solves F u ∧ u 0 ∈ Adm ∧ dist (u 0) free < η ∧ Tendsto u atTop (𝓝 e)) :
    ¬ StableIn F Adm free := by
  intro hstab
  have hd : 0 < dist e free := dist_pos.2 hne
  obtain ⟨η, hη, h1⟩ := hstab _ (half_pos hd)
  obtain ⟨u, hu, h0, hclose, hlim⟩ := h η hη
  have h2 : dist e free ≤ dist e free / 2 := le_of_tendsto (hlim.dist tendsto_const_nhds) <| by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (h1 u hu h0 hclose t ht).le
  linarith

end SIRS
