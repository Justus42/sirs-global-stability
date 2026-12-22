module

public import SIRS.Threshold.Statement
public import SIRS.Global.Main

@[expose] public section

/-!
# `1 < R0`: the function `V`, and stability of the endemic equilibrium

* `exists_lyapunov_function`: the function `V` written out, with everything that is known about it.
* `stable_of_antitone`: the classical argument of Lyapunov, in a metric space.
* `Params.IsEndemic.lyapunovStable`: the endemic equilibrium is stable.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι} {u : ℝ → State ι}

/-- The weights of `V` at an endemic equilibrium. -/
theorem Params.IsEndemic.exists_weights (hP : P.Valid) (he : P.IsEndemic e) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∑ j, c i * (e.x i * P.W i j * e.y j) = ∑ j, c j * (e.x j * P.W j i * e.y i) := by
  have : Nonempty ι := by
    by_contra h
    exact he.y_ne_zero (funext fun i => (h ⟨i⟩).elim)
  exact exists_balancing_weights (A := fun i j => e.x i * P.W i j * e.y j) hP.irreducible
    (fun i j => mul_nonneg (mul_nonneg (he.x_pos hP i).le (hP.irreducible.nonneg i j))
      (he.y_pos hP j).le)
    fun i j h => mul_pos (mul_pos (he.x_pos hP i) h) (he.y_pos hP j)

theorem Params.IsEndemic.entropyVdot_self (he : P.IsEndemic e) (c : ι → ℝ) :
    entropyVdot P c e e = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [he.dy_eq_zero i, he.dz_eq_zero i]

/-- **The function `V`.** Let `e = (x*, y*, z*)` be an endemic equilibrium. There are weights
`c i > 0` such that

  `V = ∑ i, c i * [ (x i - x* i - x* i * log (x i / x* i)) + (y i - y* i - y* i * log (y i / y* i))
                    + y* i * (z i * log (z i / z* i) - z i + z* i) ]`

has the following properties on the states with positive `x i`, `y i`, `z i` in every city:
`V ≥ 0`, and `V = 0` only at `e`; the derivative `V'` of `V` along the model is `≤ 0`, and `V' = 0`
only at `e`. Every admissible solution with `y ≠ 0` at time `0` consists of such states for `t > 0`.
An explicit formula for `V'` is `entropyVdot_eq` in `SIRS/Global/EntropyV.lean`. -/
theorem exists_lyapunov_function (hP : P.Valid) (he : P.IsEndemic e) :
    ∃ (c : ι → ℝ) (V V' : State ι → ℝ), (∀ i, 0 < c i) ∧
      (∀ s, V s = ∑ i, c i * ((s.x i - e.x i - e.x i * Real.log (s.x i / e.x i))
        + (s.y i - e.y i - e.y i * Real.log (s.y i / e.y i))
        + e.y i * (s.z i * Real.log (s.z i / e.z i) - s.z i + e.z i))) ∧
      (∀ s : State ι, (∀ i, 0 < s.x i ∧ 0 < s.y i ∧ 0 < s.z i) →
        0 ≤ V s ∧ (V s = 0 ↔ s = e) ∧ V' s ≤ 0 ∧ (V' s = 0 ↔ s = e)) ∧
      ∀ u : ℝ → State ι, P.IsSolution u → (u 0).Admissible → (u 0).y ≠ 0 → ∀ t, 0 < t →
        (∀ i, 0 < (u t).x i ∧ 0 < (u t).y i ∧ 0 < (u t).z i) ∧
        HasDerivAt (fun τ => V (u τ)) (V' (u t)) t := by
  have heI := he.inner hP
  obtain ⟨c, hc0, hc⟩ := he.exists_weights hP
  refine ⟨c, entropyV c e, entropyVdot P c e, hc0, fun _ => rfl, fun s hs => ?_,
    fun u hu h0 hy t ht => ?_⟩
  · have hsI : s ∈ Inner ι := ⟨fun i => (hs i).1, fun i => (hs i).2.1, fun i => (hs i).2.2⟩
    rcases eq_or_ne s e with rfl | hne
    · simp [entropyV_self c heI, he.entropyVdot_self c]
    · have h1 := entropyV_pos hc0 heI hsI hne
      have h2 := entropyVdot_neg hP he.stationary hc0 hc heI.1 heI.2.1 heI.2.2 hsI.1 hsI.2.1
        hsI.2.2 hne
      exact ⟨h1.le, iff_of_false h1.ne' hne, h2.le, iff_of_false h2.ne hne⟩
  · have hx := hu.x_pos hP h0 hy ht
    have hy' := hu.y_pos hP h0 hy ht
    have hz := hu.z_pos hP h0 hy ht
    exact ⟨fun i => ⟨hx i, hy' i, hz i⟩, (hasDerivWithinAt_entropyV hu heI.1 heI.2.1 heI.2.2 ht.le
      hx hy' hz).hasDerivAt (Ici_mem_nhds ht)⟩

/-- **Lyapunov's argument.** Let `L` be continuous on a neighbourhood `G` of `e` with a strict
minimum at `e`. Then curves along which `L` does not increase stay close to `e` if they start close
to `e`. -/
theorem stable_of_antitone {X : Type*} [MetricSpace X] [ProperSpace X] {e : X} {G : Set X}
    (hG : G ∈ 𝓝 e) {L : X → ℝ} (hL : ContinuousOn L G) (hmin : ∀ s ∈ G, s ≠ e → L e < L s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u : ℝ → X, ContinuousOn u (Ici 0) → AntitoneOn (fun t => L (u t)) (Ici 0) →
      dist (u 0) e < η → ∀ t, 0 ≤ t → dist (u t) e < ε := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hG
  set r := min r₀ ε with hr
  have hr0 : 0 < r := lt_min hr₀ hε
  have hsub : Metric.sphere e r ⊆ G := fun s hs =>
    hball (Metric.mem_closedBall.2 ((Metric.mem_sphere.1 hs).le.trans (min_le_left _ _)))
  -- on the sphere of radius `r`, `L` is at least some `m > L e`
  obtain ⟨m, hm, hmle⟩ : ∃ m, L e < m ∧ ∀ s ∈ Metric.sphere e r, m ≤ L s := by
    rcases (Metric.sphere e r).eq_empty_or_nonempty with h | h
    · exact ⟨L e + 1, by linarith, fun s hs => by simp [h] at hs⟩
    · obtain ⟨p, hp, hpmin⟩ := (isCompact_sphere e r).exists_isMinOn h (hL.mono hsub)
      exact ⟨L p, hmin p (hsub hp) (Metric.ne_of_mem_sphere hp hr0.ne'), fun s hs => hpmin hs⟩
  obtain ⟨η, hη, hηm⟩ := Metric.eventually_nhds_iff.1
    ((hL.continuousAt hG).eventually_lt_const hm)
  refine ⟨min η r, lt_min hη hr0, fun u hu hanti hd t ht => ?_⟩
  by_contra! hfar
  -- the curve would have to cross the sphere
  have hcont : ContinuousOn (fun τ => dist (u τ) e) (Icc 0 t) :=
    (continuous_id.dist continuous_const).comp_continuousOn (hu.mono Icc_subset_Ici_self)
  obtain ⟨τ, hτ, hτr⟩ := intermediate_value_Icc ht hcont
    ⟨(hd.trans_le (min_le_right _ _)).le, (min_le_right _ _).trans hfar⟩
  have h1 := hmle (u τ) hτr
  have h2 : L (u τ) ≤ L (u 0) := hanti self_mem_Ici hτ.1 hτ.1
  have h3 := hηm (hd.trans_le (min_le_left _ _))
  linarith

theorem isOpen_inner : IsOpen (Inner ι) := by
  have : Inner ι = (⋂ i, {s | 0 < s.x i}) ∩ ((⋂ i, {s | 0 < s.y i}) ∩ ⋂ i, {s | 0 < s.z i}) := by
    ext s
    simp [Inner]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (State.continuous_x i)).inter
    ((isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (State.continuous_y i)).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (State.continuous_z i)))

/-- **The endemic equilibrium is stable**, for any number of cities and all rates. -/
theorem Params.IsEndemic.lyapunovStable (hP : P.Valid) (he : P.IsEndemic e) :
    LyapunovStable P e := by
  intro ε hε
  have heI := he.inner hP
  obtain ⟨c, hc0, hc⟩ := he.exists_weights hP
  have hG : Inner ι ∈ 𝓝 e := isOpen_inner.mem_nhds heI
  obtain ⟨η, hη, hstab⟩ := stable_of_antitone hG (continuousOn_entropyV c heI)
    (fun s hs hne => by rw [entropyV_self c heI]; exact entropyV_pos hc0 heI hs hne) hε
  obtain ⟨η', hη', hin⟩ := Metric.mem_nhds_iff.1 hG
  refine ⟨min η η', lt_min hη hη', fun u hu h0 hd t ht => ?_⟩
  have hu0 : u 0 ∈ Inner ι := hin (hd.trans_le (min_le_right _ _))
  have hy : (u 0).y ≠ 0 := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 he.y_ne_zero
    exact fun h => (hu0.2.1 i).ne' (congrFun h i)
  have hinner : ∀ τ, 0 ≤ τ → u τ ∈ Inner ι := fun τ hτ => by
    rcases hτ.eq_or_lt with rfl | hτ
    · exact hu0
    · exact ⟨hu.x_pos hP h0 hy hτ, hu.y_pos hP h0 hy hτ, hu.z_pos hP h0 hy hτ⟩
  have hder : ∀ τ, 0 ≤ τ →
      HasDerivWithinAt (fun τ => entropyV c e (u τ)) (entropyVdot P c e (u τ)) (Ici 0) τ :=
    fun τ hτ => hasDerivWithinAt_entropyV hu heI.1 heI.2.1 heI.2.2 hτ (hinner τ hτ).1
      (hinner τ hτ).2.1 (hinner τ hτ).2.2
  refine hstab u hu.continuousOn ?_ (hd.trans_le (min_le_left _ _)) t ht
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun τ hτ => (hder τ hτ).continuousWithinAt)
    (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset) fun τ hτ => ?_
  rcases eq_or_ne (u τ) e with h | hne
  · rw [h, he.entropyVdot_self c]
  · have hs := hinner τ (interior_subset hτ)
    exact (entropyVdot_neg hP he.stationary hc0 hc heI.1 heI.2.1 heI.2.2 hs.1 hs.2.1 hs.2.2 hne).le

end SIRS
