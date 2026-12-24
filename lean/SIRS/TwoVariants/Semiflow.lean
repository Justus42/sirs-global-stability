module

public import SIRS.Demography.Fractions

@[expose] public section

/-!
# Solutions as a semiflow on a compact set, and a criterion for persistence

`Semiflow K` collects what is used about the solutions of a model with admissible states `K`:
`φ t s` is the state at time `t` after the start `s`. `exists_semiflow` provides it for a model
`s' = F s`. For any semiflow on a compact set this file proves:

* `Semiflow.persist`: let `h ≥ 0` be a quantity that decreases at most exponentially. If close to
  every state with `h = 0` it at least doubles within some time, then there is a number `η > 0` such
  that every solution with `h > 0` at the start satisfies `η ≤ h` from some time on. This is the method
  of average Lyapunov functions (Hofbauer 1981, Hutson 1984), with a proof by compactness;
* `Semiflow.stable_of_retract`: a state that is stable and attracting in an invariant subset `G` is
  stable in `K`, if the distance to `G` does not increase;
* `Semiflow.tendsto_of_stable`: a stable state attracts every solution with a limit point from which
  it is reached.
-/

open Set Filter Topology

namespace SIRS.TwoVariants

/-- The states `φ t s` at time `t` after a start `s` in the invariant set `K`. -/
structure Semiflow {E : Type*} [MetricSpace E] (K : Set E) where
  φ : ℝ → E → E
  zero : ∀ s ∈ K, φ 0 s = s
  mem : ∀ s ∈ K, ∀ t, 0 ≤ t → φ t s ∈ K
  add : ∀ s ∈ K, ∀ a b, 0 ≤ a → 0 ≤ b → φ (a + b) s = φ b (φ a s)
  lip : ∀ T, 0 ≤ T → ∃ C > 0, ∀ s ∈ K, ∀ s' ∈ K, ∀ t, 0 ≤ t → t ≤ T →
    dist (φ t s) (φ t s') ≤ C * dist s s'

section Solutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {K : Set E}

/-- A solution that starts later is a solution. -/
theorem solves_shift {u : ℝ → E} (hu : Solves F u) {T : ℝ} (hT : 0 ≤ T) :
    Solves F fun t => u (T + t) := fun t ht => by
  have h1 : HasDerivWithinAt (fun t => T + t) 1 (Ici 0) t :=
    ((hasDerivAt_id t).const_add T).hasDerivWithinAt
  have h2 := (hu (T + t) (add_nonneg hT ht)).scomp t h1 fun τ hτ => mem_Ici.2 (add_nonneg hT hτ)
  rwa [one_smul] at h2

/-- **The solutions of a model form a semiflow** on a compact set of admissible states. -/
theorem exists_semiflow (hF : LocallyLipschitz F) (hK : IsCompact K)
    (hex : ∀ s ∈ K, ∃ z : ℝ → E, z 0 = s ∧ Solves F z ∧ ∀ t, 0 ≤ t → z t ∈ K) :
    ∃ Φ : Semiflow K, (∀ s ∈ K, Solves F fun t => Φ.φ t s) ∧
      ∀ u, Solves F u → u 0 ∈ K → ∀ t, 0 ≤ t → u t = Φ.φ t (u 0) := by
  classical
  choose! z hz0 hz hzK using hex
  refine ⟨⟨fun t s => z s t, hz0, hzK, fun s hs a b ha hb => ?_, fun T hT => ?_⟩, hz,
    fun u hu h0 t ht => hu.eq_of_eq hF (hz _ h0) (hz0 _ h0).symm ht⟩
  · have hs' := hzK s hs a ha
    exact (solves_shift (hz s hs) ha).eq_of_eq hF (hz _ hs')
      (by rw [add_zero, hz0 _ hs']) hb
  · obtain ⟨L, hL⟩ := (hF.locallyLipschitzOn (s := K)).exists_lipschitzOnWith_of_compact hK
    refine ⟨Real.exp (L * T), Real.exp_pos _, fun s hs s' hs' t ht htT => ?_⟩
    have h1 : ∀ {u}, Solves F u → ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt u (F (u t)) (Ici t) t :=
      fun hu t ht => (hu t ht.1).mono (Ici_subset_Ici.2 ht.1)
    have h2 := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => K) (K := L)
      (a := 0) (b := T) (f := z s) (g := z s') (δ := dist s s') (fun _ _ => hL)
      ((hz s hs).continuousOn.mono Icc_subset_Ici_self) (h1 (hz s hs)) (fun t ht => hzK s hs t ht.1)
      ((hz s' hs').continuousOn.mono Icc_subset_Ici_self) (h1 (hz s' hs'))
      (fun t ht => hzK s' hs' t ht.1) (by rw [hz0 s hs, hz0 s' hs']) t ⟨ht, htT⟩
    refine h2.trans ?_
    rw [mul_comm, sub_zero]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left htT L.coe_nonneg)) dist_nonneg

end Solutions

namespace Semiflow

variable {E : Type*} [MetricSpace E] {K : Set E} (Φ : Semiflow K)

/-- The semiflow on a smaller invariant set. -/
def restrict {K' : Set E} (hK' : K' ⊆ K) (hinv : ∀ s ∈ K', ∀ t, 0 ≤ t → Φ.φ t s ∈ K') :
    Semiflow K' where
  φ := Φ.φ
  zero s hs := Φ.zero s (hK' hs)
  mem := hinv
  add s hs := Φ.add s (hK' hs)
  lip T hT := by
    obtain ⟨C, hC, h⟩ := Φ.lip T hT
    exact ⟨C, hC, fun s hs s' hs' => h s (hK' hs) s' (hK' hs')⟩

/-- States close to `s` are close to `φ t s` for all times up to `T`. -/
theorem exists_nhds {s : E} (hs : s ∈ K) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ s' ∈ K, dist s' s < r → ∀ t, 0 ≤ t → t ≤ T → dist (Φ.φ t s') (Φ.φ t s) < ε := by
  obtain ⟨C, hC, h⟩ := Φ.lip T hT
  refine ⟨ε / C, div_pos hε hC, fun s' hs' hd t ht htT => (h s' hs' s hs t ht htT).trans_lt ?_⟩
  rwa [lt_div_iff₀' hC] at hd

/-! ### Persistence -/

/-- Close to the states with `h = 0` the quantity `h` doubles within a bounded time. -/
theorem exists_step (hK : IsCompact K) {h : E → ℝ} (hh : ContinuousOn h K) (h0 : ∀ s ∈ K, 0 ≤ h s)
    (hb : ∀ s ∈ K, h s = 0 → ∃ T, 1 ≤ T ∧ ∃ r > 0, ∀ s' ∈ K, dist s' s < r →
      2 * h s' ≤ h (Φ.φ T s')) :
    ∃ B, 1 ≤ B ∧ ∃ ε > 0, ∀ s ∈ K, h s < ε → ∃ T, 1 ≤ T ∧ T ≤ B ∧ 2 * h s ≤ h (Φ.φ T s) := by
  have hZ : IsCompact {s ∈ K | h s = 0} := by
    obtain ⟨A, hA, hAK⟩ := continuousOn_iff_isClosed.1 hh {0} isClosed_singleton
    have h1 : {s ∈ K | h s = 0} = K ∩ A := by
      rw [inter_comm K A, ← hAK, inter_comm]; rfl
    rw [h1]
    exact hK.inter_right hA
  choose! T hT r hr hstep using hb
  obtain ⟨t, htZ, hcover⟩ := hZ.elim_nhds_subcover (fun s => Metric.ball s (r s))
    fun s hs => Metric.ball_mem_nhds s (hr s hs.1 hs.2)
  obtain ⟨B, hB⟩ := (t.image T).bddAbove
  have hB' : ∀ s ∈ t, T s ≤ B := fun s hs => hB (Finset.mem_coe.2 (Finset.mem_image_of_mem T hs))
  obtain ⟨ε, hε, hout⟩ : ∃ ε > 0, ∀ s ∈ K, h s < ε → s ∈ ⋃ p ∈ t, Metric.ball p (r p) := by
    have hO : IsOpen (⋃ p ∈ t, Metric.ball p (r p)) :=
      isOpen_biUnion fun _ _ => Metric.isOpen_ball
    rcases (K \ ⋃ p ∈ t, Metric.ball p (r p)).eq_empty_or_nonempty with hem | hne
    · exact ⟨1, one_pos, fun s hs _ => sdiff_eq_empty.1 hem hs⟩
    · obtain ⟨m, hm, hmin⟩ := (hK.diff hO).exists_isMinOn hne (hh.mono sdiff_subset)
      refine ⟨h m, (h0 m hm.1).lt_of_ne' fun h1 => hm.2 (hcover ⟨hm.1, h1⟩), fun s hs hlt => ?_⟩
      by_contra hn
      exact hlt.not_ge (hmin ⟨hs, hn⟩)
  refine ⟨max B 1, le_max_right _ _, ε, hε, fun s hs hlt => ?_⟩
  obtain ⟨p, hp, hsp⟩ := mem_iUnion₂.1 (hout s hs hlt)
  have hpZ := htZ p hp
  exact ⟨T p, hT p hpZ.1 hpZ.2, (hB' p hp).trans (le_max_left _ _),
    hstep p hpZ.1 hpZ.2 s hs hsp⟩

/-- **Persistence.** Let `h ≥ 0` be a quantity on the compact set `K` that decreases at most at the
rate `g`. If close to every state with `h = 0` it at least doubles within some time, then there is a
lower bound `η > 0` that holds from some time on for every solution with `h > 0` at the start. -/
theorem persist (hK : IsCompact K) {h : E → ℝ} (hh : ContinuousOn h K) (h0 : ∀ s ∈ K, 0 ≤ h s)
    {g : ℝ} (hg0 : 0 ≤ g) (hg : ∀ s ∈ K, ∀ t, 0 ≤ t → Real.exp (-g * t) * h s ≤ h (Φ.φ t s))
    (hb : ∀ s ∈ K, h s = 0 → ∃ T, 1 ≤ T ∧ ∃ r > 0, ∀ s' ∈ K, dist s' s < r →
      2 * h s' ≤ h (Φ.φ T s')) :
    ∃ η > 0, ∀ s ∈ K, 0 < h s → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → η ≤ h (Φ.φ t s) := by
  obtain ⟨B, hB, ε, hε, hstep⟩ := Φ.exists_step hK hh h0 hb
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-g * B) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.exp_pos _
  have hc1 : c ≤ 1 := by
    rw [hc, Real.exp_le_one_iff]
    have := mul_nonneg hg0 (zero_le_one.trans hB)
    linarith
  -- within the time `B` the factor is at least `c`
  have hloss : ∀ s ∈ K, ∀ t, 0 ≤ t → t ≤ B → c * h s ≤ h (Φ.φ t s) := fun s hs t ht htB => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (h0 s hs)) (hg s hs t ht)
    rw [hc, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left htB hg0
    linarith
  have ha0 : 0 < c * ε := mul_pos hc0 hε
  have haε : c * ε ≤ ε := mul_le_of_le_one_left hε.le hc1
  -- the level `c * ε` is reached again after a time between `1` and `B`
  have hnext : ∀ s ∈ K, c * ε ≤ h s → ∃ T, 1 ≤ T ∧ T ≤ B ∧ c * ε ≤ h (Φ.φ T s) :=
    fun s hs hle => by
      rcases lt_or_ge (h s) ε with hlt | hge
      · obtain ⟨T, h1, h2, h3⟩ := hstep s hs hlt
        exact ⟨T, h1, h2, by linarith⟩
      · exact ⟨1, le_rfl, hB,
          (mul_le_mul_of_nonneg_left hge hc0.le).trans (hloss s hs 1 zero_le_one hB)⟩
  have hstay : ∀ n : ℕ, ∀ s ∈ K, c * ε ≤ h s → ∀ t : ℝ, 0 ≤ t → t ≤ n → c * (c * ε) ≤ h (Φ.φ t s) := by
    intro n
    induction n with
    | zero =>
      intro s hs hle t ht htn
      rw [Nat.cast_zero] at htn
      exact (mul_le_mul_of_nonneg_left hle hc0.le).trans
        (hloss s hs t ht (htn.trans (zero_le_one.trans hB)))
    | succ n ih =>
      intro s hs hle t ht htn
      obtain ⟨T, h1, h2, h3⟩ := hnext s hs hle
      rcases le_total t T with htT | hTt
      · exact (mul_le_mul_of_nonneg_left hle hc0.le).trans (hloss s hs t ht (htT.trans h2))
      · have hT0 : 0 ≤ T := zero_le_one.trans h1
        have h4 := ih _ (Φ.mem s hs T hT0) h3 (t - T) (by linarith) (by push_cast at htn; linarith)
        rwa [← Φ.add s hs T (t - T) hT0 (by linarith), add_sub_cancel] at h4
  -- and it is reached a first time
  have hreach : ∀ n : ℕ, ∀ s ∈ K, c * ε ≤ 2 ^ n * h s → ∃ T, 0 ≤ T ∧ c * ε ≤ h (Φ.φ T s) := by
    intro n
    induction n with
    | zero =>
      intro s hs hle
      exact ⟨0, le_rfl, by rw [Φ.zero s hs]; simpa using hle⟩
    | succ n ih =>
      intro s hs hle
      rcases lt_or_ge (h s) ε with hlt | hge
      · obtain ⟨T, h1, h2, h3⟩ := hstep s hs hlt
        have hT0 : 0 ≤ T := zero_le_one.trans h1
        obtain ⟨T', h4, h5⟩ := ih _ (Φ.mem s hs T hT0) (by
          have := mul_le_mul_of_nonneg_left h3 (pow_nonneg zero_le_two n : (0 : ℝ) ≤ 2 ^ n)
          rw [pow_succ] at hle
          linarith)
        exact ⟨T + T', add_nonneg hT0 h4, by rwa [Φ.add s hs T T' hT0 h4]⟩
      · exact ⟨0, le_rfl, by rw [Φ.zero s hs]; exact haε.trans hge⟩
  refine ⟨c * (c * ε), mul_pos hc0 ha0, fun s hs hpos => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c * ε / h s) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨T, hT, h1⟩ := hreach n s hs ((div_lt_iff₀ hpos).1 hn).le
  refine ⟨T, hT, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (t - T)
  have h2 := hstay m _ (Φ.mem s hs T hT) h1 (t - T) (by linarith) hm
  rwa [← Φ.add s hs T (t - T) hT (by linarith), add_sub_cancel] at h2

/-! ### Stability and convergence -/

/-- Stability of `e` for the starts in `G`. -/
def StableOn (G : Set E) (e : E) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ s ∈ G, dist s e < η → ∀ t, 0 ≤ t → dist (Φ.φ t s) e < ε

variable {Φ} {G : Set E} {e : E}

/-- If `e` is stable in the compact invariant set `G` and attracts all starts in `G`, it does so
uniformly. -/
theorem exists_uniform_time (hG : IsCompact G) (hGK : G ⊆ K)
    (hinv : ∀ s ∈ G, ∀ t, 0 ≤ t → Φ.φ t s ∈ G) (hstab : Φ.StableOn G e)
    (hattr : ∀ s ∈ G, ∀ ε > 0, ∃ T, 0 ≤ T ∧ dist (Φ.φ T s) e < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, 1 ≤ T ∧ ∀ s ∈ G, ∀ t, T ≤ t → dist (Φ.φ t s) e < ε := by
  obtain ⟨η, hη, h1⟩ := hstab ε hε
  have h2 : ∀ s ∈ G, ∃ T, 0 ≤ T ∧ ∃ r > 0, ∀ s' ∈ G, dist s' s < r →
      ∀ t, T ≤ t → dist (Φ.φ t s') e < ε := fun s hs => by
    obtain ⟨T, hT, h3⟩ := hattr s hs (η / 2) (half_pos hη)
    obtain ⟨r, hr, h4⟩ := Φ.exists_nhds (hGK hs) hT (half_pos hη)
    refine ⟨T, hT, r, hr, fun s' hs' hd t ht => ?_⟩
    have h5 : dist (Φ.φ T s') e < η := by
      linarith [dist_triangle (Φ.φ T s') (Φ.φ T s) e, h4 s' (hGK hs') hd T hT le_rfl]
    have h6 := h1 _ (hinv s' hs' T hT) h5 (t - T) (by linarith)
    rwa [← Φ.add s' (hGK hs') T (t - T) hT (by linarith), add_sub_cancel] at h6
  choose! T hT r hr h3 using h2
  obtain ⟨p, hpG, hcover⟩ := hG.elim_nhds_subcover (fun s => Metric.ball s (r s))
    fun s hs => Metric.ball_mem_nhds s (hr s hs)
  obtain ⟨B, hB⟩ := (p.image T).bddAbove
  refine ⟨max B 1, le_max_right _ _, fun s hs t ht => ?_⟩
  obtain ⟨b, hb, hsb⟩ := mem_iUnion₂.1 (hcover hs)
  exact h3 b (hpG b hb) s hs hsb t
    ((hB (Finset.mem_coe.2 (Finset.mem_image_of_mem T hb))).trans ((le_max_left _ _).trans ht))

/-- **Stability in a larger set.** Let `e` be stable in the invariant set `G`, and let it attract the
starts in `G` close to `e`. If a map `ρ` sends `K` to `G`, does not increase the distance to `e`,
and the distance of `s` and `ρ s` does not increase along solutions, then `e` is stable in `K`. -/
theorem stable_of_retract (hG : IsCompact G) (hGK : G ⊆ K)
    (hinv : ∀ s ∈ G, ∀ t, 0 ≤ t → Φ.φ t s ∈ G) (hstab : Φ.StableOn G e) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hattr : ∀ s ∈ G, dist s e < r₀ → ∀ ε > 0, ∃ T, 0 ≤ T ∧ dist (Φ.φ T s) e < ε) {ρ : E → E}
    (hρG : ∀ s ∈ K, ρ s ∈ G) (hρe : ∀ s ∈ K, dist (ρ s) e ≤ dist s e)
    (hρd : ∀ s ∈ K, dist s (ρ s) ≤ dist s e)
    (hρt : ∀ s ∈ K, ∀ t, 0 ≤ t → dist (Φ.φ t s) (ρ (Φ.φ t s)) ≤ dist s (ρ s)) :
    Φ.StableOn K e := by
  intro ε hε
  obtain ⟨η₁, hη₁, h1⟩ := hstab (min (ε / 2) (r₀ / 2)) (lt_min (half_pos hε) (half_pos hr₀))
  obtain ⟨r, hr⟩ : ∃ r, r = min η₁ r₀ / 2 := ⟨_, rfl⟩
  have hm : 0 < min η₁ r₀ := lt_min hη₁ hr₀
  have hr0 : 0 < r := by rw [hr]; exact half_pos hm
  have hrη : r < η₁ := by rw [hr]; exact (half_lt_self hm).trans_le (min_le_left _ _)
  -- the solutions with a start in `G` at distance at most `r` from `e`, and their limits
  let G' : Set E := {s ∈ G | ∀ t, 0 ≤ t → dist (Φ.φ t s) e ≤ min (ε / 2) (r₀ / 2)}
  have hG' : IsCompact G' := by
    have h2 : G' = G ∩ ⋂ t : Ici (0 : ℝ), {s ∈ G | dist (Φ.φ t s) e ≤ min (ε / 2) (r₀ / 2)} := by
      ext s
      simp only [G', mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.forall, mem_Ici]
      exact ⟨fun h => ⟨h.1, fun t ht => ⟨h.1, h.2 t ht⟩⟩, fun h => ⟨h.1, fun t ht => (h.2 t ht).2⟩⟩
    rw [h2]
    refine hG.inter_right (isClosed_iInter fun t => ?_)
    have h3 : ContinuousOn (fun s => dist (Φ.φ t s) e) G := by
      refine Metric.continuousOn_iff.2 fun s hs δ hδ => ?_
      obtain ⟨a, ha, h4⟩ := Φ.exists_nhds (hGK hs) t.2 hδ
      exact ⟨a, ha, fun s' hs' hd => (dist_dist_dist_le_left _ _ _).trans_lt
        (h4 s' (hGK hs') hd t t.2 le_rfl)⟩
    exact h3.preimage_isClosed_of_isClosed hG.isClosed isClosed_Iic
  have hsub : G' ⊆ G := fun s hs => hs.1
  have hin : ∀ s ∈ G, dist s e ≤ r → s ∈ G' := fun s hs hd =>
    ⟨hs, fun t ht => (h1 s hs (hd.trans_lt hrη) t ht).le⟩
  obtain ⟨T, hT, h2⟩ := exists_uniform_time (Φ := Φ) (e := e) hG' (hsub.trans hGK)
    (fun s hs t ht => ⟨hinv s hs.1 t ht, fun t' ht' => by
      rw [← Φ.add s (hGK hs.1) t t' ht ht']
      exact hs.2 _ (add_nonneg ht ht')⟩)
    (fun ε hε => by
      obtain ⟨η, hη, h⟩ := hstab ε hε
      exact ⟨η, hη, fun s hs => h s hs.1⟩)
    (fun s hs => hattr s hs.1 (by
      have h3 := hs.2 0 le_rfl
      rw [Φ.zero s (hGK hs.1)] at h3
      exact (h3.trans (min_le_right _ _)).trans_lt (half_lt_self hr₀)))
    (half_pos hr0)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  obtain ⟨C, hC, h3⟩ := Φ.lip T hT0
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min r (min (r / 2) (ε / 2) / C) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by
    rw [hζ]
    exact lt_min hr0 (div_pos (lt_min (half_pos hr0) (half_pos hε)) hC)
  have hCζ : C * ζ ≤ min (r / 2) (ε / 2) := by
    rw [← le_div_iff₀' hC, hζ]
    exact min_le_right _ _
  have hCr := hCζ.trans (min_le_left _ _)
  have hCε := hCζ.trans (min_le_right _ _)
  -- the comparison with the solution that starts at `ρ s`
  have h4 : ∀ s ∈ K, dist s (ρ s) ≤ ζ → ∀ t, 0 ≤ t → t ≤ T →
      dist (Φ.φ t s) (Φ.φ t (ρ s)) ≤ C * ζ := fun s hs hd t ht htT =>
    (h3 s hs _ (hGK (hρG s hs)) t ht htT).trans (mul_le_mul_of_nonneg_left hd hC.le)
  have h5 : ∀ n : ℕ, ∀ s ∈ K, dist (ρ s) e ≤ r → dist s (ρ s) ≤ ζ → ∀ t : ℝ, 0 ≤ t → t ≤ n →
      dist (Φ.φ t s) e < ε := by
    have hfirst : ∀ s ∈ K, dist (ρ s) e ≤ r → dist s (ρ s) ≤ ζ → ∀ t, 0 ≤ t → t ≤ T →
        dist (Φ.φ t s) e < ε := fun s hs hd hd' t ht htT => by
      have h6 := h1 _ (hρG s hs) (hd.trans_lt hrη) t ht
      linarith [h4 s hs hd' t ht htT, dist_triangle (Φ.φ t s) (Φ.φ t (ρ s)) e,
        min_le_left (ε / 2) (r₀ / 2)]
    intro n
    induction n with
    | zero =>
      intro s hs hd hd' t ht htn
      rw [Nat.cast_zero] at htn
      exact hfirst s hs hd hd' t ht (htn.trans hT0)
    | succ n ih =>
      intro s hs hd hd' t ht htn
      rcases le_total t T with htT | hTt
      · exact hfirst s hs hd hd' t ht htT
      · have hs' := Φ.mem s hs T hT0
        have h6 := h2 _ (hin _ (hρG s hs) hd) T le_rfl
        have h7 := ih _ hs' ((hρe _ hs').trans (by
          linarith [h4 s hs hd' T hT0 le_rfl, dist_triangle (Φ.φ T s) (Φ.φ T (ρ s)) e]))
          ((hρt s hs T hT0).trans hd') (t - T) (by linarith) (by push_cast at htn; linarith)
        rwa [← Φ.add s hs T (t - T) hT0 (by linarith), add_sub_cancel] at h7
  refine ⟨ζ, hζ0, fun s hs hd t ht => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact h5 n s hs (((hρe s hs).trans hd.le).trans (hζ ▸ min_le_left _ _))
    ((hρd s hs).trans hd.le) t ht hn

/-- **Convergence.** Let `e` be stable in `K`, and let `p` be a limit point of the solution with
start `s`. If the solution with start `p` comes arbitrarily close to `e`, then the one with start `s`
converges to `e`. -/
theorem tendsto_of_stable (hstab : Φ.StableOn K e) {s p : E} (hs : s ∈ K) (hp : p ∈ K)
    (hlim : ∀ ε > 0, ∃ t, 0 ≤ t ∧ dist (Φ.φ t s) p < ε)
    (hpe : ∀ ε > 0, ∃ T, 0 ≤ T ∧ dist (Φ.φ T p) e < ε) :
    Tendsto (fun t => Φ.φ t s) atTop (𝓝 e) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨η, hη, h1⟩ := hstab ε hε
  obtain ⟨T, hT, h2⟩ := hpe (η / 2) (half_pos hη)
  obtain ⟨r, hr, h3⟩ := Φ.exists_nhds hp hT (half_pos hη)
  obtain ⟨t₀, ht₀, h4⟩ := hlim r hr
  have hs₀ := Φ.mem s hs t₀ ht₀
  have h5 : dist (Φ.φ T (Φ.φ t₀ s)) e < η := by
    linarith [dist_triangle (Φ.φ T (Φ.φ t₀ s)) (Φ.φ T p) e, h3 _ hs₀ h4 T hT le_rfl]
  refine ⟨t₀ + T, fun t ht => ?_⟩
  have h6 := h1 _ (Φ.mem _ hs₀ T hT) h5 (t - (t₀ + T)) (by linarith)
  rwa [← Φ.add s hs t₀ T ht₀ hT, ← Φ.add s hs (t₀ + T) _ (add_nonneg ht₀ hT) (by linarith),
    add_sub_cancel] at h6

end Semiflow

end SIRS.TwoVariants
