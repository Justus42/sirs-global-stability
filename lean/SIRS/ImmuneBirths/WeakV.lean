module

public import SIRS.TwoVariants.Semiflow

@[expose] public section

/-!
# Convergence with a function `V` that does not decrease strictly

`SIRS/Demography/Fractions.lean` uses `V = ∑ k, w k * G (q k s)` with weights `w k > 0` and a negative
derivative. Here some weights may be zero and the derivative only has to be `≤ 0`.

* `exists_limit_const`: a function that does not increase along a solution in a compact set is
  constant along the solutions that start at some limit point. This is the part of LaSalle's principle
  that is needed.
* `Fractions.tendsto_of_weakly_decreasing`: a stable state `e` attracts a solution, if it is reached by all
  solutions along which the derivative of `V` vanishes.
* `goh_dist`: a bound for the distance `|q - q*|` by `G q`, for stability.
-/

open Set Filter Topology

namespace SIRS

open TwoVariants (Semiflow exists_semiflow solves_shift)

/-- **Limit points.** Let the solution with start `s` stay in the compact set `A`, and let the continuous
function `L` not increase along it. Then there is a limit point `p` such that `L` is constant along the
solution with start `p`. -/
theorem exists_limit_const {E : Type*} [MetricSpace E] {K A : Set E} (Φ : Semiflow K)
    (hA : IsCompact A) (hAK : A ⊆ K) {L : E → ℝ} (hL : ContinuousOn L A) {s : E} (hsK : s ∈ K)
    (hs : ∀ t, 0 ≤ t → Φ.φ t s ∈ A) (hanti : AntitoneOn (fun t => L (Φ.φ t s)) (Ici 0)) :
    ∃ p ∈ A, (∀ ε > 0, ∃ t, 0 ≤ t ∧ dist (Φ.φ t s) p < ε) ∧
      ∀ t, 0 ≤ t → Φ.φ t p ∈ A ∧ L (Φ.φ t p) = L p := by
  obtain ⟨p, hpA, ψ, hψ, hlim⟩ := hA.tendsto_subseq (x := fun n : ℕ => Φ.φ n s)
    fun n => hs n n.cast_nonneg
  have hψ' : Tendsto (fun n => (ψ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  -- `L` has a limit along the solution
  obtain ⟨B, hB⟩ := hA.bddBelow_image hL
  have hg : Antitone fun t : ℝ => L (Φ.φ (max t 0) s) := fun a b hab =>
    hanti (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hgl := tendsto_atTop_ciInf hg ⟨B, by
    rintro _ ⟨t, rfl⟩
    exact hB (mem_image_of_mem L (hs _ (le_max_right t 0)))⟩
  set l := ⨅ t : ℝ, L (Φ.φ (max t 0) s)
  -- and this limit is its value along the solution with start `p`
  have key : ∀ t, 0 ≤ t → Φ.φ t p ∈ A ∧ L (Φ.φ t p) = l := fun t ht => by
    have h1 : Tendsto (fun n => Φ.φ (ψ n + t) s) atTop (𝓝 (Φ.φ t p)) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨r, hr, h2⟩ := Φ.exists_nhds (hAK hpA) ht hε
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hlim r hr
      refine ⟨m, fun n hn => ?_⟩
      rw [Φ.add s hsK _ t (ψ n).cast_nonneg ht]
      exact h2 _ (hAK (hs _ (ψ n).cast_nonneg)) (hm n hn) t ht le_rfl
    have h2 : ∀ n, Φ.φ (ψ n + t) s ∈ A := fun n => hs _ (add_nonneg (ψ n).cast_nonneg ht)
    have h3 : Φ.φ t p ∈ A := hA.isClosed.mem_of_tendsto h1 (Eventually.of_forall h2)
    refine ⟨h3, tendsto_nhds_unique ((hL _ h3).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall h2⟩)) ?_⟩
    refine (hgl.comp (tendsto_atTop_add_const_right _ t hψ')).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [max_eq_left (add_nonneg (ψ n).cast_nonneg ht)]
  have h0 := (key 0 le_rfl).2
  rw [Φ.zero p (hAK hpA)] at h0
  exact ⟨p, hpA, fun ε hε => by
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hlim ε hε
    exact ⟨ψ m, (ψ m).cast_nonneg, hm m le_rfl⟩, fun t ht => ⟨(key t ht).1, (key t ht).2.trans h0.symm⟩⟩

/-- The distance of `r` and `a` is bounded by the term of `V`. -/
theorem goh_dist {a r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    (r - a) ^ 2 ≤ 4 * (r - a - a * Real.log (r / a)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = √r := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √a := ⟨_, rfl⟩
  have p0 : 0 < p := hp ▸ Real.sqrt_pos.2 hr
  have q0 : 0 < q := hq ▸ Real.sqrt_pos.2 ha
  have p1 : p ≤ 1 := hp ▸ Real.sqrt_le_one.2 hr1
  have q1 : q ≤ 1 := hq ▸ Real.sqrt_le_one.2 ha1
  have er : r = p ^ 2 := by rw [hp, Real.sq_sqrt hr.le]
  have ea : a = q ^ 2 := by rw [hq, Real.sq_sqrt ha.le]
  have h1 : Real.log (r / a) ≤ 2 * (p / q - 1) := by
    rw [er, ea, ← div_pow, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (div_pos p0 q0)
    push_cast
    linarith
  have h2 : a * Real.log (r / a) ≤ 2 * (q * p - q ^ 2) := by
    refine (mul_le_mul_of_nonneg_left h1 ha.le).trans (le_of_eq ?_)
    rw [ea]; field_simp
  have h3 : (r - a) ^ 2 ≤ 4 * (p - q) ^ 2 := by
    have h4 : (p + q) ^ 2 ≤ 4 := by nlinarith
    calc (r - a) ^ 2 = (p + q) ^ 2 * (p - q) ^ 2 := by rw [er, ea]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  rw [er, ea] at h2 h3 ⊢
  linarith

namespace Fractions

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} [Fintype κ]
  {C : Fractions E κ} {w : κ → ℝ} {e : E} {u : ℝ → E}

omit [Fintype κ] in
theorem V_term_nonneg' (hw : ∀ k, 0 ≤ w k) (he : e ∈ C.inner) {s : E} (hs : s ∈ C.inner) (k : κ) :
    0 ≤ w k * (C.q k s - C.q k e - C.q k e * Real.log (C.q k s / C.q k e)) :=
  mul_nonneg (hw k) (goh_nonneg (he k) (hs k))

/-- `V` does not increase along solutions with positive fractions. -/
theorem antitoneOn_V (hu : Solves F u) (he : e ∈ C.inner) (hin : ∀ t, 0 ≤ t → u t ∈ C.inner)
    (hle : ∀ s ∈ C.inner, C.Vdot F w e s ≤ 0) : AntitoneOn (fun t => C.V w e (u t)) (Ici 0) :=
  have hder := fun τ (hτ : 0 ≤ τ) => hasDerivWithinAt_V (w := w) hu he hτ (hin τ hτ)
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun τ hτ => (hder τ hτ).continuousWithinAt)
    (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset)
    fun τ hτ => hle _ (hin τ (interior_subset hτ))

/-- **Convergence with weights `≥ 0` and a derivative `≤ 0`.** Let `e` be stable, and let every
admissible solution along which the derivative of `V` vanishes for `t > 0` converge to `e`; it may be
assumed that the fractions with a positive weight are positive at its start. Then every solution that
has positive fractions for `t > 0` converges to `e`. -/
theorem tendsto_of_weakly_decreasing (hF : LocallyLipschitz F)
    (hex : ∀ s ∈ C.adm, ∃ z : ℝ → E, z 0 = s ∧ Solves F z ∧ ∀ t, 0 ≤ t → z t ∈ C.adm)
    (hw : ∀ k, 0 ≤ w k) (he : e ∈ C.inner) (hle : ∀ s ∈ C.inner, C.Vdot F w e s ≤ 0)
    (hstab : StableIn F C.adm e)
    (hred : ∀ v : ℝ → E, Solves F v → v 0 ∈ C.adm → (∀ k, 0 < w k → 0 < C.q k (v 0)) →
      (∀ t, 0 < t → v t ∈ C.inner → C.Vdot F w e (v t) = 0) → Tendsto v atTop (𝓝 e))
    (hu : Solves F u) (h0 : u 0 ∈ C.adm) (hin : ∀ t, 0 < t → u t ∈ C.inner) :
    Tendsto u atTop (𝓝 e) := by
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_semiflow hF C.compact hex
  -- the solution from time `1` on
  let v : ℝ → E := fun t => u (1 + t)
  have hv : Solves F v := solves_shift hu zero_le_one
  have hvin : ∀ t, 0 ≤ t → v t ∈ C.inner := fun t ht => hin _ (by linarith)
  have hv0 : v 0 ∈ C.adm := C.inner_subset (hvin 0 le_rfl)
  have hvΦ : ∀ t, 0 ≤ t → v t = Φ.φ t (v 0) := hΦu v hv hv0
  have hanti := antitoneOn_V hv he hvin hle
  -- it stays in a compact set `A` on which `V` is continuous
  let ε : κ → ℝ := fun k => C.q k e * Real.exp (-(C.V w e (v 0) / w k / C.q k e + 1))
  have hε : ∀ k, 0 < ε k := fun k => mul_pos (he k) (Real.exp_pos _)
  let A : Set E := C.adm ∩ ⋂ k, ⋂ (_ : 0 < w k), {s | ε k ≤ C.q k s}
  have hAε : ∀ s ∈ A, ∀ k, 0 < w k → 0 < C.q k s := fun s hs k hk =>
    (hε k).trans_le (mem_iInter₂.1 hs.2 k hk)
  have hA : IsCompact A := C.compact.inter_right (isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le continuous_const (C.smooth k).continuous)
  have hVA : ContinuousOn (C.V w e) A := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    rcases (hw k).eq_or_lt with hk | hk
    · simp only [← hk, zero_mul]
      exact continuousOn_const
    · have hq := (C.smooth k).continuous.continuousOn (s := A)
      exact continuousOn_const.mul ((hq.sub continuousOn_const).sub (continuousOn_const.mul
        ((hq.div_const _).log fun s hs => (div_pos (hAε s hs k hk) (he k)).ne')))
  have hvA : ∀ t, 0 ≤ t → v t ∈ A := fun t ht => by
    refine ⟨C.inner_subset (hvin t ht), mem_iInter₂.2 fun k hk => goh_lower (he k) (hvin t ht k) ?_⟩
    rw [le_div_iff₀' hk]
    exact (Finset.single_le_sum (fun k _ => V_term_nonneg' hw he (hvin t ht) k)
      (Finset.mem_univ k)).trans (hanti self_mem_Ici ht ht)
  obtain ⟨p, hpA, hlim, hconst⟩ := exists_limit_const Φ hA inter_subset_left hVA hv0
    (fun t ht => hvΦ t ht ▸ hvA t ht) (hanti.congr fun t ht => by simp only; rw [hvΦ t ht])
  -- the solution with start `p` converges to `e`
  have hp0 : Φ.φ 0 p = p := Φ.zero p hpA.1
  have hpe : Tendsto (fun t => Φ.φ t p) atTop (𝓝 e) := by
    refine hred _ (hΦ p hpA.1) (hp0.symm ▸ hpA.1) (hp0.symm ▸ hAε p hpA) fun t ht hti => ?_
    have h1 := (hasDerivWithinAt_V (w := w) (hΦ p hpA.1) he ht.le hti).hasDerivAt (Ici_mem_nhds ht)
    refine h1.unique ((hasDerivAt_const t (C.V w e p)).congr_of_eventuallyEq ?_)
    filter_upwards [Ici_mem_nhds ht] with τ hτ
    exact (hconst τ hτ).2
  -- so does `u`
  have h1 : Tendsto (fun t => Φ.φ t (u 0)) atTop (𝓝 e) := by
    refine Semiflow.tendsto_of_stable (fun ε hε => ?_) h0 hpA.1 (fun ε hε => ?_) fun ε hε => ?_
    · obtain ⟨η, hη, h2⟩ := hstab ε hε
      have h3 : ∀ s ∈ C.adm, Φ.φ 0 s = s := Φ.zero
      exact ⟨η, hη, fun s hs hd => h2 _ (hΦ s hs) ((h3 s hs).symm ▸ hs) ((h3 s hs).symm ▸ hd)⟩
    · obtain ⟨t, ht, h2⟩ := hlim ε hε
      refine ⟨1 + t, by linarith, ?_⟩
      rwa [← hΦu u hu h0 (1 + t) (by linarith), show u (1 + t) = v t from rfl, hvΦ t ht]
    · obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hpe ε hε
      exact ⟨max T 0, le_max_right _ _, hT _ (le_max_left _ _)⟩
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (hΦu u hu h0 t ht).symm

end Fractions

end SIRS
