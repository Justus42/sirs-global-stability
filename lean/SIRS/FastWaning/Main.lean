import SIRS.FastWaning.Decrease
import SIRS.Dynamics.ClassicalV

/-!
# Fast loss of immunity: every solution converges, for any number of cities

`globallyStable_of_waning`: if `W` is nonnegative and irreducible, `1 < R0`, and in every city

  `(γ² - δ²) * (∑ j, W i j + δ) < 2 * γ * δ²`,

then there is exactly one endemic equilibrium and every solution with an admissible start and `y ≠ 0`
converges to it. The condition holds in particular if `γ i ≤ δ i` in every city
(`globallyStable_of_le`), whatever `W` is.

The proof: the largest relative deviation from the equilibrium decreases (`Decrease.lean`). While it
is at least `1`, missing infection cannot be the largest term, because all `y i` are positive. So it
gets below `1` in finite time, and from then on every `y i` stays away from `0`. No separate result
on persistence is needed.
-/

open Set Filter Topology

namespace SIRS

variable {ι : Type*} [Fintype ι] {P : Params ι} {e : State ι}

/-- The condition of the theorem for the rates of every city. -/
def FastWaning (P : Params ι) : Prop :=
  ∀ i, (P.γ i ^ 2 - P.δ i ^ 2) * (∑ j, P.W i j + P.δ i) < 2 * P.γ i * P.δ i ^ 2

/-- If nobody stays immune longer (on average) than infected, the condition holds. -/
theorem fastWaning_of_le (hP : P.Valid) (h : ∀ i, P.γ i ≤ P.δ i) : FastWaning P := by
  intro i
  have hγ := hP.γ_pos i
  have hδ := hP.δ_pos i
  have h1 : 0 ≤ ∑ j, P.W i j := Finset.sum_nonneg fun j _ => hP.irreducible.nonneg i j
  have h2 : P.γ i ^ 2 - P.δ i ^ 2 ≤ 0 := by nlinarith [h i]
  have h3 := mul_nonpos_of_nonpos_of_nonneg h2 (add_nonneg h1 hδ.le)
  have h4 : 0 < 2 * P.γ i * P.δ i ^ 2 := by positivity
  linarith

/-- Convergence to a given endemic equilibrium. -/
theorem tendsto_of_fastWaning (hP : P.Valid) (hF : FastWaning P) (he : P.IsEndemic e)
    {u : ℝ → State ι} (hu : P.IsSolution u) (h0 : (u 0).Admissible) (hy : (u 0).y ≠ 0) :
    Tendsto u atTop (𝓝 e) := by
  choose b m hS using fun i => exists_shape (hP.γ_pos i) (hP.δ_pos i) (hF i)
  have hadm : ∀ t, 0 ≤ t → (u t).Admissible := fun t ht => hu.admissible hP.nonneg h0 ht
  have hypos : ∀ t, 0 < t → ∀ i, 0 < (u t).y i := fun t ht i => hu.y_pos hP h0 hy ht i
  have hder : ∀ θ t₀, 0 ≤ t₀ → ∀ (k : ι × Fin 6) t, t₀ ≤ t →
      HasDerivWithinAt (fun τ => term θ b m e k (u τ)) (termDot P θ b m e k (u t)) (Ici t₀) t :=
    fun θ t₀ ht₀ k t ht => (hasDerivWithinAt_term hu k (ht₀.trans ht)).mono (Ici_subset_Ici.2 ht₀)
  -- the term `-p` is below `a` if some infection is present and `1 ≤ a`
  have hone : ∀ {s : State ι} {i : ι}, 0 < s.y i → -devY e s i < 1 := fun {s i} h => by
    have := div_pos h (he.y_pos hP i)
    simp only [devY]; linarith
  -- Phase 1: all terms get below `1`.
  obtain ⟨t₁, ht₁, hlt₁⟩ : ∃ t, 1 ≤ t ∧ ∀ k, term 0 b m e k (u t) < 1 := by
    refine exists_lt_of_faces_neg isCompact_admissible (d := termDot P 0 b m e) continuous_term
      continuous_termDot (fun s (hs : s.Admissible) k hk hmax => ?_)
      (fun t ht => hadm t (zero_le_one.trans ht)) (hder 0 1 zero_le_one)
    have ha : 0 < term 0 b m e k s := one_pos.trans_le hk
    have hk1 : k.2 ≠ 1 := by
      obtain ⟨i, k⟩ := k
      rintro rfl
      simp [term] at ha
    have hsame : ∀ j : ι × Fin 6, j.2 ≠ 1 → term 1 b m e j s = term 0 b m e j s := by
      rintro ⟨i, j⟩ hj
      fin_cases j <;> first | exact absurd rfl hj | rfl
    have hsame' : termDot P 1 b m e k s = termDot P 0 b m e k s := by
      obtain ⟨i, j⟩ := k
      fin_cases j <;> first | exact absurd rfl hk1 | rfl
    rw [← hsame']
    refine termDot_neg hP he hS hs ha (fun j => ?_) (hsame k hk1) fun h => absurd h hk1
    by_cases hj : j.2 = 1
    · obtain ⟨i, j⟩ := j
      obtain rfl : j = 1 := hj
      refine le_trans ?_ hk
      change -(1 * devY e s i) ≤ 1
      have := div_nonneg (hs.y_nonneg i) (he.y_pos hP i).le
      simp only [devY]; linarith
    · exact (hsame j hj).trans_le (hmax j)
  have ht₁0 : 0 < t₁ := one_pos.trans_le ht₁
  -- so all terms, `-p` included, are at most some `c < 1`
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ k, term 1 b m e k (u t₁) ≤ c := by
    have h1 : ∀ k, term 1 b m e k (u t₁) < 1 := by
      rintro ⟨i, k⟩
      have h2 := hlt₁ (i, k)
      fin_cases k
      · exact h2
      · change -(1 * devY e (u t₁) i) < 1
        rw [one_mul]
        exact hone (hypos t₁ ht₁0 i)
      · exact h2
      · exact h2
      · exact h2
      · exact h2
    have h2 : ∀ᶠ c in 𝓝[<] (1 : ℝ), ∀ k, term 1 b m e k (u t₁) ≤ c :=
      eventually_all.2 fun k => ((eventually_gt_nhds (h1 k)).filter_mono nhdsWithin_le_nhds).mono
        fun c hc => hc.le
    have h3 : ∀ᶠ c in 𝓝[<] (1 : ℝ), 0 < c :=
      (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds
    obtain ⟨c, ⟨h2, h3⟩, h4⟩ := ((h2.and h3).and self_mem_nhdsWithin).exists
    exact ⟨c, h3, h4, h2⟩
  -- levels are never crossed upwards
  have hstay : ∀ {a t₀ : ℝ}, 0 < a → 0 < t₀ → (∀ k, term 1 b m e k (u t₀) ≤ a) →
      ∀ t, t₀ ≤ t → ∀ k, term 1 b m e k (u t) ≤ a := by
    intro a t₀ ha ht₀ hle t ht k
    refine le_of_faces_neg (d := termDot P 1 b m e) (hder 1 t₀ ht₀.le)
      (fun τ hτ hall k hk => ?_) hle ht k
    have hτ0 : 0 < τ := ht₀.trans_le hτ
    refine termDot_neg hP he hS (hadm τ hτ0.le) ha hall hk fun hk1 => ?_
    obtain ⟨i, k⟩ := k
    obtain rfl : k = 1 := hk1
    rw [← hk]
    change -(1 * devY e (u τ) i) < 1
    rw [one_mul]
    exact hone (hypos τ hτ0 i)
  -- Phase 2: all terms get below every positive level.
  have hsmall : ∀ ε, 0 < ε → ∀ᶠ t in atTop, ∀ k, term 1 b m e k (u t) ≤ ε := by
    intro ε hε
    have hK : IsCompact ({s : State ι | s.Admissible} ∩ ⋂ k, {s | term 1 b m e k s ≤ c}) :=
      isCompact_admissible.inter_right
        (isClosed_iInter fun k => isClosed_le (continuous_term k) continuous_const)
    obtain ⟨t₂, ht₂, hlt₂⟩ : ∃ t, t₁ ≤ t ∧ ∀ k, term 1 b m e k (u t) < ε := by
      refine exists_lt_of_faces_neg hK (d := termDot P 1 b m e) continuous_term
        continuous_termDot (fun s hs k hk hmax => ?_)
        (fun t ht => ⟨hadm t (ht₁0.le.trans ht), mem_iInter.2 (hstay hc0 ht₁0 hc t ht)⟩)
        (hder 1 t₁ ht₁0.le)
      exact termDot_neg hP he hS hs.1 (hε.trans_le hk) hmax rfl
        fun _ => (mem_iInter.1 hs.2 k : term 1 b m e k s ≤ c).trans_lt hc1
    filter_upwards [eventually_ge_atTop t₂] with t ht
    exact hstay hε (ht₁0.trans_le ht₂) (fun k => (hlt₂ k).le) t ht
  -- hence the relative deviations tend to `0`
  have hdevY : ∀ i, Tendsto (fun t => devY e (u t) i) atTop (𝓝 0) := by
    intro i
    refine Metric.tendsto_nhds.2 fun ε hε => (hsmall (ε / 2) (half_pos hε)).mono fun t ht => ?_
    have h1 : devY e (u t) i ≤ ε / 2 := ht (i, 0)
    have h2 : -(1 * devY e (u t) i) ≤ ε / 2 := ht (i, 1)
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hdevZ : ∀ i, Tendsto (fun t => devZ e (u t) i) atTop (𝓝 0) := by
    intro i
    have hb : 0 < b i := one_pos.trans (hS i).one_lt_b
    have h0 : Tendsto (fun t => devZ e (u t) i / b i) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => (hsmall (ε / 2) (half_pos hε)).mono fun t ht => ?_
      have h1 : devZ e (u t) i / b i ≤ ε / 2 := ht (i, 2)
      have h2 : -(devZ e (u t) i / b i) ≤ ε / 2 := ht (i, 3)
      rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    simpa [div_mul_cancel₀ _ hb.ne'] using h0.mul_const (b i)
  have hY : Tendsto (fun t => (u t).y) atTop (𝓝 e.y) := tendsto_pi_nhds.2 fun i => by
    have h1 := ((hdevY i).add_const 1).mul_const (e.y i)
    simpa [devY, div_mul_cancel₀ _ (he.y_pos hP i).ne'] using h1
  have hZ : Tendsto (fun t => (u t).z) atTop (𝓝 e.z) := tendsto_pi_nhds.2 fun i => by
    have h1 := ((hdevZ i).add_const 1).mul_const (e.z i)
    simpa [devZ, div_mul_cancel₀ _ (he.z_pos hP i).ne'] using h1
  exact hY.prodMk_nhds hZ

/-- **Main theorem.** For any number of cities: if `W` is nonnegative and irreducible, all `γ i`,
`δ i` are positive, `1 < R0`, and `(γ² - δ²) * (∑ j, W i j + δ) < 2 * γ * δ²` in every city, then the
conjecture of Gatti and Como holds for these rates. -/
theorem globallyStable_of_waning [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0)
    (h : ∀ i, (P.γ i ^ 2 - P.δ i ^ 2) * (∑ j, P.W i j + P.δ i) < 2 * P.γ i * P.δ i ^ 2) :
    GloballyStable P := by
  obtain ⟨e, he⟩ := exists_isEndemic hP hR
  exact globallyStable_of_tendsto he fun _ hu h0 hy => tendsto_of_fastWaning hP h he hu h0 hy

/-- **Fast loss of immunity.** For any number of cities: if immunity is lost at least as fast as
infected people recover (`γ i ≤ δ i` in every city), the conjecture of Gatti and Como holds. -/
theorem globallyStable_of_le [DecidableEq ι] (hP : P.Valid) (hR : 1 < P.R0)
    (h : ∀ i, P.γ i ≤ P.δ i) : GloballyStable P :=
  globallyStable_of_waning hP hR (fastWaning_of_le hP h)

end SIRS
