module

public import SIRS.FatalNetwork.Counterexample.FastSlow
public import SIRS.Unordered.Threshold
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# The five numbers per pair that matter

In the network of the counterexample both infectious stages have the same recovery and infection rates. So the numbers
of infected people `a + y`, together with the susceptible of all cities and the immune of the first cities, form a
closed system. `redField` is this system after division by the equilibrium values: for every pair, `r 0` are the
susceptible, `r 1` the infected and `r 2` the immune of the first city, `r 3` the susceptible and `r 4` the infected of
the second city.

* `isTraj_chart`: its solutions, in the coordinates of `FastSlow.lean`.
* `start_eq_of_tendsto`: if a solution is after some time its own start, moved by one pair, and it converges, then all
  pairs start in the same state.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.FatalNetwork.Counterexample

open SIRS.Unified.Unordered.Counterexample (m c)

variable {ι : Type*}

/-- The reduced system. -/
noncomputable def redField (K : ℝ) (pr : ι → ι) (r : Fin 5 → ι → ℝ) : Fin 5 → ι → ℝ
  | 0 => fun j => K * (1 + m * K) / (K - 1) - (1 / K + K ^ 4) * r 0 j +
      (K ^ 4 + K ^ 2 - 1 - (m * K ^ 2 + 1 / K) / (K - 1)) * r 2 j - K ^ 2 * (r 0 j * r 4 (pr j))
  | 1 => fun j => K * (r 0 j * r 4 (pr j) - r 1 j)
  | 2 => fun j => (K ^ 2 - 1) * (K - 1) * r 1 j + K ^ 4 * (K - 1) * r 0 j - (K - 1) * (K ^ 4 + K ^ 2 - 1) * r 2 j
  | 3 => fun j => (1 + c * K) / K - r 3 j / K - c * (r 3 j * r 1 j)
  | 4 => fun j => K * (r 3 j * r 1 j - r 4 j)

/-- Fast and slow coordinates. -/
noncomputable def chart (K : ℝ) (pr : ι → ι) (r : Fin 5 → ι → ℝ) : Pt ι where
  v := r 1
  P := r 3
  q j := (1 - 1 / K) * r 0 j + 1 / K * r 2 j
  Y j := K * (((1 - 1 / K) * r 0 j + 1 / K * r 2 j) * r 4 (pr j) - r 1 j)
  G j := K * (r 4 j - r 3 j * r 1 j)
  Z j := K * (r 2 j - ((1 - 1 / K) * r 0 j + 1 / K * r 2 j))

/-- The state with given coordinates. -/
noncomputable def unchart (K : ℝ) (x : Pt ι) : Fin 5 → ι → ℝ
  | 0 => x.p K
  | 1 => x.v
  | 2 => x.u K
  | 3 => x.P
  | 4 => x.V K

variable {K : ℝ} {pr : ι → ι}

theorem K_facts (hK : 10 ^ 32 ≤ K) : 0 < K ∧ 0 < K - 1 := by
  have h1 : (1 : ℝ) < 10 ^ 32 := by norm_num
  exact ⟨by linarith, by linarith⟩

theorem chart_V (hK : K ≠ 0) (r : Fin 5 → ι → ℝ) (j : ι) : (chart K pr r).V K j = r 4 j := by
  simp only [Pt.V, chart]; field_simp; ring

theorem chart_u (hK : K ≠ 0) (r : Fin 5 → ι → ℝ) (j : ι) : (chart K pr r).u K j = r 2 j := by
  simp only [Pt.u, chart]; field_simp; ring

theorem chart_p (hK : 10 ^ 32 ≤ K) (r : Fin 5 → ι → ℝ) (j : ι) : (chart K pr r).p K j = r 0 j := by
  have h1 := (K_facts hK).1.ne'; have h2 := (K_facts hK).2.ne'
  simp only [Pt.p, chart]; field_simp; ring

theorem chart_W (hK : 10 ^ 32 ≤ K) (r : Fin 5 → ι → ℝ) (j : ι) :
    (chart K pr r).W K pr j = K * (r 0 j * r 4 (pr j) - r 1 j) := by
  have h1 := (K_facts hK).1.ne'; have h2 := (K_facts hK).2.ne'
  simp only [Pt.W, Pt.φ, chart_V h1]; simp only [chart]; field_simp; ring

theorem chart_unchart (hK : 10 ^ 32 ≤ K) {x : Pt ι} (hx : x.Slow K pr) : chart K pr (unchart K x) = x := by
  have h1 := (K_facts hK).1.ne'; have h2 := (K_facts hK).2.ne'
  have hq : ∀ j, (1 - 1 / K) * x.p K j + 1 / K * x.u K j = x.q j := fun j => by
    unfold Pt.p Pt.u; field_simp; ring
  have hrel := hx.rel
  rcases x with ⟨v, P, Y, G, Z, q⟩
  simp only [chart, unchart, hq, Pt.mk.injEq, true_and, and_true]
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · have := hrel j; simp only [Pt.φ] at this; rw [this]; field_simp; ring
  · simp only [Pt.V]; field_simp; ring
  · simp only [Pt.u]; field_simp; ring

/-- If the coordinates of `r` are those of `r'`, moved by one pair, then `r` is `r'`, moved by one pair. -/
theorem eq_turn (hK : 10 ^ 32 ≤ K) {r r' : Fin 5 → ι → ℝ} (hφ : ∀ j, (chart K pr r').φ K pr j ≠ 0)
    (hv : ∀ j, (chart K pr r).v j = (chart K pr r').v (pr j))
    (hP : ∀ j, (chart K pr r).P j = (chart K pr r').P (pr j))
    (hf : ∀ j a, (chart K pr r).fast (j, a) = (chart K pr r').fast (pr j, a)) : r = fun k j => r' k (pr j) := by
  have h1 := (K_facts hK).1.ne'
  have hG : ∀ j, (chart K pr r).G j = (chart K pr r').G (pr j) := fun j => hf j 1
  have hZ : ∀ j, (chart K pr r).Z j = (chart K pr r').Z (pr j) := fun j => hf j 2
  have hV : ∀ j, (chart K pr r).V K j = (chart K pr r').V K (pr j) := fun j => by
    unfold Pt.V; rw [hv, hP, hG]
  have hq : ∀ j, (chart K pr r).q j = (chart K pr r').q (pr j) := fun j => by
    have h2 : K * ((chart K pr r).q j * r 4 (pr j) - r 1 j) = K * ((chart K pr r').q (pr j) * r' 4 (pr (pr j)) - r' 1 (pr j)) :=
      hf j 0
    have h3 := hV (pr j); rw [chart_V h1, chart_V h1] at h3
    have h4 : r 1 j = r' 1 (pr j) := hv j
    have h5 := hφ (pr j); rw [Pt.φ, chart_V h1] at h5
    rw [h3, h4] at h2
    exact mul_right_cancel₀ h5 (sub_left_injective (mul_left_cancel₀ h1 h2))
  funext k j
  fin_cases k
  · change r 0 j = r' 0 (pr j)
    rw [← chart_p (pr := pr) hK r j, ← chart_p (pr := pr) hK r' (pr j)]; unfold Pt.p; rw [hq, hZ]
  · exact hv j
  · change r 2 j = r' 2 (pr j)
    rw [← chart_u (pr := pr) h1 r j, ← chart_u (pr := pr) h1 r' (pr j)]; unfold Pt.u; rw [hq, hZ]
  · exact hP j
  · change r 4 j = r' 4 (pr j)
    rw [← chart_V (pr := pr) h1 r j, ← chart_V (pr := pr) h1 r' (pr j), hV]

section Field

variable [Fintype ι]

theorem contDiff_redField : ContDiff ℝ 1 (redField K pr) := by
  refine contDiff_pi.2 fun k => contDiff_pi.2 fun j => ?_
  fin_cases k <;> simp only [redField] <;> fun_prop

/-- **A solution of the reduced system, in fast and slow coordinates and in the time `s = t / τ`, solves the
equations of `FastSlow.lean`.** -/
theorem isTraj_chart (hK : 10 ^ 32 ≤ K) {r : ℝ → Fin 5 → ι → ℝ} (hr : Solves (redField K pr) r) {τ : ℝ} (hτ : 0 < τ) :
    IsTraj K pr τ fun s => chart K pr (r (τ * s)) := by
  have h1 := (K_facts hK).1.ne'; have h2 := (K_facts hK).2.ne'
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k j, HasDerivWithinAt (fun s => r (τ * s) k j)
      (τ * redField K pr (r (τ * s)) k j) (Ici 0) s := fun s hs k j => by
    have a1 : HasDerivWithinAt (fun s => τ * s) τ (Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_mul τ).hasDerivWithinAt
    have a2 := (hr _ (mul_nonneg hτ.le hs.1)).scomp s a1 fun x hx => mul_nonneg hτ.le hx
    exact hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 a2 k) j
  have hq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, HasDerivWithinAt (fun s => (1 - 1 / K) * r (τ * s) 0 j + 1 / K * r (τ * s) 2 j)
      (τ * (K * (chart K pr (r (τ * s))).H K pr j)) (Ici 0) s := fun s hs j => by
    refine (((hd s hs 0 j).const_mul (1 - 1 / K)).add ((hd s hs 2 j).const_mul (1 / K))).congr_deriv ?_
    simp only [Pt.H, chart_u h1, chart_W hK, Pt.ζ, Pt.E]
    simp only [chart, redField]; field_simp; ring
  refine ⟨fun s hs j => ?_, fun s hs j => ?_, fun s hs j => ?_, fun s hs j => ?_, fun s hs j => ?_,
    fun s hs j => ?_, fun s hs j => ?_⟩
  · simp only [Pt.φ, chart_V h1]; simp only [chart]; field_simp; ring
  · refine (hd s hs 1 j).congr_deriv ?_
    rw [chart_W hK]; simp only [redField]
  · refine (hd s hs 3 j).congr_deriv ?_
    simp only [Pt.fP, chart, redField]; field_simp; ring
  · refine ((((hq s hs j).mul (hd s hs 4 (pr j))).sub (hd s hs 1 j)).const_mul K).congr_deriv ?_
    simp only [Pt.bY, Pt.φ, chart_V h1, chart_W hK]
    simp only [chart, redField]; ring
  · refine (((hd s hs 4 j).sub ((hd s hs 3 j).mul (hd s hs 1 j))).const_mul K).congr_deriv ?_
    simp only [Pt.bG, Pt.fP, chart_W hK]
    simp only [chart, redField]; field_simp; ring
  · refine (((hd s hs 2 j).sub (hq s hs j)).const_mul K).congr_deriv ?_
    simp only [Pt.bZ, chart_p hK]
    simp only [chart, redField]; field_simp; ring
  · have h3 := ((hd s hs 1 j).const_mul (1 - 1 / K)).add ((hq s hs j).const_mul (1 / K))
    refine (h3.congr_deriv ?_).congr (fun t ht => ?_) ?_
    · simp only [Pt.H, chart_W hK, redField]; field_simp; ring
    · simp only [Pt.ζ, Pt.E, chart, Pi.add_apply]; ring
    · simp only [Pt.ζ, Pt.E, chart, Pi.add_apply]; ring

/-- **The last step.** If a solution of the reduced system is, at one time `T > 0`, its own start moved by one pair,
and it converges, then all pairs start in the same state. -/
theorem start_eq_of_tendsto {σ : Equiv.Perm ι} {r : ℝ → Fin 5 → ι → ℝ} (hr : Solves (redField K σ) r) {T : ℝ}
    (hT : 0 < T) (h : r T = fun k j => r 0 k (σ j)) {e : Fin 5 → ι → ℝ} (he : Tendsto r atTop (𝓝 e)) :
    ∀ k j, r 0 k j = r 0 k (σ j) := by
  have hF : LocallyLipschitz (redField K σ) := contDiff_redField.locallyLipschitz
  have hrot : ∀ t, 0 ≤ t → r (T + t) = fun k j => r t k (σ j) := fun t ht => by
    have h1 : Solves (redField K σ) fun t k j => r t k (σ j) := fun t ht => by
      refine hasDerivWithinAt_pi.2 fun k => hasDerivWithinAt_pi.2 fun j => ?_
      refine (hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hr t ht) k) (σ j)).congr_deriv ?_
      fin_cases k <;> rfl
    exact (Unified.Unordered.solves_shift hr hT.le).eq_of_eq hF h1 (by simpa using h) ht
  have hiter : ∀ k : ℕ, r (k * T) = fun i j => r 0 i ((σ ^ k) j) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hrot (k * T) (by positivity)
      rw [show ((k + 1 : ℕ) : ℝ) * T = T + k * T by push_cast; ring, this, ih, pow_succ]
      rfl
  have hper : ∀ k : ℕ, r ((k * orderOf σ : ℕ) * T) = r 0 := fun k => by
    rw [hiter, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
  have h2 : Tendsto (fun k : ℕ => ((k * orderOf σ : ℕ) : ℝ) * T) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_id.atTop_mul_const' (orderOf_pos σ))).atTop_mul_const hT
  have h3 : e = r 0 := by
    refine tendsto_nhds_unique (he.comp h2) ?_
    simp only [Function.comp_def, hper]; exact tendsto_const_nhds
  have h4 : e = fun k j => r 0 k (σ j) := by
    refine tendsto_nhds_unique (he.comp (tendsto_atTop_add_const_left _ T h2)) ?_
    have : ∀ k : ℕ, r (T + ((k * orderOf σ : ℕ) : ℝ) * T) = fun i j => r 0 i (σ j) := fun k => by
      rw [hrot _ (by positivity), hper]
    simp only [Function.comp_def, this]; exact tendsto_const_nhds
  exact fun k j => congrFun (congrFun (h3.symm.trans h4) k) j

end Field

end SIRS.FatalNetwork.Counterexample
