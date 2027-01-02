module

public import SIRS.InfectionDelay.AnySize
public import SIRS.InfectionDelay.Reduction

@[expose] public section

/-!
# The course with a population of any size at the start

As in `Reduction.lean`, `y = I / N` and `z = R / N` with `N = B / μ`. The size of the population, divided by `N`, is
`ratio t = 1 + ε * exp (-μ * t)`, so the susceptible part is `ratio - y - z`. The number `J` of infections per unit of time solves
an equation with memory, and `exists_volterra` gives a solution.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionDelay

open SIRS.AgeStructure SIRS.InfectionAge SIRS.InfectionResponse

variable {P : Params} {A : Start}

namespace Start

theorem Admissible.past_continuous (hP : P.Valid) (hA : A.Admissible P) : Continuous (A.past P) :=
  hA.I_continuous.comp_continuous (by fun_prop) (past_mem hP)

theorem Admissible.past_nonneg (hP : P.Valid) (hA : A.Admissible P) (θ : ℝ) : 0 ≤ A.past P θ :=
  hA.I_nonneg _ (past_mem hP θ)

/-- The relative deviation of the size of the population from `B / μ` at time `0`. -/
noncomputable def excess (P : Params) (A : Start) : ℝ := (A.S₀ + A.I₀ 0 + A.R₀) / P.size - 1

/-- The size of the population at time `t`, divided by `B / μ`. -/
noncomputable def ratio (P : Params) (A : Start) (t : ℝ) : ℝ := 1 + A.excess P * Real.exp (-P.μ * t)

theorem ratio_continuous : Continuous (A.ratio P) := by unfold ratio; fun_prop

theorem ratio_deriv (t : ℝ) : HasDerivAt (A.ratio P) (P.μ * (1 - A.ratio P t)) t := by
  have h := ((((hasDerivAt_id t).const_mul (-P.μ)).exp).const_mul (A.excess P)).const_add 1
  refine h.congr_deriv ?_
  simp only [id, ratio]
  ring

theorem ratio_AEDeriv (a b : ℝ) : AEDeriv (A.ratio P) (fun t => P.μ * (1 - A.ratio P t)) a b :=
  ⟨((by unfold ratio; fun_prop : ContDiff ℝ 1 (A.ratio P)).contDiffOn).absolutelyContinuousOnInterval,
    ae_of_all _ fun t _ => ratio_deriv t⟩

theorem ratio_le (hP : P.Valid) {t : ℝ} (ht : 0 ≤ t) : A.ratio P t ≤ 1 + |A.excess P| := by
  have h1 : Real.exp (-P.μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hP.μ_pos])
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self (A.excess P)) (Real.exp_pos (-P.μ * t)).le
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (A.excess P))
  unfold ratio
  linarith

theorem ratio_zero : A.ratio P 0 = A.S₀ / P.size + A.I₀ 0 / P.size + A.R₀ / P.size := by
  unfold ratio excess
  rw [mul_zero, Real.exp_zero]
  ring

end Start

/-- The course in terms of `y = I / N`, `z = R / N` and the number `J` of infections per unit of time, divided by `N`. -/
structure Regular (P : Params) (A : Start) (y z J : ℝ → ℝ) (M : ℝ) : Prop where
  y_cont : Continuous y
  z_cont : Continuous z
  y_zero : y 0 = A.I₀ 0 / P.size
  z_zero : z 0 = A.R₀ / P.size
  J_meas : Measurable J
  J_bound : ∀ t, |J t| ≤ M
  J_eq : ∀ t, 0 ≤ t → J t = (A.ratio P t - y t - z t) * (P.β * P.G (infectious P A y (t - P.h)))
  y_nonneg : ∀ t, 0 ≤ t → 0 ≤ y t
  z_nonneg : ∀ t, 0 ≤ t → 0 ≤ z t
  S_nonneg : ∀ t, 0 ≤ t → 0 ≤ A.ratio P t - y t - z t
  dy : ∀ T, 0 ≤ T → AEDeriv y (fun t => J t - (P.μ + P.γ) * y t) 0 T
  dz : ∀ T, 0 ≤ T → AEDeriv z (fun t => P.γ * y t - (P.μ + P.δ) * z t) 0 T

theorem exists_regular (hP : P.Valid) (hδ : 0 < P.δ) (hA : A.Admissible P) : ∃ y z J M, Regular P A y z J M := by
  have hN := hP.size_pos
  have hh := hP.h_pos
  have hμ := hP.μ_pos
  have hγ := hP.γ_pos
  have hβ := hP.β_pos
  have hα := hP.α_pos
  have hr := hP.response
  have hs : 0 < P.β * P.size := mul_pos hβ hN
  have ha : 0 < P.μ + P.γ := add_pos hμ hγ
  have hb : 0 < P.μ + P.δ := add_pos hμ hδ
  have h0 : (0 : ℝ) ∈ Icc (-P.h) 0 := ⟨by linarith, le_rfl⟩
  set n₀ := 1 + |A.excess P| with hn₀
  have hn0 : 0 ≤ n₀ := by positivity
  set M := n₀ * (P.β * (1 / P.α)) with hM
  have hM0 : 0 ≤ M := by positivity
  let Y : (ℝ → ℝ) → ℝ → ℝ := relax (P.μ + P.γ) (A.I₀ 0 / P.size)
  let Z : (ℝ → ℝ) → ℝ → ℝ := fun J => relax (P.μ + P.δ) (A.R₀ / P.size) fun t => P.γ * Y J t
  let u : (ℝ → ℝ) → ℝ → ℝ := fun J θ => if θ ≤ 0 then A.past P θ / P.size else Y J θ
  let Ψ : (ℝ → ℝ) → ℝ → ℝ := fun J t => clip n₀ (A.ratio P t - Y J t - Z J t) * ext P.response (u J (t - P.h))
  have hext : ∀ x, 0 ≤ ext P.response x ∧ ext P.response x ≤ P.β * (1 / P.α) := fun x =>
    ⟨hr.ext_nonneg x, mul_le_mul_of_nonneg_left (hP.G_le (mul_nonneg hN.le (le_max_right _ _))) hβ.le⟩
  have hclip : Continuous (clip n₀) := by unfold clip; fun_prop
  have hii : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → ∀ a b, IntervalIntegrable J volume a b := by
    intro J hJ hb a b
    rcases le_total a b with h | h
    · exact intervalIntegrable_of_bounded hJ h fun t _ => hb t
    · exact (intervalIntegrable_of_bounded hJ h fun t _ => hb t).symm
  have hYc : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (Y J) := fun hJ hb =>
    relax_continuous (hii hJ hb)
  have hZc : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (Z J) := fun hJ hb =>
    relax_continuous fun a b => ((hYc hJ hb).const_mul P.γ).intervalIntegrable a b
  have hY0 : ∀ J, Y J 0 = A.I₀ 0 / P.size := fun J => relax_zero
  have huc : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (u J) := fun {J} hJ hb => by
    refine Continuous.if_le ((hA.past_continuous hP).div_const _) (hYc hJ hb) continuous_id continuous_const fun θ hθ => ?_
    have e : θ = 0 := hθ
    rw [e, hY0, Start.past_of_nonneg hP le_rfl]
  have hΨc : ∀ {J : ℝ → ℝ}, Measurable J → (∀ t, ‖J t‖ ≤ M) → Continuous (Ψ J) := fun {J} hJ hb => by
    have h1 : Continuous fun t => A.ratio P t - Y J t - Z J t :=
      (Start.ratio_continuous.sub (hYc hJ hb)).sub (hZc hJ hb)
    have h2 : Continuous fun t : ℝ => t - P.h := by fun_prop
    exact (hclip.comp h1).mul (hr.ext_uniformContinuous.continuous.comp ((huc hJ hb).comp h2))
  have hlip : ∀ J J' : ℝ → ℝ, Measurable J → Measurable J' → (∀ t, ‖J t‖ ≤ M) → (∀ t, ‖J' t‖ ≤ M) →
      ∀ t, 0 ≤ t → ‖Ψ J t - Ψ J' t‖ ≤
        (n₀ * (P.β * P.size) + P.β * (1 / P.α) * (1 + P.γ / (P.μ + P.δ))) * ∫ s in 0..t, ‖J s - J' s‖ := by
    intro J J' hJ hJ' h1 h2 t ht
    have hdi : ∀ a b, IntervalIntegrable (fun s => |J s - J' s|) volume a b := fun a b =>
      ((hii hJ h1 a b).sub (hii hJ' h2 a b)).abs
    set I := ∫ s in 0..t, |J s - J' s| with hI
    change _ ≤ _ * I
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht fun _ _ => abs_nonneg _
    have hmono : ∀ s ∈ Icc 0 t, ∫ r in 0..s, |J r - J' r| ≤ I := fun s hs =>
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ fun _ => abs_nonneg _) (hdi _ _)
    have h3 : |clip n₀ (A.ratio P t - Y J t - Z J t) - clip n₀ (A.ratio P t - Y J' t - Z J' t)| ≤
        (1 + P.γ / (P.μ + P.δ)) * I := by
      refine (clip_lip _ _ _).trans ?_
      have h4 := InfectionNetwork.relax_pair_sub_le (y₀ := A.I₀ 0 / P.size) (z₀ := A.R₀ / P.size) ht ha hb hγ hmono
        (fun s _ => hii hJ h1 0 s) (fun s _ => hii hJ' h2 0 s) (((hYc hJ h1).const_mul P.γ).intervalIntegrable _ _)
        (((hYc hJ' h2).const_mul P.γ).intervalIntegrable _ _)
      rw [show A.ratio P t - Y J t - Z J t - (A.ratio P t - Y J' t - Z J' t) =
        (1 - Y J t - Z J t) - (1 - Y J' t - Z J' t) by ring]
      exact h4
    have h5 : |u J (t - P.h) - u J' (t - P.h)| ≤ I := by
      simp only [u]
      rcases le_or_gt (t - P.h) 0 with h | h
      · rw [ite_eq_left h, ite_eq_left h, sub_self, abs_zero]; exact hI0
      · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h)]
        exact (relax_sub_le h.le ha.le (hii hJ h1 _ _) (hii hJ' h2 _ _)).trans (hmono _ ⟨h.le, by linarith⟩)
    have h6 := (hr.ext_lip (u J (t - P.h)) (u J' (t - P.h))).trans (mul_le_mul_of_nonneg_left h5 hs.le)
    obtain ⟨c0, c1⟩ := clip_mem hn0 (A.ratio P t - Y J t - Z J t)
    obtain ⟨e0, e1⟩ := hext (u J' (t - P.h))
    have e : Ψ J t - Ψ J' t = clip n₀ (A.ratio P t - Y J t - Z J t) *
        (ext P.response (u J (t - P.h)) - ext P.response (u J' (t - P.h))) +
        (clip n₀ (A.ratio P t - Y J t - Z J t) - clip n₀ (A.ratio P t - Y J' t - Z J' t)) *
          ext P.response (u J' (t - P.h)) := by simp only [Ψ]; ring
    rw [Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg c0, abs_of_nonneg e0]
    have h7 := mul_le_mul c1 h6 (abs_nonneg _) hn0
    have h8 := mul_le_mul h3 e1 e0 (by positivity)
    linarith
  obtain ⟨J, hJ, hJb, hfix⟩ := exists_volterra (E := ℝ) (Ψ := Ψ) (M := M) (by positivity)
    (fun J hJ h1 => (hΨc hJ h1).measurable)
    (fun J _ _ t => by
      obtain ⟨c0, c1⟩ := clip_mem hn0 (A.ratio P t - Y J t - Z J t)
      obtain ⟨e0, e1⟩ := hext (u J (t - P.h))
      rw [Real.norm_of_nonneg (mul_nonneg c0 e0)]
      exact mul_le_mul c1 e1 e0 hn0) hlip hM0
  -- nothing was cut off
  have hfix' : ∀ t, 0 ≤ t → J t = clip n₀ (A.ratio P t - Y J t - Z J t) * ext P.response (u J (t - P.h)) := hfix
  have hJ0 : ∀ t, 0 ≤ t → 0 ≤ J t := fun t ht => by
    rw [hfix' t ht]; exact mul_nonneg (clip_mem hn0 _).1 (hext _).1
  have hy0 : ∀ t, 0 ≤ t → 0 ≤ Y J t := fun t ht =>
    relax_nonneg ht (div_nonneg (hA.I_nonneg 0 h0) hN.le) fun s hs => hJ0 s hs.1
  have hz0 : ∀ t, 0 ≤ t → 0 ≤ Z J t := fun t ht =>
    relax_nonneg ht (div_nonneg hA.R_nonneg hN.le) fun s hs => mul_nonneg hγ.le (hy0 s hs.1)
  have hdy : ∀ T, 0 ≤ T → AEDeriv (Y J) (fun t => J t - (P.μ + P.γ) * Y J t) 0 T := fun T hT =>
    relax_deriv hT (hii hJ hJb _ _)
  have hdz : ∀ T, 0 ≤ T → AEDeriv (Z J) (fun t => P.γ * Y J t - (P.μ + P.δ) * Z J t) 0 T := fun T hT =>
    relax_deriv hT (((hYc hJ hJb).const_mul P.γ).intervalIntegrable _ _)
  have hS0 : ∀ t, 0 ≤ t → 0 ≤ A.ratio P t - Y J t - Z J t := fun t ht => by
    have hdS := ((Start.ratio_AEDeriv (P := P) (A := A) 0 t).sub (hdy t ht)).sub (hdz t ht)
    refine AEDeriv.nonneg_of_neg (f := fun t => A.ratio P t - Y J t - Z J t) hdS ht (K := 0)
      (ae_of_all _ fun s hs hneg => ?_) ?_
    · have h1 : J s = 0 := by rw [hfix' s hs.1.le, clip_neg hneg.le, zero_mul]
      have h2 := mul_nonneg hδ.le (hz0 s hs.1.le)
      have h3 := mul_pos hμ (neg_pos.2 hneg)
      rw [h1]
      linarith
    · simp only [Y, Z, relax_zero, Start.ratio_zero]
      have := div_nonneg hA.S_nonneg hN.le
      linarith
  have hu0 : ∀ θ, 0 ≤ u J θ := fun θ => by
    simp only [u]
    split_ifs with h
    · exact div_nonneg (hA.past_nonneg hP θ) hN.le
    · exact hy0 θ (le_of_not_ge h)
  refine ⟨Y J, Z J, J, M, hYc hJ hJb, hZc hJ hJb, hY0 J, relax_zero, hJ, hJb, fun t ht => ?_, hy0, hz0, hS0, hdy, hdz⟩
  have e : P.size * u J (t - P.h) = infectious P A (Y J) (t - P.h) := by
    simp only [u, infectious]
    split_ifs
    · field_simp
    · rfl
  rw [hfix' t ht, clip_eq (hS0 t ht) (by linarith [hy0 t ht, hz0 t ht, Start.ratio_le (A := A) hP ht]), ext_eq (hu0 _), Params.response, e]

namespace Regular

variable {y z J : ℝ → ℝ} {M : ℝ}

theorem infectious_eq (H : Regular P A y z J M) (hP : P.Valid) {θ : ℝ} (hθ : 0 ≤ θ) :
    infectious P A y θ = P.size * y θ := by
  have hN := hP.size_pos
  rcases hθ.eq_or_lt with rfl | h
  · rw [infectious, ite_eq_left le_rfl, Start.past_of_nonneg hP le_rfl, H.y_zero]; field_simp
  · rw [infectious, ite_eq_right (not_le.2 h)]

theorem infectious_nonneg (H : Regular P A y z J M) (hP : P.Valid) (hA : A.Admissible P) (θ : ℝ) :
    0 ≤ infectious P A y θ := by
  rcases le_total θ 0 with h | h
  · rw [infectious, ite_eq_left h]; exact hA.past_nonneg hP θ
  · rw [H.infectious_eq hP h]; exact mul_nonneg hP.size_pos.le (H.y_nonneg θ h)

theorem infectious_continuous (H : Regular P A y z J M) (hP : P.Valid) (hA : A.Admissible P) :
    Continuous (infectious P A y) := by
  refine Continuous.if_le (hA.past_continuous hP) (H.y_cont.const_mul _) continuous_id continuous_const fun θ hθ => ?_
  have e : θ = 0 := hθ
  rw [e, ← H.infectious_eq hP le_rfl, infectious, ite_eq_left le_rfl]

/-- The rate at which a susceptible person is infected is continuous. -/
theorem rate_continuous (H : Regular P A y z J M) (hP : P.Valid) (hA : A.Admissible P) :
    Continuous fun t => P.β * P.G (infectious P A y (t - P.h)) := by
  have icont := H.infectious_continuous hP hA
  unfold Params.G
  refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
  have := mul_nonneg hP.α_pos.le (H.infectious_nonneg hP hA (t - P.h))
  linarith

theorem course (H : Regular P A y z J M) (hP : P.Valid) (hA : A.Admissible P) :
    IsCourse P A (fun t => P.size * (A.ratio P t - y t - z t)) (infectious P A y) (fun t => P.size * z t) := by
  have hN := hP.size_pos
  have yc := H.y_cont
  have zc := H.z_cont
  have nc : Continuous (A.ratio P) := Start.ratio_continuous
  have rc := H.rate_continuous hP hA
  -- a function with a continuous derivative almost everywhere has it everywhere
  have key : ∀ {f f' g : ℝ → ℝ}, (∀ T, 0 ≤ T → AEDeriv f f' 0 T) → Continuous g → (∀ t, 0 ≤ t → f' t = g t) →
      ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici 0) t := by
    intro f f' g hf hg hfg t ht
    have e : ∀ s, 0 ≤ s → f s = f 0 + ∫ r in 0..s, g r := fun s hs => by
      have h1 := (hf s hs).integral_eq hs
      rw [intervalIntegral.integral_congr (g := g) fun r hr => hfg r (by rw [uIcc_of_le hs] at hr; exact hr.1)] at h1
      linarith
    exact ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (f 0)).hasDerivWithinAt.congr (fun s hs => e s hs) (e t ht)
  have dy := key H.dy (g := fun t => (A.ratio P t - y t - z t) * (P.β * P.G (infectious P A y (t - P.h))) -
    (P.μ + P.γ) * y t) (by fun_prop) fun t ht => by rw [H.J_eq t ht]
  have dz := key H.dz (g := fun t => P.γ * y t - (P.μ + P.δ) * z t) (by fun_prop) fun t _ => rfl
  have hsz : P.B = P.μ * P.size := by unfold Params.size; have := hP.μ_pos; field_simp
  have ipos : ∀ θ, 0 ≤ θ → infectious P A y θ = P.size * y θ := fun θ hθ => H.infectious_eq hP hθ
  refine ⟨?_, fun θ hθ => ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [H.y_zero, H.z_zero, Start.ratio_zero]
    field_simp
    ring
  · rw [infectious, ite_eq_left hθ.2, Start.past_eq hθ]
  · simp only [H.z_zero]; field_simp
  · refine ((((Start.ratio_deriv t).hasDerivWithinAt.sub (dy t ht)).sub (dz t ht)).const_mul P.size).congr_deriv ?_
    rw [hsz]; ring
  · refine (((dy t ht).const_mul P.size).congr ipos (ipos t ht)).congr_deriv ?_
    rw [ipos t ht]; ring
  · refine ((dz t ht).const_mul P.size).congr_deriv ?_
    rw [ipos t ht]; ring

end Regular

end SIRS.InfectionDelay
