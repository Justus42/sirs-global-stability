module

public import SIRS.InfectionDelay.Convergence
public import SIRS.InfectionDelay.Main

@[expose] public section

/-!
# Courses that start near the equilibrium stay near it

For a fixed delay the Lyapunov function can be written down directly. Let `gap c x = x - c - c * log (x / c)`, which is not negative and
vanishes only for `x = c`. With `a = μ + γ` and the equilibrium values `ρ`, `y₁`, `z₁`, `q = a * y₁` the function

`gap ρ T + K * gap z₁ z + gap y₁ y + ∫ s in t-h..t, gap q (a * y s)`

increases at most by an error that is proportional to the deviation of the size of the population from `B / μ`
(`Regular.balance`). At the start it is small if the start is near the equilibrium.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionDelay

open SIRS.AgeStructure SIRS.InfectionAge

/-- The distance of `x` from `c` that the Lyapunov function uses. -/
noncomputable def gap (c x : ℝ) : ℝ := x - c - c * Real.log (x / c)

theorem gap_nonneg {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : 0 ≤ gap c x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hc)) hc.le
  have e : c * (x / c - 1) = x - c := by field_simp
  unfold gap
  linarith

theorem gap_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : gap c x ≤ (x - c) ^ 2 / x := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos hx hc)) hc.le
  have e : (x - c) ^ 2 / x = x - c - c * (1 - (x / c)⁻¹) := by field_simp
  rw [e]
  unfold gap
  linarith

/-- A small gap means a small distance. -/
theorem near_of_gap {c x w : ℝ} (hc : 0 < c) (hx : 0 < x) (hw : 0 ≤ w) (hw1 : w ≤ 1) (h : gap c x ≤ c * w ^ 2) :
    |x - c| ≤ 3 * c * w := by
  have hr : 0 < x / c := div_pos hx hc
  set v := √(x / c) with hv
  have hv0 : 0 < v := Real.sqrt_pos.2 hr
  have e1 : v ^ 2 = x / c := Real.sq_sqrt hr.le
  have e2 : x = c * v ^ 2 := by rw [e1]; field_simp
  have hlog : Real.log (x / c) = 2 * Real.log v := by rw [← e1, Real.log_pow]; norm_num
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv0) hc.le
  have h2 : c * (v - 1) ^ 2 ≤ c * w ^ 2 := by
    refine le_trans ?_ h
    unfold gap
    rw [hlog]
    nlinarith
  have h3 : |v - 1| ≤ w := abs_le_of_sq_le_sq (le_of_mul_le_mul_left h2 hc) hw
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have e3 : x - c = c * ((v - 1) * (v + 1)) := by rw [e2]; ring
  rw [e3, abs_mul, abs_of_pos hc, abs_mul, abs_of_pos (by linarith : 0 < v + 1), mul_comm 3 c, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have := mul_le_mul h3 (show v + 1 ≤ 3 by linarith) (by linarith) hw
  linarith

variable {P : Params} {A : Start} {y z J : ℝ → ℝ} {M : ℝ}

namespace Regular

/-- The susceptible part stays above a value below its start and below `μ / (μ + β / α)`. -/
theorem S_above (H : Regular P A y z J M) (hP : P.Valid) (hδ : 0 < P.δ) (hA : A.Admissible P) {s₀ : ℝ}
    (h0 : s₀ ≤ A.ratio P 0 - y 0 - z 0) (h1 : (P.μ + P.β * (1 / P.α)) * s₀ ≤ P.μ) {t : ℝ} (ht : 0 ≤ t) :
    s₀ ≤ A.ratio P t - y t - z t := by
  have hdS := (((Start.ratio_AEDeriv (P := P) (A := A) 0 t).sub (H.dy t ht)).sub (H.dz t ht)).sub (AEDeriv.const s₀ 0 t)
  have h := AEDeriv.nonneg_of_nonneg (f := fun t => A.ratio P t - y t - z t - s₀) hdS ht
    (K := P.μ + P.β * (1 / P.α)) (ae_of_all _ fun s hs => ?_) (by linarith)
  · linarith
  · have h1 := mul_nonneg hδ.le (H.z_nonneg s hs.1.le)
    have h2 := mul_le_mul_of_nonneg_left (H.rate_bounds hP hA s).2 (H.S_nonneg s hs.1.le)
    rw [H.J_eq s hs.1.le]
    linarith

/-- The balance of the Lyapunov function, if there is infection in all of `[-h, 0]` and the susceptible part is at least
`s₀`. -/
theorem balance (H : Regular P A y z J M) (hP : P.Valid) (hδ : 0 < P.δ) (hA : A.Admissible P) {S₁ I₁ R₁ s₀ : ℝ}
    (hE : IsEndemic P S₁ I₁ R₁) (hpast : ∀ θ ∈ Icc (-P.h) 0, 0 < A.I₀ θ) (hz0 : 0 < z 0) (hs₀ : 0 < s₀)
    (hS : ∀ t, 0 ≤ t → s₀ ≤ A.ratio P t - y t - z t) (hε : |A.excess P| ≤ s₀ / 2) {t : ℝ} (ht : 0 ≤ t) :
    0 < y t ∧ 0 < z t ∧ 0 < 1 - y t - z t ∧
    gap (S₁ / P.size) (1 - y t - z t) +
        P.δ * (1 - S₁ / P.size) / (P.γ + P.δ + P.μ) * gap (R₁ / P.size) (z t) + gap (I₁ / P.size) (y t) ≤
      gap (S₁ / P.size) (1 - y 0 - z 0) +
        P.δ * (1 - S₁ / P.size) / (P.γ + P.δ + P.μ) * gap (R₁ / P.size) (z 0) + gap (I₁ / P.size) (y 0) +
        (∫ θ in (-P.h)..0, gap ((P.μ + P.γ) * (I₁ / P.size)) ((P.μ + P.γ) * (infectious P A y θ / P.size))) +
        (S₁ / P.size * (P.β * (1 / P.α)) / (s₀ / 2) + (P.μ + P.γ) * (I₁ / P.size) / s₀) * |A.excess P| / P.μ := by
  have hN := hP.size_pos
  have hh := hP.h_pos
  have hμ := hP.μ_pos
  have hγ := hP.γ_pos
  have hβ := hP.β_pos
  have hα := hP.α_pos
  have hS₁ := hE.S_pos
  have hI₁ := hE.I_pos
  have hR₁ := hE.R_pos
  have hr := hP.response
  have ha : 0 < P.μ + P.γ := add_pos hμ hγ
  have hsz : P.B = P.μ * P.size := by unfold Params.size; field_simp
  have hsum : S₁ + I₁ + R₁ = P.size := by
    refine mul_left_cancel₀ hμ.ne' ?_
    rw [← hsz]
    linear_combination -hE.S_eq - hE.I_eq - hE.R_eq
  -- the equilibrium
  set ρ := S₁ / P.size with hρ
  set y₁ := I₁ / P.size with hy₁
  set q := (P.μ + P.γ) * y₁ with hq
  have hy10 : 0 < y₁ := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hq0 : 0 < q := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hN]; linarith
  have eq1 : ρ * P.response y₁ = q := by
    rw [Params.response, hq, hy₁, mul_div_cancel₀ _ hN.ne', hρ, div_mul_eq_mul_div, ← mul_div_assoc]
    congr 1
    linear_combination hE.I_eq
  have ez : P.γ * (1 - ρ) / (P.γ + P.δ + P.μ) = R₁ / P.size := by
    rw [hρ, div_eq_div_iff (by positivity) hN.ne']
    field_simp
    linear_combination -P.γ * hsum + hE.R_eq
  have eq2 : (1 - ρ) * (P.μ + P.γ * P.δ / (P.γ + P.δ + P.μ)) = q := by
    rw [hq, hρ, hy₁]
    field_simp
    have e : P.γ * I₁ = (P.μ + P.δ) * R₁ := by linear_combination hE.R_eq
    rw [← hsum]
    linear_combination -(P.μ + P.γ) * e
  set L := P.β * (1 / P.α) with hL
  set E₀ := ρ * L / (s₀ / 2) + q / s₀ with hE₀
  have hE0 : 0 < E₀ := by positivity
  -- everything is positive
  set u : ℝ → ℝ := fun θ => infectious P A y θ / P.size with hu
  have hu0 : ∀ θ, 0 ≤ θ → u θ = y θ := fun θ hθ => by
    simp only [hu]; rw [H.infectious_eq hP hθ]; field_simp
  have hy00 : 0 < y 0 := by
    rw [H.y_zero]; exact div_pos (hpast 0 ⟨by linarith, le_rfl⟩) hN
  have hypos : ∀ t, 0 ≤ t → 0 < y t := fun t ht => by
    refine (H.dy t ht).pos_of_pos ht (K := P.μ + P.γ) (ae_of_all _ fun s hs => ?_) hy00
    have h3 := mul_nonneg (H.S_nonneg s hs.1.le) (H.rate_bounds hP hA s).1
    rw [H.J_eq s hs.1.le]
    linarith
  have hzpos : ∀ t, 0 ≤ t → 0 < z t := fun t ht => by
    refine (H.dz t ht).pos_of_pos ht (K := P.μ + P.δ) (ae_of_all _ fun s hs => ?_) hz0
    have := mul_nonneg hγ.le (H.y_nonneg s hs.1.le)
    linarith
  have hupos : ∀ θ, -P.h ≤ θ → 0 < u θ := fun θ hθ => by
    rcases le_total θ 0 with h | h
    · simp only [hu]
      rw [infectious, ite_eq_left h, Start.past_eq ⟨hθ, h⟩]
      exact div_pos (hpast θ ⟨hθ, h⟩) hN
    · rw [hu0 θ h]; exact hypos θ h
  set ε : ℝ → ℝ := fun t => |A.excess P| * Real.exp (-P.μ * t) with hεd
  have hεr : ∀ t, |A.ratio P t - 1| = ε t := fun t => by
    simp only [hεd, Start.ratio, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hεs : ∀ t, 0 ≤ t → ε t ≤ s₀ / 2 := fun t ht => by
    refine le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)) hε
    nlinarith
  have hT : ∀ t, 0 ≤ t → s₀ / 2 ≤ 1 - y t - z t := fun t ht => by
    have h1 := hS t ht
    have h2 := hεs t ht
    have h3 := le_abs_self (A.ratio P t - 1)
    rw [hεr] at h3
    linarith
  have hT0 : ∀ t, 0 ≤ t → 0 < 1 - y t - z t := fun t ht => (half_pos hs₀).trans_le (hT t ht)
  refine ⟨hypos t ht, hzpos t ht, hT0 t ht, ?_⟩
  -- the part of the function without the past
  have ucont : Continuous u := (H.infectious_continuous hP hA).div_const _
  have gcont : ContinuousOn (fun θ => gap q ((P.μ + P.γ) * u θ)) (Ici (-P.h)) := by
    unfold gap
    refine ((by fun_prop : Continuous fun θ => (P.μ + P.γ) * u θ - q).continuousOn).sub
      (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun θ hθ => ?_))
    have := hupos θ hθ
    positivity
  have gi : ∀ {b c : ℝ}, -P.h ≤ b → b ≤ c → IntervalIntegrable (fun θ => gap q ((P.μ + P.γ) * u θ)) volume b c :=
    fun hb hbc => (gcont.mono fun x hx => by rw [uIcc_of_le hbc] at hx; exact hb.trans hx.1).intervalIntegrable
  have gi' : IntervalIntegrable (fun s => gap q ((P.μ + P.γ) * u (s - P.h))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable (gcont.comp (by fun_prop) fun s hs => ?_)
    rw [uIcc_of_le ht] at hs
    exact (by linarith [hs.1] : -P.h ≤ s - P.h)
  have ei : IntervalIntegrable (fun s => E₀ * ε s) volume 0 t :=
    (by fun_prop : Continuous fun s => E₀ * ε s).intervalIntegrable _ _
  have dT : AEDeriv (fun t => 1 - y t - z t) (fun t => P.μ * (1 - (1 - y t - z t)) + P.δ * z t -
      (1 - y t - z t) * (J t / (1 - y t - z t))) 0 t := by
    refine (((AEDeriv.const 1 0 t).sub (H.dy t ht)).sub (H.dz t ht)).congr' (ae_of_all _ fun s hs => ?_)
    rw [mul_div_cancel₀ _ (hT0 s hs.1.le).ne']
    ring
  have dz : AEDeriv z (fun t => P.γ * (1 - (1 - y t - z t)) - (P.γ + P.δ + P.μ) * z t) 0 t :=
    (H.dz t ht).congr_deriv fun s => by ring
  have dU := energy_deriv (ρ := ρ) ht dT dz (fun s hs => hT0 s hs.1) (fun s hs => hzpos s hs.1)
  have dl : AEDeriv (fun t => Real.log (y t)) (fun t => (y t)⁻¹ * (J t - (P.μ + P.γ) * y t)) 0 t :=
    (H.dy t ht).comp ht isOpen_Ioi (fun x hx => Real.hasDerivAt_log (ne_of_gt hx))
      (continuousOn_inv₀.mono fun x hx => ne_of_gt hx) fun s hs => hypos s hs.1
  have dW := dU.add ((H.dy t ht).sub (dl.const_mul y₁))
  have dG := AEDeriv.integral ((gi'.sub (gi (by linarith) ht)).add ei) ht
  have key := (dG.sub dW).le_of_nonneg ht (ae_of_all _ fun s hs => ?_)
  · -- the integral over the past
    have e1 : ∫ s in 0..t, (gap q ((P.μ + P.γ) * u (s - P.h)) - gap q ((P.μ + P.γ) * u s) + E₀ * ε s) ≤
        (∫ θ in (-P.h)..0, gap q ((P.μ + P.γ) * u θ)) + E₀ * |A.excess P| / P.μ := by
      have h1 : ∫ s in 0..t, gap q ((P.μ + P.γ) * u (s - P.h)) = ∫ θ in (-P.h)..(t - P.h), gap q ((P.μ + P.γ) * u θ) := by
        rw [intervalIntegral.integral_comp_sub_right (fun θ => gap q ((P.μ + P.γ) * u θ)) P.h, zero_sub]
      have h2 : (∫ θ in (-P.h)..(t - P.h), gap q ((P.μ + P.γ) * u θ)) + ∫ θ in (t - P.h)..t, gap q ((P.μ + P.γ) * u θ) =
          (∫ θ in (-P.h)..0, gap q ((P.μ + P.γ) * u θ)) + ∫ θ in 0..t, gap q ((P.μ + P.γ) * u θ) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (gi le_rfl (by linarith)) (gi (by linarith) (by linarith)),
          intervalIntegral.integral_add_adjacent_intervals (gi le_rfl (by linarith)) (gi (by linarith) ht)]
      have h3 : 0 ≤ ∫ θ in (t - P.h)..t, gap q ((P.μ + P.γ) * u θ) :=
        intervalIntegral.integral_nonneg (by linarith) fun θ hθ =>
          InfectionDelay.gap_nonneg hq0 (mul_pos ha (hupos θ (by linarith [hθ.1])))
      have h4 : ∫ s in 0..t, E₀ * ε s ≤ E₀ * |A.excess P| / P.μ := by
        refine le_of_eq_of_le (intervalIntegral.integral_congr fun s _ => ?_)
          (integral_exp_le (a := 0) (t := t) hμ (mul_nonneg hE0.le (abs_nonneg (A.excess P))))
        simp only [hεd]
        rw [sub_zero, neg_mul, mul_assoc]
      rw [intervalIntegral.integral_add (gi'.sub (gi (by linarith) ht)) ei,
        intervalIntegral.integral_sub gi' (gi (by linarith) ht), h1]
      linarith
    have split : ∀ {c x : ℝ}, 0 < c → 0 < x → x - c * Real.log x = gap c x + (c - c * Real.log c) := fun hc hx => by
      unfold gap
      rw [Real.log_div hx.ne' hc.ne']
      ring
    have hen : ∀ s, 0 ≤ s → energy P.γ P.δ P.μ ρ (1 - y s - z s) (z s) = gap ρ (1 - y s - z s) + (ρ - ρ * Real.log ρ) +
        P.δ * (1 - ρ) / (P.γ + P.δ + P.μ) * (gap (R₁ / P.size) (z s) +
          (R₁ / P.size - R₁ / P.size * Real.log (R₁ / P.size))) := fun s hs => by
      unfold energy
      rw [ez, split hρ0 (hT0 s hs), split (div_pos hR₁ hN) (hzpos s hs)]
    have key' := key
    simp only [intervalIntegral.integral_same] at key'
    rw [hen 0 le_rfl, hen t ht, split hy10 (hypos 0 le_rfl), split hy10 (hypos t ht)] at key'
    linarith
  · have hs0 := hs.1.le
    have hx := hupos (s - P.h) (by linarith)
    have hS' := hS s hs0
    have hSpos : 0 < A.ratio P s - y s - z s := hs₀.trans_le hS'
    have hT' := hT0 s hs0
    have hys := hypos s hs0
    set T := 1 - y s - z s with hTd
    set S := A.ratio P s - y s - z s with hSd
    have hrate : P.β * P.G (infectious P A y (s - P.h)) = P.response (u (s - P.h)) := by
      simp only [Params.response, hu]; rw [mul_div_cancel₀ _ hN.ne']
    have hf := hr.pos hx
    have hJ : J s = S * P.response (u (s - P.h)) := by rw [H.J_eq s hs0, hrate]
    have hJ0 : 0 < J s := by rw [hJ]; exact mul_pos hSpos hf
    have hd : |S - T| ≤ ε s := by rw [← hεr s]; exact le_of_eq (congrArg _ (by simp only [hSd, hTd]; ring))
    have h1 := rate_compare (σ := P.μ + P.γ) (L := L) hr hx hy10 hq0 hρ0 eq1 rfl
      (by rw [← hrate]; exact (H.rate_bounds hP hA s).2) hs₀ hS' (hT s hs0) hd
    have eF : P.response (u (s - P.h)) * (S / T) = J s / T := by rw [hJ]; ring
    rw [eF, ← hE₀] at h1
    have h2 : Real.log (T / ρ) = Real.log (J s / q) - Real.log (ρ * (J s / T) / q) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hJ0 (mul_pos ha hys))) hq0.le
    have h4 : Real.log (J s / ((P.μ + P.γ) * y s)) = Real.log (J s / q) - Real.log ((P.μ + P.γ) * y s / q) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      field_simp
    have h5 : y₁ * ((y s)⁻¹ * (J s - (P.μ + P.γ) * y s)) = q * (J s / ((P.μ + P.γ) * y s)) - q := by
      rw [hq]; field_simp
    have h6 := loss_nonneg (c := P.γ) (d := P.δ) (m := P.μ) hγ hδ hμ.le hρ0 hρ1 hT'
      (by linarith [hzpos s hs0]) (hzpos s hs0)
    rw [h4] at h3
    rw [h5, eq2, h2, hu0 s hs0, mul_div_cancel₀ _ hT'.ne']
    unfold gap
    linarith

end Regular

/-- At a start near the equilibrium the Lyapunov function, together with the error, is at most a multiple of the distance. -/
theorem start_small {ρ y₁ z₁ K a h E m ζ ε T y₀ z₀ : ℝ} {u : ℝ → ℝ} (hρ : 0 < ρ) (hy : 0 < y₁) (hz : 0 < z₁) (hK : 0 < K)
    (ha : 0 < a) (hh : 0 < h) (hE : 0 < E) (hm : 0 < m) (hζ : 0 < ζ) (h1 : ζ ≤ 1) (h2 : ζ ≤ ρ / 4) (h3 : ζ ≤ y₁ / 2)
    (h4 : ζ ≤ z₁ / 2) (dT : |T - ρ| ≤ 2 * ζ) (dy : |y₀ - y₁| ≤ ζ) (dz : |z₀ - z₁| ≤ ζ)
    (du : ∀ θ ∈ Icc (-h) 0, |u θ - y₁| ≤ ζ) (dε : ε ≤ 3 * ζ) :
    gap ρ T + K * gap z₁ z₀ + gap y₁ y₀ + (∫ θ in (-h)..0, gap (a * y₁) (a * u θ)) + E * ε / m ≤
      (8 / ρ + K * (2 / z₁) + 2 / y₁ + h * (2 * a / y₁) + 3 * E / m) * ζ := by
  have hζ2 : ζ ^ 2 ≤ ζ := by nlinarith
  have g1 : gap ρ T ≤ 8 / ρ * ζ := by
    have hT : ρ / 2 ≤ T := by linarith [(abs_le.1 dT).1]
    refine (gap_le hρ ((half_pos hρ).trans_le hT)).trans ?_
    refine (div_le_div₀ (by positivity : 0 ≤ 4 * ζ) ?_ (half_pos hρ) hT).trans_eq (by field_simp; ring)
    have := sq_le_sq' (by linarith [(abs_le.1 dT).1]) (abs_le.1 dT).2
    nlinarith
  have sq : ∀ {c x : ℝ}, 0 < c → ζ ≤ c / 2 → |x - c| ≤ ζ → 0 < x ∧ gap c x ≤ 2 / c * ζ := fun {c x} hc hζc hd => by
    have hx : c / 2 ≤ x := by linarith [(abs_le.1 hd).1]
    refine ⟨(half_pos hc).trans_le hx, (gap_le hc ((half_pos hc).trans_le hx)).trans ?_⟩
    refine (div_le_div₀ hζ.le ?_ (half_pos hc) hx).trans_eq (by field_simp)
    have := sq_le_sq' (by linarith [(abs_le.1 hd).1]) (abs_le.1 hd).2
    linarith
  have g2 := mul_le_mul_of_nonneg_left (sq hz h4 dz).2 hK.le
  have g3 := (sq hy h3 dy).2
  have g4 : ∫ θ in (-h)..0, gap (a * y₁) (a * u θ) ≤ h * (2 * a / y₁) * ζ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -h) (b := 0) (C := 2 * a / y₁ * ζ)
      (f := fun θ => gap (a * y₁) (a * u θ)) fun θ hθ => ?_
    · refine (le_abs_self _).trans (h.trans_eq ?_)
      rw [zero_sub, neg_neg, abs_of_pos hh]
      ring
    · rw [uIoc_of_le (by linarith)] at hθ
      obtain ⟨hu0, hu⟩ := sq hy h3 (du θ ⟨hθ.1.le, hθ.2⟩)
      have hg : gap (a * y₁) (a * u θ) = a * gap y₁ (u θ) := by
        unfold gap; rw [mul_div_mul_left _ _ ha.ne']; ring
      rw [hg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.le (gap_nonneg hy hu0))]
      exact (mul_le_mul_of_nonneg_left hu ha.le).trans_eq (by ring)
  have g5 : E * ε / m ≤ 3 * E / m * ζ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left dε hE.le) hm.le).trans_eq (by ring)
  linarith

/-- The choice of the distance `ζ` at the start; `w` measures the gaps that still mean near. -/
theorem exists_tolerance {ρ y₁ z₁ K s₀ η C : ℝ} (hρ : 0 < ρ) (hy : 0 < y₁) (hz : 0 < z₁) (hK : 0 < K) (hs : 0 < s₀)
    (hη : 0 < η) (hC : 0 < C) : ∃ ζ w : ℝ, 0 < ζ ∧ 0 < w ∧ w ≤ 1 ∧ w ≤ η / 6 ∧ ζ ≤ 1 ∧ ζ ≤ ρ / 4 ∧ ζ ≤ y₁ / 2 ∧
      ζ ≤ z₁ / 2 ∧ ζ ≤ s₀ / 6 ∧ ζ ≤ η / 7 ∧ C * ζ ≤ ρ * w ^ 2 ∧ C * ζ ≤ y₁ * w ^ 2 ∧ C * ζ ≤ K * (z₁ * w ^ 2) := by
  obtain ⟨w, hw, hw1, hw2⟩ : ∃ w > 0, w ≤ 1 ∧ w ≤ η / 6 :=
    ⟨min 1 (η / 6), lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  have h : ∀ b : ℝ, 0 < b → ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ζ ≤ b := fun b hb =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hb)
  have h' : ∀ b : ℝ, 0 < b → ∀ᶠ ζ in 𝓝[>] (0 : ℝ), C * ζ ≤ b := fun b hb => by
    filter_upwards [h (b / C) (by positivity)] with ζ hζ
    rw [le_div_iff₀ hC] at hζ
    linarith
  have hpos : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < ζ := self_mem_nhdsWithin
  obtain ⟨ζ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (hpos.and ((h 1 one_pos).and
    ((h (ρ / 4) (by positivity)).and ((h (y₁ / 2) (by positivity)).and ((h (z₁ / 2) (by positivity)).and
    ((h (s₀ / 6) (by positivity)).and ((h (η / 7) (by positivity)).and ((h' (ρ * w ^ 2) (by positivity)).and
    ((h' (y₁ * w ^ 2) (by positivity)).and (h' (K * (z₁ * w ^ 2)) (by positivity))))))))))).exists
  exact ⟨ζ, w, h0, hw, hw1, hw2, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- A start near the equilibrium gives a course near the equilibrium, in parts of `B / μ`. -/
theorem near_scaled (hP : P.Valid) (hδ : 0 < P.δ) {S₁ I₁ R₁ : ℝ} (hE : IsEndemic P S₁ I₁ R₁) {η : ℝ} (hη : 0 < η) :
    ∃ ζ > 0, ∀ A : Start, A.Admissible P → |A.S₀ / P.size - S₁ / P.size| ≤ ζ →
      (∀ θ ∈ Icc (-P.h) 0, |A.I₀ θ / P.size - I₁ / P.size| ≤ ζ) → |A.R₀ / P.size - R₁ / P.size| ≤ ζ →
      ∀ y z J : ℝ → ℝ, ∀ M : ℝ, Regular P A y z J M → ∀ t, 0 ≤ t →
        |A.ratio P t - y t - z t - S₁ / P.size| < η ∧ |y t - I₁ / P.size| < η ∧ |z t - R₁ / P.size| < η := by
  have hN := hP.size_pos
  have hh := hP.h_pos
  have hμ := hP.μ_pos
  have hγ := hP.γ_pos
  have hβ := hP.β_pos
  have hα := hP.α_pos
  have hS₁ := hE.S_pos
  have hI₁ := hE.I_pos
  have hR₁ := hE.R_pos
  have ha : 0 < P.μ + P.γ := add_pos hμ hγ
  have hsum : S₁ + I₁ + R₁ = P.size := by
    refine mul_left_cancel₀ hμ.ne' ?_
    rw [show P.μ * P.size = P.B by unfold Params.size; field_simp]
    linear_combination -hE.S_eq - hE.I_eq - hE.R_eq
  have hsum1 : S₁ / P.size + I₁ / P.size + R₁ / P.size = 1 := by
    rw [← add_div, ← add_div, hsum, div_self hN.ne']
  have hρ0 : 0 < S₁ / P.size := div_pos hS₁ hN
  have hy0 : 0 < I₁ / P.size := div_pos hI₁ hN
  have hz0 : 0 < R₁ / P.size := div_pos hR₁ hN
  have hK : 0 < P.δ * (1 - S₁ / P.size) / (P.γ + P.δ + P.μ) :=
    div_pos (mul_pos hδ (by linarith)) (by positivity)
  have hbal := fun {A : Start} {y z J : ℝ → ℝ} {M : ℝ} (H : Regular P A y z J M) (hA : A.Admissible P) {s₀ : ℝ} =>
    H.balance hP hδ hA hE (s₀ := s₀)
  set ρ := S₁ / P.size
  set y₁ := I₁ / P.size
  set z₁ := R₁ / P.size
  set K := P.δ * (1 - ρ) / (P.γ + P.δ + P.μ)
  set a := P.μ + P.γ
  set L := P.β * (1 / P.α)
  have hL : 0 < L := by positivity
  -- the lower bound of the susceptible part
  obtain ⟨s₀, hs₀, hs1, hs2⟩ : ∃ s₀ > 0, s₀ ≤ ρ / 2 ∧ s₀ ≤ P.μ / (P.μ + L) :=
    ⟨min (ρ / 2) (P.μ / (P.μ + L)), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hs3 : (P.μ + L) * s₀ ≤ P.μ := by
    rw [le_div_iff₀ (by positivity)] at hs2
    linarith
  set E₀ := ρ * L / (s₀ / 2) + a * y₁ / s₀
  have hE0 : 0 < E₀ := by positivity
  set C := 8 / ρ + K * (2 / z₁) + 2 / y₁ + P.h * (2 * a / y₁) + 3 * E₀ / P.μ
  have hC0 : 0 < C := by positivity
  obtain ⟨ζ, w, hζ, hw, hw1, hwη, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_tolerance hρ0 hy0 hz0 hK hs₀ hη hC0
  refine ⟨ζ, hζ, fun A hA dS dI dR y z J M H t ht => ?_⟩
  -- the start
  have ey : y 0 = A.I₀ 0 / P.size := H.y_zero
  have ez : z 0 = A.R₀ / P.size := H.z_zero
  have dy := dI 0 ⟨by linarith, le_rfl⟩
  rw [← ey] at dy
  rw [← ez] at dR
  have er := Start.ratio_zero (P := P) (A := A)
  rw [← ey, ← ez] at er
  have eε : A.excess P = A.ratio P 0 - 1 := by
    unfold Start.ratio; rw [mul_zero, Real.exp_zero]; ring
  obtain ⟨dS1, dS2⟩ := abs_le.1 dS
  obtain ⟨dy1, dy2⟩ := abs_le.1 dy
  obtain ⟨dR1, dR2⟩ := abs_le.1 dR
  have hε : |A.excess P| ≤ 3 * ζ := by
    rw [eε, er]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hpast : ∀ θ ∈ Icc (-P.h) 0, y₁ / 2 ≤ A.I₀ θ / P.size := fun θ hθ => by linarith [(abs_le.1 (dI θ hθ)).1]
  have hpast0 : ∀ θ ∈ Icc (-P.h) 0, 0 < A.I₀ θ := fun θ hθ =>
    (div_pos_iff_of_pos_right hN).1 ((half_pos hy0).trans_le (hpast θ hθ))
  obtain ⟨yt, zt, Tt, key⟩ := hbal H hA (s₀ := s₀) hpast0 (by linarith) hs₀
    (fun t ht => H.S_above hP hδ hA (by linarith) hs3 ht) (by linarith) ht
  -- at the start the function is small
  have hin : ∀ θ ∈ Icc (-P.h) 0, infectious P A y θ / P.size = A.I₀ θ / P.size := fun θ hθ => by
    rw [infectious, ite_eq_left hθ.2, Start.past_eq hθ]
  have small := start_small (T := 1 - y 0 - z 0) (u := fun θ => infectious P A y θ / P.size) hρ0 hy0 hz0 hK ha hh hE0 hμ hζ
    h1 h2 h3 h4 (abs_le.2 ⟨by linarith, by linarith⟩) dy dR (fun θ hθ => by simp only [hin θ hθ]; exact dI θ hθ) hε
  have total := key.trans small
  -- so all parts stay near
  have n1 := gap_nonneg hρ0 Tt
  have n2 := mul_nonneg hK.le (gap_nonneg hz0 zt)
  have n3 := gap_nonneg hy0 yt
  have m1 := near_of_gap hρ0 Tt hw.le hw1 (by linarith)
  have m2 := near_of_gap hy0 yt hw.le hw1 (by linarith)
  have m3 := near_of_gap hz0 zt hw.le hw1 (le_of_mul_le_mul_left
    (by linarith) hK)
  have sm : ∀ {b : ℝ}, 0 < b → b ≤ 1 → 3 * b * w ≤ η / 2 := fun hb hb1 => by
    have := mul_le_mul_of_nonneg_right hb1 hw.le
    linarith
  have m1' := m1.trans (sm hρ0 (by linarith))
  have hr : |A.ratio P t - 1| ≤ 3 * ζ := by
    refine le_trans ?_ hε
    rw [Start.ratio, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    nlinarith
  refine ⟨?_, (m2.trans (sm hy0 (by linarith))).trans_lt (by linarith),
    (m3.trans (sm hz0 (by linarith))).trans_lt (by linarith)⟩
  obtain ⟨p1, p2⟩ := abs_le.1 m1'
  obtain ⟨p3, p4⟩ := abs_le.1 hr
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem stableAnySize : StableAnySize := by
  intro P hP hδ _ S₁ I₁ R₁ hE
  refine ⟨fun η hη => ?_, fun A hA hAI S I R H' => tends hP hδ hE hA hAI H'⟩
  have hN := hP.size_pos
  obtain ⟨ζ, hζ, h⟩ := near_scaled hP hδ hE (div_pos hη hN)
  refine ⟨P.size * ζ, mul_pos hN hζ, fun A hA dS dI dR S I R H' t ht => ?_⟩
  have sc : ∀ {x c : ℝ}, |x - c| < P.size * ζ → |x / P.size - c / P.size| ≤ ζ := fun hx => by
    rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    linarith
  obtain ⟨y, z, J, M, H⟩ := exists_regular hP hδ hA
  obtain ⟨e1, e2, e3⟩ := (H.course hP hA).eqOn hP (H.infectious_nonneg hP hA) H'
  obtain ⟨n1, n2, n3⟩ := h A hA (sc dS) (fun θ hθ => sc (dI θ hθ)) (sc dR) y z J M H t ht
  have back : ∀ {x c : ℝ}, |x - c / P.size| < η / P.size → |P.size * x - c| < η := fun {x c} hx => by
    rw [show P.size * x - c = P.size * (x - c / P.size) by field_simp, abs_mul, abs_of_pos hN]
    rw [lt_div_iff₀ hN] at hx
    linarith
  rw [e1 ht, e2 (show -P.h ≤ t by linarith [hP.h_pos]), e3 ht, H.infectious_eq hP ht]
  exact ⟨back n1, back n2, back n3⟩

theorem bothFailAnySize : BothFailAnySize := by
  intro P hP hR S₁ I₁ R₁ hE _ C₁ C₂ hC hslow
  refine stableAnySize P hP ?_ hR S₁ I₁ R₁ hE
  have h1 : lossBound P C₁ C₂ ≤ P.δ := by
    by_contra! h
    exact hslow ⟨hP.δ_nonneg, h⟩
  exact (lossBound_pos hP hC.C₁_pos hC.C₂_pos).trans_le h1

end SIRS.InfectionDelay
