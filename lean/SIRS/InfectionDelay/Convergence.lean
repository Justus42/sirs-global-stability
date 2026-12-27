module

public import SIRS.InfectionDelay.Core
public import SIRS.InfectionDelay.Existence
public import SIRS.InfectionDelay.Main

@[expose] public section

/-!
# Convergence with a population of any size at the start

Let `T = 1 - y - z`. This is what the susceptible part would be if the population had the size `B / μ`, and it differs from the
susceptible part `ratio - y - z` by `ε * exp (-μ * t)`. In terms of `T`, `z` and the rate `J / T` instead of the true rate of
infection the equations are those of a population of the size `B / μ`. So the Lyapunov function of `Core.lean` applies. The
two rates differ by an error that is integrable in time, because the susceptible part stays away from `0`.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionDelay

open SIRS.AgeStructure SIRS.InfectionAge

variable {P : Params} {A : Start} {y z J : ℝ → ℝ} {M : ℝ}

/-- The comparison of the rates in the Lyapunov function, if the true susceptible part `s` is replaced by `T`. -/
theorem rate_compare {g : ℝ → ℝ} {r ρ σ q x x₁ s T d s₀ L : ℝ} (hr : InfectionResponse.IsResponse g r) (hx : 0 < x)
    (hx₁ : 0 < x₁) (hq : 0 < q) (hρ : 0 < ρ) (e1 : ρ * g x₁ = q) (e2 : σ * x₁ = q) (hL : g x ≤ L) (hs₀ : 0 < s₀)
    (hs : s₀ ≤ s) (hT : s₀ / 2 ≤ T) (hd : |s - T| ≤ d) :
    ρ * (g x * (s / T)) - q * Real.log (ρ * (g x * (s / T)) / q) ≤
      σ * x - q * Real.log (σ * x / q) + (ρ * L / (s₀ / 2) + q / s₀) * d := by
  have hf0 := hr.pos hx
  have hs2 : 0 < s := hs₀.trans_le hs
  have hT2 : 0 < T := (half_pos hs₀).trans_le hT
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hL0 : 0 ≤ L := hf0.le.trans hL
  have h1 := hr.entropy' hx hx₁ hq e1 e2
  have h2 : Real.log (ρ * (g x * (s / T)) / q) = Real.log (ρ * g x / q) - Real.log (T / s) := by
    rw [show ρ * (g x * (s / T)) / q = ρ * g x / q / (T / s) by field_simp, Real.log_div (by positivity) (by positivity)]
  have h3 : Real.log (T / s) ≤ d / s₀ := by
    have h4 := Real.log_le_sub_one_of_pos (div_pos hT2 hs2)
    have h5 : T / s - 1 = (T - s) / s := by field_simp
    rw [h5] at h4
    refine h4.trans ?_
    have h6 : T - s ≤ d := (le_abs_self _).trans (by rwa [abs_sub_comm])
    exact (div_le_div_of_nonneg_right h6 hs2.le).trans (div_le_div_of_nonneg_left hd0 hs₀ hs)
  have h4 : ρ * (g x * (s / T)) ≤ ρ * g x + ρ * L / (s₀ / 2) * d := by
    have h5 : g x * (s / T) - g x = g x * (s - T) / T := by field_simp
    have h6 : g x * (s - T) / T ≤ L * d / (s₀ / 2) := by
      have h7 : g x * (s - T) ≤ L * d :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) hf0.le).trans (mul_le_mul_of_nonneg_right hL hd0)
      exact (div_le_div_of_nonneg_right h7 hT2.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hL0 hd0) (half_pos hs₀) hT)
    have h8 := mul_le_mul_of_nonneg_left (h5.trans_le h6) hρ.le
    have e : ρ * (L * d / (s₀ / 2)) = ρ * L / (s₀ / 2) * d := by ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hq.le
  have e : (ρ * L / (s₀ / 2) + q / s₀) * d = ρ * L / (s₀ / 2) * d + q * (d / s₀) := by ring
  rw [h2, e]
  linarith

namespace Regular

/-- The rate at which a susceptible person is infected. -/
theorem rate_bounds (H : Regular P A y z J M) (hP : P.Valid) (hA : A.Admissible P) (t : ℝ) :
    0 ≤ P.β * P.G (infectious P A y (t - P.h)) ∧ P.β * P.G (infectious P A y (t - P.h)) ≤ P.β * (1 / P.α) := by
  have h := H.infectious_nonneg hP hA (t - P.h)
  exact ⟨mul_nonneg hP.β_pos.le (hP.G_nonneg h), mul_le_mul_of_nonneg_left (hP.G_le h) hP.β_pos.le⟩

/-- The susceptible part is at least a value that is positive for `0 < t` and does not decrease. -/
theorem S_lower (H : Regular P A y z J M) (hP : P.Valid) (hδ : 0 < P.δ) (hA : A.Admissible P) {t : ℝ} (ht : 0 ≤ t) :
    P.μ / (P.μ + P.β * (1 / P.α)) * (1 - Real.exp (-((P.μ + P.β * (1 / P.α)) * t))) ≤ A.ratio P t - y t - z t := by
  have hμ := hP.μ_pos
  have hβ := hP.β_pos
  have hα := hP.α_pos
  have hdS := ((Start.ratio_AEDeriv (P := P) (A := A) 0 t).sub (H.dy t ht)).sub (H.dz t ht)
  have h := linear_lower_bound (f := fun t => A.ratio P t - y t - z t) (A := P.μ) (B := P.μ + P.β * (1 / P.α)) hdS ht
    (by positivity) (ae_of_all _ fun s hs => ?_) (H.S_nonneg 0 le_rfl)
  · rwa [sub_zero] at h
  · have h1 := mul_nonneg hδ.le (H.z_nonneg s hs.1.le)
    have h2 := mul_le_mul_of_nonneg_left (H.rate_bounds hP hA s).2 (H.S_nonneg s hs.1.le)
    rw [H.J_eq s hs.1.le]
    linarith

/-- There is infection at some time, and from then on it decays at most exponentially. -/
theorem exists_infection (H : Regular P A y z J M) (hP : P.Valid) (hδ : 0 < P.δ) (hA : A.Admissible P)
    (hI : A.Infected P) : ∃ t₁ > 0, 0 < y t₁ ∧
      ∀ t, t₁ ≤ t → y t₁ * Real.exp ((P.μ + P.γ) * t₁) ≤ y t * Real.exp ((P.μ + P.γ) * t) := by
  have hN := hP.size_pos
  have hh := hP.h_pos
  have hμ := hP.μ_pos
  have hβ := hP.β_pos
  have hα := hP.α_pos
  have ha : 0 < P.μ + P.γ := add_pos hμ hP.γ_pos
  obtain ⟨θ, hθ, hpos⟩ := hI
  -- infection at some time after `-h`
  obtain ⟨θ', h1, h2⟩ : ((A.past P) ⁻¹' Ioi 0 ∩ Ioo (-P.h) 0).Nonempty := by
    have h3 : θ ∈ closure (Ioo (-P.h) 0) := by rw [closure_Ioo (by linarith)]; exact hθ
    exact mem_closure_iff.1 h3 _ (isOpen_Ioi.preimage (hA.past_continuous hP))
      (by simp only [mem_preimage, mem_Ioi, Start.past_eq hθ]; exact hpos)
  have h1 : 0 < A.past P θ' := h1
  set t₁ := θ' + P.h with ht₁
  have ht0 : 0 < t₁ := by linarith [h2.1]
  refine ⟨t₁, ht0, ?_, fun t ht => ?_⟩
  · set ψ : ℝ → ℝ := fun t => (A.ratio P t - y t - z t) * (P.β * P.G (infectious P A y (t - P.h))) with hψ
    have hψc : Continuous ψ :=
      ((Start.ratio_continuous.sub H.y_cont).sub H.z_cont).mul (H.rate_continuous hP hA)
    have hψ1 : 0 < ψ t₁ := by
      have h3 : 0 < A.ratio P t₁ - y t₁ - z t₁ := by
        refine lt_of_lt_of_le ?_ (H.S_lower hP hδ hA ht0.le)
        have h4 : Real.exp (-((P.μ + P.β * (1 / P.α)) * t₁)) < 1 :=
          Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
        have h5 := sub_pos.2 h4
        positivity
      have h4 : infectious P A y (t₁ - P.h) = A.past P θ' := by
        rw [ht₁, add_sub_cancel_right, infectious, ite_eq_left h2.2.le]
      simp only [hψ, h4]
      unfold Params.G
      positivity
    obtain ⟨b, hb, hball⟩ : ∃ b ∈ Ico 0 t₁, ∀ s ∈ Icc b t₁, 0 < ψ s := by
      obtain ⟨r, hr, h3⟩ := Metric.isOpen_iff.1 (isOpen_Ioi.preimage hψc) t₁ hψ1
      refine ⟨max 0 (t₁ - r / 2), ⟨le_max_left _ _, max_lt ht0 (by linarith)⟩, fun s hs => h3 ?_⟩
      have h4 := (le_max_right 0 (t₁ - r / 2)).trans hs.1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.2]
    exact pos_of_source ((H.dy t₁ ht0.le).mono hb.1 hb.2.le le_rfl) hb.2 ha hψc.continuousOn hball
      (fun s hs => by rw [H.J_eq s (hb.1.trans hs.1.le)]) (H.y_nonneg b hb.1)
  · refine ((H.dy t (ht0.le.trans ht)).mono ht0.le ht le_rfl).exp_le ht (ae_of_all _ fun s hs => ?_)
    have hs0 : 0 ≤ s := ht0.le.trans hs.1.le
    have h3 := mul_nonneg (H.S_nonneg s hs0) (H.rate_bounds hP hA s).1
    rw [H.J_eq s hs0]
    linarith

/-- What was infected before the time `a` contributes to `y (t - h)` an amount that decays exponentially. -/
theorem past_split (H : Regular P A y z J M) (hP : P.Valid) {a t n₀ : ℝ} (ha : P.h ≤ a) (ht : a ≤ t)
    (hn : ∀ s, 0 ≤ s → y s ≤ n₀) :
    0 ≤ y (t - P.h) - ∫ s in a..t, P.age.past (t - s) * J s ∧
      y (t - P.h) - ∫ s in a..t, P.age.past (t - s) * J s ≤
        n₀ * Real.exp ((P.μ + P.γ) * (P.h + a)) * Real.exp (-(P.μ + P.γ) * t) := by
  have hh := hP.h_pos
  have hκ : 0 < P.μ + P.γ := add_pos hP.μ_pos hP.γ_pos
  have ha0 : 0 ≤ a := hh.le.trans ha
  have hn0 : 0 ≤ n₀ := (H.y_nonneg 0 le_rfl).trans (hn 0 le_rfl)
  have hJi : ∀ a b, IntervalIntegrable J volume a b := fun a b =>
    (intervalIntegrable_const (c := M)).mono_fun H.J_meas.aestronglyMeasurable (ae_of_all _ fun t =>
      ((H.J_bound t).trans (le_abs_self M)))
  have zero : ∀ {b : ℝ}, t - P.h ≤ b → b ≤ t → EqOn (fun _ => (0 : ℝ)) (fun s => P.age.past (t - s) * J s) (uIoc b t) := by
    intro b hb hbt s hs
    rw [uIoc_of_le hbt] at hs
    simp only
    rw [InfectionAge.Params.past_of_nonneg (by linarith [hs.2]), P.kernel_age, ite_eq_right (by linarith [hs.1]), zero_mul]
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total (t - P.h) a with h | h
  · rw [← intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => zero h ht hs), intervalIntegral.integral_zero, sub_zero]
    refine ⟨H.y_nonneg _ (by linarith), (hn _ (by linarith)).trans (le_mul_of_one_le_right hn0 (Real.one_le_exp ?_))⟩
    nlinarith
  · have c1 : EqOn (fun s => Real.exp (-(P.μ + P.γ) * (t - P.h)) * (Real.exp ((P.μ + P.γ) * s) * J s))
        (fun s => P.age.past (t - s) * J s) (uIcc a (t - P.h)) := fun s hs => by
      rw [uIcc_of_le h] at hs
      simp only
      rw [InfectionAge.Params.past_of_nonneg (by linarith [hs.2]), P.kernel_age, ite_eq_left (by linarith [hs.2]), ← mul_assoc,
        ← Real.exp_add]
      congr 2
      ring
    have j0 : IntervalIntegrable (fun s => Real.exp ((P.μ + P.γ) * s) * J s) volume a (t - P.h) :=
      (hJi a (t - P.h)).continuousOn_mul (by fun_prop : Continuous fun s => Real.exp ((P.μ + P.γ) * s)).continuousOn
    have j1 : IntervalIntegrable (fun s => P.age.past (t - s) * J s) volume a (t - P.h) :=
      (j0.const_mul _).congr (c1.mono uIoc_subset_uIcc)
    have j2 : IntervalIntegrable (fun s => P.age.past (t - s) * J s) volume (t - P.h) t :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr (zero le_rfl (by linarith))
    have h1 := (((H.dy (t - P.h) (by linarith)).mono ha0 h le_rfl).mul ((AEDeriv.id_mul (P.μ + P.γ) a (t - P.h)).exp h)).integral_eq h
    rw [intervalIntegral.integral_congr (g := fun s => Real.exp ((P.μ + P.γ) * s) * J s) fun s _ => by ring] at h1
    have e : y (t - P.h) - ∫ s in a..t, P.age.past (t - s) * J s =
        y a * Real.exp ((P.μ + P.γ) * a + -(P.μ + P.γ) * (t - P.h)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2, ← intervalIntegral.integral_congr c1,
        ← intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => zero le_rfl (by linarith) hs),
        intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_const_mul, h1, Real.exp_add]
      have e1 : Real.exp (-(P.μ + P.γ) * (t - P.h)) * Real.exp ((P.μ + P.γ) * (t - P.h)) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      linear_combination -(y (t - P.h)) * e1
    rw [e, show (P.μ + P.γ) * a + -(P.μ + P.γ) * (t - P.h) = (P.μ + P.γ) * (P.h + a) + -(P.μ + P.γ) * t by ring]
    exact ⟨mul_nonneg (H.y_nonneg a ha0) (Real.exp_pos _).le, mul_le_mul_of_nonneg_right (hn a ha0) (Real.exp_pos _).le⟩

/-- The state tends to the equilibrium. -/
theorem state (H : Regular P A y z J M) (hP : P.Valid) (hδ : 0 < P.δ) (hA : A.Admissible P) (hI : A.Infected P)
    {S₁ I₁ R₁ : ℝ} (hE : IsEndemic P S₁ I₁ R₁) :
    Tendsto (fun t => (1 - y t - z t, z t)) atTop (𝓝 (S₁ / P.size, R₁ / P.size)) := by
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
  have hs : 0 < P.β * P.size := mul_pos hβ hN
  have ha : 0 < P.μ + P.γ := add_pos hμ hγ
  have hsz : P.B = P.μ * P.size := by unfold Params.size; field_simp
  have hsum : S₁ + I₁ + R₁ = P.size := by
    refine mul_left_cancel₀ hμ.ne' ?_
    rw [← hsz]
    linear_combination -hE.S_eq - hE.I_eq - hE.R_eq
  obtain ⟨C, κ, D⟩ := (hP.age hδ).exists_decay
  have hC := D.C_nonneg
  have hκ := D.κ_pos
  -- the equilibrium
  set ρ := S₁ / P.size with hρ
  set q := (P.μ + P.γ) * (I₁ / P.size) with hq
  have hρ0 : 0 < ρ := by positivity
  have hq0 : 0 < q := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hN]; linarith
  have eq1 : ρ * P.response (I₁ / P.size) = q := by
    rw [Params.response, mul_div_cancel₀ _ hN.ne', hρ, hq]
    field_simp
    linear_combination hE.I_eq
  -- the bounds
  set L := P.β * (1 / P.α) with hL
  have hL0 : 0 < L := by positivity
  set n₀ := 1 + |A.excess P| with hn₀
  have hn0 : 0 < n₀ := by positivity
  have hyn : ∀ s, 0 ≤ s → y s ≤ n₀ := fun s hs => by
    linarith [H.S_nonneg s hs, H.z_nonneg s hs, Start.ratio_le (A := A) hP hs]
  set s₀ := P.μ / (P.μ + L) * (1 - Real.exp (-((P.μ + L) * 1))) with hs₀
  have hs0 : 0 < s₀ := by
    have h4 : Real.exp (-((P.μ + L) * 1)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
    have h5 := sub_pos.2 h4
    positivity
  have hS : ∀ t, 1 ≤ t → s₀ ≤ A.ratio P t - y t - z t := fun t ht => by
    refine le_trans ?_ (H.S_lower hP hδ hA (by linarith))
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) _) (by positivity)
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  -- the deviation of the size of the population
  set ε : ℝ → ℝ := fun t => |A.excess P| * Real.exp (-P.μ * t) with hε
  have hε0 : ∀ t, 0 ≤ ε t := fun t => by positivity
  have hεr : ∀ t, |A.ratio P t - 1| = ε t := fun t => by
    simp only [hε, Start.ratio, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, ∀ t, T₁ ≤ t → ε t ≤ s₀ / 2 := by
    have h1 : Tendsto ε atTop (𝓝 0) := by
      have h2 : Tendsto (fun t => -P.μ * t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
      have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul |A.excess P|
      rwa [mul_zero] at h3
    exact eventually_atTop.1 (h1.eventually (ge_mem_nhds (half_pos hs0)))
  obtain ⟨t₁, ht₁, hy₁, hyl⟩ := H.exists_infection hP hδ hA hI
  set a := max T₁ (1 + t₁ + P.h) with haa
  have ha1 : 1 + t₁ + P.h ≤ a := le_max_right _ _
  have ha2 : T₁ ≤ a := le_max_left _ _
  have hypos : ∀ t, t₁ ≤ t → 0 < y t := fun t ht =>
    pos_of_mul_pos_left ((mul_pos hy₁ (Real.exp_pos _)).trans_le (hyl t ht)) (Real.exp_pos _).le
  have hzpos : ∀ t, a ≤ t → 0 < z t := fun t ht => by
    have h1 : t₁ < t := by linarith
    exact pos_of_source ((H.dz t (by linarith)).mono ht₁.le h1.le le_rfl) h1 (add_pos hμ hδ)
      (H.y_cont.const_mul P.γ).continuousOn (fun s hs => mul_pos hγ (hypos s hs.1)) (fun s _ => le_rfl)
      (H.z_nonneg t₁ ht₁.le)
  have hrate : ∀ t, a ≤ t → P.β * P.G (infectious P A y (t - P.h)) = P.response (y (t - P.h)) := fun t ht => by
    rw [H.infectious_eq hP (by linarith), Params.response]
  have hrpos : ∀ t, a ≤ t → 0 < P.response (y (t - P.h)) ∧ P.response (y (t - P.h)) ≤ L := fun t ht =>
    ⟨hr.pos (hypos _ (by linarith)), by rw [← hrate t ht]; exact (H.rate_bounds hP hA t).2⟩
  have hJ' : ∀ t, a ≤ t → J t = (A.ratio P t - y t - z t) * P.response (y (t - P.h)) := fun t ht => by
    rw [H.J_eq t (by linarith), hrate t ht]
  -- `T = 1 - y - z` is close to the susceptible part
  have hT : ∀ t, a ≤ t → s₀ / 2 ≤ 1 - y t - z t := fun t ht => by
    have h1 := hS t (by linarith)
    have h2 := hT₁ t (ha2.trans ht)
    have h3 := le_abs_self (A.ratio P t - 1)
    rw [hεr] at h3
    linarith
  have hJpos : ∀ t, a ≤ t → 0 < J t := fun t ht => by
    rw [hJ' t ht]; exact mul_pos (hs0.trans_le (hS t (by linarith))) (hrpos t ht).1
  have hM : 0 < M := (hJpos a le_rfl).trans_le ((le_abs_self _).trans (H.J_bound a))
  set F : ℝ → ℝ := fun t => J t / (1 - y t - z t) with hF
  have hTF : ∀ t, a ≤ t → (1 - y t - z t) * F t = J t := fun t ht => by
    have h1 : 0 < 1 - y t - z t := (half_pos hs0).trans_le (hT t ht)
    simp only [hF]; field_simp
  set E₀ := ρ * L / (s₀ / 2) + q / s₀ with hE₀
  have hE0 : 0 < E₀ := by positivity
  have hexp : ∀ {c : ℝ}, 0 < c → ∀ K b : ℝ, IntegrableOn (fun t => K * Real.exp (-c * t)) (Ioi b) := fun hc K b =>
    (integrableOn_exp_mul_Ioi (by linarith) b).const_mul K
  -- a lower bound for the infections
  set l := s₀ * (P.response n₀ / n₀) * (y t₁ * Real.exp ((P.μ + P.γ) * t₁)) with hl
  have hl0 : 0 < l := by have := hr.pos hn0; positivity
  have key := state_tendsto (ι := Unit) (c := fun _ => P.γ) (d := fun _ => P.δ) (m := fun _ => P.μ) (ρ := fun _ => ρ)
    (q := fun _ => q) (v := fun _ => 1) (C₁ := fun _ => -Real.log l) (C₂ := fun _ => P.μ + P.γ) (a := a) (κ := κ)
    (C := (P.μ + P.γ) * (C / κ)) (M := M / (s₀ / 2) + (P.μ + P.γ) * n₀)
    (G := fun _ _ u => (P.μ + P.γ) * P.age.past u) (k := fun _ _ => 1) (S := fun _ t => 1 - y t - z t) (z := fun _ => z)
    (F := fun _ => F) (P := fun _ t => (P.μ + P.γ) * y (t - P.h)) (J := fun _ => J)
    (E := fun _ t => (P.μ + P.γ) * (n₀ * Real.exp ((P.μ + P.γ) * (P.h + a))) * Real.exp (-(P.μ + P.γ) * t))
    (e := fun _ t => E₀ * |A.excess P| * Real.exp (-P.μ * t))
    (K := n₀ * (P.β * P.size) / (P.μ + P.γ))
    (fun _ => hγ) (fun _ => hδ) (fun _ => hμ.le) (fun _ => hρ0) (fun _ => hρ1) (fun _ => ?_) (fun _ => by simp)
    (fun _ => one_pos) (fun _ => by simp) (fun _ _ => D.integrable.const_mul _)
    (fun _ _ u => mul_nonneg ha.le (D.nonneg u)) (fun _ _ u hu => by simp only [D.neg u hu, mul_zero]) hκ (by positivity)
    (fun _ _ u hu => ?_) (fun _ b hb => ?_) (fun _ b hb => ?_)
    (fun _ t ht => ⟨(half_pos hs0).trans_le (hT t ht), by
      linarith [H.y_nonneg t (by linarith), H.z_nonneg t (by linarith)]⟩)
    (fun _ t ht => ⟨hzpos t ht, by linarith [H.y_nonneg t (by linarith), hT t ht]⟩)
    (fun _ t ht => ⟨div_pos (hJpos t ht) ((half_pos hs0).trans_le (hT t ht)), ?_⟩) (by positivity)
    (fun _ t ht => ⟨mul_pos ha (hypos _ (by linarith)), ?_, ?_⟩) (fun _ t ht => ?_) (fun _ t _ => by positivity)
    (fun _ => hexp hμ _ _) (fun _ => H.J_meas) (fun _ t ht => (hTF t ht).symm) (fun _ t ht => ?_)
    (fun _ => hexp ha _ _) (fun _ t ht => ?_) ()
  · have e : P.γ * (1 - ρ) / (P.γ + P.δ + P.μ) = R₁ / P.size := by
      rw [hρ, div_eq_div_iff (by positivity) hN.ne']
      field_simp
      linear_combination -P.γ * hsum + hE.R_eq
    rw [e] at key
    exact key
  · rw [hq, hρ]
    field_simp
    have e : P.γ * I₁ = (P.μ + P.δ) * R₁ := by linear_combination hE.R_eq
    rw [← hsum]
    linear_combination (P.μ + P.γ) * e
  · obtain ⟨h1, h2, h3⟩ := D.tail hu
    rw [hP.R0_age] at h1
    have e : 1 - ∫ x in 0..u, (P.μ + P.γ) * P.age.past x = (P.μ + P.γ) * ∫ x in Ioi u, P.age.past x := by
      rw [intervalIntegral.integral_const_mul, ← h1]
      field_simp
    rw [e, mul_assoc]
    exact ⟨mul_nonneg ha.le h2, mul_le_mul_of_nonneg_left h3 ha.le⟩
  · have hab : 0 ≤ b := by linarith
    refine (((AEDeriv.const 1 a b).sub ((H.dy b hab).mono (by linarith) hb le_rfl)).sub
      ((H.dz b hab).mono (by linarith) hb le_rfl)).congr' (ae_of_all _ fun t ht => ?_)
    rw [hTF t ht.1.le]
    ring
  · exact ((H.dz b (by linarith)).mono (by linarith) hb le_rfl).congr_deriv fun t => by ring
  · have h1 : F t ≤ M / (s₀ / 2) :=
      div_le_div₀ hM.le ((le_abs_self _).trans (H.J_bound t)) (half_pos hs0) (hT t ht)
    have h2 : 0 ≤ (P.μ + P.γ) * n₀ := by positivity
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hyn (t - P.h) (by linarith)) ha.le
    have h2 : 0 ≤ M / (s₀ / 2) := by positivity
    linarith
  · -- `J ≤ K * P`
    have h1 := hypos (t - P.h) (by linarith)
    rw [hJ' t ht]
    calc (A.ratio P t - y t - z t) * P.response (y (t - P.h)) ≤ n₀ * (P.β * P.size * y (t - P.h)) :=
          mul_le_mul (by linarith [H.y_nonneg t (by linarith), H.z_nonneg t (by linarith),
            Start.ratio_le (A := A) hP (show 0 ≤ t by linarith)]) (hr.le_slope h1.le) (hrpos t ht).1.le hn0.le
      _ = _ := by field_simp
  · -- the error in the comparison of the rates
    obtain ⟨-, hfL⟩ := hrpos t ht
    have hd : |A.ratio P t - y t - z t - (1 - y t - z t)| ≤ ε t := by
      rw [← hεr t]; exact le_of_eq (congrArg _ (by ring))
    have h1 := rate_compare (σ := P.μ + P.γ) hr (hypos _ (by linarith)) (div_pos hI₁ hN) hq0 hρ0 eq1 rfl hfL hs0
      (hS t (by linarith)) (hT t ht) hd
    have eF : F t = P.response (y (t - P.h)) * ((A.ratio P t - y t - z t) / (1 - y t - z t)) := by
      simp only [hF]; rw [hJ' t ht]; ring
    rw [eF, mul_assoc E₀]
    exact h1
  · -- the infections decay at most exponentially
    have h1 : l * Real.exp (-((P.μ + P.γ) * t)) ≤ J t := by
      rw [hJ' t ht]
      have h2 := hyl (t - P.h) (by linarith)
      have h3 := hypos (t - P.h) (by linarith)
      have h4 : y t₁ * Real.exp ((P.μ + P.γ) * t₁) * Real.exp (-((P.μ + P.γ) * t)) ≤ y (t - P.h) := by
        refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        exact mul_le_of_le_one_right h3.le (Real.exp_le_one_iff.2 (by nlinarith))
      have h5 : 0 < P.response n₀ / n₀ := div_pos (hr.pos hn0) hn0
      calc l * Real.exp (-((P.μ + P.γ) * t)) = s₀ * (P.response n₀ / n₀ *
            (y t₁ * Real.exp ((P.μ + P.γ) * t₁) * Real.exp (-((P.μ + P.γ) * t)))) := by rw [hl]; ring
        _ ≤ s₀ * (P.response n₀ / n₀ * y (t - P.h)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h5.le) hs0.le
        _ ≤ _ := mul_le_mul (hS t (by linarith)) (hr.lower h3.le (hyn _ (by linarith)) hn0) (by positivity)
          (H.S_nonneg t (by linarith))
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hl0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  · obtain ⟨h1, h2⟩ := H.past_split hP (a := a) (t := t) (by linarith) ht hyn
    have e : (P.μ + P.γ) * y (t - P.h) - ∑ _j : Unit, ∫ s in a..t, (P.μ + P.γ) * P.age.past (t - s) * J s =
        (P.μ + P.γ) * (y (t - P.h) - ∫ s in a..t, P.age.past (t - s) * J s) := by
      simp only [Finset.univ_unique, Finset.sum_singleton, mul_assoc, intervalIntegral.integral_const_mul]
      ring
    rw [e]
    refine ⟨mul_nonneg ha.le h1, ?_⟩
    have := mul_le_mul_of_nonneg_left h2 ha.le
    linarith

end Regular

/-! ## The statements -/

/-- Every start has exactly one course, whatever the size of the population. -/
theorem exactlyOneCourseAnySize : ExactlyOneCourseAnySize := by
  intro P hP hδ A hA
  have hN := hP.size_pos
  obtain ⟨y, z, J, M, H⟩ := exists_regular hP hδ hA
  have C := H.course hP hA
  refine ⟨_, _, _, C, fun t ht => ⟨mul_nonneg hN.le (H.S_nonneg t ht), H.infectious_nonneg hP hA t,
    mul_nonneg hN.le (H.z_nonneg t ht)⟩, ?_, fun S' I' R' H' => C.eqOn hP (H.infectious_nonneg hP hA) H'⟩
  have h1 : Tendsto (fun t => P.size * A.ratio P t) atTop (𝓝 (P.size * (1 + A.excess P * 0))) := by
    refine Tendsto.const_mul _ (tendsto_const_nhds.add (Tendsto.const_mul _ ?_))
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hP.μ_pos))
  rw [mul_zero, add_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [H.infectious_eq hP ht]
  ring

/-- Every course with infection in the start tends to the equilibrium with infection, whatever the size of the population. -/
theorem tends {P : Params} (hP : P.Valid) (hδ : 0 < P.δ) {S₁ I₁ R₁ : ℝ} (hE : IsEndemic P S₁ I₁ R₁) {A : Start}
    (hA : A.Admissible P) (hAI : A.Infected P) {S I R : ℝ → ℝ} (H' : IsCourse P A S I R) :
    Tendsto S atTop (𝓝 S₁) ∧ Tendsto I atTop (𝓝 I₁) ∧ Tendsto R atTop (𝓝 R₁) := by
  have hN := hP.size_pos
  have hμ := hP.μ_pos
  have hsum : S₁ + I₁ + R₁ = P.size := by
    refine mul_left_cancel₀ hμ.ne' ?_
    rw [show P.μ * P.size = P.B by unfold Params.size; field_simp]
    linear_combination -hE.S_eq - hE.I_eq - hE.R_eq
  obtain ⟨y, z, J, M, H⟩ := exists_regular hP hδ hA
  have C := H.course hP hA
  obtain ⟨e1, e2, e3⟩ := C.eqOn hP (H.infectious_nonneg hP hA) H'
  have h1 := H.state hP hδ hA hAI hE
  have hT := (continuous_fst.tendsto _).comp h1
  have hz := (continuous_snd.tendsto _).comp h1
  simp only [Function.comp_def] at hT hz
  have hn : Tendsto (fun t => A.ratio P t - 1) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => A.excess P * Real.exp (-P.μ * t)) atTop (𝓝 (A.excess P * 0)) :=
      Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hμ)))
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    unfold Start.ratio; ring
  refine ⟨?_, ?_, ?_⟩
  · have h2 := (hT.add hn).const_mul P.size
    rw [add_zero, mul_div_cancel₀ _ hN.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [e1 ht]; ring
  · have h2 := ((hT.const_sub 1).sub hz).const_mul P.size
    rw [show P.size * (1 - S₁ / P.size - R₁ / P.size) = I₁ by field_simp; linear_combination -hsum] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [e2 (show -P.h ≤ t by linarith [hP.h_pos]), H.infectious_eq hP ht]; ring
  · have h2 := hz.const_mul P.size
    rw [mul_div_cancel₀ _ hN.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [e3 ht]

end SIRS.InfectionDelay
