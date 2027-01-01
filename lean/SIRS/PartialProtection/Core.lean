module

public import SIRS.InfectionNetwork.Core
public import SIRS.PartialProtection.Energy

@[expose] public section

/-!
# The Lyapunov function along a course

Section 5 of `verallgemeinerung/schutzverlauf-zwei-schritte-lean/BEWEIS.md`. As in `SIRS/InfectionNetwork/Core.lean`, the energy of the
states together with the storage of the past infections falls up to an error with finite integral, so the losses have a
finite integral. Here the energy of the state does not bound the state away from the boundary. The storage does this
(`city_tendsto`): if there had been too few infections recently, it would be too large.

`state_tendsto` is stated for finitely many cities. For one population, take one city.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtection

open SIRS.AgeStructure SIRS.InfectionAge SIRS.InfectionNetwork

/-- The storage: what past infections will still contribute, weighted with `h`. It is the difference between what they
contribute altogether and what they contributed up to now, and it is bounded below. -/
theorem store_eq {g h : ℝ → ℝ} {a t K H C κ : ℝ} (hat : a ≤ t) (hg : Integrable g) (hgn : ∀ u < 0, g u = 0)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (htail : ∀ u, 0 ≤ u → 0 ≤ K - ∫ v in 0..u, g v ∧ K - ∫ v in 0..u, g v ≤ C * Real.exp (-(κ * u)))
    (hh : IntervalIntegrable h volume a t) (hlow : ∀ s ∈ Icc a t, -H ≤ h s) :
    ∫ s in a..t, ∫ r in a..s, g (s - r) * h r =
      K * (∫ s in a..t, h s) - ∫ r in a..t, (K - ∫ u in 0..t - r, g u) * h r ∧
    -(H * C / κ) ≤ ∫ r in a..t, (K - ∫ u in 0..t - r, g u) * h r := by
  have hGi : IntervalIntegrable (fun r => (∫ u in 0..t - r, g u) * h r) volume a t := by
    refine hh.continuousOn_mul (Continuous.continuousOn ?_)
    exact (intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable) 0).comp
      (by fun_prop : Continuous fun r => t - r)
  have e : ∫ s in a..t, ∫ r in a..s, g (s - r) * h r =
      K * (∫ s in a..t, h s) - ∫ r in a..t, (K - ∫ u in 0..t - r, g u) * h r := by
    simp only [sub_mul]
    rw [(integral_past hg hgn hat hh).2, intervalIntegral.integral_sub (hh.const_mul K) hGi,
      intervalIntegral.integral_const_mul K h]
    ring
  have h1 := store_bound hat hg hgn hκ hC hH htail hh hlow
  exact ⟨e, by linarith⟩

/-- One city: if the storage and the losses up to now stay bounded, the state tends to the equilibrium. The infectivity of
the people of this city must decay as fast as their full protection. -/
theorem city_tendsto {c d σ xE pE zE FE ρ a C q B₁ B₂ M : ℝ} {Γ x p z F J : ℝ → ℝ} {D : ℝ × ℝ → ℝ}
    (L : Level c d σ xE pE zE FE ρ) (hDc : ContinuousOn D (Ioi 0 ×ˢ Ioi 0))
    (hD : ∀ x p, 0 < x → 0 < p → x + p ≤ 1 → 0 ≤ D (x, p) ∧ (D (x, p) = 0 → (x, p) = (xE, pE)))
    (hx : ∀ b, a ≤ b → AEDeriv x (fun t => d * p t - F t * x t) a b)
    (hp : ∀ b, a ≤ b → AEDeriv p (fun t => c * (1 - x t - p t) - d * p t - σ * F t * p t) a b)
    (hz : ∀ b, a ≤ b → AEDeriv z (fun t => J t - c * z t) a b) (hsum : ∀ t, a ≤ t → x t + p t + z t = 1)
    (hx0 : ∀ t, a ≤ t → 0 < x t) (hp0 : ∀ t, a ≤ t → 0 < p t) (hz0 : ∀ t, a ≤ t → 0 ≤ z t)
    (hF : ∀ t, a ≤ t → 0 < F t ∧ F t ≤ M) (hJ0 : ∀ t, a ≤ t → 0 < J t) (hq : 0 < q)
    (hJi : ∀ t, a ≤ t → IntervalIntegrable J volume a t)
    (hli : ∀ t, a ≤ t → IntervalIntegrable (fun s => Real.log (J s / q)) volume a t)
    (hΓc : Continuous Γ) (hΓ0 : ∀ u, 0 ≤ u → 0 ≤ Γ u) (hΓ1 : 0 < Γ 0) (hΓC : ∀ u, 0 ≤ u → Γ u ≤ C * Real.exp (-(c * u)))
    (hV : ∀ t, a ≤ t → ∫ s in a..t, Γ (t - s) * (J s - q * Real.log (J s / q)) ≤ B₁)
    (hI : ∀ t, a ≤ t → ∫ s in a..t, D (x s, p s) ≤ B₂) :
    Tendsto (fun t => (x t, p t)) atTop (𝓝 (xE, pE)) := by
  have hc := L.c_pos
  have hd := L.d_pos
  have hσ := L.σ_pos
  have hσ1 := L.σ_lt
  have hM : 0 < M := (hF a le_rfl).1.trans_le (hF a le_rfl).2
  have hC : 0 < C := by
    have := hΓC 0 le_rfl
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    exact hΓ1.trans_le this
  -- full protection stays away from zero
  set μ := ∫ u in 0..1, Γ u with hμ
  have hμ0 : 0 < μ := intervalIntegral.integral_pos one_pos hΓc.continuousOn (fun u hu => hΓ0 u hu.1.le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hΓ1⟩
  set Y := (|B₁| + 1) / (q * μ) with hY
  have hY0 : 0 < Y := by positivity
  have hYe : q * μ * Y = |B₁| + 1 := by rw [hY]; field_simp
  set ζ := Real.exp (-Y) with hζ
  have hζ0 : 0 < ζ := Real.exp_pos _
  have hlowz : ∀ t, a + 1 ≤ t → ζ / C ≤ z t := by
    intro t ht
    have ht' : a ≤ t := by linarith
    have cΓ : ContinuousOn (fun s => Γ (t - s)) (uIcc a t) := (hΓc.comp (by fun_prop : Continuous fun s => t - s)).continuousOn
    have i0 : IntervalIntegrable (fun s => Γ (t - s)) volume a t := cΓ.intervalIntegrable
    have i1 : IntervalIntegrable (fun s => Γ (t - s) * J s) volume a t := (hJi t ht').continuousOn_mul cΓ
    have i2 : IntervalIntegrable (fun s => Γ (t - s) * (J s - q * Real.log (J s / q))) volume a t :=
      ((hJi t ht').sub ((hli t ht').const_mul q)).continuousOn_mul cΓ
    have h1 : ∫ s in a..t, (Γ (t - s) * (q * (1 + Y)) - Γ (t - s) * J s * ζ⁻¹) ≤ B₁ := by
      refine le_trans (intervalIntegral.integral_mono_on ht' ((i0.mul_const _).sub (i1.mul_const _)) i2 fun s hs => ?_) (hV t ht')
      have h2 := Real.log_le_sub_one_of_pos (div_pos (div_pos (hJ0 s hs.1) hq) hζ0)
      rw [Real.log_div (div_pos (hJ0 s hs.1) hq).ne' hζ0.ne', hζ, Real.log_exp, ← hζ] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hq.le
      have e : q * (J s / q / ζ - 1) = J s * ζ⁻¹ - q := by field_simp
      rw [e] at h3
      have h4 := mul_le_mul_of_nonneg_left (show q * (1 + Y) - J s * ζ⁻¹ ≤ J s - q * Real.log (J s / q) by
        linarith [hJ0 s hs.1]) (hΓ0 (t - s) (by linarith [hs.2]))
      linarith
    rw [intervalIntegral.integral_sub (i0.mul_const _) (i1.mul_const _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const] at h1
    have h2 : μ ≤ ∫ s in a..t, Γ (t - s) := by
      rw [intervalIntegral.integral_comp_sub_left (fun s => Γ s) t, sub_self, hμ]
      refine intervalIntegral.integral_mono_interval le_rfl zero_le_one (by linarith) ?_ (hΓc.intervalIntegrable _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hΓ0 u hu.1.le
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ q * (1 + Y) by positivity)
    have h4 : 1 ≤ (∫ s in a..t, Γ (t - s) * J s) * ζ⁻¹ := by
      have := le_abs_self B₁
      have : 0 < μ * q := by positivity
      linarith
    have h5 : ζ ≤ ∫ s in a..t, Γ (t - s) * J s := by
      rwa [← div_eq_mul_inv, one_le_div hζ0] at h4
    have h6 : ∫ s in a..t, Γ (t - s) * J s ≤ C * z t := by
      have h7 := (((AEDeriv.id_mul c a t).exp ht').mul (hz t ht')).congr_deriv
        (h' := fun s => Real.exp (c * s) * J s) fun s => by ring
      have h8 := h7.integral_eq ht'
      have h9 : ∫ s in a..t, Γ (t - s) * J s ≤ ∫ s in a..t, C * Real.exp (-(c * t)) * (Real.exp (c * s) * J s) := by
        refine intervalIntegral.integral_mono_on ht' i1 ((h7.intervalIntegrable ht').const_mul _) fun s hs => ?_
        have h10 := mul_le_mul_of_nonneg_right (hΓC (t - s) (by linarith [hs.2])) (hJ0 s hs.1).le
        rw [show -(c * (t - s)) = -(c * t) + c * s by ring, Real.exp_add] at h10
        linarith
      rw [intervalIntegral.integral_const_mul, h8] at h9
      have h10 : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
      have h11 : 0 ≤ C * Real.exp (-(c * t)) * (Real.exp (c * a) * z a) := by
        have := hz0 a le_rfl
        positivity
      have h12 : C * Real.exp (-(c * t)) * (Real.exp (c * t) * z t) = C * z t := by linear_combination C * z t * h10
      linarith
    rw [div_le_iff₀ hC]
    linarith
  -- then partial protection, then full susceptibility
  have hexp : ∀ {B : ℝ}, 0 < B → ∀ s, 1 ≤ s → 1 - Real.exp (-B) ≤ 1 - Real.exp (-(B * s)) := fun {B} hB s hs => by
    have := mul_le_mul_of_nonneg_left hs hB.le
    linarith [Real.exp_le_exp.2 (show -(B * s) ≤ -B by linarith)]
  have hexp0 : ∀ {B : ℝ}, 0 < B → 0 < 1 - Real.exp (-B) := fun hB => sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hdM : 0 < d + M := by positivity
  set ε₁ := c * (ζ / C) / (d + M) * (1 - Real.exp (-(d + M))) with hε₁
  have hε₁0 : 0 < ε₁ := mul_pos (by positivity) (hexp0 hdM)
  have hlowp : ∀ t, a + 2 ≤ t → ε₁ ≤ p t := fun t ht => by
    have h1 := linear_lower_bound (A := c * (ζ / C)) (B := d + M)
      ((hp t (by linarith)).mono (c := a + 1) (by linarith) (by linarith) le_rfl) (by linarith) hdM
      (ae_of_all _ fun s hs => by
        have ha : a ≤ s := by linarith [hs.1]
        have h2 := mul_le_mul_of_nonneg_left (hlowz s hs.1.le) hc.le
        have h3 := hp0 s ha
        have h4 := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (hF s ha).1.le hσ1.le).trans (hF s ha).2) h3.le
        have e : 1 - x s - p s = z s := by linarith [hsum s ha]
        rw [e]
        linarith) (hp0 _ (by linarith)).le
    exact (mul_le_mul_of_nonneg_left (hexp hdM _ (by linarith)) (by positivity)).trans h1
  set ε₂ := d * ε₁ / M * (1 - Real.exp (-M)) with hε₂
  have hε₂0 : 0 < ε₂ := mul_pos (by positivity) (hexp0 hM)
  have hlowx : ∀ t, a + 3 ≤ t → ε₂ ≤ x t := fun t ht => by
    have h1 := linear_lower_bound (A := d * ε₁) (B := M)
      ((hx t (by linarith)).mono (c := a + 2) (by linarith) (by linarith) le_rfl) (by linarith) hM
      (ae_of_all _ fun s hs => by
        have ha : a ≤ s := by linarith [hs.1]
        have h2 := mul_le_mul_of_nonneg_left (hlowp s hs.1.le) hd.le
        have h4 := mul_le_mul_of_nonneg_right (hF s ha).2 (hx0 s ha).le
        linarith) (hx0 _ (by linarith)).le
    exact (mul_le_mul_of_nonneg_left (hexp hM _ (by linarith)) (by positivity)).trans h1
  -- convergence
  set K : Set (ℝ × ℝ) := (Icc ε₂ 1 ×ˢ Icc ε₁ 1) ∩ {v | v.1 + v.2 ≤ 1} with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hsub : K ⊆ Ioi 0 ×ˢ Ioi 0 := fun v hv => ⟨hε₂0.trans_le hv.1.1.1, hε₁0.trans_le hv.1.2.1⟩
  have hle : ∀ t, a ≤ t → x t ≤ 1 ∧ p t ≤ 1 ∧ x t + p t ≤ 1 := fun t ht => by
    have h1 := hsum t ht
    have h2 := hx0 t ht
    have h3 := hp0 t ht
    have h4 := hz0 t ht
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hDi : ∀ b t, a ≤ b → b ≤ t → IntervalIntegrable (fun s => D (x s, p s)) volume b t := fun b t hb hbt => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hbt]
    have hs : Icc b t ⊆ Icc a t := Icc_subset_Icc_left hb
    exact hDc.comp ((((hx t (hb.trans hbt)).continuousOn (hb.trans hbt)).mono hs).prodMk
      (((hp t (hb.trans hbt)).continuousOn (hb.trans hbt)).mono hs)) fun s hs => ⟨hx0 s (hb.trans hs.1), hp0 s (hb.trans hs.1)⟩
  have hD0 : ∀ s, a ≤ s → 0 ≤ D (x s, p s) := fun s hs => (hD _ _ (hx0 s hs) (hp0 s hs) (hle s hs).2.2).1
  refine tendsto_of_integral_bounded (a := a + 3) (L := c + d + M) (B := B₂) hKc (hDc.mono hsub)
    (fun v hv => (hD v.1 v.2 (hsub hv).1 (hsub hv).2 hv.2).1) (fun v hv => (hD v.1 v.2 (hsub hv).1 (hsub hv).2 hv.2).2)
    (fun t ht => ?_) (fun s t hs hst => ?_) fun t ht => ?_
  · have h1 := hle t (by linarith)
    exact ⟨⟨⟨hlowx t ht, h1.1⟩, hlowp t (by linarith), h1.2.1⟩, h1.2.2⟩
  · have has : a ≤ s := by linarith
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_sub_le_of_deriv ((hx t (has.trans hst)).mono has hst le_rfl) hst fun r hr => ?_)
      (abs_sub_le_of_deriv ((hp t (has.trans hst)).mono has hst le_rfl) hst fun r hr => ?_)
    · have ha : a ≤ r := has.trans hr.1.le
      have h2 := hF r ha
      have h3 := mul_le_mul_of_nonneg_left (hle r ha).2.1 hd.le
      have h4 := mul_le_mul h2.2 (hle r ha).1 (hx0 r ha).le hM.le
      have h5 := mul_pos hd (hp0 r ha)
      have h6 := mul_pos h2.1 (hx0 r ha)
      rw [abs_le]
      constructor <;> linarith
    · have ha : a ≤ r := has.trans hr.1.le
      have h2 := hF r ha
      have e : 1 - x r - p r = z r := by linarith [hsum r ha]
      have h3 := mul_le_mul_of_nonneg_left (hle r ha).2.1 hd.le
      have h4 := mul_le_mul h2.2 (hle r ha).2.1 (hp0 r ha).le hM.le
      have h5 := mul_pos hd (hp0 r ha)
      have h6 := mul_pos h2.1 (hp0 r ha)
      have h7 := mul_le_of_le_one_left h6.le hσ1.le
      have h8 := mul_pos hσ h6
      have h9 := mul_nonneg hc.le (hz0 r ha)
      have h10 := mul_le_mul_of_nonneg_left (show z r ≤ 1 by linarith [hx0 r ha, hp0 r ha, hsum r ha]) hc.le
      rw [e, abs_le]
      constructor <;> linarith
  · have h1 := intervalIntegral.integral_add_adjacent_intervals (hDi a (a + 3) le_rfl (by linarith))
      (hDi (a + 3) t (by linarith) ht)
    have h2 : 0 ≤ ∫ s in a..a + 3, D (x s, p s) := intervalIntegral.integral_nonneg (by linarith) fun s hs => hD0 s hs.1
    linarith [hI t (by linarith)]

/-- If the infection is present in every city from a time `a` on, all cities tend to their equilibria. `q i` is the number of
infections per unit of time in city `i` at the equilibrium, and the weights `v i` cancel the exchange between the cities. -/
theorem state_tendsto {ι : Type*} [Fintype ι] {c d σ xE pE zE FE ρ q v C₁ C₂ : ι → ℝ} {a κ C M : ℝ} {G : ι → ι → ℝ → ℝ}
    {k : ι → ι → ℝ} {x p z F J E : ι → ℝ → ℝ} (L : ∀ i, Level (c i) (d i) (σ i) (xE i) (pE i) (zE i) (FE i) (ρ i))
    (hq : ∀ i, q i = ρ i * FE i)
    (hkq : ∀ i, ∑ j, k i j * q j = q i) (hv : ∀ i, 0 < v i) (hvk : ∀ j, ∑ i, v i * k i j = v j)
    (hG : ∀ i j, Integrable (G i j)) (hG0 : ∀ i j u, 0 ≤ G i j u) (hGn : ∀ i j, ∀ u < 0, G i j u = 0) (hκ : 0 < κ)
    (hκc : ∀ j, κ ≤ c j) (hC : 0 ≤ C) (htail' : ∀ i j u, 0 ≤ u →
      0 ≤ k i j - ∫ x in 0..u, G i j x ∧ k i j - ∫ x in 0..u, G i j x ≤ C * Real.exp (-(c j * u)))
    (hx : ∀ i b, a ≤ b → AEDeriv (x i) (fun t => d i * p i t - F i t * x i t) a b)
    (hp : ∀ i b, a ≤ b → AEDeriv (p i) (fun t => c i * (1 - x i t - p i t) - d i * p i t - σ i * F i t * p i t) a b)
    (hz : ∀ i b, a ≤ b → AEDeriv (z i) (fun t => J i t - c i * z i t) a b)
    (hsum : ∀ i t, a ≤ t → x i t + p i t + z i t = 1)
    (hx0 : ∀ i t, a ≤ t → 0 < x i t) (hp0 : ∀ i t, a ≤ t → 0 < p i t) (hz0 : ∀ i t, a ≤ t → 0 ≤ z i t)
    (hF : ∀ i t, a ≤ t → 0 < F i t ∧ F i t ≤ M) (hJm : ∀ i, Measurable (J i))
    (hJ : ∀ i t, a ≤ t → J i t = (x i t + σ i * p i t) * F i t) (hlog : ∀ i t, a ≤ t → -Real.log (J i t) ≤ C₁ i + C₂ i * t)
    (hE : ∀ i, IntegrableOn (E i) (Ioi a))
    (hpast : ∀ i t, a ≤ t → 0 ≤ ρ i * F i t - ∑ j, ∫ s in a..t, G i j (t - s) * J j s ∧
      ρ i * F i t - ∑ j, ∫ s in a..t, G i j (t - s) * J j s ≤ E i t) (l : ι) :
    Tendsto (fun t => (x l t, p l t)) atTop (𝓝 (xE l, pE l)) := by
  choose U D B₀ hDc hDl hU using fun i => (L i).exists_energy
  have h0 : ∀ i, 0 < ρ i := fun i => (L i).ρ_pos
  have hq0 : ∀ i, 0 < q i := fun i => by rw [hq i]; exact mul_pos (h0 i) (L i).FE_pos
  have htail : ∀ i j u, 0 ≤ u →
      0 ≤ k i j - ∫ x in 0..u, G i j x ∧ k i j - ∫ x in 0..u, G i j x ≤ C * Real.exp (-(κ * u)) := fun i j u hu =>
    ⟨(htail' i j u hu).1, (htail' i j u hu).2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hκc j) hu))) hC)⟩
  set S : ι → ℝ → ℝ := fun i t => x i t + σ i * p i t with hSd
  have hxp : ∀ i t, a ≤ t → x i t + p i t ≤ 1 := fun i t ht => by linarith [hsum i t ht, hz0 i t ht]
  have hS0 : ∀ i t, a ≤ t → 0 < S i t ∧ S i t ≤ 1 := fun i t ht => by
    have h1 := mul_pos (L i).σ_pos (hp0 i t ht)
    have h2 := mul_le_of_le_one_left (hp0 i t ht).le (L i).σ_lt.le
    have h3 := hx0 i t ht
    have h4 := hxp i t ht
    simp only [hSd]
    constructor <;> linarith
  have hM : 0 < M := (hF l a le_rfl).1.trans_le (hF l a le_rfl).2
  have hJ0 : ∀ i t, a ≤ t → 0 < J i t ∧ J i t ≤ F i t ∧ J i t ≤ M := fun i t ht => by
    have h2 := hS0 i t ht
    have h3 := hF i t ht
    have e : J i t = S i t * F i t := hJ i t ht
    rw [e]
    have h4 : S i t * F i t ≤ F i t := mul_le_of_le_one_left h3.1.le h2.2
    exact ⟨mul_pos h2.1 h3.1, h4, h4.trans h3.2⟩
  -- common bounds for the logarithms
  obtain ⟨A, L', hA0, hL0, hlogJ, hlogN⟩ : ∃ A L' : ℝ, 0 ≤ A ∧ 0 ≤ L' ∧
      (∀ i t, a ≤ t → |Real.log (J i t / q i)| ≤ A + L' * (t - a)) ∧
      ∀ i t, a ≤ t → |Real.log (ρ i * F i t / q i)| ≤ A + L' * (t - a) := by
    choose A hA h2 using fun i => city_logs (h0 i) (hq0 i) (hF i) (hJ0 i) (hlog i)
    have h3 : ∀ i t, a ≤ t → A i + |C₂ i| * (t - a) ≤ ∑ i, A i + (∑ i, |C₂ i|) * (t - a) := fun i t ht =>
      add_le_add (Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ i)) (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ => abs_nonneg (C₂ i)) (Finset.mem_univ i)) (by linarith))
    exact ⟨∑ i, A i, ∑ i, |C₂ i|, Finset.sum_nonneg fun i _ => hA i, Finset.sum_nonneg fun i _ => abs_nonneg _,
      fun i t ht => (h2 i t ht).1.trans (h3 i t ht), fun i t ht => (h2 i t ht).2.trans (h3 i t ht)⟩
  -- the storage
  set h : ι → ℝ → ℝ := fun j s => J j s - q j * Real.log (J j s / q j) with hh
  have hlm : ∀ j, Measurable fun s => Real.log (J j s / q j) := fun j =>
    Real.measurable_log.comp ((hJm j).div_const _)
  have hJi : ∀ j t, a ≤ t → IntervalIntegrable (J j) volume a t := fun j t ht =>
    intervalIntegrable_of_le_continuous (hJm j) ht (G := fun _ => M) (by fun_prop) fun s hs => by
      rw [abs_of_pos (hJ0 j s hs.1).1]; exact (hJ0 j s hs.1).2.2
  have hhi : ∀ j t, a ≤ t → IntervalIntegrable (h j) volume a t := fun j t ht =>
    (hJi j t ht).sub ((intervalIntegrable_of_le_continuous (hlm j) ht (G := fun s => A + L' * (s - a)) (by fun_prop)
      fun s hs => hlogJ j s hs.1).const_mul (q j))
  set H : ι → ℝ := fun j => q j * |Real.log (M / q j)| with hH
  have hH0 : ∀ j, 0 ≤ H j := fun j => mul_nonneg (hq0 j).le (abs_nonneg _)
  have hhlow : ∀ j s, a ≤ s → -H j ≤ h j s := fun j s hs => by
    have h2 := Real.log_le_log (div_pos (hJ0 j s hs).1 (hq0 j)) (div_le_div_of_nonneg_right (hJ0 j s hs).2.2 (hq0 j).le)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self _)) (hq0 j).le
    have h4 := (hJ0 j s hs).1
    simp only [hh, hH]
    linarith
  set V : ι → ι → ℝ → ℝ := fun i j t => ∫ r in a..t, (k i j - ∫ u in 0..t - r, G i j u) * h j r with hV
  have hstore : ∀ i j t, a ≤ t →
      ∫ s in a..t, ∫ r in a..s, G i j (s - r) * h j r = k i j * (∫ s in a..t, h j s) - V i j t ∧
        -(H j * C / κ) ≤ V i j t :=
    fun i j t ht => store_eq ht (hG i j) (hGn i j) hκ hC (hH0 j) (htail i j) (hhi j t ht)
      fun s hs => hhlow j s hs.1
  -- the error
  have hQ0 : 0 ≤ ∑ j, q j := Finset.sum_nonneg fun j _ => (hq0 j).le
  set D' := (∑ j, q j) * C * (1 + A + L' * (2 / κ)) with hD
  have hD0 : 0 ≤ D' := by positivity
  have hmem : ∀ i t, a ≤ t → ρ i * F i t - q i * Real.log (ρ i * F i t / q i) ≤
      (∑ j, ∫ s in a..t, G i j (t - s) * h j s) + E i t + D' * Real.exp (-(κ / 2 * (t - a))) := by
    intro i t ht
    have hgi : ∀ j, IntervalIntegrable (fun s => G i j (t - s)) volume a t := fun j =>
      ((hG i j).comp_sub_left t).intervalIntegrable
    have hμ : ∀ j, ∫ s in a..t, G i j (t - s) = ∫ x in 0..t - a, G i j x := fun j => by
      rw [intervalIntegral.integral_comp_sub_left (fun s => G i j s) t, sub_self]
    have hb : ∀ j, ∀ {f : ℝ → ℝ} {B : ℝ}, Measurable f → (∀ s ∈ Icc a t, |f s| ≤ B) →
        IntervalIntegrable (fun s => G i j (t - s) * f s) volume a t := by
      intro j f B hf hB
      have h2 := hgi j
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at h2 ⊢
      refine h2.mul_bdd (c := B) hf.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hB s (Ioc_subset_Icc_self hs)
    have e1 : q i - ∑ j, q j * ∫ s in a..t, G i j (t - s) = ∑ j, q j * (k i j - ∫ x in 0..t - a, G i j x) := by
      rw [← hkq i, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hμ j]
      ring
    have h3 : 0 ≤ q i - ∑ j, q j * ∫ s in a..t, G i j (t - s) := by
      rw [e1]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hq0 j).le (htail i j (t - a) (by linarith)).1
    have h4 : q i - ∑ j, q j * ∫ s in a..t, G i j (t - s) ≤ (∑ j, q j) * (C * Real.exp (-(κ * (t - a)))) := by
      rw [e1, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (htail i j (t - a) (by linarith)).2 (hq0 j).le
    have h2 := past_bound ht (hG0 i) (fun j s hs => (hJ0 j s hs.1).1) hq0 (mul_pos (h0 i) (hF i t ht).1) (hq0 i) hgi
      (fun j => hb j (B := M) (hJm j) fun s hs => by rw [abs_of_pos (hJ0 j s hs.1).1]; exact (hJ0 j s hs.1).2.2)
      (fun j => hb j (B := A + L' * (t - a)) (hlm j) fun s hs => (hlogJ j s hs.1).trans (by
        have := mul_le_mul_of_nonneg_left (show s - a ≤ t - a by linarith [hs.2]) hL0
        linarith))
      (by linarith) (by linarith [(hpast i t ht).1])
    have h6 : (q i - ∑ j, q j * ∫ s in a..t, G i j (t - s)) * (1 + |Real.log (ρ i * F i t / q i)|) ≤
        (∑ j, q j) * C * ((1 + A + L' * (2 / κ)) * Real.exp (-(κ / 2 * (t - a)))) := by
      have h7 := linear_mul_exp_le (A := 1 + A) (B := L') (x := t - a) hκ (by linarith) hL0 (by linarith)
      calc _ ≤ (∑ j, q j) * (C * Real.exp (-(κ * (t - a)))) * (1 + A + L' * (t - a)) :=
            mul_le_mul h4 (by linarith [hlogN i t ht]) (by positivity) (by positivity)
        _ = (∑ j, q j) * C * ((1 + A + L' * (t - a)) * Real.exp (-(κ * (t - a)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
    have h9 := (hpast i t ht).2
    have e : (∑ j, q j) * C * ((1 + A + L' * (2 / κ)) * Real.exp (-(κ / 2 * (t - a)))) =
      D' * Real.exp (-(κ / 2 * (t - a))) := by rw [hD]; ring
    linarith
  -- the balance of one city
  have hlossi : ∀ i t, a ≤ t → IntervalIntegrable (fun s => D i (x i s, p i s)) volume a t := fun i t ht => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact (hDc i).comp (((hx i t ht).continuousOn ht).prodMk ((hp i t ht).continuousOn ht)) fun s hs =>
      ⟨hx0 i s hs.1, hp0 i s hs.1⟩
  have hE0 : ∀ i s, a ≤ s → 0 ≤ E i s := fun i s hs => (hpast i s hs).1.trans (hpast i s hs).2
  set b : ι → ℝ := fun i => U i (x i a, p i a) + (∫ s in Ioi a, E i s) + D' / (κ / 2) with hb
  have hcity : ∀ i t, a ≤ t → U i (x i t, p i t) + (∫ s in a..t, D i (x i s, p i s)) + ∑ j, V i j t ≤
      b i + (∑ j, k i j * ∫ s in a..t, h j s) - ∫ s in a..t, h i s := by
    intro i t ht
    have hUd := hU i a t (x i) (p i) (F i) ht (hx i t ht) (hp i t ht) (fun s hs => hx0 i s hs.1) (fun s hs => hp0 i s hs.1)
    have h2 := hUd.integral_eq ht
    have hUi := hUd.intervalIntegrable ht
    have hEi : IntervalIntegrable (E i) volume a t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]; exact (hE i).mono_set Ioc_subset_Ioi_self
    have hxi : IntervalIntegrable (fun s => D' * Real.exp (-(κ / 2 * (s - a)))) volume a t :=
      (by fun_prop : Continuous fun s => D' * Real.exp (-(κ / 2 * (s - a)))).intervalIntegrable _ _
    have hpj : ∀ j, IntervalIntegrable (fun s => ∫ r in a..s, G i j (s - r) * h j r) volume a t := fun j =>
      (integral_past (hG i j) (hGn i j) ht (hhi j t ht)).1
    have hpi : IntervalIntegrable (fun s => ∑ j, ∫ r in a..s, G i j (s - r) * h j r) volume a t := by
      have := IntervalIntegrable.sum Finset.univ fun j _ => hpj j
      refine this.congr fun s _ => ?_
      simp only [Finset.sum_apply]
    have h3 : ∫ s in a..t, (ρ i * FE i * Real.log ((x i s + σ i * p i s) / ρ i) - (x i s + σ i * p i s) * F i s +
        ρ i * F i s - D i (x i s, p i s)) ≤
        ∫ s in a..t, ((∑ j, ∫ r in a..s, G i j (s - r) * h j r) - h i s + E i s +
          D' * Real.exp (-(κ / 2 * (s - a))) - D i (x i s, p i s)) := by
      refine intervalIntegral.integral_mono_on ht hUi
        ((((hpi.sub (hhi i t ht)).add hEi).add hxi).sub (hlossi i t ht)) fun s hs => ?_
      have h4 := hmem i s hs.1
      have h5 : Real.log ((x i s + σ i * p i s) / ρ i) = Real.log (J i s / q i) - Real.log (ρ i * F i s / q i) := by
        have h6 := (hF i s hs.1).1.ne'
        have h7 : x i s + σ i * p i s ≠ 0 := (hS0 i s hs.1).1.ne'
        rw [hJ i s hs.1, Real.log_div h7 (h0 i).ne', Real.log_div (mul_ne_zero h7 h6) (hq0 i).ne',
          Real.log_div (mul_ne_zero (h0 i).ne' h6) (hq0 i).ne', Real.log_mul h7 h6, Real.log_mul (h0 i).ne' h6]
        ring
      rw [h5, ← hJ i s hs.1, ← hq i]
      have e : h i s = J i s - q i * Real.log (J i s / q i) := rfl
      rw [e]
      linarith
    rw [h2, intervalIntegral.integral_sub (((hpi.sub (hhi i t ht)).add hEi).add hxi) (hlossi i t ht),
      intervalIntegral.integral_add ((hpi.sub (hhi i t ht)).add hEi) hxi,
      intervalIntegral.integral_add (hpi.sub (hhi i t ht)) hEi, intervalIntegral.integral_sub hpi (hhi i t ht),
      intervalIntegral.integral_finsetSum fun j _ => hpj j] at h3
    have h4 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => (hstore i j t ht).1
    rw [h4, Finset.sum_sub_distrib] at h3
    have h5 := integral_exp_le (a := a) (t := t) (half_pos hκ) hD0
    have h6 : ∫ s in a..t, E i s ≤ ∫ s in Ioi a, E i s := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_mono_set (hE i) ?_ (ae_of_all _ Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hE0 i s (le_of_lt hs)
    simp only [hb]
    linarith
  -- the weighted sum over all cities, with constants added so that every term is nonnegative
  set W : ι → ℝ → ℝ := fun i t => (U i (x i t, p i t) + B₀ i) + (∫ s in a..t, D i (x i s, p i s)) +
    ∑ j, (V i j t + H j * C / κ) with hW
  set b' : ι → ℝ := fun i => b i + B₀ i + ∑ j, H j * C / κ with hb'
  have hU0 : ∀ i t, a ≤ t → 0 ≤ U i (x i t, p i t) + B₀ i := fun i t ht => by
    linarith [(hDl i _ _ (hx0 i t ht) (hp0 i t ht) (hxp i t ht)).2.2]
  have hI0 : ∀ i t, a ≤ t → 0 ≤ ∫ s in a..t, D i (x i s, p i s) := fun i t ht =>
    intervalIntegral.integral_nonneg ht fun s hs => (hDl i _ _ (hx0 i s hs.1) (hp0 i s hs.1) (hxp i s hs.1)).1
  have hV0 : ∀ i j t, a ≤ t → 0 ≤ V i j t + H j * C / κ := fun i j t ht => by linarith [(hstore i j t ht).2]
  have hVs : ∀ i t, a ≤ t → 0 ≤ ∑ j, (V i j t + H j * C / κ) := fun i t ht => Finset.sum_nonneg fun j _ => hV0 i j t ht
  have hW0 : ∀ i t, a ≤ t → 0 ≤ W i t := fun i t ht => add_nonneg (add_nonneg (hU0 i t ht) (hI0 i t ht)) (hVs i t ht)
  have hsumW : ∀ t, a ≤ t → ∑ i, v i * W i t ≤ ∑ i, v i * b' i := fun t ht => by
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (show W i t ≤ b' i + (∑ j, k i j * ∫ s in a..t, h j s) - ∫ s in a..t, h i s by
        have := hcity i t ht
        simp only [hW, hb']
        rw [Finset.sum_add_distrib]
        linarith) (hv i).le
    have h3 : ∑ i, v i * ∑ j, k i j * ∫ s in a..t, h j s = ∑ j, v j * ∫ s in a..t, h j s := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hvk j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2
    rw [h3] at h2
    linarith
  have hWi : ∀ i t, a ≤ t → W i t ≤ (∑ i, v i * b' i) / v i := fun i t ht => by
    rw [le_div_iff₀ (hv i), mul_comm]
    exact (Finset.single_le_sum (f := fun i => v i * W i t) (fun i _ => mul_nonneg (hv i).le (hW0 i t ht))
      (Finset.mem_univ i)).trans (hsumW t ht)
  -- the people of city `l` infect somebody in some city `i`
  obtain ⟨i, hi⟩ : ∃ i, 0 < k i l := by
    by_contra! hno
    have h1 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => mul_nonpos_of_nonneg_of_nonpos (hv i).le (hno i)
    rw [hvk l] at h1
    exact (hv l).not_ge h1
  refine city_tendsto (Γ := fun u => k i l - ∫ v in 0..u, G i l v) (C := C) (q := q l) (B₁ := (∑ i, v i * b' i) / v i)
    (B₂ := (∑ i, v i * b' i) / v l) (M := M) (L l) (hDc l) (fun x p h1 h2 h3 => ⟨(hDl l x p h1 h2 h3).1, (hDl l x p h1 h2 h3).2.1⟩)
    (hx l) (hp l) (hz l) (hsum l) (hx0 l) (hp0 l) (hz0 l) (hF l) (fun t ht => (hJ0 l t ht).1) (hq0 l) (hJi l)
    (fun t ht => intervalIntegrable_of_le_continuous (hlm l) ht (G := fun s => A + L' * (s - a)) (by fun_prop)
      fun s hs => hlogJ l s hs.1)
    (continuous_const.sub (intervalIntegral.continuous_primitive (fun _ _ => (hG i l).intervalIntegrable) 0))
    (fun u hu => (htail' i l u hu).1) (by simpa using hi) (fun u hu => (htail' i l u hu).2) (fun t ht => ?_) fun t ht => ?_
  · have h1 := Finset.single_le_sum (f := fun j => V i j t + H j * C / κ) (fun j _ => hV0 i j t ht) (Finset.mem_univ l)
    have h2 := hWi i t ht
    have h3 := hU0 i t ht
    have h4 := hI0 i t ht
    have h5 : 0 ≤ H l * C / κ := div_nonneg (mul_nonneg (hH0 l) hC) hκ.le
    have h6 : V i l t ≤ (∑ i, v i * b' i) / v i := by
      simp only [hW] at h2
      linarith
    exact h6
  · have h2 := hWi l t ht
    have h3 := hU0 l t ht
    have h4 := hVs l t ht
    simp only [hW] at h2
    linarith

end SIRS.PartialProtection
