module

public import SIRS.VaccinatedNetwork.Certificate

@[expose] public section

/-!
# From one function per city to global stability

`globallyStable_of_cert`: if every city has a function as in `Cert`, then the equilibrium with infection is
unique, stable, and attracts every solution with infection.

The function of the network is defined on states with two additional variables per city, so the proof
works with solutions of the enlarged model. They start with the value `1` of the additional variables. Along
such a solution the function decreases, so every `a i` stays away from `0`. Then `y i` and
`δ i * z i + μ i` do so too, `x i` does so by `Params.Basic.exists_x_lower`, and the solution stays in a
compact set (`Clock.exists_compact`).
-/

open Set Filter Topology

namespace SIRS.VaccinatedNetwork

open Latency (admissible)

variable {ι : Type*} [Fintype ι] {P : Params ι} {K : Clock ι} {e : State ι} {ξ : ℝ}

/-- The bounds `ρ i` for `x i / x* i` are admissible: they lie above `x₀ i / x* i`, or `x₀ i = 1`. -/
def Clock.Fits (K : Clock ι) (P : Params ι) (e : State ι) : Prop :=
  ∀ i, P.x₀ i < K.ρ i * e.x i ∨ P.x₀ i = 1 ∧ 1 ≤ K.ρ i * e.x i

namespace Params.Basic

variable (hP : P.Basic)

include hP

/-- The force of infection is bounded. -/
theorem force_le {s : State ι} (hs : s ∈ admissible ι) (i : ι) :
    P.toParams.force s i ≤ ∑ j, (P.WA i j + P.WI i j) := by
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := s.sum_eq_one j
  obtain ⟨h2, h3, h4, h5⟩ := hs j
  exact add_le_add (mul_le_of_le_one_right (hP.WA_nonneg i j) (by linarith))
    (mul_le_of_le_one_right (hP.WI_nonneg i j) (by linarith))

/-- For a short time the susceptible fraction cannot drop much. -/
theorem x_ge_exp {u : ℝ → State ι} (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) :
    (u 0).x i * Real.exp (-(P.δ i + P.μ i + P.ν i + ∑ j, (P.WA i j + P.WI i j)) * t) ≤ (u t).x i := by
  have h1 := le_exp_of_deriv_le (t₀ := 0) (a := 0)
    (c := P.δ i + P.μ i + P.ν i + ∑ j, (P.WA i j + P.WI i j))
    (fun t ht => (Latency.State.hasDerivWithinAt_x (hu t ht) i).neg) (fun t ht => ?_) ht
  · simp only [Pi.neg_apply, sub_zero, zero_add] at h1
    linarith
  · have hs := hP.stays_admissible hu h0 ht
    have h2 := mul_le_mul_of_nonneg_left (hP.force_le hs i) (hs i).1
    have h3 := P.dx_eq (u t) i
    have h4 := mul_nonneg (hP.δ_nonneg i) (hs i).2.2.2
    have h5 := mul_nonneg (hP.δ_nonneg i) (hs i).1
    have h6 := hP.μ_nonneg i
    change -(-(P.toParams.da (u t) i + P.toParams.dy (u t) i + P.dz (u t) i)) ≤ _
    simp only [Pi.neg_apply]
    linarith

end Params.Basic

section Along

variable (hP : P.Basic) (he : P.IsEndemic e) (hK : K.Valid)

include hP he hK

/-- Solutions of the enlarged model stay in the region if the solution of the model does. -/
theorem Clock.stays (hξ0 : 0 < ξ) (hξ : ∀ i, ξ < e.x i) {v : ℝ → Ext ι} (hv : Solves (K.field P e) v)
    (h0 : (v 0).2 = (1, 1)) (hdom : ∀ t, 0 ≤ t → (v t).1 ∈ P.domain)
    (hx : ∀ t, 0 ≤ t → ∀ i, ξ ≤ (v t).1.x i ∧ (v t).1.x i ≤ K.ρ i * e.x i) {t : ℝ} (ht : 0 ≤ t) :
    v t ∈ K.region P e ξ := by
  refine ⟨hdom t ht, fun i => ⟨(hx t ht i).1, (hx t ht i).2, ?_⟩⟩
  have hX := (hP.endemic_mem_domain he i).1
  have hX1 : e.x i ≤ 1 := by
    have := e.sum_eq_one i
    linarith [(he.1 i).2.1, (he.1 i).2.2.1, (he.1 i).2.2.2]
  have h1 : (v 0).2.1 i = 1 := congrFun (congrArg Prod.fst h0) i
  have h2 : (v 0).2.2 i = 1 := congrFun (congrArg Prod.snd h0) i
  have hl : ξ < 1 := (hξ i).trans_le hX1
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5⟩ := Clock.bounds hK hv hl (hK.ρ_gt i)
    (fun t ht => ⟨(le_div_iff₀ hX).2 ((mul_le_of_le_one_right hξ0.le hX1).trans (hx t ht i).1),
      (div_le_iff₀ hX).2 (hx t ht i).2⟩) (by rw [h1]; exact ⟨hl, hK.ρ_gt i⟩)
    (by rw [h2]; exact ⟨hl, hK.ρ_gt i⟩) (by rw [h1, h2, Clock.mean_one hK]; exact hl) ht
  exact ⟨hξ0.trans k1, k2, hξ0.trans k3, k4, hξ0.trans k5⟩

/-- **A solution whose fractions `a i` stay away from `0` stays in a compact part of the region.** -/
theorem Clock.exists_compact (hfit : K.Fits P e) (hξ0 : 0 < ξ) (hξ : ∀ i, ξ < e.x i) {v : ℝ → Ext ι}
    (hv : Solves (K.field P e) v) (h0 : (v 0).2 = (1, 1)) (hadm : ∀ t, 0 ≤ t → (v t).1 ∈ admissible ι)
    (hdom : (v 0).1 ∈ P.domain) (hx : ∀ t, 0 ≤ t → ∀ i, ξ ≤ (v t).1.x i)
    (hx₀ : ∀ i, P.x₀ i < K.ρ i * e.x i → ∃ b < K.ρ i, ∀ t, 0 ≤ t → (v t).1.x i ≤ b * e.x i)
    {η : ι → ℝ} (hη : ∀ i, 0 < η i) (ha : ∀ t, 0 ≤ t → ∀ i, η i ≤ (v t).1.a i) :
    ∃ B ⊆ K.region P e ξ, IsCompact B ∧ ∀ t, 0 ≤ t → v t ∈ B := by
  have key : ∀ i, ∃ m > 0, ∃ b < K.ρ i, ∀ t, 0 ≤ t → m ≤ (v t).1.y i ∧ m ≤ P.δ i * (v t).1.z i + P.μ i ∧
      (v t).1.x i ≤ b * e.x i ∧ ξ ≤ (v t).2.1 i ∧ (v t).2.1 i ≤ b ∧ ξ ≤ (v t).2.2 i ∧ (v t).2.2 i ≤ b ∧
      ξ ≤ K.mean i ((v t).2.1 i) ((v t).2.2 i) := fun i => by
    have hX := (hP.endemic_mem_domain he i).1
    have hX1 : e.x i ≤ 1 := by
      have := e.sum_eq_one i
      linarith [(he.1 i).2.1, (he.1 i).2.2.1, (he.1 i).2.2.2]
    have hα := hP.α_pos i
    have hg := hP.γμ_pos i
    have hδ := hP.δ_nonneg i
    have hδμ := hP.δμ_pos i
    have hμ := hP.μ_nonneg i
    have hγ := hP.γ_nonneg i
    -- the second stage
    obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m > 0, m < (v 0).1.y i ∧ (P.γ i + P.μ i) * m ≤ P.α i * η i := by
      have h1 : 0 < P.α i * η i / (P.γ i + P.μ i) := div_pos (mul_pos hα (hη i)) hg
      refine ⟨min ((v 0).1.y i / 2) (P.α i * η i / (P.γ i + P.μ i)),
        lt_min (half_pos (hdom i).2.2.1) h1, (min_le_left _ _).trans_lt (half_lt_self (hdom i).2.2.1), ?_⟩
      rw [← le_div_iff₀' hg]
      exact min_le_right _ _
    have hy : ∀ t, 0 ≤ t → m < (v t).1.y i := fun t ht => by
      refine sub_pos.1 (VaccinatedStages.pos_of_deriv_ge (c := P.γ i + P.μ i)
        (fun t ht => (Latency.State.hasDerivWithinAt_y (Clock.hasDeriv_state hv ht) i).sub_const m)
        (fun t ht => ?_) (sub_pos.2 hm1) ht)
      have h1 := mul_le_mul_of_nonneg_left (ha t ht i) hα.le
      change _ ≤ P.α i * (v t).1.a i - (P.γ i + P.μ i) * (v t).1.y i
      linarith
    -- the immune
    have hk : 0 < P.δ i * (P.γ i * m) + (P.δ i + P.μ i) * P.μ i := by
      rcases hμ.eq_or_lt with h | h
      · have h1 : 0 < P.γ i := by linarith
        have h2 : 0 < P.δ i := by linarith
        rw [← h, mul_zero, add_zero]; positivity
      · positivity
    obtain ⟨n, hn0, hn1, hn2⟩ : ∃ n > 0, n < P.δ i * (v 0).1.z i + P.μ i ∧
        (P.δ i + P.μ i) * n ≤ P.δ i * (P.γ i * m) + (P.δ i + P.μ i) * P.μ i := by
      have hA := hδμ
      have h1 := div_pos hk hA
      have h2 := (hdom i).2.2.2
      refine ⟨min ((P.δ i * (v 0).1.z i + P.μ i) / 2) _, lt_min (half_pos h2) h1,
        (min_le_left _ _).trans_lt (half_lt_self h2), ?_⟩
      rw [← le_div_iff₀' hA]
      exact min_le_right _ _
    have hz : ∀ t, 0 ≤ t → n < P.δ i * (v t).1.z i + P.μ i := fun t ht => by
      refine sub_pos.1 (VaccinatedStages.pos_of_deriv_ge (c := P.δ i + P.μ i)
        (fun t ht => (((Latency.State.hasDerivWithinAt_z (Clock.hasDeriv_state hv ht) i).const_mul
          (P.δ i)).add_const (P.μ i)).sub_const n) (fun t ht => ?_) (sub_pos.2 hn1) ht)
      have h1 := mul_le_mul_of_nonneg_left (hy t ht).le hγ
      have h2 := mul_nonneg (hP.κ_nonneg i) (hadm t ht i).2.1
      have h3 := mul_nonneg (hP.ν_nonneg i) (hadm t ht i).1
      change _ ≤ P.δ i * (P.κ i * (v t).1.a i + P.γ i * (v t).1.y i + P.ν i * (v t).1.x i
        - (P.δ i + P.μ i) * (v t).1.z i)
      have h4 := mul_le_mul_of_nonneg_left (by linarith : P.γ i * m ≤ P.κ i * (v t).1.a i
        + P.γ i * (v t).1.y i + P.ν i * (v t).1.x i) hδ
      linarith
    -- the susceptible
    obtain ⟨b, hb1, hbρ, hb⟩ : ∃ b, 1 < b ∧ b < K.ρ i ∧ ∀ t, 0 ≤ t → (v t).1.x i ≤ b * e.x i := by
      have hmid : 1 < (1 + K.ρ i) / 2 ∧ (1 + K.ρ i) / 2 < K.ρ i := by
        have := hK.ρ_gt i
        constructor <;> linarith
      obtain ⟨b, hb, hbx⟩ : ∃ b < K.ρ i, ∀ t, 0 ≤ t → (v t).1.x i ≤ b * e.x i := by
        rcases hfit i with h | ⟨-, h⟩
        · exact hx₀ i h
        · refine ⟨(1 - η i) / e.x i, ?_, fun t ht => ?_⟩
          · rw [div_lt_iff₀ hX]; linarith [hη i]
          · rw [div_mul_cancel₀ _ hX.ne']
            linarith [(v t).1.sum_eq_one i, ha t ht i, (hadm t ht i).2.2.1, (hadm t ht i).2.2.2]
      refine ⟨max b ((1 + K.ρ i) / 2), lt_max_of_lt_right hmid.1, max_lt hb hmid.2, fun t ht =>
        (hbx t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)⟩
    have h1 : (v 0).2.1 i = 1 := congrFun (congrArg Prod.fst h0) i
    have h2 : (v 0).2.2 i = 1 := congrFun (congrArg Prod.snd h0) i
    have hl : ξ < 1 := (hξ i).trans_le hX1
    refine ⟨min m n, lt_min hm0 hn0, b, hbρ, fun t ht => ?_⟩
    obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5⟩ := Clock.bounds hK hv hl hb1
      (fun t ht => ⟨(le_div_iff₀ hX).2 ((mul_le_of_le_one_right hξ0.le hX1).trans (hx t ht i)),
        (div_le_iff₀ hX).2 (hb t ht)⟩) (by rw [h1]; exact ⟨hl, hb1⟩)
      (by rw [h2]; exact ⟨hl, hb1⟩) (by rw [h1, h2, Clock.mean_one hK]; exact hl) ht
    exact ⟨(min_le_left _ _).trans (hy t ht).le, (min_le_right _ _).trans (hz t ht).le, hb t ht,
      k1.le, k2.le, k3.le, k4.le, k5.le⟩
  choose m hm b hb hmb using key
  have hc₁ : ∀ i, Continuous fun q : Ext ι => q.2.1 i := fun i => by fun_prop
  have hc₂ : ∀ i, Continuous fun q : Ext ι => q.2.2 i := fun i => by fun_prop
  refine ⟨(admissible ι ×ˢ (Icc 0 K.ρ ×ˢ Icc 0 K.ρ)) ∩ ⋂ i, ({q | ξ ≤ q.1.x i} ∩ ({q | η i ≤ q.1.a i}
      ∩ ({q | m i ≤ q.1.y i} ∩ ({q | m i ≤ P.δ i * q.1.z i + P.μ i} ∩ ({q | q.1.x i ≤ b i * e.x i}
      ∩ ({q | ξ ≤ q.2.1 i} ∩ ({q | q.2.1 i ≤ b i} ∩ ({q | ξ ≤ q.2.2 i} ∩ ({q | q.2.2 i ≤ b i}
      ∩ {q | ξ ≤ K.mean i (q.2.1 i) (q.2.2 i)}))))))))), ?_, ?_, ?_⟩
  · rintro q ⟨-, hq⟩
    rw [mem_iInter] at hq
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := hq i
      exact ⟨hξ0.trans_le h1, (hη i).trans_le h2, (hm i).trans_le h3, (hm i).trans_le h4⟩
    · obtain ⟨h1, -, -, -, h5, h6, h7, h8, h9, h10⟩ := hq i
      exact ⟨h1, h5.trans (mul_le_mul_of_nonneg_right (hb i).le (hP.endemic_mem_domain he i).1.le),
        hξ0.trans_le h6, h7.trans_lt (hb i), hξ0.trans_le h8, h9.trans_lt (hb i), hξ0.trans_le h10⟩
  · refine (Latency.isCompact_admissible.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_iInter fun i => ?_)
    have hx := Clock.continuous_x (ι := ι) i
    have ha := (Latency.State.continuous_a (ι := ι) i).comp (continuous_fst (Y := (ι → ℝ) × (ι → ℝ)))
    have hy := (Latency.State.continuous_y (ι := ι) i).comp (continuous_fst (Y := (ι → ℝ) × (ι → ℝ)))
    have hz := (Latency.State.continuous_z (ι := ι) i).comp (continuous_fst (Y := (ι → ℝ) × (ι → ℝ)))
    exact (isClosed_le continuous_const hx).inter ((isClosed_le continuous_const ha).inter
      ((isClosed_le continuous_const hy).inter ((isClosed_le continuous_const
        ((continuous_const.mul hz).add continuous_const)).inter ((isClosed_le hx continuous_const).inter
      ((isClosed_le continuous_const (hc₁ i)).inter ((isClosed_le (hc₁ i) continuous_const).inter
      ((isClosed_le continuous_const (hc₂ i)).inter ((isClosed_le (hc₂ i) continuous_const).inter
      (isClosed_le continuous_const (K.continuous_mean i))))))))))
  · intro t ht
    refine ⟨⟨hadm t ht, ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_⟩, mem_iInter.2 fun i => ?_⟩
    all_goals obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hmb i t ht
    · exact hξ0.le.trans k4
    · exact k5.trans (hb i).le
    · exact hξ0.le.trans k6
    · exact k7.trans (hb i).le
    · exact ⟨hx t ht i, ha t ht i, k1, k2, k3, k4, k5, k6, k7, k8⟩

end Along

/-- **One function per city is enough.** -/
theorem globallyStable_of_cert (hP : P.Basic) (he : P.IsEndemic e) {c : ι → ℝ} (hc0 : ∀ i, 0 < c i)
    (hc : ∀ i, ∑ j, c i * (e.x i * (P.WA i j * e.a j + P.WI i j * e.y j))
      = ∑ j, c j * (e.x j * (P.WA j i * e.a i + P.WI j i * e.y i))) (hK : K.Valid) (hfit : K.Fits P e)
    (h : ∀ ξ > 0, ∀ i, ∃ E D, Cert K P c e ξ i E D) : P.GloballyStable e := by
  have : Nonempty ι := ⟨he.2.1.choose⟩
  have hd := hP.endemic_mem_domain he
  obtain ⟨ξ₁, hξ₁, hlow⟩ := hP.exists_x_lower
  -- a number below all `x* i`
  obtain ⟨X, hX0, hX⟩ : ∃ X > 0, ∀ i, X ≤ e.x i := by
    obtain ⟨j, hj⟩ := Finite.exists_min fun i => e.x i
    exact ⟨e.x j, (hd j).1, hj⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, P.δ i + P.μ i + P.ν i + ∑ j, (P.WA i j + P.WI i j) ≤ M := by
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => P.δ i + P.μ i + P.ν i + ∑ j, (P.WA i j + P.WI i j)
    exact ⟨_, hj⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = min ξ₁ (X / 2 * Real.exp (-|M|)) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by rw [hξ]; exact lt_min hξ₁ (by positivity)
  have hξX : ξ < X := by
    refine (hξ ▸ min_le_right _ _ : ξ ≤ _).trans_lt ?_
    have : Real.exp (-|M|) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    nlinarith
  have hξe : ∀ i, ξ < e.x i := fun i => hξX.trans_le (hX i)
  choose E D hE using h ξ hξ0
  have hneg := fun q hq => totalDot_neg hE hc (q := q) hq
  have hmin : ∀ q ∈ K.region P e ξ, q ≠ Clock.rest e → total P c e E (Clock.rest e) < total P c e E q :=
    fun q hq hne => by rw [total_self hP he hE]; exact total_pos hP he hc0 hE hq hne
  have hanti : ∀ v : ℝ → Ext ι, Solves (K.field P e) v → (∀ t, 0 ≤ t → v t ∈ K.region P e ξ) →
      AntitoneOn (fun t => total P c e E (v t)) (Ici 0) := fun v hv hreg =>
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun τ hτ => (hasDerivWithinAt_total hP he hE hv hτ (hreg τ hτ)).continuousWithinAt)
      (fun τ hτ => (hasDerivWithinAt_total hP he hE hv (interior_subset hτ)
        (hreg τ (interior_subset hτ))).mono interior_subset)
      fun τ hτ => (hneg _ (hreg τ (interior_subset hτ))).1
  -- convergence
  have hconv : ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι →
      u 0 ∈ P.toParams.infected → Tendsto u atTop (𝓝 e) := by
    intro u hu h0 h1
    have hbx : ∀ i, ∃ b, (P.x₀ i < K.ρ i * e.x i → b < K.ρ i) ∧
        ∀ᶠ t in atTop, P.x₀ i < K.ρ i * e.x i → (u t).x i < b * e.x i := fun i => by
      have hXi := (hd i).1
      by_cases hc : P.x₀ i < K.ρ i * e.x i
      · obtain ⟨β, h2, h3⟩ := exists_between hc
        refine ⟨β / e.x i, fun _ => (div_lt_iff₀ hXi).2 h3, ?_⟩
        filter_upwards [hP.eventually_x_lt hu h0 h2] with t ht _
        rwa [div_mul_cancel₀ _ hXi.ne']
      · exact ⟨0, fun h => absurd h hc, Eventually.of_forall fun t h => absurd h hc⟩
    choose b hb hbt using hbx
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_all.2 hbt).and (eventually_ge_atTop (1 : ℝ)))
    have hT1 : 1 ≤ T := (hT T le_rfl).2
    have hT0 : 0 < T := one_pos.trans_le hT1
    have hu' := solves_translate hu hT0.le
    obtain ⟨v, hv, hvu, hv0⟩ := Clock.exists_solution K P e hu'
    have hadm : ∀ t, 0 ≤ t → (v t).1 ∈ admissible ι := fun t ht => by
      rw [hvu]; exact hP.stays_admissible hu h0 (by linarith)
    have hdom : ∀ t, 0 ≤ t → (v t).1 ∈ P.domain := fun t ht => by
      rw [hvu]; exact hP.domain_of_infected hu h0 h1 (by linarith)
    have hx : ∀ t, 0 ≤ t → ∀ i, ξ ≤ (v t).1.x i := fun t ht i => by
      rw [hvu]
      exact (hξ ▸ min_le_left _ _ : ξ ≤ ξ₁).trans (hlow u hu h0 _ (by linarith) i)
    have hx₀ : ∀ i, P.x₀ i < K.ρ i * e.x i → ∀ t, 0 ≤ t → (v t).1.x i ≤ b i * e.x i :=
      fun i hi t ht => by rw [hvu]; exact ((hT (T + t) (by linarith)).1 i hi).le
    have hx₁ : ∀ t, 0 ≤ t → ∀ i, (v t).1.x i ≤ K.ρ i * e.x i := fun t ht i => by
      rcases hfit i with h | ⟨-, h⟩
      · exact (hx₀ i h t ht).trans (mul_le_mul_of_nonneg_right (hb i h).le (hd i).1.le)
      · have := (v t).1.sum_eq_one i
        linarith [(hadm t ht i).2.1, (hadm t ht i).2.2.1, (hadm t ht i).2.2.2]
    have hreg := fun t ht => Clock.stays hP he hK hξ0 hξe hv hv0 hdom
      (fun t ht i => ⟨hx t ht i, hx₁ t ht i⟩) (t := t) ht
    -- the first stage does not vanish
    have ha : ∀ i, ∃ η > 0, ∀ t, 0 ≤ t → η ≤ (v t).1.a i := fun i => by
      have hA := (hd i).2.1
      refine ⟨e.a i * Real.exp (-(total P c e E (v 0) / c i / e.a i + 1)), by positivity, fun t ht => ?_⟩
      refine goh_lower hA (hdom t ht i).2.1 ((le_div_iff₀' (hc0 i)).2 ?_)
      have k1 := (goh_parts hP he hc0 (hdom t ht) i).2.2.2
      have k2 := (hE i).nonneg _ (hreg t ht)
      have k3 := (part_le_total hP he hc0 hE (hreg t ht) i).2
      have k4 := hanti v hv hreg self_mem_Ici ht ht
      simp only at k4
      linarith
    choose η hη haη using ha
    obtain ⟨B, hBr, hBc, hvB⟩ := Clock.exists_compact hP he hK hfit hξ0 hξe hv hv0 hadm
      (hdom 0 le_rfl) hx (fun i hi => ⟨b i, hb i hi, hx₀ i hi⟩) hη fun t ht i => haη i t ht
    have hlim : Tendsto v atTop (𝓝 (Clock.rest e)) :=
      tendsto_of_strictLyapunov (t₀ := 0) ((continuousOn_total hP he hE).mono hBr)
        ((continuousOn_totalDot hE).mono hBr) (fun q hq => hmin q (hBr hq))
        (fun _ => ⟨B, Subset.rfl, hBc, fun q hq _ => hq⟩) (fun q hq => (hneg q (hBr hq)).1)
        (fun q hq => (hneg q (hBr hq)).2) hvB
        fun t ht => hasDerivWithinAt_total hP he hE hv ht (hreg t ht)
    have h2 : Tendsto (fun t => (v (t - T)).1) atTop (𝓝 e) :=
      (continuous_fst.tendsto _).comp (hlim.comp (tendsto_atTop_add_const_right _ (-T) tendsto_id))
    refine h2.congr fun t => ?_
    rw [hvu]
    congr 1
    ring
  refine ⟨fun e' he' => tendsto_nhds_unique tendsto_const_nhds
    (hconv _ (solves_const he'.2.2) he'.1 he'.2.1), fun ε hε => ?_, hconv⟩
  -- stability
  have hG := Clock.region_mem_nhds (P := P) hK hd hξe
  obtain ⟨η, hη, hstab⟩ := stable_of_antitone hG (continuousOn_total hP he hE) hmin hε
  have hN : P.domain ∩ ⋂ i, ({s | X / 2 < s.x i} ∩ {s | s.x i < K.ρ i * e.x i}) ∈ 𝓝 e :=
    (P.isOpen_domain.inter (isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (Latency.State.continuous_x i)).inter
      (isOpen_lt (Latency.State.continuous_x i) continuous_const))).mem_nhds
      ⟨hd, mem_iInter.2 fun i => ⟨(half_lt_self hX0).trans_le (hX i),
        lt_mul_of_one_lt_left (hd i).1 (hK.ρ_gt i)⟩⟩
  obtain ⟨η', hη', hball⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨min η η', lt_min hη hη', fun u hu h0 hdist t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hball (hdist.trans_le (min_le_right _ _))
  rw [mem_iInter] at h2
  have hI : u 0 ∈ P.toParams.infected := ⟨Classical.arbitrary ι, Or.inl (h1 _).2.1.ne'⟩
  obtain ⟨v, hv, hvu, hv0⟩ := Clock.exists_solution K P e hu
  have hdom : ∀ t, 0 ≤ t → (v t).1 ∈ P.domain := fun t ht => by
    rw [hvu]
    rcases ht.eq_or_lt with rfl | ht
    · exact h1
    · exact hP.domain_of_infected hu h0 hI ht
  have hx : ∀ t, 0 ≤ t → ∀ i, ξ ≤ (v t).1.x i ∧ (v t).1.x i ≤ K.ρ i * e.x i := fun t ht i => by
    rw [hvu]
    constructor
    · rcases le_total 1 t with h | h
      · exact (hξ ▸ min_le_left _ _ : ξ ≤ ξ₁).trans (hlow u hu h0 _ h i)
      · refine (hξ ▸ min_le_right _ _ : ξ ≤ _).trans (le_trans ?_ (hP.x_ge_exp hu h0 i ht))
        refine mul_le_mul (h2 i).1.le (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
          ((half_pos hX0).trans (h2 i).1).le
        have k1 := mul_le_mul_of_nonneg_right ((hM i).trans (le_abs_self M)) ht
        have k2 := mul_le_mul_of_nonneg_left h (abs_nonneg M)
        linarith
    · rcases hfit i with h | ⟨-, h⟩
      · exact (hP.x_lt_of_lt hu h0 h.le (h2 i).2 ht).le
      · have hs := hP.stays_admissible hu h0 ht
        linarith [(u t).sum_eq_one i, (hs i).2.1, (hs i).2.2.1, (hs i).2.2.2]
  have hreg := fun t ht => Clock.stays hP he hK hξ0 hξe hv hv0 hdom hx (t := t) ht
  have hdist' : dist (v 0) (Clock.rest e) < η := by
    have k1 : v 0 = (u 0, 1, 1) := Prod.ext (hvu 0) hv0
    rw [k1, Clock.rest, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hdist.trans_le (min_le_left _ _)
  have h3 := hstab v hv.continuousOn (hanti v hv hreg) hdist' t ht
  rw [← hvu t]
  exact (le_max_left _ _).trans_lt (Prod.dist_eq (x := v t) (y := Clock.rest e) ▸ h3)

end SIRS.VaccinatedNetwork
