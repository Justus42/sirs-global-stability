module

public import SIRS.FatalNetwork.NetStable
public import SIRS.FatalNetwork.NetPersistence

@[expose] public section

/-!
# Convergence to the equilibrium with infection

* `Valid.tendsto_of_tight`: a solution on which every city has `x = X` (and `z = Z` in a closed city) or `a = A` at all
  times converges to the equilibrium.
* `Valid.eventually_base`: from some time on every city lies in its region.
* `Valid.exists_a_lower`: the function of the network keeps all `a i` away from `0`.
* `Valid.tendsto_endemic`: every solution with infection converges to the equilibrium, if every city is good.
-/

open Set Filter Topology Real

namespace SIRS.FatalNetwork

/-- `m` ends up above every number below `l`, for `m' = g - c * m` with `g ≥ c * l` from some time on. -/
theorem eventually_ge_of_input {m g : ℝ → ℝ} {c l l' : ℝ} (hc : 0 < c) (hl : l' < l) (hg : ∀ᶠ t in atTop, c * l ≤ g t)
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt m (g t - c * m t) (Ici 0) t) : ∀ᶠ t in atTop, l' < m t := by
  have h1 := eventually_le_of_filter (f := fun t => -m t) (g := fun t => -g t) (b := -l) (b' := -l') hc
    (fun t ht => (h t ht).continuousWithinAt.neg) (hg.mono fun t ht => by linarith) (by linarith)
    fun t ht => (LDini.of_deriv (left_deriv (h t ht.le).neg ht)).mono (by linarith)
  exact h1.mono fun t ht => by linarith

/-- The derivative of a constant function on `[0, ∞)`. -/
theorem deriv_zero_of_const {f : ℝ → ℝ} {f' b t : ℝ} (ht : 0 ≤ t) (h : HasDerivWithinAt f f' (Ici 0) t)
    (hf : ∀ t, 0 ≤ t → f t = b) : f' = 0 :=
  (uniqueDiffOn_Ici 0 t ht).eq_deriv _ h
    ((hasDerivWithinAt_const t (Ici 0) b).congr (fun s hs => hf s hs) (hf t ht))

/-- Bounds for the additional variables. -/
theorem clock_bounds {f T₁ T₂ : ℝ → ℝ} {p₁ p₂ l r : ℝ} (hp : 0 < p₁) (hpp : p₁ < p₂) (hl : l ≤ 1) (hr : 1 ≤ r)
    (hf : ∀ t, 0 ≤ t → l ≤ f t ∧ f t ≤ r) (h₁ : ∀ t, 0 ≤ t → HasDerivWithinAt T₁ (p₁ * (f t - T₁ t)) (Ici 0) t)
    (h₂ : ∀ t, 0 ≤ t → HasDerivWithinAt T₂ (p₂ * (f t - T₂ t)) (Ici 0) t) (h10 : T₁ 0 = 1) (h20 : T₂ 0 = 1) {t : ℝ}
    (ht : 0 ≤ t) : (l ≤ T₁ t ∧ T₁ t ≤ r) ∧ (l ≤ T₂ t ∧ T₂ t ≤ r) ∧ l ≤ (p₂ * T₁ t - p₁ * T₂ t) / (p₂ - p₁) := by
  have key : ∀ {T : ℝ → ℝ} {p : ℝ} {g : ℝ → ℝ}, 0 < p → T 0 = 1 → (∀ t, 0 ≤ t → l ≤ g t) →
      (∀ t, 0 ≤ t → HasDerivWithinAt T (p * (g t - T t)) (Ici 0) t) → ∀ t, 0 ≤ t → l ≤ T t := by
    intro T p g hp h0 hg h t ht
    have h1 := le_of_filter (f := fun t => -T t) (g := fun t => -(p * g t)) (b := -l) hp ht
      (fun s hs => ((h s hs.1).continuousWithinAt.mono Icc_subset_Ici_self).neg) (by linarith)
      (fun s hs _ => by linarith [mul_le_mul_of_nonneg_left (hg s hs.le) hp.le])
      fun s hs _ => (LDini.of_deriv (left_deriv (h s hs.le).neg hs)).mono (by linarith)
    linarith
  have key' : ∀ {T : ℝ → ℝ} {p : ℝ}, 0 < p → T 0 = 1 →
      (∀ t, 0 ≤ t → HasDerivWithinAt T (p * (f t - T t)) (Ici 0) t) → T t ≤ r := by
    intro T p hp h0 h
    exact le_of_filter (f := T) (g := fun t => p * f t) (b := r) hp ht
      (fun s hs => (h s hs.1).continuousWithinAt.mono Icc_subset_Ici_self) (by linarith)
      (fun s hs _ => mul_le_mul_of_nonneg_left (hf s hs.le).2 hp.le)
      fun s hs _ => (LDini.of_deriv (left_deriv (h s hs.le) hs)).mono (by linarith)
  have hp₂ := hp.trans hpp
  have hd : 0 < p₂ - p₁ := sub_pos.2 hpp
  have h2 := key hp₂ h20 (fun t ht => (hf t ht).1) h₂
  refine ⟨⟨key hp h10 (fun t ht => (hf t ht).1) h₁ t ht, key' hp h10 h₁⟩, ⟨h2 t ht, key' hp₂ h20 h₂⟩, ?_⟩
  refine key (T := fun t => (p₂ * T₁ t - p₁ * T₂ t) / (p₂ - p₁)) (g := T₂) hp ?_ h2 (fun t ht => ?_) t ht
  · simp only [h10, h20, mul_one]; exact div_self hd.ne'
  · refine ((((h₁ t ht).const_mul p₂).sub ((h₂ t ht).const_mul p₁)).div_const _).congr_deriv ?_
    field_simp; ring

namespace Net

variable {ι : Type*} [Fintype ι] {N : Net ι}

/-- What the region demands of the numbers of city `i`, without the additional variables and the zone. -/
def Base (N : Net ι) (e : State ι) (ρ : ι → ℝ) (ξ : ℝ) (s : State ι) (i : ι) : Prop :=
  ξ ≤ s.x i ∧ s.x i ≤ ρ i * e.x i ∧ 0 < s.a i ∧ 0 < s.y i ∧ (N.δ i ≠ 0 →
    (N.cityAt e i).ImmuneOk (Ext.pt (s, fun _ => 1, fun _ => 1) i) ∧ (¬(N.cityAt e i).NoDeaths → size s i ≤ 1))

namespace Valid

variable (hN : N.Valid)

include hN

variable {e : State ι} (he : N.IsEndemic e)

include he

/-! ### Solutions on which equality holds -/

theorem tendsto_of_tight {v : ℝ → State ι} (hv : Solves N.field v) (h0 : v 0 ∈ N.adm)
    (h : ∀ i, (∀ t, 0 ≤ t → (v t).x i = e.x i ∧ (N.μ i = 0 → (v t).z i = e.z i)) ∨ ∀ t, 0 ≤ t → (v t).a i = e.a i) :
    Tendsto v atTop (𝓝 e) := by
  refine State.tendsto_iff.2 fun i => ?_
  obtain ⟨eqX, eqA, eqY, eqZ⟩ := field_eq_zero_iff.1 he.eq i
  have hr := hN.r_pos i
  have hg := hN.g_pos i
  have hee := hN.e_pos i
  have dx := fun t ht => State.deriv_x (hv t ht) i
  have da := fun t ht => State.deriv_a (hv t ht) i
  have dy := fun t ht => State.deriv_y (hv t ht) i
  have dz := fun t ht => State.deriv_z (hv t ht) i
  -- the second stage follows the first
  have hy : Tendsto (fun t => (v t).a i) atTop (𝓝 (e.a i)) → Tendsto (fun t => (v t).y i) atTop (𝓝 (e.y i)) := fun ha =>
    tendsto_of_input (g := fun t => N.α i * (v t).a i) hg (by rw [← eqY]; exact ha.const_mul _) dy
  have cst : ∀ {f : ℝ → ℝ} {b : ℝ}, (∀ t, 0 ≤ t → f t = b) → Tendsto f atTop (𝓝 b) := fun hf =>
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 0] with t ht using (hf t ht).symm)
  have size_eq : N.μ i = 0 → ∀ t, 0 ≤ t → (v t).x i + (v t).a i + (v t).y i + (v t).z i = 1 := fun hμ t ht =>
    ((hN.stays hv h0 ht) i).2.2.2.2 hμ
  have size_eq' : N.μ i = 0 → e.x i + e.a i + e.y i + e.z i = 1 := fun hμ => (he.mem i).2.2.2.2 hμ
  have back : ∀ {f : ℝ → ℝ} {b : ℝ}, Tendsto (fun t => f t - b) atTop (𝓝 0) → Tendsto f atTop (𝓝 b) := fun {f b} hf => by
    simpa using hf.add_const b
  rcases h i with h | h
  · -- `x = X`
    have hx := cst fun t ht => (h t ht).1
    have hj : ∀ t, 0 ≤ t → (v t).x i * N.force (v t) i = e.x i * N.force e i + N.δ i * ((v t).z i - e.z i) :=
      fun t ht => by
        have h1 := deriv_zero_of_const ht (dx t ht) fun t ht => (h t ht).1
        rw [field_x, (h t ht).1] at h1
        rw [(h t ht).1]
        linarith
    rcases (hN.μ_nonneg i).eq_or_lt with hμ | hμ
    · have hz := fun t ht => (h t ht).2 hμ.symm
      have ha : Tendsto (fun t => (v t).a i) atTop (𝓝 (e.a i)) :=
        tendsto_of_input (g := fun _ => e.x i * N.force e i) hr (by rw [eqA]; exact tendsto_const_nhds)
          fun t ht => (da t ht).congr_deriv (by rw [field_a, hj t ht, hz t ht]; ring)
      exact ⟨hx, ha, hy ha, cst hz⟩
    · have key : Tendsto (fun t => |(v t).a i - e.a i| + |(v t).y i - e.y i| + |(v t).z i - e.z i|) atTop (𝓝 0) := by
        refine tendsto_of_filter (g := fun _ => 0) hμ (fun t ht => (((da t ht).continuousWithinAt.sub_const _).abs.add
          ((dy t ht).continuousWithinAt.sub_const _).abs).add ((dz t ht).continuousWithinAt.sub_const _).abs)
          (fun _ _ => by positivity) tendsto_const_nhds fun t ht => ?_
        have k1 := LDini.abs_input (m := fun t => (v t).a i - e.a i) (c := N.r i) (g := N.δ i * ((v t).z i - e.z i))
          ((left_deriv ((da t ht.le).sub_const _) ht).congr_deriv (by
            rw [field_a, hj t ht.le]; linear_combination eqA))
        have k2 := LDini.abs_input (m := fun t => (v t).y i - e.y i) (c := N.g i) (g := N.α i * ((v t).a i - e.a i))
          ((left_deriv ((dy t ht.le).sub_const _) ht).congr_deriv (by rw [field_y]; linear_combination eqY))
        have k3 := LDini.abs_input (m := fun t => (v t).z i - e.z i) (c := N.e i)
          (g := N.κ i * ((v t).a i - e.a i) + N.γ i * ((v t).y i - e.y i))
          ((left_deriv ((dz t ht.le).sub_const _) ht).congr_deriv (by
            rw [field_z, (h t ht.le).1]; linear_combination eqZ))
        refine ((k1.add k2).add k3).mono ?_
        have k4 := abs_add_le (N.κ i * ((v t).a i - e.a i)) (N.γ i * ((v t).y i - e.y i))
        rw [abs_mul, abs_mul, abs_of_nonneg (hN.κ_nonneg i), abs_of_nonneg (hN.γ_nonneg i)] at k4
        rw [abs_mul (N.δ i), abs_mul (N.α i), abs_of_nonneg (hN.δ_nonneg i), abs_of_pos (hN.α_pos i)]
        have k5 := mul_nonneg (hN.dA_nonneg i) (abs_nonneg ((v t).a i - e.a i))
        have k6 := mul_nonneg (hN.dY_nonneg i) (abs_nonneg ((v t).y i - e.y i))
        have k7 := mul_nonneg (hN.dZ_nonneg i) (abs_nonneg ((v t).z i - e.z i))
        simp only [r, g, Net.e]
        linarith
      have sq : ∀ {f : ℝ → ℝ}, (∀ t, |f t| ≤ |(v t).a i - e.a i| + |(v t).y i - e.y i| + |(v t).z i - e.z i|) →
          Tendsto f atTop (𝓝 0) := fun hf => squeeze_zero_norm hf key
      have n1 := fun t => abs_nonneg ((v t).a i - e.a i)
      have n2 := fun t => abs_nonneg ((v t).y i - e.y i)
      have n3 := fun t => abs_nonneg ((v t).z i - e.z i)
      exact ⟨hx, back (sq fun t => by linarith [n2 t, n3 t]), back (sq fun t => by linarith [n1 t, n3 t]),
        back (sq fun t => by linarith [n1 t, n2 t])⟩
  · -- `a = A`
    have ha := cst h
    have hy := hy ha
    have hj : ∀ t, 0 ≤ t → (v t).x i * N.force (v t) i = e.x i * N.force e i := fun t ht => by
      have h1 := deriv_zero_of_const ht (da t ht) h
      rw [field_a, h t ht] at h1
      linarith
    have hy0 : Tendsto (fun t => (v t).y i - e.y i) atTop (𝓝 0) := by simpa using hy.sub_const (e.y i)
    rcases (hN.μ_nonneg i).eq_or_lt with hμ | hμ
    · have hδ : 0 < N.δ i + N.ν i := by have := hN.δμ_pos i; have := hN.ν_nonneg i; linarith
      have hx : Tendsto (fun t => (v t).x i) atTop (𝓝 (e.x i)) := back <|
        tendsto_zero_of_filter (g := fun t => -N.δ i * ((v t).y i - e.y i)) hδ (by simpa using hy0.const_mul (-N.δ i))
          fun t ht => ((dx t ht).sub_const _).congr_deriv (by
            have h1 := size_eq hμ.symm t ht
            have h2 := size_eq' hμ.symm
            rw [h t ht] at h1
            rw [field_x, hj t ht, ← hμ]
            rw [← hμ] at eqX
            linear_combination eqX + N.δ i * h1 - N.δ i * h2)
      refine ⟨hx, ha, hy, ?_⟩
      have h1 := ((hx.const_sub 1).sub ha).sub hy
      rw [show 1 - e.x i - e.a i - e.y i = e.z i by linarith [size_eq' hμ.symm]] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      linarith [size_eq hμ.symm t ht]
    · obtain ⟨h1, h2⟩ := tendsto_pair (X := fun t => (v t).x i - e.x i) (Z := fun t => (v t).z i - e.z i)
        (g := fun _ => 0) (h := fun t => N.γ i * ((v t).y i - e.y i)) hμ (hN.ν_nonneg i) (hN.δ_nonneg i) (hN.dZ_nonneg i)
        (fun t ht => ((dx t ht).sub_const _).congr_deriv (by rw [field_x, hj t ht]; linear_combination eqX))
        (fun t ht => ((dz t ht).sub_const _).congr_deriv (by
          rw [field_z, h t ht]; simp only [Net.e] at *; linear_combination eqZ))
        tendsto_const_nhds (by simpa using hy0.const_mul (N.γ i))
      exact ⟨back h1, ha, hy, back h2⟩

variable {p₁ p₂ ρ : ι → ℝ} {D E : ι → Set City.Pt} (hc : N.Choice e p₁ p₂ ρ D E)

include hc

/-! ### Entering the region -/

variable {u : ℝ → State ι} (hu : Solves N.field u) (h0 : u 0 ∈ N.adm)

include hu h0

omit he in
/-- The bound for `x i`. -/
theorem eventually_x_bound (i : ι) :
    (∃ b < ρ i * e.x i, ∀ᶠ t in atTop, (u t).x i ≤ b) ∨ (N.μ i = 0 ∧ 1 ≤ ρ i * e.x i) := by
  rcases (hc.clock i).bound with h | ⟨h, h1⟩ | h
  · replace h : 1 < ρ i * e.x i := h
    left
    obtain ⟨b, hb1, hb2⟩ := exists_between h
    refine ⟨b, hb2, ?_⟩
    filter_upwards [hN.eventually_size_lt hu h0 i (show 1 < 1 + (b - 1) / 2 by linarith),
      hN.eventually_z_gt hu h0 i (show 0 < (b - 1) / 2 by linarith), eventually_ge_atTop 0] with t h1 h2 ht
    have hs := hN.stays hu h0 ht i
    unfold size at h1
    linarith [hs.2.1, hs.2.2.1]
  · replace h1 : (N.μ i + N.δ i) / (N.μ i + N.δ i + N.ν i) < ρ i * e.x i := h1
    have hZ : N.dZ i = 0 := h.2.2
    have hx : N.x₀ i = (N.μ i + N.δ i) / (N.μ i + N.δ i + N.ν i) := by
      unfold x₀
      split_ifs with hμ
      · rw [hμ, zero_add]
      · have := hN.δμ_pos i
        have := hN.ν_nonneg i
        have h2 : N.μ i + N.δ i + N.ν i ≠ 0 := by linarith
        have h3 : 0 < N.μ i := (hN.μ_nonneg i).lt_of_ne' hμ
        rw [div_eq_div_iff _ h2]
        · simp only [Net.e, hZ]; ring
        · simp only [Net.e, hZ]
          have h4 : N.μ i * (N.δ i + N.μ i + 0) + N.ν i * (N.μ i + 0) = N.μ i * (N.μ i + N.δ i + N.ν i) := by ring
          rw [h4]; exact mul_ne_zero h3.ne' h2
    left
    obtain ⟨b, hb1, hb2⟩ := exists_between h1
    exact ⟨b, hb2, (hN.eventually_x_lt (Or.inr (Or.inl hZ)) hu h0 (hx ▸ hb1)).mono fun t ht => ht.le⟩
  · exact Or.inr h

variable (hI : u 0 ∈ N.infected)

include hI

/-- **Every solution with infection enters the region**, except for the zone. -/
theorem eventually_base : ∃ ξ > 0, (∀ i, ξ ≤ e.x i) ∧ ∀ᶠ t in atTop, ∀ i, N.Base e ρ ξ (u t) i := by
  have hd := hN.pos_of_isEndemic he
  obtain ⟨i₀, -⟩ := id he.infected
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨M, hM, hsM, hM'⟩ := hN.exists_bound (u 0)
  obtain ⟨ξ, hξ, hx⟩ := hN.exists_x_lower hM hM'
  obtain ⟨j, hj⟩ := Finite.exists_min e.x
  refine ⟨min ξ (e.x j), lt_min hξ (hd j).1, fun i => (min_le_right _ _).trans (hj i), eventually_all.2 fun i => ?_⟩
  have h1 : ∀ᶠ t in atTop, (u t).x i ≤ ρ i * e.x i := by
    rcases hN.eventually_x_bound hc hu h0 i with ⟨b, hb, h⟩ | ⟨hμ, h⟩
    · exact h.mono fun t ht => ht.trans hb.le
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have hs := hN.stays hu h0 ht i
      have h2 := hs.2.2.2.2 hμ
      have h3 := hN.ζ_eq hμ
      unfold size at h2
      rw [h3] at hs
      linarith [hs.2.1, hs.2.2.1, hs.2.2.2.1]
  have h2 : ∀ᶠ t in atTop, N.δ i ≠ 0 → (N.cityAt e i).ImmuneOk (Ext.pt (u t, fun _ => 1, fun _ => 1) i) ∧
      (¬(N.cityAt e i).NoDeaths → size (u t) i ≤ 1) := by
    by_cases hδ : N.δ i = 0
    · exact Eventually.of_forall fun t h => absurd hδ h
    have hδ0 : 0 < N.δ i := (hN.δ_nonneg i).lt_of_ne' hδ
    by_cases hnd : (N.cityAt e i).NoDeaths
    · have hnd' : N.dA i = 0 ∧ N.dY i = 0 ∧ N.dZ i = 0 := hnd
      rcases (hN.μ_nonneg i).eq_or_lt with hμ | hμ
      · have hγ : 0 < N.γ i := by have := hN.γμ_pos i; rwa [← hμ, add_zero] at this
        filter_upwards [hN.eventually_z_pos hu h0 he hI hγ, eventually_ge_atTop 0] with t hz ht _
        refine ⟨Or.inr ⟨Or.inr hμ.symm, hz, fun h => ?_⟩, fun h => absurd hnd h⟩
        change size (u t) i - 1 = 0
        rw [(hN.stays hu h0 ht i).2.2.2.2 h, sub_self]
      · have hq : 0 < N.μ i / (4 * N.δ i) := by positivity
        have hlim : Tendsto (fun t => size (u t) i) atTop (𝓝 1) :=
          tendsto_of_input (g := fun _ => N.μ i) hμ (by simp) fun t ht => (hN.deriv_size hu i ht).congr_deriv (by
            rw [hnd'.1, hnd'.2.1, hnd'.2.2]; ring)
        have hlim' : Tendsto (fun t => |size (u t) i - 1|) atTop (𝓝 0) := by simpa using (hlim.sub_const 1).abs
        filter_upwards [hN.eventually_z_gt hu h0 i hq, hlim'.eventually_lt_const hq] with t hz hs _
        exact ⟨Or.inl ⟨hnd, hμ, hz.le, hs.le⟩, fun h => absurd hnd h⟩
    · have hγ := hc.γ_pos i hδ hnd
      have hμ : N.μ i ≠ 0 := fun h => hnd (hN.closed i h)
      filter_upwards [hN.eventually_z_pos hu h0 he hI hγ, hN.eventually_size_le hu h0 he hI hγ hnd] with t hz hs _
      exact ⟨Or.inr ⟨Or.inl hnd, hz, fun h => absurd h hμ⟩, fun _ => hs⟩
  filter_upwards [h1, h2, eventually_ge_atTop 1] with t h1 h2 ht
  have h3 := hN.pos_of_infected hu h0 hI (zero_lt_one.trans_le ht) i
  exact ⟨(min_le_left _ _).trans (hx u hu ⟨h0, hsM⟩ t ht i), h1, h3.1, h3.2, h2⟩

omit hu h0 hI

omit hN he hc in
theorem base_zoned {ξ : ℝ} {w : Ext ι} {i : ι} (h : N.Base e ρ ξ w.1 i) (hD : w.pt i ∈ D i)
    (ht : 0 < w.2.1 i ∧ w.2.1 i < ρ i) (ht' : 0 < w.2.2 i ∧ w.2.2 i < ρ i)
    (hm : 0 < (p₂ i * w.2.1 i - p₁ i * w.2.2 i) / (p₂ i - p₁ i)) :
    w.pt i ∈ (N.cityAt e i).zoned (p₁ i) (p₂ i) (ρ i) ξ (D i) :=
  ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hδ => (h.2.2.2.2 hδ).1, ht.1, ht.2, ht'.1, ht'.2, hm⟩,
    fun hδ hnd => sub_nonpos.2 ((h.2.2.2.2 hδ).2 hnd), hD⟩

omit he in
/-- Every city enters its zone. -/
theorem eventually_zone {ξ : ℝ} (hξ : 0 < ξ) {w : ℝ → Ext ι} (hw : Solves (N.extField e p₁ p₂) w)
    (hb : ∀ t, 0 ≤ t → ∀ i, N.Base e ρ ξ (w t).1 i) : ∀ᶠ t in atTop, ∀ i, (w t).pt i ∈ D i := by
  refine eventually_all.2 fun i => ?_
  rcases hc.zone i with h | ⟨hδ, hnd, h⟩
  · exact Eventually.of_forall fun t => by rw [h]; trivial
  · have hv := solves_fst hw
    refine h.enter _ _ _ _ (fun t => (w t).1.x i * N.force (w t).1 i) _ _
      ⟨fun t ht => State.deriv_x (hv t ht) i, fun t ht => State.deriv_a (hv t ht) i,
        fun t ht => State.deriv_y (hv t ht) i, fun t ht => State.deriv_z (hv t ht) i,
        fun t ht => hξ.trans_le (hb t ht i).1, fun t ht => (hb t ht i).2.2.1, fun t ht => (hb t ht i).2.2.2.1,
        fun t ht => ?_, fun t ht => ?_, fun t ht => ((hb t ht i).2.2.2.2 hδ).2 hnd⟩
      (fun t ht => (deriv_clock hw i ht).1) fun t ht => (deriv_clock hw i ht).2
    · rcases ((hb t ht i).2.2.2.2 hδ).1 with h1 | h1
      · exact absurd h1.1 hnd
      · exact h1.2.1
    · exact mul_pos (hξ.trans_le (hb t ht i).1)
        (hN.force_pos (fun j => (hb t ht j).2.2.1) (fun j => (hb t ht j).2.2.2.1) i)

omit hc in
/-- In the region the function of the network does not increase. -/
theorem energy_antitone {c k : ι → ℝ} (hck : N.Weights e c k) {ξ : ℝ} (hξ : 0 < ξ) {U : ι → City.Pt → ℝ}
    (hU : ∀ i, (N.cityAt e i).Fits (p₁ i) (p₂ i) ((N.cityAt e i).zoned (p₁ i) (p₂ i) (ρ i) ξ (D i)) (E i) (U i))
    {w : ℝ → Ext ι} (hw : Solves (N.extField e p₁ p₂) w)
    (hR : ∀ t, 0 ≤ t → ∀ i, (w t).pt i ∈ (N.cityAt e i).zoned (p₁ i) (p₂ i) (ρ i) ξ (D i)) :
    AntitoneOn (fun t => N.energy e c k U (w t)) (Ici 0) := by
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < (w t).1.x i ∧ 0 < (w t).1.a i ∧ 0 < (w t).1.y i := fun t ht i =>
    ⟨hξ.trans_le (hR t ht i).1.1, (hR t ht i).1.2.2.1, (hR t ht i).1.2.2.2.1⟩
  refine antitoneOn_of_lDini ((continuousOn_energy (hN.cityAt_ok he) hU).comp hw.continuousOn
    fun t ht i => ⟨hR t ht i, hpos t ht i⟩) fun t ht => ?_
  obtain ⟨D', hD', h1, -⟩ := hN.energy_decr he hck hU hw ht (hpos t ht.le) (hR t ht.le) fun i => by
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs using hR s hs.1.le i
  exact h1.mono hD'

include hu h0 hI

/-- **The first stage stays away from `0` in all cities.** -/
theorem exists_a_lower : ∃ η > 0, ∀ᶠ t in atTop, ∀ i, η ≤ (u t).a i := by
  have hd := hN.pos_of_isEndemic he
  have hok := hN.cityAt_ok he
  obtain ⟨i₀, -⟩ := id he.infected
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨ξ, hξ, hξX, hb⟩ := hN.eventually_base he hc hu h0 hI
  obtain ⟨U, hU⟩ := hc.fits ξ hξ
  obtain ⟨c, k, hck⟩ := hN.exists_weights he
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hb.and (eventually_ge_atTop 0))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  obtain ⟨w, hw, hwu, hw0⟩ := exists_ext (e := e) (p₁ := p₁) (p₂ := p₂)
    (VaccinatedNetwork.solves_translate hu hT0) (fun _ => 1) fun _ => 1
  have hbw : ∀ t, 0 ≤ t → ∀ i, N.Base e ρ ξ (w t).1 i := fun t ht => by
    rw [hwu]; exact (hT _ (by linarith)).1
  obtain ⟨T', hT'⟩ := eventually_atTop.1 ((hN.eventually_zone hc hξ hw hbw).and (eventually_ge_atTop 0))
  have hT'0 : 0 ≤ T' := (hT' T' le_rfl).2
  have hR : ∀ t, T' ≤ t → ∀ i, (w t).pt i ∈ (N.cityAt e i).zoned (p₁ i) (p₂ i) (ρ i) ξ (D i) := fun t ht i => by
    have ht0 := hT'0.trans ht
    have hX := (hd i).1
    obtain ⟨hp, hpp, hρ, -⟩ := hc.clock i
    have hx : ∀ t, 0 ≤ t → ξ / e.x i ≤ (w t).1.x i / e.x i ∧ (w t).1.x i / e.x i ≤ ρ i := fun t ht =>
      ⟨div_le_div_of_nonneg_right (hbw t ht i).1 hX.le, (div_le_iff₀ hX).2 (hbw t ht i).2.1⟩
    have hl : 0 < ξ / e.x i := div_pos hξ hX
    have c1 := fun t ht => (deriv_clock hw i (t := t) ht).1
    have c2 := fun t ht => (deriv_clock hw i (t := t) ht).2
    have s1 : (w 0).2.1 i = 1 := by rw [hw0]
    have s2 : (w 0).2.2 i = 1 := by rw [hw0]
    obtain ⟨h1, h2, h3⟩ := clock_bounds hp hpp ((div_le_one hX).2 (hξX i)) hρ.le hx c1 c2 s1 s2 ht0
    have strict : ∀ {p : ℝ} {τ : ℝ → ℝ}, 0 < p → τ 0 = 1 →
        (∀ t, 0 ≤ t → HasDerivWithinAt τ (p * ((w t).1.x i / e.x i - τ t)) (Ici 0) t) → τ t < ρ i := by
      intro p τ hp h0 h
      refine sub_pos.1 (Unified.pos_of_deriv (f := fun t => ρ i - τ t) (c := p) (fun t ht => (h t ht).const_sub _)
        (fun t ht => ?_) (by rw [h0]; linarith) ht0)
      have := mul_le_mul_of_nonneg_left (hx t ht).2 hp.le
      linarith
    exact base_zoned (hbw t ht0 i) ((hT' t ht).1 i) ⟨hl.trans_le h1.1, strict hp s1 c1⟩
      ⟨hl.trans_le h2.1, strict (hp.trans hpp) s2 c2⟩ (hl.trans_le h3)
  have hanti := hN.energy_antitone he hck hξ hU (w := fun t => w (T' + t))
    (VaccinatedNetwork.solves_translate hw hT'0) fun t ht => hR _ (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = N.energy e c k U (w (T' + 0)) := ⟨_, rfl⟩
  have hcJ : ∀ i, 0 < c i * (e.x i * N.force e i) := fun i => mul_pos (hck.c_pos i) (hok i).J_pos
  choose d hdp hdl using fun i => (hU i).lower
  let b : ι → ℝ := fun i => e.a i * Real.exp (-1 - B / (c i * (e.x i * N.force e i)) / d i)
  have hbp : ∀ i, 0 < b i := fun i => mul_pos (hd i).2.1 (Real.exp_pos _)
  obtain ⟨j, hj⟩ := Finite.exists_min b
  refine ⟨b j, hbp j, ?_⟩
  filter_upwards [eventually_ge_atTop (T + T')] with t ht i
  refine (hj i).trans ?_
  have ht' : T' ≤ t - T := by linarith
  have h1 := hR _ ht'
  have ha := (h1 i).1.2.2.1
  have h2 := (part_le_energy hck hok hU h1 (fun i => ⟨(h1 i).1.2.2.1, (h1 i).1.2.2.2.1⟩) i).2
  have h3 : N.energy e c k U (w (t - T)) ≤ B := by
    have := hanti self_mem_Ici (show t - T - T' ∈ Ici (0 : ℝ) by simpa using ht') (by simpa using ht')
    simpa [hB] using this
  have h4 := hdl i _ (h1 i)
  have h5 : hfun ((w (t - T)).1.a i / e.a i) ≤ B / (c i * (e.x i * N.force e i)) / d i := by
    rw [le_div_iff₀ (hdp i), le_div_iff₀ (hcJ i)]
    have := mul_le_mul_of_nonneg_left h4 (hcJ i).le
    refine le_trans (le_of_eq ?_) (this.trans (h2.trans h3))
    change _ = _ * (d i * hfun ((w (t - T)).1.a i / e.a i))
    ring
  have ha' : 0 < (w (t - T)).1.a i / e.a i := div_pos ha (hd i).2.1
  have h6 : (w (t - T)).1 = u t := by rw [hwu]; congr 1; ring
  rw [h6] at h5 ha'
  have h7 : -1 - B / (c i * (e.x i * N.force e i)) / d i ≤ Real.log ((u t).a i / e.a i) := by
    unfold hfun at h5; linarith
  have h8 := (Real.le_log_iff_exp_le ha').1 h7
  rw [le_div_iff₀ (hd i).2.1] at h8
  simp only [b]; linarith

/-- **Convergence to the equilibrium with infection.** -/
theorem tendsto_endemic : Tendsto u atTop (𝓝 e) := by
  have hd := hN.pos_of_isEndemic he
  obtain ⟨M, hM, hsM, hM'⟩ := hN.exists_bound (u 0)
  obtain ⟨ξ, hξ, hξX, hb⟩ := hN.eventually_base he hc hu h0 hI
  obtain ⟨U, hU⟩ := hc.fits ξ hξ
  obtain ⟨c, k, hck⟩ := hN.exists_weights he
  obtain ⟨η, hη, ha⟩ := hN.exists_a_lower he hc hu h0 hI
  -- a better bound for `x`
  have h1 : ∀ i, ∃ ρ', 1 ≤ ρ' ∧ ρ' < ρ i ∧ ∀ᶠ t in atTop, (u t).x i ≤ ρ' * e.x i := fun i => by
    have hX := (hd i).1
    have hρ := (hc.clock i).ρ_gt
    have key : ∀ b < ρ i * e.x i, (∀ᶠ t in atTop, (u t).x i ≤ b) →
        ∃ ρ', 1 ≤ ρ' ∧ ρ' < ρ i ∧ ∀ᶠ t in atTop, (u t).x i ≤ ρ' * e.x i := fun b hb h =>
      ⟨max 1 (b / e.x i), le_max_left _ _, max_lt hρ ((div_lt_iff₀ hX).2 hb), h.mono fun t ht =>
        ht.trans ((div_le_iff₀ hX).1 (le_max_right _ _))⟩
    rcases hN.eventually_x_bound hc hu h0 i with ⟨b, hb, h⟩ | ⟨hμ, h⟩
    · exact key b hb h
    · refine key (1 - η) (by linarith) ?_
      filter_upwards [ha, eventually_ge_atTop 0] with t ht ht0
      have hs := hN.stays hu h0 ht0 i
      have h2 := hs.2.2.2.2 hμ
      have h3 := hN.ζ_eq hμ
      unfold size at h2
      rw [h3] at hs
      linarith [ht i, hs.2.2.1, hs.2.2.2.1]
  choose ρ' hρ1 hρ hxρ using h1
  -- lower bounds for `y` and `z`
  have h2 : ∀ i, ∃ θ > 0, ∀ᶠ t in atTop, θ ≤ (u t).y i ∧ (0 < N.γ i → θ ≤ (u t).z i) := fun i => by
    have hg := hN.g_pos i
    have hee := hN.e_pos i
    have hα := hN.α_pos i
    have k1 : 0 < N.α i * η / N.g i := by positivity
    have k2 := eventually_ge_of_input (g := fun t => N.α i * (u t).a i) hg (half_lt_self k1) (by
      filter_upwards [ha] with t ht
      rw [mul_div_cancel₀ _ hg.ne']
      exact mul_le_mul_of_nonneg_left (ht i) hα.le) fun t ht => State.deriv_y (hu t ht) i
    by_cases hγ : 0 < N.γ i
    · have k3 : 0 < N.γ i * (N.α i * η / N.g i / 2) / N.e i := by positivity
      have k4 := eventually_ge_of_input (g := fun t => N.κ i * (u t).a i + N.γ i * (u t).y i + N.ν i * (u t).x i) hee
        (half_lt_self k3) (by
          filter_upwards [k2, eventually_ge_atTop 0] with t ht ht0
          have hs := hN.stays hu h0 ht0 i
          rw [mul_div_cancel₀ _ hee.ne']
          have := mul_le_mul_of_nonneg_left ht.le hγ.le
          have := mul_nonneg (hN.κ_nonneg i) hs.2.1
          have := mul_nonneg (hN.ν_nonneg i) hs.1
          linarith) fun t ht => State.deriv_z (hu t ht) i
      refine ⟨min _ _, lt_min (half_pos k1) (half_pos k3), ?_⟩
      filter_upwards [k2, k4] with t h3 h4
      exact ⟨(min_le_left _ _).trans h3.le, fun _ => (min_le_right _ _).trans h4.le⟩
    · exact ⟨_, half_pos k1, k2.mono fun t ht => ⟨ht.le, fun h => absurd h hγ⟩⟩
  choose θ hθ hyz using h2
  -- start later, with new additional variables
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hb.and (ha.and ((eventually_all.2 hxρ).and
    ((eventually_all.2 hyz).and (eventually_ge_atTop 0)))))
  have hT0 : 0 ≤ T := (hT T le_rfl).2.2.2.2
  obtain ⟨w₀, hw₀, hw₀u, hw₀0⟩ := exists_ext (e := e) (p₁ := p₁) (p₂ := p₂)
    (VaccinatedNetwork.solves_translate hu hT0) (fun _ => 1) fun _ => 1
  obtain ⟨T', hT'⟩ := eventually_atTop.1 ((hN.eventually_zone hc hξ hw₀ fun t ht => by
    rw [hw₀u]; exact (hT _ (by linarith)).1).and (eventually_ge_atTop 0))
  have hT'0 : 0 ≤ T' := (hT' T' le_rfl).2
  let w : ℝ → Ext ι := fun t => w₀ (T' + t)
  have hw : Solves (N.extField e p₁ p₂) w := VaccinatedNetwork.solves_translate hw₀ hT'0
  have hwu : ∀ t, (w t).1 = u (T + (T' + t)) := fun t => hw₀u _
  -- the compact set
  let l : ι → ℝ := fun i => ξ / e.x i
  have hl : ∀ i, 0 < l i := fun i => div_pos hξ (hd i).1
  let S : ι → Set (Ext ι) := fun i => {w | (ξ ≤ w.1.x i ∧ w.1.x i ≤ ρ' i * e.x i ∧ η ≤ w.1.a i ∧ θ i ≤ w.1.y i) ∧
    ((l i ≤ w.2.1 i ∧ w.2.1 i ≤ ρ' i) ∧ (l i ≤ w.2.2 i ∧ w.2.2 i ≤ ρ' i) ∧
      l i ≤ (p₂ i * w.2.1 i - p₁ i * w.2.2 i) / (p₂ i - p₁ i)) ∧ w.pt i ∈ D i ∧
    (¬(0 < N.γ i) ∨ θ i ≤ w.1.z i) ∧
    (¬(N.δ i ≠ 0 ∧ (N.cityAt e i).NoDeaths ∧ 0 < N.μ i) ∨
      (-(N.μ i / (4 * N.δ i)) ≤ w.1.z i ∧ |size w.1 i - 1| ≤ N.μ i / (4 * N.δ i))) ∧
    (¬(N.δ i ≠ 0 ∧ ¬(N.cityAt e i).NoDeaths) ∨ size w.1 i ≤ 1)}
  have hSc : ∀ i, IsClosed (S i) := fun i => by
    have cs : Continuous fun w : Ext ι => size w.1 i := by unfold size; fun_prop
    have le : ∀ {f g : Ext ι → ℝ}, Continuous f → Continuous g → IsClosed {w | f w ≤ g w} := fun hf hg =>
      isClosed_le hf hg
    have or : ∀ {p : Prop} {P : Ext ι → Prop}, IsClosed {w | P w} → IsClosed {w | p ∨ P w} := fun h =>
      isClosed_const.union h
    refine IsClosed.and ((le (by fun_prop) (by fun_prop)).and ((le (by fun_prop) (by fun_prop)).and
      ((le (by fun_prop) (by fun_prop)).and (le (by fun_prop) (by fun_prop))))) (IsClosed.and
      (((le (by fun_prop) (by fun_prop)).and (le (by fun_prop) (by fun_prop))).and
        (((le (by fun_prop) (by fun_prop)).and (le (by fun_prop) (by fun_prop))).and
          (le (by fun_prop) (by fun_prop)))) (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))))
    · exact (hc.isClosed_zone i).preimage (Ext.continuous_pt i)
    · exact or (le (by fun_prop) (by fun_prop))
    · exact or ((le (by fun_prop) (by fun_prop)).and (le (by fun_prop) (by fun_prop)))
    · exact or (le (by fun_prop) (by fun_prop))
  let K : Set (Ext ι) := (N.box M ×ˢ (Icc l ρ' ×ˢ Icc l ρ')) ∩ ⋂ i, S i
  have hK : IsCompact K := ((N.isCompact_box M).prod (isCompact_Icc.prod isCompact_Icc)).inter_right (isClosed_iInter hSc)
  have hKR : ∀ w ∈ K, ∀ i, w.pt i ∈ (N.cityAt e i).zoned (p₁ i) (p₂ i) (ρ i) ξ (D i) ∧
      0 < w.1.x i ∧ 0 < w.1.a i ∧ 0 < w.1.y i := fun w hw i => by
    obtain ⟨⟨k1, k2, k3, k4⟩, ⟨⟨k5, k6⟩, ⟨k7, k8⟩, k9⟩, k10, k11, k12, k13⟩ := mem_iInter.1 hw.2 i
    have hadm := (hw.1.1).1 i
    have hli := hl i
    have hρi := hρ i
    refine ⟨⟨⟨k1, k2.trans (mul_le_mul_of_nonneg_right hρi.le (hd i).1.le), hη.trans_le k3, (hθ i).trans_le k4,
      fun hδ => ?_, hli.trans_le k5, k6.trans_lt hρi, hli.trans_le k7, k8.trans_lt hρi, hli.trans_le k9⟩,
      fun hδ hnd => sub_nonpos.2 (k13.resolve_left (not_not.2 ⟨hδ, hnd⟩)), k10⟩,
      hξ.trans_le k1, hη.trans_le k3, (hθ i).trans_le k4⟩
    by_cases h3 : (N.cityAt e i).NoDeaths ∧ 0 < N.μ i
    · obtain ⟨k14, k15⟩ := k12.resolve_left (not_not.2 ⟨hδ, h3.1, h3.2⟩)
      exact Or.inl ⟨h3.1, h3.2, k14, k15⟩
    · have h4 : ¬(N.cityAt e i).NoDeaths ∨ N.μ i = 0 := by
        by_contra! h5
        exact h3 ⟨h5.1, (hN.μ_nonneg i).lt_of_ne' h5.2⟩
      have hγ : 0 < N.γ i := by
        rcases h4 with h4 | h4
        · exact hc.γ_pos i hδ h4
        · have := hN.γμ_pos i; rwa [h4, add_zero] at this
      exact Or.inr ⟨h4, (hθ i).trans_le (k11.resolve_left (not_not.2 hγ)), fun h =>
        sub_eq_zero.2 (hadm.2.2.2.2 h)⟩
  have hwK : ∀ t, 0 ≤ t → w t ∈ K := fun t ht => by
    have ht1 : 0 ≤ T' + t := by linarith
    obtain ⟨m1, m2, m3, m4, m5⟩ := hT (T + (T' + t)) (by linarith)
    have hclk : ∀ i, (l i ≤ (w t).2.1 i ∧ (w t).2.1 i ≤ ρ' i) ∧ (l i ≤ (w t).2.2 i ∧ (w t).2.2 i ≤ ρ' i) ∧
        l i ≤ (p₂ i * (w t).2.1 i - p₁ i * (w t).2.2 i) / (p₂ i - p₁ i) := fun i => by
      have hX := (hd i).1
      refine clock_bounds (f := fun t => (w₀ t).1.x i / e.x i) (hc.clock i).p₁_pos (hc.clock i).p_lt
        ((div_le_one hX).2 (hξX i)) (hρ1 i) (fun t ht => ?_) (fun t ht => (deriv_clock hw₀ i ht).1)
        (fun t ht => (deriv_clock hw₀ i ht).2) (by rw [hw₀0]) (by rw [hw₀0]) ht1
      rw [hw₀u]
      obtain ⟨n1, -, n3, -⟩ := hT (T + t) (by linarith)
      exact ⟨div_le_div_of_nonneg_right (n1 i).1 hX.le, (div_le_iff₀ hX).2 (n3 i)⟩
    refine ⟨⟨?_, ⟨fun i => (hclk i).1.1, fun i => (hclk i).1.2⟩, ⟨fun i => (hclk i).2.1.1, fun i => (hclk i).2.1.2⟩⟩,
      mem_iInter.2 fun i => ?_⟩
    · rw [hwu]; exact hN.stays_box hu hM hM' ⟨h0, hsM⟩ m5
    · refine ⟨?_, hclk i, (hT' _ (by linarith)).1 i, ?_⟩
      · rw [hwu]; exact ⟨(m1 i).1, m3 i, m2 i, (m4 i).1⟩
      · rw [hwu]
        refine ⟨or_iff_not_imp_left.2 fun h => (m4 i).2 (not_not.1 h), or_iff_not_imp_left.2 fun h => ?_,
          or_iff_not_imp_left.2 fun h => ?_⟩
        · obtain ⟨h1, h2, h3⟩ := not_not.1 h
          rcases ((m1 i).2.2.2.2 h1).1 with h4 | h4
          · exact h4.2.2
          · exact absurd h4.1 (not_or.2 ⟨not_not.2 h2, h3.ne'⟩)
        · obtain ⟨h1, h2⟩ := not_not.1 h
          exact ((m1 i).2.2.2.2 h1).2 h2
  have hF : LocallyLipschitz (N.extField e p₁ p₂) := by
    refine ContDiff.locallyLipschitz (𝕂 := ℝ) ?_
    have c1 : ∀ i, ContDiff ℝ 1 fun w : Ext ι => w.1.x i := fun i => by unfold State.x; fun_prop
    have c2 : ∀ i, ContDiff ℝ 1 fun w : Ext ι => w.2.1 i := fun i => by fun_prop
    have c3 : ∀ i, ContDiff ℝ 1 fun w : Ext ι => w.2.2 i := fun i => by fun_prop
    exact (N.contDiff_field.comp contDiff_fst).prodMk ((contDiff_pi.2 fun i =>
      contDiff_const.mul (((c1 i).div_const _).sub (c2 i))).prodMk (contDiff_pi.2 fun i =>
        contDiff_const.mul (((c1 i).div_const _).sub (c3 i))))
  have hex : ∀ s ∈ K, ∃ w : ℝ → Ext ι, w 0 = s ∧ Solves (N.extField e p₁ p₂) w := fun s hs => by
    obtain ⟨v, h1, h2, -⟩ := hN.exists_solution_le hM hM' hs.1.1
    obtain ⟨w, h3, h4, h5⟩ := exists_ext (e := e) (p₁ := p₁) (p₂ := p₂) h2 s.2.1 s.2.2
    exact ⟨w, Prod.ext ((h4 0).trans h1) h5, h3⟩
  obtain ⟨v, hv, hvK, hvW, hlim⟩ := exists_limit_solution hF hK hw hwK hex
    ((continuousOn_energy (hN.cityAt_ok he) hU).mono hKR)
    (hN.energy_antitone he hck hξ hU hw fun t ht i => (hKR _ (hwK t ht) i).1)
  -- the limit solution
  have hE : ∀ t, 0 < t → ∀ i, (v t).pt i ∈ E i := fun t ht => by
    obtain ⟨D', hD', h1, h2⟩ := hN.energy_decr he hck hU hv ht (fun i => (hKR _ (hvK t ht.le) i).2)
      (fun i => (hKR _ (hvK t ht.le) i).1) fun i => by
        filter_upwards [Ioo_mem_nhdsLT ht] with s hs using (hKR _ (hvK s hs.1.le) i).1
    refine h2 (le_antisymm hD' (h1.nonneg_of_const ?_))
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    rw [hvW s hs.1.le, hvW t ht.le]
  have hve : Tendsto (fun t => (v (1 + t)).1) atTop (𝓝 e) := by
    refine hN.tendsto_of_tight he (VaccinatedNetwork.solves_translate (solves_fst hv) zero_le_one)
      (hvK _ (by norm_num)).1.1.1 fun i => ?_
    rcases hc.tight i with h | h
    · refine Or.inl fun t ht => ?_
      have := hE (1 + t) (by linarith) i
      rw [h] at this; exact this
    · refine Or.inr fun t ht => ?_
      have := hE (1 + t) (by linarith) i
      rw [h] at this; exact this
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨r, hr, hst⟩ := hN.stable_endemic he hc ε hε
  obtain ⟨t, h1, h2⟩ := ((hve.eventually (Metric.ball_mem_nhds _ (half_pos hr))).and (eventually_ge_atTop 0)).exists
  obtain ⟨s, -, hs0, h3⟩ := hlim (1 + t) (by linarith) (r / 2) (half_pos hr) 0
  have hs1 : 0 ≤ T + (T' + s) := by linarith
  refine ⟨T + (T' + s), fun τ hτ => ?_⟩
  have h4 := hst (fun τ => u (T + (T' + s) + τ)) (VaccinatedNetwork.solves_translate hu hs1)
    (by simpa using hN.stays hu h0 hs1) (by
      have h5 : dist (w s).1 (v (1 + t)).1 ≤ dist (w s) (v (1 + t)) := by rw [Prod.dist_eq]; exact le_max_left _ _
      have h6 := dist_triangle (w s).1 (v (1 + t)).1 e
      have h7 : dist (v (1 + t)).1 e < r / 2 := h1
      rw [hwu] at h5 h6
      simp only [add_zero]
      linarith) (τ - (T + (T' + s))) (sub_nonneg.2 hτ)
  simpa using h4

end Valid

end Net

end SIRS.FatalNetwork
