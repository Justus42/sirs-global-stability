module

public import SIRS.FatalNetwork.NetLyapunov
public import SIRS.FatalNetwork.Linear

@[expose] public section

/-!
# Stability of the equilibrium with infection

`Choice` collects what `City.Good` provides for all cities. `Valid.stable_ext`: the equilibrium is stable for the extended
model. Close to it the function of the network bounds `x` and `a`, and the other numbers follow these two through linear
equations.
-/

open Set Filter Topology Real

namespace SIRS.FatalNetwork

/-- A bound that cannot be reached for the first time holds for ever. -/
theorem lt_of_first_exit {φ : ℝ → ℝ} {r : ℝ} (hφ : ContinuousOn φ (Ici 0)) (h0 : φ 0 < r)
    (h : ∀ T, 0 ≤ T → (∀ t, 0 ≤ t → t ≤ T → φ t ≤ r) → φ T < r) {t : ℝ} (ht : 0 ≤ t) : φ t < r := by
  by_contra! hr
  have hc : IsCompact (Icc 0 t ∩ {s | r ≤ φ s}) :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const (hφ.mono Icc_subset_Ici_self))
      inter_subset_left
  obtain ⟨T, ⟨hT, hTr⟩, hmin⟩ := hc.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, hr⟩
  have h1 : ∀ s, 0 ≤ s → s < T → φ s < r := fun s hs hsT => by
    by_contra! h2
    exact absurd (hmin ⟨⟨hs, hsT.le.trans hT.2⟩, h2⟩) (not_le.2 hsT)
  have h2 : φ T ≤ r := by
    by_contra! h2
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc hT.1 (hφ.mono Icc_subset_Ici_self) ⟨h0.le, h2.le⟩
    rcases hs.2.eq_or_lt with h3 | h3
    · rw [h3] at hsr; linarith
    · linarith [h1 s hs.1 h3]
  refine absurd (h T hT.1 fun s hs hsT => ?_) (not_lt.2 hTr)
  rcases hsT.eq_or_lt with h3 | h3
  · rw [h3]; exact h2
  · exact (h1 s hs h3).le

namespace Net

variable {ι : Type*} [Fintype ι] {N : Net ι}

/-- The rates, bounds, zones and sets chosen for all cities. -/
structure Choice (N : Net ι) (e : State ι) (p₁ p₂ ρ : ι → ℝ) (D E : ι → Set City.Pt) : Prop where
  clock : ∀ i, (N.cityAt e i).Clock (p₁ i) (p₂ i) (ρ i)
  γ_pos : ∀ i, N.δ i ≠ 0 → ¬(N.cityAt e i).NoDeaths → 0 < N.γ i
  zone : ∀ i, D i = univ ∨ (N.δ i ≠ 0 ∧ ¬(N.cityAt e i).NoDeaths ∧ (N.cityAt e i).Zone (p₁ i) (p₂ i) (D i))
  tight : ∀ i, (N.cityAt e i).IsTight (E i)
  fits : ∀ ξ > 0, ∃ U : ι → City.Pt → ℝ, ∀ i,
    (N.cityAt e i).Fits (p₁ i) (p₂ i) ((N.cityAt e i).zoned (p₁ i) (p₂ i) (ρ i) ξ (D i)) (E i) (U i)

theorem exists_choice {e : State ι} (h : ∀ i, (N.cityAt e i).Good) : ∃ p₁ p₂ ρ D E, N.Choice e p₁ p₂ ρ D E := by
  choose p₁ p₂ ρ h1 h2 D h3 E h4 h5 using h
  exact ⟨p₁, p₂, ρ, D, E, h1, h2, h3, h4, fun ξ hξ => by
    choose U hU using fun i => h5 i ξ hξ
    exact ⟨U, hU⟩⟩

namespace Choice

variable {e : State ι} {p₁ p₂ ρ : ι → ℝ} {D E : ι → Set City.Pt} (hc : N.Choice e p₁ p₂ ρ D E)

include hc

theorem isClosed_zone (i : ι) : IsClosed (D i) := by
  rcases hc.zone i with h | ⟨-, -, h⟩
  · rw [h]; exact isClosed_univ
  · exact h.closed

theorem zone_mem_nhds (i : ι) : D i ∈ 𝓝 (N.cityAt e i).rest := by
  rcases hc.zone i with h | ⟨-, -, h⟩
  · rw [h]; exact univ_mem
  · exact h.nhds

end Choice

/-! ### Values of the function of the network -/

section

variable {e : State ι} {c k : ι → ℝ} (hck : N.Weights e c k) (hok : ∀ i, (N.cityAt e i).Ok)
  {p₁ p₂ : ι → ℝ} {R E : ι → Set City.Pt} {U : ι → City.Pt → ℝ}
  (hU : ∀ i, (N.cityAt e i).Fits (p₁ i) (p₂ i) (R i) (E i) (U i))

include hck hok hU

/-- The part of one city is at most the function of the network. -/
theorem part_le_energy {w : Ext ι} (hR : ∀ i, w.pt i ∈ R i) (hpos : ∀ i, 0 < w.1.a i ∧ 0 < w.1.y i) (i : ι) :
    0 ≤ (N.cityAt e i).share (w.pt i) + U i (w.pt i) ∧
      c i * (e.x i * N.force e i) * ((N.cityAt e i).share (w.pt i) + U i (w.pt i)) ≤ N.energy e c k U w := by
  have h1 : ∀ i, 0 ≤ (N.cityAt e i).share (w.pt i) + U i (w.pt i) := fun i => by
    obtain ⟨d, hd, h2⟩ := (hU i).lower
    exact (mul_nonneg hd.le (hfun_nonneg (div_pos (hpos i).1 (hok i).A_pos))).trans (h2 _ (hR i))
  have h2 : ∀ i, 0 < c i * (e.x i * N.force e i) := fun i => mul_pos (hck.c_pos i) (hok i).J_pos
  have h3 : ∀ i, 0 ≤ k i * (e.y i * hfun (w.1.y i / e.y i)) := fun i =>
    mul_nonneg (hck.k_nonneg i) (mul_nonneg (hok i).Y_pos.le (hfun_nonneg (div_pos (hpos i).2 (hok i).Y_pos)))
  refine ⟨h1 i, (le_add_of_nonneg_right (h3 i)).trans ?_⟩
  exact Finset.single_le_sum (f := fun i => c i * (e.x i * N.force e i) * ((N.cityAt e i).share (w.pt i) + U i (w.pt i))
    + k i * (e.y i * hfun (w.1.y i / e.y i))) (fun i _ => add_nonneg (mul_nonneg (h2 i).le (h1 i)) (h3 i))
    (Finset.mem_univ i)

theorem energy_nonneg {w : Ext ι} (hR : ∀ i, w.pt i ∈ R i) (hpos : ∀ i, 0 < w.1.a i ∧ 0 < w.1.y i) :
    0 ≤ N.energy e c k U w := Finset.sum_nonneg fun i _ =>
  add_nonneg (mul_nonneg (mul_pos (hck.c_pos i) (hok i).J_pos).le (part_le_energy hck hok hU hR hpos i).1)
    (mul_nonneg (hck.k_nonneg i) (mul_nonneg (hok i).Y_pos.le (hfun_nonneg (div_pos (hpos i).2 (hok i).Y_pos))))

theorem eq_of_energy_eq_zero {w : Ext ι} (hR : ∀ i, w.pt i ∈ R i) (hpos : ∀ i, 0 < w.1.a i ∧ 0 < w.1.y i)
    (h0 : N.energy e c k U w = 0) (i : ι) : w.1.x i = e.x i ∧ w.1.a i = e.a i := by
  obtain ⟨h1, h2⟩ := part_le_energy hck hok hU hR hpos i
  rw [h0] at h2
  have h3 : 0 < c i * (e.x i * N.force e i) := mul_pos (hck.c_pos i) (hok i).J_pos
  exact (hU i).pos _ (hR i) (le_antisymm (by
    by_contra! h4
    exact absurd h2 (not_le.2 (mul_pos h3 h4))) h1)

omit hck in
theorem energy_rest : N.energy e c k U (e, fun _ => 1, fun _ => 1) = 0 := Finset.sum_eq_zero fun i _ => by
  have h1 : U i (Ext.pt (e, fun _ => 1, fun _ => 1) i) = 0 := (hU i).rest
  have h2 : (N.cityAt e i).share (Ext.pt (e, fun _ => 1, fun _ => 1) i) = 0 := by
    change (e.x i * hfun (e.x i / e.x i) + e.a i * hfun (e.a i / e.a i)) / _ = 0
    have k1 : e.x i ≠ 0 := (hok i).X_pos.ne'
    have k2 : e.a i ≠ 0 := (hok i).A_pos.ne'
    rw [div_self k1, div_self k2, hfun_one]; simp
  have h3 : e.y i ≠ 0 := (hok i).Y_pos.ne'
  change c i * (e.x i * N.force e i) * (_ + _) + k i * (e.y i * hfun (e.y i / e.y i)) = 0
  rw [h1, h2, div_self h3, hfun_one]; ring

omit hck in
theorem continuousOn_energy : ContinuousOn (N.energy e c k U)
    {w | ∀ i, w.pt i ∈ R i ∧ 0 < w.1.x i ∧ 0 < w.1.a i ∧ 0 < w.1.y i} := by
  have hh : ∀ {f : Ext ι → ℝ} {X : ℝ} {S : Set (Ext ι)}, Continuous f → 0 < X → (∀ w ∈ S, 0 < f w) →
      ContinuousOn (fun w => hfun (f w / X)) S := by
    intro f X S hf hX hS
    have h1 : ContinuousOn (fun w => f w / X) S := (hf.div_const X).continuousOn
    unfold hfun
    exact (h1.sub continuousOn_const).sub (h1.log fun w hw => (div_pos (hS w hw) hX).ne')
  refine continuousOn_finsetSum _ fun i _ => ((continuousOn_const.mul (ContinuousOn.add ?_ ?_)).add
    (continuousOn_const.mul (continuousOn_const.mul (hh (by fun_prop) (hok i).Y_pos fun w hw => (hw i).2.2.2))))
  · exact ((continuousOn_const.mul (hh (f := fun w => w.1.x i) (by fun_prop) (hok i).X_pos fun w hw => (hw i).2.1)).add
      (continuousOn_const.mul (hh (f := fun w => w.1.a i) (by fun_prop) (hok i).A_pos fun w hw => (hw i).2.2.1))).div_const _
  · exact (hU i).cont.comp (Ext.continuous_pt i).continuousOn fun w hw => (hw i).1

end

namespace Valid

variable (hN : N.Valid)

include hN

variable {e : State ι} (he : N.IsEndemic e) {p₁ p₂ ρ : ι → ℝ} {D E : ι → Set City.Pt} (hc : N.Choice e p₁ p₂ ρ D E)

include he hc

/-- Admissible states close to the equilibrium lie in the region. -/
theorem eventually_zoned {ξ : ℝ} (hξ : ∀ i, ξ < e.x i) : ∀ᶠ w : Ext ι in 𝓝 (e, fun _ => 1, fun _ => 1),
    w.1 ∈ N.adm → ∀ i, w.pt i ∈ (N.cityAt e i).zoned (p₁ i) (p₂ i) (ρ i) ξ (D i) ∧
      0 < w.1.x i ∧ 0 < w.1.a i ∧ 0 < w.1.y i := by
  have hd := hN.pos_of_isEndemic he
  suffices h : ∀ i, ∀ᶠ w : Ext ι in 𝓝 (e, fun _ => 1, fun _ => 1), w.1 ∈ N.adm →
      w.pt i ∈ (N.cityAt e i).zoned (p₁ i) (p₂ i) (ρ i) ξ (D i) ∧ 0 < w.1.x i ∧ 0 < w.1.a i ∧ 0 < w.1.y i by
    exact (eventually_all.2 h).mono fun w hw hadm i => hw i hadm
  intro i
  obtain ⟨hp, hpp, hρ, -⟩ := hc.clock i
  have hdet : 0 < p₂ i - p₁ i := sub_pos.2 hpp
  have ev : ∀ {f : Ext ι → ℝ} {b : ℝ}, Continuous f → b < f (e, fun _ => 1, fun _ => 1) →
      ∀ᶠ w in 𝓝 ((e, fun _ => 1, fun _ => 1) : Ext ι), b < f w := fun hf h =>
    hf.continuousAt.eventually (lt_mem_nhds h)
  have h1 := ev (f := fun w => w.1.x i) (by fun_prop) (hξ i)
  have h2 := ev (f := fun w => ρ i * e.x i - w.1.x i) (b := 0) (by fun_prop) (by
    change 0 < ρ i * e.x i - e.x i
    linarith [mul_pos (sub_pos.2 hρ) (hd i).1])
  have h3 := ev (f := fun w => w.1.a i) (by fun_prop) (hd i).2.1
  have h4 := ev (f := fun w => w.1.y i) (by fun_prop) (hd i).2.2.1
  have h5 := ev (f := fun w => w.1.x i) (by fun_prop) (hd i).1
  have h3' := ev (f := fun w => w.1.a i) (b := 0) (by fun_prop) (hd i).2.1
  have h4' := ev (f := fun w => w.1.y i) (b := 0) (by fun_prop) (hd i).2.2.1
  have t1 := ev (f := fun w => w.2.1 i) (b := 0) (by fun_prop) one_pos
  have t2 := ev (f := fun w => w.2.2 i) (b := 0) (by fun_prop) one_pos
  have t3 := ev (f := fun w => ρ i - w.2.1 i) (b := 0) (by fun_prop) (sub_pos.2 hρ)
  have t4 := ev (f := fun w => ρ i - w.2.2 i) (b := 0) (by fun_prop) (sub_pos.2 hρ)
  have t5 := ev (f := fun w => (p₂ i * w.2.1 i - p₁ i * w.2.2 i) / (p₂ i - p₁ i)) (b := 0) (by fun_prop) (by
    change 0 < (p₂ i * 1 - p₁ i * 1) / (p₂ i - p₁ i)
    rw [mul_one, mul_one, div_self hdet.ne']; exact one_pos)
  have hzone : ∀ᶠ w : Ext ι in 𝓝 (e, fun _ => 1, fun _ => 1), w.pt i ∈ D i :=
    (Ext.continuous_pt i).continuousAt.eventually (hc.zone_mem_nhds i)
  -- the condition on the immune
  have himm : ∀ᶠ w : Ext ι in 𝓝 (e, fun _ => 1, fun _ => 1), w.1 ∈ N.adm → N.δ i ≠ 0 →
      (N.cityAt e i).ImmuneOk (w.pt i) ∧ (¬(N.cityAt e i).NoDeaths → City.excess (w.pt i) ≤ 0) := by
    by_cases hδ : N.δ i = 0
    · exact Eventually.of_forall fun w _ h => absurd hδ h
    have hδ0 : 0 < N.δ i := (hN.δ_nonneg i).lt_of_ne' hδ
    have hexc : ∀ w : Ext ι, City.excess (w.pt i) = size w.1 i - 1 := fun w => rfl
    -- the size at the equilibrium
    have hsize : N.μ i * (1 - size e i) = N.dA i * e.a i + N.dY i * e.y i + N.dZ i * e.z i := by
      obtain ⟨k1, k2, k3, k4⟩ := field_eq_zero_iff.1 he.eq i
      simp only [size, r, g, Net.e] at *
      linarith
    have hzpos : 0 < N.γ i → 0 < e.z i := fun hγ => by
      have k4 := (field_eq_zero_iff.1 he.eq i).2.2.2
      have k5 := mul_pos hγ (hd i).2.2.1
      have k6 := mul_nonneg (hN.κ_nonneg i) (hd i).2.1.le
      have k7 := mul_nonneg (hN.ν_nonneg i) (hd i).1.le
      exact pos_of_mul_pos_right (by linarith : 0 < N.e i * e.z i) (hN.e_pos i).le
    by_cases hnd : (N.cityAt e i).NoDeaths
    · have hnd' : N.dA i = 0 ∧ N.dY i = 0 ∧ N.dZ i = 0 := hnd
      rcases (hN.μ_nonneg i).eq_or_lt with hμ | hμ
      · have hγ : 0 < N.γ i := by have := hN.γμ_pos i; rwa [← hμ, add_zero] at this
        have z1 := ev (f := fun w => w.1.z i) (b := 0) (by fun_prop) (hzpos hγ)
        filter_upwards [z1] with w z1 hadm _
        refine ⟨Or.inr ⟨Or.inr hμ.symm, z1, fun h => ?_⟩, fun h => absurd hnd h⟩
        rw [hexc, (hadm i).2.2.2.2 h, sub_self]
      · have hq : 0 < N.μ i / (4 * N.δ i) := by positivity
        have hs1 : size e i = 1 := by
          rw [hnd'.1, hnd'.2.1, hnd'.2.2] at hsize
          have := (mul_eq_zero.1 (hsize.trans (by ring))).resolve_left hμ.ne'
          linarith
        have z1 := ev (f := fun w => w.1.z i) (b := -(N.μ i / (4 * N.δ i))) (by fun_prop)
          (lt_of_lt_of_le (neg_lt_zero.2 hq) (hd i).2.2.2)
        have z2 := ev (f := fun w => N.μ i / (4 * N.δ i) - |size w.1 i - 1|) (b := 0) (by unfold size; fun_prop) (by
          change 0 < _ - |size e i - 1|
          rw [hs1, sub_self, abs_zero, sub_zero]; exact hq)
        filter_upwards [z1, z2] with w z1 z2 hadm _
        exact ⟨Or.inl ⟨hnd, hμ, z1.le, (sub_pos.1 z2).le⟩, fun h => absurd hnd h⟩
    · have hγ := hc.γ_pos i hδ hnd
      have hz := hzpos hγ
      have hμ : 0 < N.μ i := (hN.μ_nonneg i).lt_of_ne' fun h => hnd (hN.closed i h)
      have hs1 : size e i < 1 := by
        by_contra! h
        have k0 := mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.2 h)
        have k1 := mul_nonneg (hN.dA_nonneg i) (hd i).2.1.le
        have k2 := mul_nonneg (hN.dY_nonneg i) (hd i).2.2.1.le
        have k3 := mul_nonneg (hN.dZ_nonneg i) hz.le
        exact hnd ⟨(mul_eq_zero.1 (by linarith : N.dA i * e.a i = 0)).resolve_right (hd i).2.1.ne',
          (mul_eq_zero.1 (by linarith : N.dY i * e.y i = 0)).resolve_right (hd i).2.2.1.ne',
          (mul_eq_zero.1 (by linarith : N.dZ i * e.z i = 0)).resolve_right hz.ne'⟩
      have z1 := ev (f := fun w => w.1.z i) (b := 0) (by fun_prop) hz
      have z2 := ev (f := fun w => 1 - size w.1 i) (b := 0) (by unfold size; fun_prop) (sub_pos.2 hs1)
      filter_upwards [z1, z2] with w z1 z2 hadm _
      exact ⟨Or.inr ⟨Or.inl hnd, z1, fun h => absurd h hμ.ne'⟩, fun _ => by rw [hexc]; linarith⟩
  filter_upwards [h1, h2, h3', h4', h5, t1, t2, t3, t4, t5, hzone, himm] with w h1 h2 h3 h4 h5 t1 t2 t3 t4 t5 hz hi hadm
  exact ⟨⟨⟨h1.le, (sub_pos.1 h2).le, h3, h4, fun hδ => (hi hadm hδ).1, t1, sub_pos.1 t3, t2, sub_pos.1 t4, t5⟩,
    fun hδ hnd => (hi hadm hδ).2 hnd, hz⟩, h5, h3, h4⟩

omit hN he hc in
theorem ext_dist_lt_iff {w w' : Ext ι} {r : ℝ} (hr : 0 < r) : dist w w' < r ↔ dist w.1 w'.1 < r ∧
    (∀ i, |w.2.1 i - w'.2.1 i| < r) ∧ ∀ i, |w.2.2 i - w'.2.2 i| < r := by
  simp only [Prod.dist_eq (α := State ι), Prod.dist_eq (α := ι → ℝ), max_lt_iff, dist_pi_lt_iff hr, Real.dist_eq]

omit hc in
/-- On a compact part of the region a small value of the function of the network keeps `x` and `a` close to the
equilibrium. -/
theorem exists_level {c k : ι → ℝ} (hck : N.Weights e c k) {R : ι → Set City.Pt} {U : ι → City.Pt → ℝ}
    (hU : ∀ i, (N.cityAt e i).Fits (p₁ i) (p₂ i) (R i) (E i) (U i)) {K : Set (Ext ι)} (hK : IsCompact K)
    (hKR : ∀ w ∈ K, ∀ i, w.pt i ∈ R i ∧ 0 < w.1.x i ∧ 0 < w.1.a i ∧ 0 < w.1.y i) {η : ℝ} (hη : 0 < η) :
    ∃ m > 0, ∀ w ∈ K, N.energy e c k U w < m → ∀ i, |w.1.x i - e.x i| < η ∧ |w.1.a i - e.a i| < η := by
  have hok := hN.cityAt_ok he
  let S : Set (Ext ι) := ⋃ i, ({w | η ≤ |w.1.x i - e.x i|} ∪ {w | η ≤ |w.1.a i - e.a i|})
  have hS : IsClosed S := isClosed_iUnion_of_finite fun i =>
    (isClosed_le continuous_const (by fun_prop)).union (isClosed_le continuous_const (by fun_prop))
  have hKS : IsCompact (K ∩ S) := hK.inter_right hS
  have hcont : ContinuousOn (N.energy e c k U) (K ∩ S) :=
    (continuousOn_energy hok hU).mono fun w hw => hKR w hw.1
  have hout : ∀ w, w ∉ S → ∀ i, |w.1.x i - e.x i| < η ∧ |w.1.a i - e.a i| < η := fun w hw i => by
    simp only [S, mem_iUnion, mem_union, mem_ofPred_eq, not_exists, not_or, not_le] at hw
    exact hw i
  rcases (K ∩ S).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun w hw _ => hout w fun hwS => (h ▸ ⟨hw, hwS⟩ : w ∈ (∅ : Set (Ext ι)))⟩
  · obtain ⟨w₀, hw₀, hmin⟩ := hKS.exists_isMinOn h hcont
    have hR₀ := hKR w₀ hw₀.1
    have hpos : 0 < N.energy e c k U w₀ := by
      refine (energy_nonneg hck hok hU (fun i => (hR₀ i).1) fun i => (hR₀ i).2.2).lt_of_ne' fun h0 => ?_
      have h1 := eq_of_energy_eq_zero hck hok hU (fun i => (hR₀ i).1) (fun i => (hR₀ i).2.2) h0
      obtain ⟨i, hi⟩ := mem_iUnion.1 hw₀.2
      rcases hi with hi | hi
      · rw [mem_ofPred_eq, (h1 i).1, sub_self, abs_zero] at hi; linarith
      · rw [mem_ofPred_eq, (h1 i).2, sub_self, abs_zero] at hi; linarith
    exact ⟨_, hpos, fun w hw hlt => hout w fun hwS => absurd (hmin ⟨hw, hwS⟩) (not_le.2 hlt)⟩

/-- **The equilibrium is stable for the extended model.** -/
theorem stable_ext {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ w : ℝ → Ext ι, Solves (N.extField e p₁ p₂) w →
    (w 0).1 ∈ N.adm → dist (w 0) (e, fun _ => 1, fun _ => 1) < η →
      ∀ t, 0 ≤ t → dist (w t) (e, fun _ => 1, fun _ => 1) < ε := by
  have hd := hN.pos_of_isEndemic he
  have hok := hN.cityAt_ok he
  obtain ⟨i₀, -⟩ := id he.infected
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨ξ, hξ, hξX⟩ : ∃ ξ > 0, ∀ i, ξ < e.x i := by
    obtain ⟨j, hj⟩ := Finite.exists_min e.x
    exact ⟨e.x j / 2, half_pos (hd j).1, fun i => (half_lt_self (hd j).1).trans_le (hj i)⟩
  obtain ⟨U, hU⟩ := hc.fits ξ hξ
  obtain ⟨c, k, hck⟩ := hN.exists_weights he
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 (hN.eventually_zoned he hc hξX)
  obtain ⟨r, hr, hrε, hrr⟩ : ∃ r > 0, r < ε ∧ r < r₀ :=
    ⟨min ε r₀ / 2, by positivity, by linarith [min_le_left ε r₀, lt_min hε hr₀], by
      linarith [min_le_right ε r₀, lt_min hε hr₀]⟩
  let K : Set (Ext ι) := Metric.closedBall (e, fun _ => 1, fun _ => 1) r ∩ {w | w.1 ∈ N.adm}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (N.isClosed_adm.preimage continuous_fst)
  have hKR : ∀ w ∈ K, ∀ i, w.pt i ∈ (N.cityAt e i).zoned (p₁ i) (p₂ i) (ρ i) ξ (D i) ∧
      0 < w.1.x i ∧ 0 < w.1.a i ∧ 0 < w.1.y i := fun w hw => hball (lt_of_le_of_lt hw.1 hrr) hw.2
  -- the constants of the linear equations
  let Cy : ι → ℝ := fun i => 1 + N.α i / N.g i
  let Cz : ι → ℝ := fun i => 1 + (N.κ i + N.γ i * Cy i + N.ν i) / N.e i
  let Cx : ι → ℝ := fun i => 1 + 1 / e.x i
  have hCy : ∀ i, 1 ≤ Cy i := fun i => by have := div_pos (hN.α_pos i) (hN.g_pos i); simp only [Cy]; linarith
  have hnum : ∀ i, 0 ≤ N.κ i + N.γ i * Cy i + N.ν i := fun i => by
    have := mul_nonneg (hN.γ_nonneg i) (zero_le_one.trans (hCy i))
    linarith [hN.κ_nonneg i, hN.ν_nonneg i]
  have hCz : ∀ i, 1 ≤ Cz i := fun i => by have := div_nonneg (hnum i) (hN.e_pos i).le; simp only [Cz]; linarith
  have hCx : ∀ i, 1 ≤ Cx i := fun i => by have := one_div_pos.2 (hd i).1; simp only [Cx]; linarith
  obtain ⟨C, hC1, hC⟩ : ∃ C, 1 ≤ C ∧ ∀ i, Cy i ≤ C ∧ Cz i ≤ C ∧ Cx i ≤ C := by
    have h1 : ∀ i, Cy i + Cz i + Cx i ≤ ∑ i, (Cy i + Cz i + Cx i) := fun i =>
      Finset.single_le_sum (f := fun i => Cy i + Cz i + Cx i)
        (fun i _ => by linarith [hCy i, hCz i, hCx i]) (Finset.mem_univ i)
    exact ⟨∑ i, (Cy i + Cz i + Cx i), by linarith [h1 i₀, hCy i₀, hCz i₀, hCx i₀], fun i =>
      ⟨by linarith [h1 i, hCz i, hCx i], by linarith [h1 i, hCy i, hCx i], by linarith [h1 i, hCy i, hCz i]⟩⟩
  obtain ⟨η, hη, hηr⟩ : ∃ η > 0, C * η < r := ⟨r / (2 * C), by positivity, by field_simp; linarith⟩
  have hηC : η ≤ C * η := le_mul_of_one_le_left hη.le hC1
  obtain ⟨m, hm, hlevel⟩ := hN.exists_level he hck hU hK hKR hη
  -- the neighbourhood
  have hmemK : (e, fun _ => 1, fun _ => 1) ∈ K := ⟨Metric.mem_closedBall_self hr.le, he.mem⟩
  have hnear : ∀ᶠ w in 𝓝[K] ((e, fun _ => 1, fun _ => 1) : Ext ι), N.energy e c k U w < m :=
    ((continuousOn_energy hok hU).mono hKR _ hmemK).eventually_lt_const (by rwa [energy_rest hok hU])
  obtain ⟨η₁, hη₁, hnear⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
  refine ⟨min η₁ η, lt_min hη₁ hη, fun w hw h0 hdist t ht => ?_⟩
  have hu := solves_fst hw
  have hadm : ∀ t, 0 ≤ t → (w t).1 ∈ N.adm := fun t ht => hN.stays hu h0 ht
  have hdη := hdist.trans_le (min_le_right _ _)
  refine (lt_of_first_exit (φ := fun t => dist (w t) (e, fun _ => 1, fun _ => 1)) (r := r)
    ((continuous_id.dist continuous_const).comp_continuousOn hw.continuousOn) (hdη.trans (hηC.trans_lt hηr)) (fun T hT hle => ?_) ht).trans hrε
  have hwK : ∀ t, 0 ≤ t → t ≤ T → w t ∈ K := fun t ht htT => ⟨hle t ht htT, hadm t ht⟩
  have henergy : ∀ t, 0 ≤ t → t ≤ T → N.energy e c k U (w t) < m := fun t ht htT => by
    refine lt_of_le_of_lt ?_ (hnear (hdist.trans_le (min_le_left _ _)) (hwK 0 le_rfl hT))
    refine le_of_lDini ht (((continuousOn_energy hok hU).mono hKR).comp (hw.continuousOn.mono Icc_subset_Ici_self)
      fun s hs => hwK s hs.1 (hs.2.trans htT)) fun s hs hst => ?_
    obtain ⟨D', hD', h1, -⟩ := hN.energy_decr he hck hU hw hs
      (fun i => (hKR _ (hwK s hs.le (hst.trans htT)) i).2) (fun i => (hKR _ (hwK s hs.le (hst.trans htT)) i).1)
      fun i => by
        filter_upwards [Ioo_mem_nhdsLT hs] with τ hτ
        exact (hKR _ (hwK τ hτ.1.le (hτ.2.le.trans (hst.trans htT))) i).1
    exact h1.mono hD'
  have hxa := fun t (ht : 0 ≤ t) (htT : t ≤ T) => hlevel _ (hwK t ht htT) (henergy t ht htT)
  obtain ⟨hs0, hs1, hs2⟩ := (ext_dist_lt_iff hη).1 hdη
  replace hs0 := (State.dist_lt_iff hη).1 hs0
  -- the second stage
  have hy : ∀ i t, 0 ≤ t → t ≤ T → |(w t).1.y i - e.y i| ≤ Cy i * η := fun i t ht htT => by
    refine abs_sub_le_of_input (hN.g_pos i) ht ((hs0 i).2.2.1.le.trans (le_mul_of_one_le_left hη.le (hCy i)))
      (g := fun t => N.α i * (w t).1.a i) (fun s hs hst => ?_) fun s hs => State.deriv_y (hu s hs) i
    have h1 := (hxa s hs.le (hst.trans htT) i).2.le
    have h2 : N.g i * e.y i = N.α i * e.a i := (hok i).eqY.symm
    rw [h2, ← mul_sub, abs_mul, abs_of_pos (hN.α_pos i)]
    have h3 := mul_le_mul_of_nonneg_left h1 (hN.α_pos i).le
    have h4 : N.g i * (Cy i * η) = N.g i * η + N.α i * η := by
      have := (hN.g_pos i).ne'
      simp only [Cy]; field_simp
    linarith [mul_pos (hN.g_pos i) hη]
  -- the immune
  have hz : ∀ i t, 0 ≤ t → t ≤ T → |(w t).1.z i - e.z i| ≤ Cz i * η := fun i t ht htT => by
    refine abs_sub_le_of_input (hN.e_pos i) ht ((hs0 i).2.2.2.le.trans (le_mul_of_one_le_left hη.le (hCz i)))
      (g := fun t => N.κ i * (w t).1.a i + N.γ i * (w t).1.y i + N.ν i * (w t).1.x i) (fun s hs hst => ?_)
      fun s hs => State.deriv_z (hu s hs) i
    obtain ⟨h1, h1'⟩ := hxa s hs.le (hst.trans htT) i
    have h2 : N.e i * e.z i = N.κ i * e.a i + N.γ i * e.y i + N.ν i * e.x i := (hok i).eqZ.symm
    have h3 := mul_le_mul_of_nonneg_left h1'.le (hN.κ_nonneg i)
    have h4 := mul_le_mul_of_nonneg_left (hy i s hs.le (hst.trans htT)) (hN.γ_nonneg i)
    have h5 := mul_le_mul_of_nonneg_left h1.le (hN.ν_nonneg i)
    rw [← abs_of_nonneg (hN.κ_nonneg i), ← abs_mul, abs_of_nonneg (hN.κ_nonneg i)] at h3
    rw [← abs_of_nonneg (hN.γ_nonneg i), ← abs_mul, abs_of_nonneg (hN.γ_nonneg i)] at h4
    rw [← abs_of_nonneg (hN.ν_nonneg i), ← abs_mul, abs_of_nonneg (hN.ν_nonneg i)] at h5
    have h6 := abs_add_three (N.κ i * ((w s).1.a i - e.a i)) (N.γ i * ((w s).1.y i - e.y i))
      (N.ν i * ((w s).1.x i - e.x i))
    have h7 : N.e i * (Cz i * η) = N.e i * η + (N.κ i + N.γ i * Cy i + N.ν i) * η := by
      have := (hN.e_pos i).ne'
      simp only [Cz]; field_simp
    rw [h2, h7]
    refine le_trans (le_of_eq (congrArg _ (by ring))) (h6.trans ?_)
    linarith [mul_pos (hN.e_pos i) hη]
  -- the additional variables
  have hT' : ∀ i t, 0 ≤ t → t ≤ T → |(w t).1.x i / e.x i - 1| ≤ Cx i * η := fun i t ht htT => by
    have h1 := (hxa t ht htT i).1.le
    have h2 := (hd i).1
    rw [div_sub_one h2.ne', abs_div, abs_of_pos h2, div_le_iff₀ h2]
    have h3 : Cx i * η * e.x i = η * e.x i + η := by simp only [Cx]; field_simp
    rw [h3]; linarith [mul_pos hη h2]
  have hclock : ∀ {p : ℝ} {T₁ : ℝ → ℝ} (i : ι), 0 < p → |T₁ 0 - 1| < η →
      (∀ t, 0 ≤ t → HasDerivWithinAt T₁ (p * ((w t).1.x i / e.x i - T₁ t)) (Ici 0) t) → |T₁ T - 1| ≤ Cx i * η := by
    intro p T₁ i hp h0 hT₁
    refine abs_sub_le_of_input hp hT (h0.le.trans (le_mul_of_one_le_left hη.le (hCx i)))
      (g := fun t => p * ((w t).1.x i / e.x i)) (fun s hs hst => ?_) fun s hs => (hT₁ s hs).congr_deriv (by ring)
    rw [← mul_sub, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hT' i s hs.le hst) hp.le
  have hfin : ∀ {q b : ℝ}, q ≤ b * η → b ≤ C → q < r := fun h1 h2 =>
    (h1.trans (mul_le_mul_of_nonneg_right h2 hη.le)).trans_lt hηr
  have hp := fun i => (hc.clock i).p₁_pos
  refine (ext_dist_lt_iff hr).2 ⟨(State.dist_lt_iff hr).2 fun i => ⟨?_, ?_, ?_, ?_⟩, fun i => ?_, fun i => ?_⟩
  · exact (hxa T hT le_rfl i).1.trans (hηC.trans_lt hηr)
  · exact (hxa T hT le_rfl i).2.trans (hηC.trans_lt hηr)
  · exact hfin (hy i T hT le_rfl) (hC i).1
  · exact hfin (hz i T hT le_rfl) (hC i).2.1
  · exact hfin (hclock i (hp i) (hs1 i) fun t ht => (deriv_clock hw i ht).1) (hC i).2.2
  · exact hfin (hclock i ((hp i).trans (hc.clock i).p_lt) (hs2 i) fun t ht => (deriv_clock hw i ht).2) (hC i).2.2

/-! ### Extended solutions -/

omit hN he hc in
/-- Every solution can be extended, with any start of the additional variables. -/
theorem exists_ext {u : ℝ → State ι} (hu : Solves N.field u) (q₁ q₂ : ι → ℝ) : ∃ w : ℝ → Ext ι,
    Solves (N.extField e p₁ p₂) w ∧ (∀ t, (w t).1 = u t) ∧ (w 0).2 = (q₁, q₂) := by
  have h1 : ∀ (p : ι → ℝ) (q : ι → ℝ), ∃ g : ℝ → ι → ℝ, g 0 = q ∧ ∀ i t, 0 ≤ t →
      HasDerivWithinAt (fun t => g t i) (p i * ((u t).x i / e.x i - g t i)) (Ici 0) t := fun p q => by
    choose g hg0 hg using fun i => VaccinatedNetwork.Clock.exists_lag_solution (f := fun t => (u t).x i / e.x i)
      (((State.continuous_x i).comp_continuousOn hu.continuousOn).div_const _) (p i)
    refine ⟨fun t i => g i t + (q i - 1) * Real.exp (-(p i * t)), funext fun i => ?_, fun i t ht => ?_⟩
    · simp only [hg0, mul_zero, neg_zero, Real.exp_zero]; ring
    · have h2 : HasDerivAt (fun t => Real.exp (-(p i * t))) (Real.exp (-(p i * t)) * -p i) t := by
        simpa using (((hasDerivAt_id t).const_mul (p i)).neg).exp
      exact ((hg i t ht).add (h2.const_mul (q i - 1)).hasDerivWithinAt).congr_deriv (by ring)
  obtain ⟨g₁, h2, h3⟩ := h1 p₁ q₁
  obtain ⟨g₂, h4, h5⟩ := h1 p₂ q₂
  exact ⟨fun t => (u t, g₁ t, g₂ t), fun t ht => (hu t ht).prodMk
    ((hasDerivWithinAt_pi.2 fun i => h3 i t ht).prodMk (hasDerivWithinAt_pi.2 fun i => h5 i t ht)),
    fun t => rfl, by simp only [h2, h4]⟩

/-- **The equilibrium with infection is stable.** -/
theorem stable_endemic : StableIn N.field N.adm e := fun ε hε => by
  obtain ⟨η, hη, h⟩ := hN.stable_ext he hc hε
  refine ⟨η, hη, fun u hu h0 hdist t ht => ?_⟩
  obtain ⟨w, hw, hwu, hw0⟩ := exists_ext (e := e) (p₁ := p₁) (p₂ := p₂) hu (fun _ => 1) fun _ => 1
  have h1 := h w hw (by rw [hwu]; exact h0) (by
    refine (ext_dist_lt_iff hη).2 ⟨by rw [hwu]; exact hdist, fun i => ?_, fun i => ?_⟩
    · rw [hw0]; simpa using hη
    · rw [hw0]; simpa using hη) t ht
  rw [← hwu]
  exact ((ext_dist_lt_iff hε).1 h1).1

end Valid

end Net

end SIRS.FatalNetwork
