module

public import SIRS.FatalNetwork.Net
public import SIRS.FatalNetwork.Transfer
public import SIRS.VaccinatedNetwork.GeneralStatement

@[expose] public section

/-!
# The theorem without deaths from the disease is a special case

`FatalTheorem.everyNetworkTheorem`: the statement `FatalTheorem` implies `VaccinatedNetwork.EveryNetworkTheorem`. In the
earlier model all cities have the size `1`, so a state has three numbers per city, `x i = 1 - a i - y i - z i`. Without
additional deaths and without vaccination of the newborn a city of the size `1` keeps this size (`size_eq_one`).
-/

open Set Filter Topology

namespace SIRS

namespace VaccinatedNetwork

open Latency (admissible)

variable {ι : Type*}

/-- The rates of the earlier model in the new one. -/
def Params.toFatal (P : Params ι) : FatalNetwork.Params ι :=
  ⟨P.WA, P.WI, P.α, P.κ, P.γ, P.δ, P.ν, P.μ, 0, 0, 0, 0⟩

/-- A state of the earlier model with the number of the susceptible. -/
def embed (s : State ι) : FatalNetwork.State ι := (s.x, s.a, s.y, s.z)

/-- The numbers of the infected and the immune. -/
def forget (s : FatalNetwork.State ι) : State ι := (s.a, s.y, s.z)

theorem forget_embed (s : State ι) : forget (embed s) = s := rfl

@[fun_prop]
theorem continuous_embed : Continuous (embed : State ι → _) := by
  unfold embed Latency.State.x Latency.State.a Latency.State.y Latency.State.z; fun_prop

@[fun_prop]
theorem continuous_forget : Continuous (forget : _ → State ι) := by
  unfold forget FatalNetwork.State.a FatalNetwork.State.y FatalNetwork.State.z; fun_prop

theorem embed_forget {s : FatalNetwork.State ι} (h : ∀ i, FatalNetwork.Net.size s i = 1) : embed (forget s) = s :=
  FatalNetwork.State.ext' fun i => ⟨by
    have := h i
    unfold FatalNetwork.Net.size at this
    change 1 - s.a i - s.y i - s.z i = s.x i
    linarith, rfl, rfl, rfl⟩

namespace Params.Basic

variable {P : Params ι} (hP : P.Basic)

include hP

theorem toFatal_valid : P.toFatal.Valid where
  WA_nonneg := hP.WA_nonneg
  WI_nonneg := hP.WI_nonneg
  irreducible := hP.irreducible
  α_pos := hP.α_pos
  κ_nonneg := hP.κ_nonneg
  γ_nonneg := hP.γ_nonneg
  δ_nonneg := hP.δ_nonneg
  ν_nonneg := hP.ν_nonneg
  μ_nonneg := hP.μ_nonneg
  p_nonneg _ := le_rfl
  p_le_one _ := zero_le_one
  dA_nonneg _ := le_rfl
  dY_nonneg _ := le_rfl
  dZ_nonneg _ := le_rfl
  γμ_pos := hP.γμ_pos
  δμ_pos i := by
    change 0 < P.δ i + P.μ i * (1 - 0)
    rw [sub_zero, mul_one]; exact hP.δμ_pos i
  closed _ _ := ⟨rfl, rfl, rfl⟩

theorem toFatal_x₀ (i : ι) : P.toFatal.x₀ i = P.x₀ i := by
  have h1 := hP.δμ_pos i
  have h2 := hP.ν_nonneg i
  change (if P.μ i = 0 then P.δ i / (P.δ i + P.ν i) else P.μ i * (P.δ i + P.μ i + 0 - 0 * (P.μ i + 0))
    / (P.μ i * (P.δ i + P.μ i + 0) + P.ν i * (P.μ i + 0))) = (P.δ i + P.μ i) / (P.δ i + P.μ i + P.ν i)
  split_ifs with hμ
  · rw [hμ, add_zero]
  · have h3 : P.δ i + P.μ i + P.ν i ≠ 0 := by linarith
    rw [show P.μ i * (P.δ i + P.μ i + 0) + P.ν i * (P.μ i + 0) = P.μ i * (P.δ i + P.μ i + P.ν i) by ring,
      show P.μ i * (P.δ i + P.μ i + 0 - 0 * (P.μ i + 0)) = P.μ i * (P.δ i + P.μ i) by ring, mul_div_mul_left _ _ hμ]

theorem embed_free : embed P.diseaseFree = P.toFatal.diseaseFree := FatalNetwork.State.ext' fun i => by
  have h1 := hP.δμ_pos i
  have h2 := hP.ν_nonneg i
  have h3 : P.δ i + P.μ i + P.ν i ≠ 0 := by linarith
  refine ⟨?_, rfl, rfl, ?_⟩
  · refine Eq.trans ?_ (hP.toFatal_x₀ i).symm
    change 1 - 0 - 0 - P.ν i / (P.δ i + P.μ i + P.ν i) = (P.δ i + P.μ i) / (P.δ i + P.μ i + P.ν i)
    field_simp
    ring
  · change P.ν i / (P.δ i + P.μ i + P.ν i) = (P.μ i * 0 + P.ν i * P.toFatal.x₀ i) / (P.δ i + P.μ i + 0)
    have h4 : P.δ i + P.μ i + 0 ≠ 0 := by linarith
    rw [hP.toFatal_x₀ i, x₀]
    field_simp
    ring

omit hP in
theorem embed_mem {s : State ι} (hs : s ∈ admissible ι) : embed s ∈ P.toFatal.admissible := fun i =>
  ⟨(hs i).1, (hs i).2.1, (hs i).2.2.1, (hs i).2.2.2, fun _ => by
    change 1 - s.a i - s.y i - s.z i + s.a i + s.y i + s.z i = 1
    ring⟩

variable [Fintype ι]

theorem toFatal_R0 [DecidableEq ι] : P.toFatal.R0 = P.R0 := by
  have h : P.toFatal.nextGen = P.nextGen := by
    ext i j
    change P.toFatal.x₀ i * (P.WA i j / (P.α j + P.κ j + P.μ j + 0)
      + P.WI i j * P.α j / ((P.α j + P.κ j + P.μ j + 0) * (P.γ j + P.μ j + 0))) = _
    rw [hP.toFatal_x₀ i, add_zero, add_zero]
    rfl
  rw [FatalNetwork.Params.R0, h, R0]

omit hP in
/-- The equations of the two models agree. -/
theorem field_embed (s : State ι) (i : ι) :
    (P.toFatal.field (embed s)).x i = -((P.field s).a i + (P.field s).y i + (P.field s).z i) ∧
    (P.toFatal.field (embed s)).a i = (P.field s).a i ∧ (P.toFatal.field (embed s)).y i = (P.field s).y i ∧
    (P.toFatal.field (embed s)).z i = (P.field s).z i := by
  have h1 := P.dx_eq s i
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ h1.symm
    change P.μ i * (1 - 0) - P.μ i * s.x i + P.δ i * s.z i - P.ν i * s.x i - s.x i * P.toParams.force s i = _
    ring
  · change s.x i * P.toParams.force s i - (P.α i + P.κ i + P.μ i + 0) * s.a i
      = s.x i * P.toParams.force s i - (P.α i + P.κ i + P.μ i) * s.a i
    ring
  · change P.α i * s.a i - (P.γ i + P.μ i + 0) * s.y i = P.α i * s.a i - (P.γ i + P.μ i) * s.y i
    ring
  · change P.μ i * 0 + P.κ i * s.a i + P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μ i + 0) * s.z i
      = P.κ i * s.a i + P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μ i) * s.z i
    ring

omit hP in
theorem solves_embed {u : ℝ → State ι} (hu : Solves P.field u) : Solves P.toFatal.field fun t => embed (u t) :=
  fun t ht => by
    have ha : ∀ i, HasDerivWithinAt (fun t => (u t).a i) ((P.field (u t)).a i) (Ici 0) t := fun i =>
      hasDerivWithinAt_pi.1 ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivWithinAt t (hu t ht)) i
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivWithinAt t (hu t ht)
    have hy : ∀ i, HasDerivWithinAt (fun t => (u t).y i) ((P.field (u t)).y i) (Ici 0) t := fun i =>
      hasDerivWithinAt_pi.1 ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivWithinAt t h1) i
    have hz : ∀ i, HasDerivWithinAt (fun t => (u t).z i) ((P.field (u t)).z i) (Ici 0) t := fun i =>
      hasDerivWithinAt_pi.1 ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivWithinAt t h1) i
    have h2 := fun i => field_embed (P := P) (u t) i
    exact (hasDerivWithinAt_pi.2 fun i => (((ha i).const_sub 1).sub (hy i)).sub (hz i) |>.congr_deriv (by
      refine Eq.trans ?_ (h2 i).1.symm; ring)).prodMk ((hasDerivWithinAt_pi.2 fun i => (ha i).congr_deriv
        (h2 i).2.1.symm).prodMk ((hasDerivWithinAt_pi.2 fun i => (hy i).congr_deriv (h2 i).2.2.1.symm).prodMk
          (hasDerivWithinAt_pi.2 fun i => (hz i).congr_deriv (h2 i).2.2.2.symm)))

omit hP in
/-- **A city of the size `1` keeps this size.** -/
theorem size_eq_one {u : ℝ → FatalNetwork.State ι} (hu : Solves P.toFatal.field u)
    (h0 : ∀ i, FatalNetwork.Net.size (u 0) i = 1) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    FatalNetwork.Net.size (u t) i = 1 := by
  have h1 : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => FatalNetwork.Net.size (u t) i - 1)
      (P.μ i * -(FatalNetwork.Net.size (u t) i - 1)) (Ici 0) t := fun t ht =>
    ((((FatalNetwork.State.deriv_x (hu t ht) i).add (FatalNetwork.State.deriv_a (hu t ht) i)).add
      (FatalNetwork.State.deriv_y (hu t ht) i)).add (FatalNetwork.State.deriv_z (hu t ht) i)).sub_const 1
        |>.congr_deriv (by
          change P.μ i * (1 - 0) - P.μ i * (u t).x i + P.δ i * (u t).z i - P.ν i * (u t).x i
              - (u t).x i * P.toFatal.force (u t) i
            + ((u t).x i * P.toFatal.force (u t) i - (P.α i + P.κ i + P.μ i + 0) * (u t).a i)
            + (P.α i * (u t).a i - (P.γ i + P.μ i + 0) * (u t).y i)
            + (P.μ i * 0 + P.κ i * (u t).a i + P.γ i * (u t).y i + P.ν i * (u t).x i
              - (P.δ i + P.μ i + 0) * (u t).z i) = _
          unfold FatalNetwork.Net.size; ring)
  -- multiply by `exp (μ t)`
  have h2 : ∀ t, 0 ≤ t → HasDerivWithinAt
      (fun t => (FatalNetwork.Net.size (u t) i - 1) * Real.exp (P.μ i * t)) 0 (Ici 0) t := fun t ht => by
    have h3 : HasDerivAt (fun t => Real.exp (P.μ i * t)) (Real.exp (P.μ i * t) * P.μ i) t := by
      simpa using ((hasDerivAt_id t).const_mul (P.μ i)).exp
    exact ((h1 t ht).mul h3.hasDerivWithinAt).congr_deriv (by ring)
  have h3 := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun t => (FatalNetwork.Net.size (u t) i - 1) * Real.exp (P.μ i * t))
    (fun t ht => (h2 t ht).differentiableWithinAt) (fun t ht => by
      have := (h2 t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)
      rw [this]; ext; simp) (mem_Ici.2 ht) self_mem_Ici
  simp only [h0 i, sub_self, zero_mul] at h3
  linarith [(mul_eq_zero.1 h3).resolve_right (Real.exp_pos _).ne']

omit hP in
theorem solves_forget {u : ℝ → FatalNetwork.State ι} (hu : Solves P.toFatal.field u)
    (h0 : ∀ i, FatalNetwork.Net.size (u 0) i = 1) : Solves P.field fun t => forget (u t) := fun t ht => by
  have h1 := fun i => field_embed (P := P) (forget (u t)) i
  rw [embed_forget (size_eq_one hu h0 ht)] at h1
  exact (hasDerivWithinAt_pi.2 fun i => (FatalNetwork.State.deriv_a (hu t ht) i).congr_deriv (h1 i).2.1).prodMk
    ((hasDerivWithinAt_pi.2 fun i => (FatalNetwork.State.deriv_y (hu t ht) i).congr_deriv (h1 i).2.2.1).prodMk
      (hasDerivWithinAt_pi.2 fun i => (FatalNetwork.State.deriv_z (hu t ht) i).congr_deriv (h1 i).2.2.2))

/-- **From the new model to the earlier one.** -/
theorem thresholdLaw_of_fatal [DecidableEq ι]
    (h : ThresholdLaw P.toFatal.field P.toFatal.admissible P.toFatal.infected P.toFatal.diseaseFree P.toFatal.R0) :
    ThresholdLaw P.field (admissible ι) P.toParams.infected P.diseaseFree P.R0 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [hP.toFatal_R0] at h2 h3
  have size : ∀ s : State ι, ∀ i, FatalNetwork.Net.size (embed s) i = 1 := fun s i => by
    change 1 - s.a i - s.y i - s.z i + s.a i + s.y i + s.z i = 1
    ring
  have zero : ∀ {s : State ι}, P.field s = 0 → P.toFatal.field (embed s) = 0 := fun hs =>
    FatalNetwork.eq_zero_of_solves (solves_embed (solves_const hs))
  have stab : ∀ {s : State ι}, StableIn P.toFatal.field P.toFatal.admissible (embed s) →
      StableIn P.field (admissible ι) s := fun hs =>
    FatalNetwork.stable_of_embedding continuous_embed continuous_forget forget_embed (fun _ hu => solves_embed hu)
      (fun _ hs => embed_mem hs) hs
  have lim : ∀ {u : ℝ → State ι} {s : State ι}, Tendsto (fun t => embed (u t)) atTop (𝓝 (embed s)) →
      Tendsto u atTop (𝓝 s) := fun hu => FatalNetwork.tendsto_of_embedding continuous_forget forget_embed hu
  have sol : ∀ s ∈ admissible ι, ∃ u : ℝ → State ι, u 0 = s ∧ Solves P.field u ∧ (∀ t, 0 ≤ t → u t ∈ admissible ι) ∧
      ∀ v : ℝ → State ι, v 0 = s → Solves P.field v → ∀ t, 0 ≤ t → v t = u t := fun s hs => by
    obtain ⟨u, k1, k2, k3, k4⟩ := h1 _ (embed_mem hs)
    have k5 : ∀ i, FatalNetwork.Net.size (u 0) i = 1 := by rw [k1]; exact size s
    refine ⟨fun t => forget (u t), by simp only [k1, forget_embed], solves_forget k2 k5, fun t ht i => ?_,
      fun v hv0 hv t ht => ?_⟩
    · have k6 := k3 t ht i
      rw [← embed_forget (size_eq_one k2 k5 ht)] at k6
      exact ⟨k6.1, k6.2.1, k6.2.2.1, k6.2.2.2.1⟩
    · change v t = forget (u t)
      rw [← k4 (fun t => embed (v t)) (by simp only [hv0]) (solves_embed hv) t ht, forget_embed]
  refine ⟨sol, fun hR => ?_, fun hR => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := h2 hR
    rw [← hP.embed_free] at k2 k3
    exact ⟨fun e he hI h0 => k1 _ (embed_mem he) hI (zero h0), stab k2, fun u hu hu0 =>
      lim (k3 _ (solves_embed hu) (embed_mem hu0))⟩
  · obtain ⟨-, k2, e, k3, k4, k5, k6, k7, k8⟩ := h3 hR
    rw [← hP.embed_free] at k2
    -- the equilibrium has cities of the size `1`
    have hse : ∀ i, FatalNetwork.Net.size e i = 1 := fun i => by
      by_cases hμ : P.μ i = 0
      · exact (k3 i).2.2.2.2 hμ
      · have hx : (P.toFatal.field e).x i = 0 := by rw [k5]; rfl
        have ha : (P.toFatal.field e).a i = 0 := by rw [k5]; rfl
        have hy : (P.toFatal.field e).y i = 0 := by rw [k5]; rfl
        have hz : (P.toFatal.field e).z i = 0 := by rw [k5]; rfl
        change P.μ i * (1 - 0) - P.μ i * e.x i + P.δ i * e.z i - P.ν i * e.x i - e.x i * P.toFatal.force e i = 0 at hx
        change e.x i * P.toFatal.force e i - (P.α i + P.κ i + P.μ i + 0) * e.a i = 0 at ha
        change P.α i * e.a i - (P.γ i + P.μ i + 0) * e.y i = 0 at hy
        change P.μ i * 0 + P.κ i * e.a i + P.γ i * e.y i + P.ν i * e.x i - (P.δ i + P.μ i + 0) * e.z i = 0 at hz
        have h4 : P.μ i * (1 - FatalNetwork.Net.size e i) = 0 := by
          unfold FatalNetwork.Net.size; linear_combination hx + ha + hy + hz
        linarith [(mul_eq_zero.1 h4).resolve_left hμ]
    obtain ⟨e', rfl⟩ : ∃ e', e = embed e' := ⟨forget e, (embed_forget hse).symm⟩
    have he' : e' ∈ admissible ι := fun i => ⟨(k3 i).1, (k3 i).2.1, (k3 i).2.2.1, (k3 i).2.2.2.1⟩
    have hconv : ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ admissible ι → u 0 ∈ P.toParams.infected →
        Tendsto u atTop (𝓝 e') := fun u hu hu0 hI => lim (k8 _ (solves_embed hu) (embed_mem hu0) hI)
    have hinf : ∀ s ∈ admissible ι, s ∈ P.toParams.infected → P.field s = 0 → s = e' := fun s hs hI h0 => by
      have := k6 _ (embed_mem hs) hI (zero h0)
      rw [← forget_embed s, this, forget_embed]
    have h0 : P.field e' = 0 := by
      have k9 := fun i => field_embed (P := P) e' i
      rw [k5] at k9
      exact Prod.ext (funext fun i => (k9 i).2.1.symm) (Prod.ext (funext fun i => (k9 i).2.2.1.symm)
        (funext fun i => (k9 i).2.2.2.symm))
    refine ⟨not_stableIn (e := e') (fun h => ?_) fun η hη => ?_, fun u hu hu0 hI => lim
      (k2 _ (solves_embed hu) (embed_mem hu0) hI), e', he', k4, h0, hinf, stab k7, hconv⟩
    · obtain ⟨i, hi⟩ := k4
      rw [h] at hi
      rcases hi with hi | hi
      · exact hi rfl
      · exact hi.1 rfl
    · -- a start with a few infected people in one city
      obtain ⟨i, -⟩ := id k4
      have hx : ∀ j, 0 < P.x₀ j := fun j => div_pos (hP.δμ_pos j) (by linarith [hP.δμ_pos j, hP.ν_nonneg j])
      have hxz : ∀ j, 1 - P.ν j / (P.δ j + P.μ j + P.ν j) = P.x₀ j := fun j => by
        have : P.δ j + P.μ j + P.ν j ≠ 0 := by linarith [hP.δμ_pos j, hP.ν_nonneg j]
        unfold x₀; field_simp; ring
      obtain ⟨τ, hτ, hτη, hτx⟩ : ∃ τ > 0, τ < η ∧ τ ≤ P.x₀ i :=
        ⟨min (η / 2) (P.x₀ i), lt_min (half_pos hη) (hx i), (min_le_left _ _).trans_lt (half_lt_self hη),
          min_le_right _ _⟩
      let d : ι → ℝ := fun j => if j = i then τ else 0
      have hd : ∀ j, 0 ≤ d j ∧ d j ≤ P.x₀ j ∧ d j < η := fun j => by
        simp only [d]
        split_ifs with h
        · rw [h]; exact ⟨hτ.le, hτx, hτη⟩
        · exact ⟨le_rfl, (hx j).le, hη⟩
      let s : State ι := (d, 0, fun j => P.ν j / (P.δ j + P.μ j + P.ν j))
      have hs : s ∈ admissible ι := fun j => ⟨by
        change 0 ≤ 1 - d j - 0 - P.ν j / (P.δ j + P.μ j + P.ν j)
        linarith [hxz j, (hd j).2.1], (hd j).1, le_rfl, div_nonneg (hP.ν_nonneg j)
          (by linarith [hP.δμ_pos j, hP.ν_nonneg j])⟩
      obtain ⟨u, m1, m2, -⟩ := sol s hs
      refine ⟨u, m2, by rw [m1]; exact hs, ?_, hconv u m2 (by rw [m1]; exact hs) ?_⟩
      · rw [m1, Prod.dist_eq]
        refine max_lt ((dist_pi_lt_iff hη).2 fun j => ?_) ?_
        · change dist (d j) 0 < η
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd j).1]; exact (hd j).2.2
        · change dist ((0 : ι → ℝ), _) ((0 : ι → ℝ), _) < η
          rw [dist_self]; exact hη
      · rw [m1]
        refine ⟨i, Or.inl ?_⟩
        change d i ≠ 0
        simp only [d, ite_true]
        exact hτ.ne'

end Params.Basic

end VaccinatedNetwork

/-- **The earlier theorem is a special case of the new one.** -/
theorem FatalNetwork.FatalTheorem.everyNetworkTheorem (h : FatalNetwork.FatalTheorem) :
    VaccinatedNetwork.EveryNetworkTheorem := fun _ _ hP =>
  hP.thresholdLaw_of_fatal (h _ _ hP.toFatal_valid fun _ => Or.inl ⟨rfl, rfl, rfl⟩)

end SIRS
