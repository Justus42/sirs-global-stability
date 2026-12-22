module

public import SIRS.Unified.Main

@[expose] public section

/-!
# The earlier theorems as special cases

* `demography_thresholdTheorem`: the theorem with births and deaths, `Demography.ThresholdTheorem`,
  derived from the unified theorem (`g y = y`, no vaccination, equal death rates);
* `gattiComo_thresholdTheorem`: the theorem for the model of Gatti and Como,
  `SIRS.ThresholdTheorem`, derived from the previous one (no births and deaths);
* `thresholdLaw_vaccination`, `thresholdLaw_deaths`, `thresholdLaw_saturation`: one extension at a
  time, with the assumptions that remain.
-/

open Set Filter Topology

namespace SIRS

/-! ### Transfer of the threshold behaviour to an invariant part of the state space -/

/-- If `φ` embeds the states of the model `F` as an invariant part into those of `F'`, and `π` is a
left inverse, then `F` has the threshold behaviour if `F'` has it. -/
theorem ThresholdLaw.pullback {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : E → E} {F' : E' → E'} {Adm Inf : Set E}
    {Adm' Inf' : Set E'} {free : E} {free' : E'} {R0 : ENNReal} (φ : E → E') (π : E' → E)
    (hφ : Continuous φ) (hπ : Continuous π) (hπφ : ∀ s, π (φ s) = s)
    (hAdm : ∀ s, s ∈ Adm ↔ φ s ∈ Adm') (hInf : ∀ s, s ∈ Inf ↔ φ s ∈ Inf') (hfree : φ free = free')
    (hsol : ∀ u, Solves F u → Solves F' fun t => φ (u t))
    (hsol' : ∀ u' s, Solves F' u' → s ∈ Adm → u' 0 = φ s →
      Solves F (fun t => π (u' t)) ∧ ∀ t, 0 ≤ t → φ (π (u' t)) = u' t)
    (heq : ∀ e, F e = 0 ↔ F' (φ e) = 0) (heq' : ∀ e' ∈ Adm', F' e' = 0 → ∃ e, φ e = e')
    (hnear : Inf.Nonempty → ∀ η > 0, ∃ s ∈ Adm, s ∈ Inf ∧ dist s free < η) (hfI : free ∉ Inf)
    (h : ThresholdLaw F' Adm' Inf' free' R0) : ThresholdLaw F Adm Inf free R0 := by
  obtain ⟨h1, h2, h3⟩ := h
  -- existence and uniqueness
  have ex : ∀ s ∈ Adm, ∃ u : ℝ → E, u 0 = s ∧ Solves F u ∧ (∀ t, 0 ≤ t → u t ∈ Adm) ∧
      ∀ v : ℝ → E, v 0 = s → Solves F v → ∀ t, 0 ≤ t → v t = u t := fun s hs => by
    obtain ⟨u', hu0, hu, hadm, huniq⟩ := h1 (φ s) ((hAdm s).1 hs)
    obtain ⟨hu', hφπ⟩ := hsol' u' s hu hs hu0
    refine ⟨fun t => π (u' t), by simp only [hu0, hπφ], hu', fun t ht => ?_, fun v hv0 hv t ht => ?_⟩
    · rw [hAdm, hφπ t ht]; exact hadm t ht
    · change v t = π (u' t)
      rw [← huniq (fun t => φ (v t)) (by simp only [hv0]) (hsol v hv) t ht, hπφ]
  -- limits and stability
  have lim : ∀ (u : ℝ → E) (e : E), Tendsto (fun t => φ (u t)) atTop (𝓝 (φ e)) →
      Tendsto u atTop (𝓝 e) := fun u e hu => by
    have := (hπ.tendsto (φ e)).comp hu
    simp only [hπφ] at this
    exact this.congr fun t => hπφ _
  have stab : ∀ e, StableIn F' Adm' (φ e) → StableIn F Adm e := fun e he ε hε => by
    obtain ⟨ε', hε', c1⟩ := Metric.continuousAt_iff.1 hπ.continuousAt ε hε
    obtain ⟨η', hη', c2⟩ := he ε' hε'
    obtain ⟨η, hη, c3⟩ := Metric.continuousAt_iff.1 (hφ.continuousAt (x := e)) η' hη'
    refine ⟨η, hη, fun u hu h0 hd t ht => ?_⟩
    have := c1 (c2 _ (hsol u hu) ((hAdm _).1 h0) (c3 hd) t ht)
    rwa [hπφ, hπφ] at this
  refine ⟨ex, fun hR => ?_, fun hR => ?_⟩
  · obtain ⟨c1, c2, c3⟩ := h2 hR
    exact ⟨fun e he hI hF => c1 _ ((hAdm e).1 he) ((hInf e).1 hI) ((heq e).1 hF),
      stab free (hfree ▸ c2), fun u hu h0 =>
        lim u free (hfree ▸ c3 _ (hsol u hu) ((hAdm _).1 h0))⟩
  · obtain ⟨-, c2, e', he', hI', hF', c3, c4, c5⟩ := h3 hR
    obtain ⟨e, rfl⟩ := heq' e' he' hF'
    have hconv : ∀ u : ℝ → E, Solves F u → u 0 ∈ Adm → u 0 ∈ Inf → Tendsto u atTop (𝓝 e) :=
      fun u hu h0 hI => lim u e (c5 _ (hsol u hu) ((hAdm _).1 h0) ((hInf _).1 hI))
    refine ⟨not_stableIn (e := e) (fun h => hfI (h ▸ (hInf e).2 hI')) fun η hη => ?_,
      fun u hu h0 hI => lim u free (hfree ▸ c2 _ (hsol u hu) ((hAdm _).1 h0)
        fun h => hI ((hInf _).2 h)),
      e, (hAdm e).2 he', (hInf e).2 hI', (heq e).2 hF', fun e₂ a1 a2 a3 => ?_, stab e c4, hconv⟩
    · obtain ⟨s, hs, hsI, hd⟩ := hnear ⟨e, (hInf e).2 hI'⟩ η hη
      obtain ⟨u, hu0, hu, -⟩ := ex s hs
      exact ⟨u, hu, hu0 ▸ hs, hu0 ▸ hd, hconv u hu (hu0 ▸ hs) (hu0 ▸ hsI)⟩
    · rw [← hπφ e₂, c3 _ ((hAdm _).1 a1) ((hInf _).1 a2) ((heq _).1 a3), hπφ]

namespace Unified

/-! ### One extension at a time -/

/-- No saturation: `g y = y`. -/
theorem isSaturating_id : IsSaturating fun y => y where
  zero := rfl
  increasing _ _ _ _ h := h
  ratio_decreasing a ha b hb _ := by
    simp only
    rw [div_self (mem_Ioi.1 ha).ne', div_self (mem_Ioi.1 hb).ne']
  slope := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (div_self (mem_Ioi.1 ha).ne').symm)
  lipschitz := LocallyLipschitz.id

variable {ι : Type*}

/-- Without vaccination everybody is susceptible in the disease-free state. -/
theorem Params.Valid.x₀_eq_one {P : Params ι} (hP : P.Valid) {i : ι} (h : P.ν i = 0) :
    P.x₀ i = 1 := by
  have h1 := hP.δ_pos i
  unfold Params.x₀
  split_ifs with h0
  · rw [h, add_zero, div_self h1.ne']
  · rw [h, zero_mul, add_zero, div_self (mul_ne_zero h0 (hP.waning_pos i).ne')]

section OneAtATime

variable [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ} {γ δ : ι → ℝ}

/-- **Vaccination** at any rate `ν i ≥ 0`, with the same birth and death rate `μ i ≥ 0` for all people
of a city and without saturation. No further condition. -/
theorem thresholdLaw_vaccination (hW : W.IsIrreducible) (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {ν μ : ι → ℝ} (hν : ∀ i, 0 ≤ ν i) (hμ : ∀ i, 0 ≤ μ i) {P : Params ι}
    (h : P = ⟨W, fun _ _ y => y, γ, δ, ν, μ, μ, μ⟩) :
    ThresholdLaw P.field P.admissible (infected ι) P.diseaseFree P.R0 := by
  subst h
  exact thresholdLaw ⟨hW, fun _ _ => isSaturating_id, hγ, hδ, hν, hμ, fun _ => le_rfl,
    fun _ => le_rfl, fun _ _ => le_rfl, fun _ h => ⟨h, h⟩⟩

/-- **Deaths from the disease**: in every city the infected and the immune die at least as fast as
the susceptible, whose death rate is positive. No vaccination, no saturation. -/
theorem thresholdLaw_deaths (hW : W.IsIrreducible) (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {μS μI μR : ι → ℝ} (hS : ∀ i, 0 < μS i) (hI : ∀ i, μS i ≤ μI i) (hR : ∀ i, μS i ≤ μR i)
    {P : Params ι} (h : P = ⟨W, fun _ _ y => y, γ, δ, 0, μS, μI, μR⟩) :
    ThresholdLaw P.field P.admissible (infected ι) P.diseaseFree P.R0 := by
  subst h
  exact thresholdLaw ⟨hW, fun _ _ => isSaturating_id, hγ, hδ, fun _ => le_rfl, fun i => (hS i).le,
    hI, hR, fun i h => absurd h (hγ i).not_gt, fun i h => absurd h (hS i).ne'⟩

/-- **Saturation** with its own function `g i j` for every pair of cities; no births, deaths or
vaccination. -/
theorem thresholdLaw_saturation (hW : W.IsIrreducible) (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    {g : ι → ι → ℝ → ℝ} (hg : ∀ i j, IsSaturating (g i j)) {P : Params ι}
    (h : P = ⟨W, g, γ, δ, 0, 0, 0, 0⟩) :
    ThresholdLaw P.field P.admissible (infected ι) P.diseaseFree P.R0 := by
  subst h
  exact thresholdLaw ⟨hW, hg, hγ, hδ, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
    fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ => ⟨rfl, rfl⟩⟩

end OneAtATime

/-! ### Births and deaths, and the model of Gatti and Como -/

/-- The model with births and deaths of `SIRS/Demography/Statement.lean` as a unified model. -/
def ofDemography (P : Demography.Params ι) : Params ι :=
  ⟨P.W, fun _ _ y => y, P.γ, P.δ, 0, P.μ, P.μ, P.μ⟩

theorem ofDemography_valid {P : Demography.Params ι} (hP : P.Valid) : (ofDemography P).Valid :=
  ⟨hP.rates.irreducible, fun _ _ => isSaturating_id, hP.rates.γ_pos, hP.rates.δ_pos,
    fun _ => le_rfl, hP.μ_nonneg, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl,
    fun _ h => ⟨h, h⟩⟩

/-- A state `(y, z)` of the earlier models as a state `(x, y, z)` with `x = 1 - y - z`. -/
def ofFractions (s : SIRS.State ι) : State ι := (s.x, s.y, s.z)

variable [Fintype ι]

theorem field_ofFractions (P : Demography.Params ι) (s : SIRS.State ι) :
    (ofDemography P).field (ofFractions s) = (fun i => -(P.dy s i + P.dz s i), P.dy s, P.dz s) := by
  refine State.ext fun i => ⟨?_, rfl, ?_⟩
  · change P.μ i * (1 - s.x i) - 0 * s.x i + P.δ i * s.z i - s.x i * ∑ j, P.W i j * s.y j = _
    change _ = -(P.dy s i + P.dz s i)
    rw [P.dx_eq]; ring
  · change P.γ i * s.y i + 0 * s.x i - (P.δ i + P.μ i) * s.z i = P.γ i * s.y i - (P.δ i + P.μ i) * s.z i
    ring

/-- **The theorem with births and deaths follows**, for any finite set of cities. -/
theorem demography_thresholdLaw [DecidableEq ι] {P : Demography.Params ι} (hP : P.Valid) :
    ThresholdLaw P.field (Demography.admissible ι) (Demography.infected ι)
      (Demography.diseaseFree ι) P.R0 := by
  have hQ := ofDemography_valid hP
  have hx₀ : ∀ i, (ofDemography P).x₀ i = 1 := fun i => hQ.x₀_eq_one rfl
  have hR : (ofDemography P).R0 = P.R0 := by
    have : (ofDemography P).nextGen = P.nextGen := by
      ext i j
      change (ofDemography P).x₀ i * P.W i j / (P.γ j + P.μ j) = P.W i j / (P.γ j + P.μ j)
      rw [hx₀, one_mul]
    rw [Params.R0, this]; rfl
  have hfield : ∀ s i, ((ofDemography P).field s).x i + ((ofDemography P).field s).y i
      + ((ofDemography P).field s).z i = P.μ i * (1 - (s.x i + s.y i + s.z i)) := fun s i => by
    change P.μ i * (1 - s.x i) - 0 * s.x i + P.δ i * s.z i - s.x i * ∑ j, P.W i j * s.y j
      + (s.x i * ∑ j, P.W i j * s.y j - (P.γ i + P.μ i) * s.y i)
      + (P.γ i * s.y i + 0 * s.x i - (P.δ i + P.μ i) * s.z i) = _
    ring
  have hback : ∀ s : State ι, (∀ i, s.x i + s.y i + s.z i = 1) →
      ofFractions (s.y, s.z) = s := fun s h => State.ext fun i =>
    ⟨by change 1 - s.y i - s.z i = s.x i; linarith [h i], rfl, rfl⟩
  refine ThresholdLaw.pullback ofFractions (fun s => (s.y, s.z)) ?_ ?_ (fun s => rfl) (fun s => ?_)
    (fun s => Iff.rfl) ?_ (fun u hu t ht => ?_) (fun u' s hu' hs h0 => ?_) (fun e => ?_)
    (fun e' he' hF => ?_) (fun ⟨_, i₀, _⟩ η hη => ?_) (fun ⟨i, hi⟩ => hi rfl) (hR ▸ thresholdLaw hQ)
  · unfold ofFractions SIRS.State.x SIRS.State.y SIRS.State.z
    fun_prop
  · unfold State.y State.z
    fun_prop
  · exact forall_congr' fun i => ⟨fun h => ⟨h.1, h.2.1, h.2.2, fun _ => s.x_add_y_add_z i⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
  · refine State.ext fun i => ⟨?_, rfl, ?_⟩
    · change 1 - (0 : ℝ) - 0 = (ofDemography P).x₀ i
      rw [hx₀]; norm_num
    · change (0 : ℝ) = 0 * _ / _
      rw [zero_mul, zero_div]
  · rw [field_ofFractions]
    have h1 := hasDerivWithinAt_pi.2 fun i => SIRS.State.hasDerivWithinAt_x (hu t ht) i
    exact h1.prodMk (hu t ht)
  · -- the numbers of people keep adding up to `1`
    have dN : ∀ i t, 0 ≤ t → HasDerivWithinAt
        (fun τ => (u' τ).x i + (u' τ).y i + (u' τ).z i)
        (P.μ i * (1 - ((u' t).x i + (u' t).y i + (u' t).z i))) (Ici 0) t := fun i t ht =>
      (((State.hasDerivWithinAt_x (hu' t ht) i).add (State.hasDerivWithinAt_y (hu' t ht) i)).add
        (State.hasDerivWithinAt_z (hu' t ht) i)).congr_deriv (hfield _ i)
    have hN0 : ∀ i, (u' 0).x i + (u' 0).y i + (u' 0).z i = 1 := fun i => by
      rw [h0]; exact s.x_add_y_add_z i
    have hN : ∀ i t, 0 ≤ t → (u' t).x i + (u' t).y i + (u' t).z i = 1 := fun i t ht => by
      have h1 := nonneg_of_deriv (fun t ht => (dN i t ht).const_sub 1) (by simp [hN0 i])
        (fun t _ h => by
          have := mul_nonneg (hP.μ_nonneg i) (neg_nonneg.2 h.le)
          linarith) ht
      have h2 := nonneg_of_deriv (fun t ht => (dN i t ht).sub_const 1) (by simp [hN0 i])
        (fun t _ h => mul_nonneg (hP.μ_nonneg i) (by linarith)) ht
      linarith
    have hφ : ∀ t, 0 ≤ t → ofFractions ((u' t).y, (u' t).z) = u' t := fun t ht =>
      hback _ fun i => hN i t ht
    refine ⟨fun t ht => ?_, hφ⟩
    have h1 := (hu' t ht).snd
    rw [← hφ t ht, field_ofFractions] at h1
    exact h1
  · rw [field_ofFractions]
    constructor
    · intro h
      have h1 : P.dy e = 0 := congrArg Prod.fst h
      have h2 : P.dz e = 0 := congrArg Prod.snd h
      rw [h1, h2]
      exact State.ext fun i => ⟨by change -((0 : ℝ) + 0) = 0; norm_num, rfl, rfl⟩
    · exact fun h => congrArg Prod.snd h
  · refine ⟨(e'.y, e'.z), hback e' fun i => ?_⟩
    have h1 := hfield e' i
    rw [hF] at h1
    change (0 : ℝ) + 0 + 0 = _ at h1
    rcases (hP.μ_nonneg i).eq_or_lt with h | h
    · exact (he' i).2.2.2 h.symm
    · have h2 := (mul_eq_zero.1 (by linarith : P.μ i * (1 - (e'.x i + e'.y i + e'.z i)) = 0))
        |>.resolve_left h.ne'
      linarith
  · -- the same small infected fraction `a` in every city
    obtain ⟨a, ha0, ha⟩ := exists_between (lt_min hη one_pos)
    refine ⟨(fun _ => a, 0), fun i => ⟨?_, ha0.le, le_rfl⟩, ⟨i₀, ha0.ne'⟩, ?_⟩
    · change 0 ≤ 1 - a - 0
      linarith [ha.trans_le (min_le_right _ _)]
    · rw [Prod.dist_eq]
      refine max_lt ((dist_pi_lt_iff hη).2 fun i => ?_)
        (by simpa [Demography.diseaseFree] using hη)
      simpa [Demography.diseaseFree, abs_of_pos ha0] using ha.trans_le (min_le_left _ _)

/-- **The theorem with births and deaths**, as stated in `SIRS/Demography/Statement.lean`, derived
from the unified theorem. -/
theorem demography_thresholdTheorem : Demography.ThresholdTheorem :=
  fun _ _ hP => demography_thresholdLaw hP

/-- **The theorem for the model of Gatti and Como**, as stated in `SIRS/Threshold/Statement.lean`,
derived from the unified theorem. -/
theorem gattiComo_thresholdTheorem : SIRS.ThresholdTheorem := fun n P hP => by
  let Q : Demography.Params (Fin n) := ⟨P, 0⟩
  have hQ : Q.Valid := ⟨hP, fun _ => le_rfl⟩
  have h := demography_thresholdLaw hQ
  rw [Demography.Params.field_of_μ_eq_zero rfl, Demography.Params.R0_of_μ_eq_zero hQ rfl] at h
  exact (thresholdBehaviour_iff P).2 h

end Unified

end SIRS
