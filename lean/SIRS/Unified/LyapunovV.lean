module

public import SIRS.Global.Weights
public import SIRS.Unified.City
public import SIRS.Unified.Dynamics
public import SIRS.Unified.GohSum

@[expose] public section

/-!
# The function `V` for the network

  `V = ∑ i, c i * [ G (x i) + G (y i) + w i * G (x i + y i + t i * z i) + κ i * G (z i) ]`,
  `G r = r - r* - r* * log (r / r*)`

with the numbers `t i, w i, κ i` of `SIRS/Unified/City.lean` and `c i > 0` such that the matrix
`c i * x* i * W i j * g i j (y* j)` has equal row and column sums.

* `Vdot_neg`: `V' < 0` at all admissible states with `x, y, z > 0` except the equilibrium;
* `stable_and_tendsto`: the endemic equilibrium is stable and attracts all solutions with infection.
-/

open Set Filter Topology

namespace SIRS.Unified

/-- `h r = r - 1 - log r` is smaller at `r` than at `s` if `r` lies between `1` and `s`. -/
theorem hfun_le_of_between {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : 0 ≤ (s - r) * (r - 1)) :
    hfun r ≤ hfun s := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs hr)
  rw [Real.log_div hs.ne' hr.ne'] at h1
  have h2 : (s - r) - (s / r - 1) = (s - r) * (r - 1) / r := by field_simp
  have h3 : 0 ≤ (s - r) * (r - 1) / r := div_nonneg h hr.le
  unfold hfun
  linarith

/-- Saturation: the ratio of the infectiousness lies between `1` and the ratio of the infected. -/
theorem IsSaturating.hfun_le {g : ℝ → ℝ} (hg : IsSaturating g) {y Y : ℝ} (hy : 0 < y) (hY : 0 < Y) :
    hfun (g y / g Y) ≤ hfun (y / Y) := by
  have h1 := hg.pos hy
  have h2 := hg.pos hY
  refine hfun_le_of_between (div_pos h1 h2) (div_pos hy hY) ?_
  have h3 : (y / Y - g y / g Y) * (g y / g Y - 1)
      = (y * g Y - Y * g y) * (g y - g Y) / (Y * g Y ^ 2) := by field_simp
  rw [h3]
  refine div_nonneg ?_ (by positivity)
  rcases le_total Y y with h | h
  · have h4 := hg.increasing hY.le hy.le h
    have h5 := hg.ratio_decreasing (mem_Ioi.2 hY) (mem_Ioi.2 hy) h
    simp only at h5
    rw [div_le_div_iff₀ hy hY] at h5
    exact mul_nonneg (by linarith) (by linarith)
  · have h4 := hg.increasing hy.le hY.le h
    have h5 := hg.ratio_decreasing (mem_Ioi.2 hy) (mem_Ioi.2 hY) h
    simp only at h5
    rw [div_le_div_iff₀ hY hy] at h5
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- One infection term: `p`, `v` are the ratios for `x i`, `y i`, and `f` that for `g i j (y j)`. -/
theorem infection_term {p f v : ℝ} (hp : 0 < p) (hf : 0 < f) (hv : 0 < v) :
    Real.log p + f - p * f / v - v + 1 ≤ hfun f - hfun v := by
  have h1 := hfun_nonneg (div_pos (mul_pos hp hf) hv)
  unfold hfun at *
  rw [Real.log_div (mul_pos hp hf).ne' hv.ne', Real.log_mul hp.ne' hf.ne'] at h1
  linarith

variable {ι : Type*} [Fintype ι] {P : Params ι} {e s : State ι}

/-- The four linear functions of a state that occur in `V`. -/
def coord (t : ι → ℝ) (k : ι × Fin 4) : State ι →L[ℝ] ℝ :=
  let x : State ι →L[ℝ] ℝ := (ContinuousLinearMap.proj k.1).comp (ContinuousLinearMap.fst ℝ _ _)
  let y : State ι →L[ℝ] ℝ := (ContinuousLinearMap.proj k.1).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let z : State ι →L[ℝ] ℝ := (ContinuousLinearMap.proj k.1).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  ![x, y, x + y + t k.1 • z, z] k.2

/-- The weights in `V`. -/
def coordWeight (c w κ : ι → ℝ) (k : ι × Fin 4) : ℝ :=
  c k.1 * ![1, 1, w k.1, κ k.1] k.2

omit [Fintype ι] in
theorem coord_pos {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    (∀ k, 0 < coord t k s) ↔ s ∈ Inner ι := by
  constructor
  · exact fun h i => ⟨h (i, 0), h (i, 1), h (i, 3)⟩
  · rintro h ⟨i, l⟩
    fin_cases l
    · exact (h i).1
    · exact (h i).2.1
    · exact add_pos (add_pos (h i).1 (h i).2.1) (mul_pos (ht i) (h i).2.2)
    · exact (h i).2.2

/-- The rates of a city at an equilibrium with positive numbers satisfy `City`. -/
theorem Params.Valid.city (hP : P.Valid) (he : e ∈ P.admissible) (hin : e ∈ Inner ι)
    (hF : P.field e = 0) (i : ι) :
    City (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i) := by
  have h1 : P.μS i * (1 - e.x i) - P.ν i * e.x i + P.δ i * e.z i - P.newInfections e i = 0 :=
    congrFun (congrArg Prod.fst hF) i
  have h2 : P.newInfections e i - (P.γ i + P.μI i) * e.y i = 0 :=
    congrFun (congrArg (fun s => s.2.1) hF) i
  have h3 : P.γ i * e.y i + P.ν i * e.x i - (P.δ i + P.μR i) * e.z i = 0 :=
    congrFun (congrArg (fun s => s.2.2) hF) i
  exact ⟨hP.γ_pos i, hP.δ_pos i, hP.ν_nonneg i, hP.μS_nonneg i, hP.μS_le_μI i, hP.μS_le_μR i,
    hP.μR_le_μI i, hP.closed i, (hin i).1, (hin i).2.1, (hin i).2.2, by linarith, by linarith,
    (he i).2.2.2⟩

/-- The contribution of one city to `V'`. -/
theorem Vdot_city_le (hP : P.Valid) (hin : e ∈ Inner ι) (hF : P.field e = 0) (hs : s ∈ Inner ι)
    (t w κ : ℝ) (i : ι) :
    (1 - e.x i / s.x i) * (P.field s).x i + (1 - e.y i / s.y i) * (P.field s).y i
        + w * ((1 - (e.x i + e.y i + t * e.z i) / (s.x i + s.y i + t * s.z i))
          * ((P.field s).x i + (P.field s).y i + t * (P.field s).z i))
        + κ * ((1 - e.z i / s.z i) * (P.field s).z i)
      ≤ ∑ j, e.x i * (P.W i j * P.g i j (e.y j)) * (hfun (s.y j / e.y j) - hfun (s.y i / e.y i))
        - cityE (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i) t w κ
          (s.x i) (s.y i) (s.z i) := by
  obtain ⟨X0, Y0, Z0⟩ := hin i
  obtain ⟨x0, y0, z0⟩ := hs i
  have h2 : e.x i * ∑ j, P.W i j * P.g i j (e.y j) - (P.γ i + P.μI i) * e.y i = 0 :=
    congrFun (congrArg (fun s => s.2.1) hF) i
  -- the infection terms
  have h3 : ∑ j, e.x i * (P.W i j * P.g i j (e.y j))
        * (Real.log (s.x i / e.x i) + P.g i j (s.y j) / P.g i j (e.y j)
          - s.x i / e.x i * (P.g i j (s.y j) / P.g i j (e.y j)) / (s.y i / e.y i)
          - s.y i / e.y i + 1)
      ≤ ∑ j, e.x i * (P.W i j * P.g i j (e.y j))
        * (hfun (s.y j / e.y j) - hfun (s.y i / e.y i)) := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ?_
    · have hg := hP.saturating i j
      have h4 := infection_term (div_pos x0 X0)
        (div_pos (hg.pos (hs j).2.1) (hg.pos (hin j).2.1)) (div_pos y0 Y0)
      linarith [hg.hfun_le (hs j).2.1 (hin j).2.1]
    · exact mul_nonneg X0.le (mul_nonneg (hP.irreducible.nonneg i j)
        ((hP.saturating i j).pos (hin j).2.1).le)
  have h4 : ∑ j, e.x i * (P.W i j * P.g i j (e.y j))
        * (Real.log (s.x i / e.x i) + P.g i j (s.y j) / P.g i j (e.y j)
          - s.x i / e.x i * (P.g i j (s.y j) / P.g i j (e.y j)) / (s.y i / e.y i)
          - s.y i / e.y i + 1)
      = (e.x i * ∑ j, P.W i j * P.g i j (e.y j)) * (Real.log (s.x i / e.x i) - s.y i / e.y i + 1)
        + (e.x i - s.x i * e.y i / s.y i) * ∑ j, P.W i j * P.g i j (s.y j) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hP.saturating i j).pos (hin j).2.1
    field_simp
    ring
  rw [h4, sub_eq_zero.1 h2] at h3
  refine le_trans (le_of_eq ?_) (sub_le_sub_right h3 _)
  change (1 - e.x i / s.x i) * (P.μS i * (1 - s.x i) - P.ν i * s.x i + P.δ i * s.z i
      - s.x i * ∑ j, P.W i j * P.g i j (s.y j))
    + (1 - e.y i / s.y i) * (s.x i * ∑ j, P.W i j * P.g i j (s.y j) - (P.γ i + P.μI i) * s.y i)
    + w * ((1 - (e.x i + e.y i + t * e.z i) / (s.x i + s.y i + t * s.z i))
      * (P.μS i * (1 - s.x i) - P.ν i * s.x i + P.δ i * s.z i
        - s.x i * ∑ j, P.W i j * P.g i j (s.y j)
        + (s.x i * ∑ j, P.W i j * P.g i j (s.y j) - (P.γ i + P.μI i) * s.y i)
        + t * (P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μR i) * s.z i)))
    + κ * ((1 - e.z i / s.z i) * (P.γ i * s.y i + P.ν i * s.x i - (P.δ i + P.μR i) * s.z i)) = _
  generalize ∑ j, P.W i j * P.g i j (s.y j) = f
  unfold cityE
  have h5 : (1 - e.x i / s.x i) * (s.x i * f) = s.x i * f - e.x i * f := by field_simp
  have h6 : e.y i / s.y i * s.y i = e.y i := div_mul_cancel₀ _ y0.ne'
  have h7 : e.y i * (s.y i / e.y i) = s.y i := by field_simp
  have h8 : s.x i * e.y i / s.y i * f = e.y i / s.y i * (s.x i * f) := by ring
  linear_combination (-1) * h5 + (P.γ i + P.μI i) * h6 + (P.γ i + P.μI i) * h7 - h8

/-- **`V` strictly decreases** at every admissible state with `x, y, z > 0` except the
equilibrium. -/
theorem Vdot_neg (hP : P.Valid) (hin : e ∈ Inner ι) (hF : P.field e = 0)
    {c t w κ : ι → ℝ} (hc0 : ∀ i, 0 < c i)
    (hc : ∀ i, ∑ j, c i * (e.x i * (P.W i j * P.g i j (e.y j)))
      = ∑ j, c j * (e.x j * (P.W j i * P.g j i (e.y i))))
    (hw : ∀ i, GoodWeights (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i)
      (e.z i) (t i) (w i) (κ i)) (hsa : s ∈ P.admissible) (hs : s ∈ Inner ι) (hne : s ≠ e) :
    GohSum.Vdot (coord t) (coordWeight c w κ) e P.field s < 0 := by
  have h1 := sum_balanced hc fun j => hfun (s.y j / e.y j)
  have hE := fun i => (hw i).2.2.2 (s.x i) (s.y i) (s.z i) (hs i).1 (hs i).2.1 (hs i).2.2
    (hsa i).2.2.2
  have h2 : 0 < ∑ i, c i * cityE (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i)
      (e.y i) (e.z i) (t i) (w i) (κ i) (s.x i) (s.y i) (s.z i) := by
    obtain ⟨i, hi⟩ : ∃ i, ¬ (s.x i = e.x i ∧ s.y i = e.y i ∧ s.z i = e.z i) := by
      by_contra! h
      exact hne (State.ext h)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hc0 i).le (hE i).1)
      ⟨i, Finset.mem_univ i, mul_pos (hc0 i) ((hE i).1.lt_of_ne' fun h => hi ((hE i).2 h))⟩
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (Vdot_city_le hP hin hF hs (t i) (w i) (κ i) i) (hc0 i).le
  have h4 : GohSum.Vdot (coord t) (coordWeight c w κ) e P.field s = ∑ i, c i *
      ((1 - e.x i / s.x i) * (P.field s).x i + (1 - e.y i / s.y i) * (P.field s).y i
        + w i * ((1 - (e.x i + e.y i + t i * e.z i) / (s.x i + s.y i + t i * s.z i))
          * ((P.field s).x i + (P.field s).y i + t i * (P.field s).z i))
        + κ i * ((1 - e.z i / s.z i) * (P.field s).z i)) := by
    rw [GohSum.Vdot, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_four]
    change c i * 1 * ((1 - e.x i / s.x i) * (P.field s).x i)
      + c i * 1 * ((1 - e.y i / s.y i) * (P.field s).y i)
      + c i * w i * ((1 - (e.x i + e.y i + t i * e.z i) / (s.x i + s.y i + t i * s.z i))
          * ((P.field s).x i + (P.field s).y i + t i * (P.field s).z i))
      + c i * κ i * ((1 - e.z i / s.z i) * (P.field s).z i) = _
    ring
  rw [h4]
  refine h3.trans_lt ?_
  simp only [mul_sub (c _), Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc] at h1 h2 ⊢
  linarith

theorem inner_of_equilibrium (hP : P.Valid) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : e ∈ Inner ι :=
  inner_of_infected hP (solves_const hF) he hI one_pos

/-- **The endemic equilibrium** is stable and attracts every admissible solution with infection. -/
theorem stable_and_tendsto (hP : P.Valid) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) : StableIn P.field P.admissible e ∧
      ∀ u : ℝ → State ι, Solves P.field u → u 0 ∈ P.admissible → u 0 ∈ infected ι →
        Tendsto u atTop (𝓝 e) := by
  have hin := inner_of_equilibrium hP he hI hF
  have : Nonempty ι := ⟨hI.choose⟩
  obtain ⟨c, hc0, hc⟩ := exists_balancing_weights
    (A := fun i j => e.x i * (P.W i j * P.g i j (e.y j))) hP.irreducible
    (fun i j => mul_nonneg (hin i).1.le (mul_nonneg (hP.irreducible.nonneg i j)
      ((hP.saturating i j).pos (hin j).2.1).le))
    fun i j h => mul_pos (hin i).1 (mul_pos h ((hP.saturating i j).pos (hin j).2.1))
  choose t w κ hw using fun i => (hP.city he hin hF i).exists_weights
  have ht := fun i => (hw i).1
  have hW : ∀ k, 0 < coordWeight c w κ k := by
    rintro ⟨i, l⟩
    refine mul_pos (hc0 i) ?_
    fin_cases l
    · exact one_pos
    · exact one_pos
    · exact (hw i).2.1
    · exact (hw i).2.2.1
  have he' := (coord_pos ht).2 hin
  have inj : ∀ s, (∀ k, coord t k s = coord t k e) → s = e := fun s h =>
    State.ext fun i => ⟨h (i, 0), h (i, 1), h (i, 3)⟩
  have hlt : ∀ s ∈ P.admissible, (∀ k, 0 < coord t k s) → s ≠ e →
      GohSum.Vdot (coord t) (coordWeight c w κ) e P.field s < 0 := fun s hsa hs hne =>
    Vdot_neg hP hin hF hc0 hc hw hsa ((coord_pos ht).1 hs) hne
  have hK : ∀ b, IsCompact {s ∈ P.admissible | ∀ k, 0 ≤ coord t k s ∧ coord t k s ≤ b} := by
    intro b
    refine (isCompact_bounded P (3 * b)).of_isClosed_subset ?_ fun s hs => ⟨hs.1, fun i => ?_⟩
    · have : {s ∈ P.admissible | ∀ k, 0 ≤ coord t k s ∧ coord t k s ≤ b}
          = P.admissible ∩ ⋂ k, {s | 0 ≤ coord t k s ∧ coord t k s ≤ b} := by ext; simp
      rw [this]
      exact (isClosed_admissible P).inter (isClosed_iInter fun k =>
        (isClosed_le continuous_const (coord t k).continuous).inter
          (isClosed_le (coord t k).continuous continuous_const))
    · have h0 : s.x i ≤ b := (hs.2 (i, 0)).2
      have h1 : s.y i ≤ b := (hs.2 (i, 1)).2
      have h3 : s.z i ≤ b := (hs.2 (i, 3)).2
      linarith
  refine ⟨GohSum.stableIn hW he' inj hlt (fun u hu h0 t ht => stays_admissible hP hu h0 ht)
    fun u hu h0 h1 τ hτ => (coord_pos ht).2 ?_, fun u hu h0 h1 =>
    GohSum.tendsto hP.continuous_field hW he' inj hK hlt hu
      (fun t ht => stays_admissible hP hu h0 ht)
      fun τ hτ => (coord_pos ht).2 (inner_of_infected hP hu h0 h1 hτ)⟩
  have h1 := (coord_pos ht).1 h1
  rcases hτ.eq_or_lt with rfl | hτ
  · exact h1
  · obtain ⟨i, -⟩ := hI
    exact inner_of_infected hP hu h0 ⟨i, (h1 i).2.1.ne'⟩ hτ

end SIRS.Unified
