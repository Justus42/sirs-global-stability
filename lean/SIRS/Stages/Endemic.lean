module

public import SIRS.Global.Weights
public import SIRS.Stages.Extinction

@[expose] public section

/-!
# Any number of stages: `1 < R0`

`stable_and_tendsto`: an equilibrium with infection is stable and attracts all solutions with
infection at time `0`. `exists_lyapunov_function`: the function `V` written out.

`V` decreases (`Vdot_le`), but `V' = 0` is possible away from the equilibrium, and `V` does not see
the stages from which nobody gets infected any more. So the proof has more steps than for one stage:

1. `V'` tends to zero (Barbalat's lemma), hence `x i` and `z i` converge to `x* i` and `z* i`;
2. then `x i'` tends to zero (again Barbalat's lemma), hence the new infections converge;
3. everything follows the new infections (`tendsto_of_newInf`).
-/

open Set Filter Topology

namespace SIRS.Stages

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [Fintype ι] [∀ i, DecidableEq (κ i)]
  {P : Params κ} {u : ℝ → State κ} {e s : State κ}

/-! ### `1 < R0` -/

/-- The weights `c i` of `V`. -/
theorem exists_weights (hP : P.Valid) (hF : P.field e = 0) (hne : Nonempty ι)
    (hx : ∀ i, 0 < e.x i) (hJ : ∀ i, 0 < P.newInf e i) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ j, ∑ i, c i * e.x i * P.nextGen i j = c j := by
  obtain ⟨c, hc0, hc⟩ := exists_balancing_weights
    (A := fun i j => e.x i * P.nextGen i j * P.newInf e j) hP.irreducible
    (fun i j => mul_nonneg (mul_nonneg (hx i).le (hP.irreducible.nonneg i j)) (hJ j).le)
    fun i j h => mul_pos (mul_pos (hx i) h) (hJ j)
  refine ⟨c, hc0, fun j => ?_⟩
  have h1 : ∑ k, e.x j * P.nextGen j k * P.newInf e k = P.newInf e j := by
    change _ = e.x j * ∑ k, ∑ q, P.W j k q * e.I k q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Params.nextGen_eq, mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => by rw [hP.I_eq hF]; ring)
  have h2 := hc j
  rw [← Finset.mul_sum, h1] at h2
  refine mul_right_cancel₀ (hJ j).ne' (Eq.trans ?_ h2.symm)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The part of `good e` that `V` controls: a stage with weight zero does not occur in `V`. -/
def region (P : Params κ) (c : ι → ℝ) (e : State κ) : Set (State κ) :=
  {s | s ∈ admissible κ ∧ (∀ i, 0 < s.x i ∧ 0 < s.z i) ∧
    ∀ i q, 0 < e.I i q → 0 < P.value (fun i => c i * e.x i) i q → 0 < s.I i q}

theorem good_subset (P : Params κ) (c : ι → ℝ) (e : State κ) : good e ⊆ region P c e :=
  fun _ hs => ⟨hs.1, hs.2.1, fun i q h _ => hs.2.2 i q h⟩

omit [∀ i, Fintype (κ i)] [Fintype ι] [∀ i, DecidableEq (κ i)] in
theorem continuousOn_goh {S : Set (State κ)} {f : State κ → ℝ} (hf : Continuous f) {a : ℝ}
    (h : ∀ s ∈ S, 0 < a → 0 < f s) (ha : 0 ≤ a) : ContinuousOn (fun s => goh a (f s)) S := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa only [goh_zero] using hf.continuousOn
  · exact (hf.continuousOn.sub continuousOn_const).sub (continuousOn_const.mul
      ((hf.continuousOn.div_const _).log fun s hs => (div_pos (h s hs ha) ha).ne'))

omit [∀ i, Fintype (κ i)] [Fintype ι] [∀ i, DecidableEq (κ i)] in
theorem continuousOn_ratio {S : Set (State κ)} {f g : State κ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {a : ℝ} (h : ∀ s ∈ S, 0 < a → 0 < f s) (ha : 0 ≤ a) :
    ContinuousOn (fun s => (1 - a / f s) * g s) S := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hg.continuousOn
  · exact (continuousOn_const.sub (continuousOn_const.div hf.continuousOn fun s hs =>
      (h s hs ha).ne')).mul hg.continuousOn

section Endemic

variable {c : ι → ℝ}

theorem weightN_pos (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ good e) (i : ι) :
    0 < P.δ i * e.N i / (P.δ i + P.μ i) := by
  have h1 := (equilibrium_eqs hP hF i).2
  have h2 : 0 < e.N i := pos_of_mul_pos_right
    (h1 ▸ mul_pos (hP.δμ_pos i) (he.2.1 i).2) (hP.r_pos i).le
  exact div_pos (mul_pos (hP.δ_pos i) h2) (hP.δμ_pos i)

theorem continuousOn_V (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (he : e ∈ good e) :
    ContinuousOn (V P c e) (region P c e) := by
  refine (continuousOn_finsetSum _ fun i _ => ?_).add
    (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun q _ => ?_)
  · exact (continuousOn_const.mul (continuousOn_goh (State.continuous_x i)
      (fun s hs _ => (hs.2.1 i).1) (he.1 i).1)).add (continuousOn_const.mul
        (continuousOn_goh (State.continuous_z i) (fun s hs _ => (hs.2.1 i).2) (he.1 i).2.2))
  · rcases (hP.value_nonneg (fun i => (mul_pos (hc0 i) (he.2.1 i).1).le) j q).eq_or_lt with h | h
    · simp only [← h, zero_mul]
      exact continuousOn_const
    · exact continuousOn_const.mul (continuousOn_goh (State.continuous_I j q)
        (fun s hs h' => hs.2.2 j q h' h) ((he.1 j).2.1 q))

theorem continuousOn_Vdot (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (he : e ∈ good e) :
    ContinuousOn (Vdot P c e) (region P c e) := by
  have hI : ∀ i q, Continuous fun s => P.dI s i q := fun i q =>
    (State.continuous_I i q).comp P.contDiff_field.continuous
  have hz : ∀ i, Continuous fun s => P.dz s i := fun i =>
    (State.continuous_z i).comp P.contDiff_field.continuous
  refine (continuousOn_finsetSum _ fun i _ => ?_).add
    (continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun q _ => ?_)
  · exact (continuousOn_const.mul (continuousOn_ratio (State.continuous_x i)
      ((continuous_finsetSum _ fun q _ => hI i q).add (hz i)).neg
      (fun s hs _ => (hs.2.1 i).1) (he.1 i).1)).add (continuousOn_const.mul
        (continuousOn_ratio (State.continuous_z i) (hz i) (fun s hs _ => (hs.2.1 i).2)
          (he.1 i).2.2))
  · rcases (hP.value_nonneg (fun i => (mul_pos (hc0 i) (he.2.1 i).1).le) j q).eq_or_lt with h | h
    · simp only [← h, zero_mul]
      exact continuousOn_const
    · exact continuousOn_const.mul (continuousOn_ratio (State.continuous_I j q) (hI j q)
        (fun s hs h' => hs.2.2 j q h' h) ((he.1 j).2.1 q))

/-- `Vdot` is the derivative of `V` along solutions. -/
theorem hasDerivWithinAt_V (P : Params κ) (c : ι → ℝ) (he : e ∈ good e) (hu : Solves P.field u)
    {t : ℝ} (ht : 0 ≤ t) (hs : u t ∈ good e) :
    HasDerivWithinAt (fun τ => V P c e (u τ)) (Vdot P c e (u t)) (Ici 0) t := by
  refine (HasDerivWithinAt.fun_sum fun i _ => ?_).add
    (HasDerivWithinAt.fun_sum fun j _ => HasDerivWithinAt.fun_sum fun q _ => ?_)
  · exact ((hasDerivWithinAt_goh (State.hasDerivWithinAt_x (hu t ht) i)
      fun _ => (hs.2.1 i).1.ne').const_mul _).add
      ((hasDerivWithinAt_goh (State.hasDerivWithinAt_z (hu t ht) i)
        fun _ => (hs.2.1 i).2.ne').const_mul _)
  · exact (hasDerivWithinAt_goh (State.hasDerivWithinAt_I (hu t ht) j q)
      fun h => (hs.2.2 j q (((he.1 j).2.1 q).lt_of_ne' h)).ne').const_mul _

/-- The single terms of `V`. -/
theorem V_terms (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (hF : P.field e = 0) (he : e ∈ good e)
    (hs : s ∈ region P c e) : 0 ≤ V P c e s ∧ (∀ i, c i * goh (e.x i) (s.x i) ≤ V P c e s) ∧
      (∀ i, c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i) ≤ V P c e s) ∧
      ∀ j q, 0 ≤ P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q) ∧
        P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q) ≤ V P c e s := by
  have h1 : ∀ i, 0 ≤ c i * goh (e.x i) (s.x i) := fun i => mul_nonneg (hc0 i).le
    (goh_nonneg' (he.1 i).1 (hs.1 i).1 fun _ => (hs.2.1 i).1)
  have h2 : ∀ i, 0 ≤ c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i) := fun i =>
    mul_nonneg (mul_pos (hc0 i) (weightN_pos hP hF he i)).le
      (goh_nonneg' (he.1 i).2.2 (hs.1 i).2.2 fun _ => (hs.2.1 i).2)
  have h3 : ∀ j q, 0 ≤ P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q) := fun j q => by
    rcases (hP.value_nonneg (fun i => (mul_pos (hc0 i) (he.2.1 i).1).le) j q).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonneg h.le
        (goh_nonneg' ((he.1 j).2.1 q) ((hs.1 j).2.1 q) fun h' => hs.2.2 j q h' h)
  have h4 : 0 ≤ ∑ i, (c i * goh (e.x i) (s.x i)
      + c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (h1 i) (h2 i)
  have h5 : 0 ≤ ∑ j, ∑ q, P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun q _ => h3 j q
  have h6 : ∀ i, c i * goh (e.x i) (s.x i)
      + c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i) ≤ V P c e s := fun i =>
    (Finset.single_le_sum (f := fun i => c i * goh (e.x i) (s.x i)
      + c i * (P.δ i * e.N i / (P.δ i + P.μ i)) * goh (e.z i) (s.z i))
      (fun i _ => add_nonneg (h1 i) (h2 i)) (Finset.mem_univ i)).trans (le_add_of_nonneg_right h5)
  refine ⟨add_nonneg h4 h5, fun i => by linarith [h2 i, h6 i], fun i => by linarith [h1 i, h6 i],
    fun j q => ⟨h3 j q, ?_⟩⟩
  exact ((Finset.single_le_sum (fun q _ => h3 j q) (Finset.mem_univ q)).trans
    (Finset.single_le_sum
      (f := fun j => ∑ q, P.value (fun i => c i * e.x i) j q * goh (e.I j q) (s.I j q))
      (fun j _ => Finset.sum_nonneg fun q _ => h3 j q) (Finset.mem_univ j))).trans
    (le_add_of_nonneg_left h4)

/-- If `V = 0`, then the new infections are those of the equilibrium. -/
theorem newInf_eq_of_V (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (hF : P.field e = 0) (he : e ∈ good e)
    (hs : s ∈ region P c e) (h : V P c e s = 0) (i : ι) : P.newInf s i = P.newInf e i := by
  obtain ⟨-, h1, -, h3⟩ := V_terms hP hc0 hF he hs
  rw [h] at h1 h3
  have hx : s.x i = e.x i := goh_eq_zero (he.1 i).1 (fun _ => (hs.2.1 i).1)
    (le_antisymm (nonpos_of_mul_nonpos_right (h1 i) (hc0 i))
      (goh_nonneg' (he.1 i).1 (hs.1 i).1 fun _ => (hs.2.1 i).1))
  rw [Params.newInf, Params.newInf, hx]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_)
  rcases (hP.W_nonneg i j q).eq_or_lt with h4 | h4
  · rw [← h4, zero_mul, zero_mul]
  · have h5 := hP.value_pos (fun i => mul_pos (hc0 i) (he.2.1 i).1) h4
    have h6 := (mul_eq_zero.1 (le_antisymm (h3 j q).2 (h3 j q).1)).resolve_left h5.ne'
    rw [goh_eq_zero ((he.1 j).2.1 q) (fun h' => hs.2.2 j q h' h5) h6]

/-- The sets `V ≤ C` keep away from the boundary. -/
theorem exists_compact_sublevel (hP : P.Valid) (hc0 : ∀ i, 0 < c i) (hF : P.field e = 0)
    (he : e ∈ good e) (C : ℝ) : ∃ K ⊆ region P c e, IsCompact K ∧
      ∀ s ∈ region P c e, V P c e s ≤ C → s ∈ K := by
  let low : ℝ → ℝ → ℝ := fun w a => a * Real.exp (-(C / w / a + 1))
  have hlow : ∀ {w a r : ℝ}, 0 < w → 0 < a → 0 < r → w * goh a r ≤ C → low w a ≤ r :=
    fun hw ha hr h => goh_lower ha hr ((le_div_iff₀' hw).2 h)
  have hlow0 : ∀ {w a : ℝ}, 0 < a → 0 < low w a := fun ha => mul_pos ha (Real.exp_pos _)
  let val := P.value fun i => c i * e.x i
  let K : Set (State κ) := admissible κ ∩
    ((⋂ i, {s | low (c i) (e.x i) ≤ s.x i})
      ∩ ((⋂ i, {s | low (c i * (P.δ i * e.N i / (P.δ i + P.μ i))) (e.z i) ≤ s.z i})
        ∩ ⋂ j, ⋂ q, {s | 0 < e.I j q → 0 < val j q → low (val j q) (e.I j q) ≤ s.I j q}))
  have hK : ∀ s, s ∈ K ↔ s ∈ admissible κ ∧ (∀ i, low (c i) (e.x i) ≤ s.x i) ∧
      (∀ i, low (c i * (P.δ i * e.N i / (P.δ i + P.μ i))) (e.z i) ≤ s.z i) ∧
      ∀ j q, 0 < e.I j q → 0 < val j q → low (val j q) (e.I j q) ≤ s.I j q := fun s => by
    simp only [K, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  refine ⟨K, fun s hs => ?_, ?_, fun s hs h => (hK s).2 ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := (hK s).1 hs
    exact ⟨h1, fun i => ⟨(hlow0 (he.2.1 i).1).trans_le (h2 i), (hlow0 (he.2.1 i).2).trans_le (h3 i)⟩,
      fun j q h h' => (hlow0 h).trans_le (h4 j q h h')⟩
  · refine isCompact_admissible.inter_right
      ((isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_x i)).inter
        ((isClosed_iInter fun i => isClosed_le continuous_const (State.continuous_z i)).inter
          (isClosed_iInter fun j => isClosed_iInter fun q => ?_)))
    by_cases h1 : 0 < e.I j q
    · by_cases h2 : 0 < val j q
      · simpa only [h1, h2, true_imp_iff] using
          isClosed_le continuous_const (State.continuous_I j q)
      · simp [h2]
    · simp [h1]
  · obtain ⟨-, h1, h2, h3⟩ := V_terms hP hc0 hF he hs
    exact ⟨hs.1, fun i => hlow (hc0 i) (he.2.1 i).1 (hs.2.1 i).1 ((h1 i).trans h),
      fun i => hlow (mul_pos (hc0 i) (weightN_pos hP hF he i)) (he.2.1 i).2 (hs.2.1 i).2
        ((h2 i).trans h),
      fun j q h4 h5 => hlow h5 h4 (hs.2.2 j q h4 h5) ((h3 j q).2.trans h)⟩

end Endemic

/-- With infection at time `0`, all states for `t > 0` are in `good e`. -/
theorem good_of_infected (hP : P.Valid) (hF : P.field e = 0) (he : e ∈ admissible κ)
    (hu : Solves P.field u) (h0 : u 0 ∈ admissible κ) (hI : u 0 ∈ P.infected) {t : ℝ}
    (ht : 0 < t) : u t ∈ good e := by
  refine ⟨stays_admissible hP hu h0 ht.le, fun i => ?_, fun i q hq => ?_⟩
  · obtain ⟨h1, h2, -⟩ := pos_of_infected hP hu h0 ht hI i
    exact ⟨h1, h2⟩
  · rw [hP.I_eq hF] at hq
    exact (pos_of_infected hP hu h0 ht hI i).2.2.2 q
      (pos_of_mul_pos_right hq (hP.newInf_nonneg he i))

/-- **The function `V`.** Let `e` be an admissible equilibrium with infection. There are `c i > 0`
with `∑ i, c i * x* i * nextGen i j = c j` for all `j`. For all such `c` the function `V` (see
`SIRS/Stages/LyapunovV.lean`) and its derivative `Vdot` satisfy, along every admissible solution with
infection at time `0` and for all `t > 0`: `V ≥ 0`, `V' = Vdot ≤ -∑ i, c i * loss i ≤ 0`, and
`Vdot = 0` only if `x i = x* i` and `z i = z* i` in every city. -/
theorem exists_lyapunov_function (hP : P.Valid) (he : e ∈ admissible κ) (hI : e ∈ P.infected)
    (hF : P.field e = 0) :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ j, ∑ i, c i * e.x i * P.nextGen i j = c j) ∧
    ∀ c : ι → ℝ, (∀ i, 0 < c i) → (∀ j, ∑ i, c i * e.x i * P.nextGen i j = c j) →
      ∀ u : ℝ → State κ, Solves P.field u → u 0 ∈ admissible κ → u 0 ∈ P.infected → ∀ t, 0 < t →
        HasDerivAt (fun τ => V P c e (u τ)) (Vdot P c e (u t)) t ∧ 0 ≤ V P c e (u t) ∧
        Vdot P c e (u t) ≤ -∑ i, c i * loss P e (u t) i ∧ 0 ≤ ∑ i, c i * loss P e (u t) i ∧
        (Vdot P c e (u t) = 0 → ∀ i, (u t).x i = e.x i ∧ (u t).z i = e.z i) := by
  have hpos := pos_of_equilibrium hP he hI hF
  have hg : e ∈ good e := good_of_infected hP hF he (solves_const hF) he hI one_pos
  refine ⟨exists_weights hP hF ⟨hI.choose⟩ (fun i => (hpos i).1) fun i => (hpos i).2.2.1,
    fun c hc0 hc u hu h0 h1 t ht => ?_⟩
  have hs := good_of_infected hP hF he hu h0 h1 ht
  have hloss := loss_nonneg hP hg hs.1 hs.2.1
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ c i * loss P e (u t) i := fun i _ =>
    mul_nonneg (hc0 i).le (hloss i).1
  have h3 := Vdot_le hP hc0 hc hF hg (fun i => (hpos i).2.2.2) hs
  have h4 := Finset.sum_nonneg h2
  refine ⟨(hasDerivWithinAt_V P c hg hu ht.le hs).hasDerivAt (Ici_mem_nhds ht),
    (V_terms hP hc0 hF hg (good_subset P c e hs)).1, h3, h4, fun h5 i => (hloss i).2 ?_⟩
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (le_antisymm (by linarith) h4) i
    (Finset.mem_univ i)
  exact (mul_eq_zero.1 h6).resolve_left (hc0 i).ne'

/-- **The endemic equilibrium** is stable and attracts every admissible solution with infection. -/
theorem stable_and_tendsto (hP : P.Valid) (he : e ∈ admissible κ) (hI : e ∈ P.infected)
    (hF : P.field e = 0) : StableIn P.field (admissible κ) e ∧
      ∀ u : ℝ → State κ, Solves P.field u → u 0 ∈ admissible κ → u 0 ∈ P.infected →
        Tendsto u atTop (𝓝 e) := by
  have hpos := pos_of_equilibrium hP he hI hF
  have hg : e ∈ good e := good_of_infected hP hF he (solves_const hF) he hI one_pos
  obtain ⟨j₀, -⟩ := id hI
  obtain ⟨c, hc0, hc⟩ := exists_weights hP hF ⟨j₀⟩ (fun i => (hpos i).1) fun i => (hpos i).2.2.1
  have hloss := fun s (hs : s ∈ good e) i => loss_nonneg hP hg hs.1 hs.2.1 i
  have hsum : ∀ s ∈ good e, 0 ≤ ∑ i, c i * loss P e s i := fun s hs =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i).le (hloss s hs i).1
  have hle : ∀ s ∈ good e, Vdot P c e s ≤ -∑ i, c i * loss P e s i := fun s hs =>
    Vdot_le hP hc0 hc hF hg (fun i => (hpos i).2.2.2) hs
  have hanti : ∀ u, Solves P.field u → ∀ t₀, 0 ≤ t₀ → (∀ t, t₀ ≤ t → u t ∈ good e) →
      AntitoneOn (fun t => V P c e (u t)) (Ici t₀) := fun u hu t₀ ht₀ hin =>
    antitoneOn_of_deriv_le (fun t ht => (hasDerivWithinAt_V P c hg hu (ht₀.trans ht) (hin t ht)).mono
      (Ici_subset_Ici.2 ht₀)) fun t ht =>
        (hle _ (hin t ht)).trans (neg_nonpos.2 (hsum _ (hin t ht)))
  have hsub := good_subset P c e
  have hVe : V P c e e = 0 := by simp [V, goh_self]
  refine ⟨stableIn_of_newInf hP hF fun η hη => ?_, fun u hu h0 h1 => ?_⟩
  · -- where `V` is small, the new infections are close to those of `e`
    obtain ⟨K, hKs, hK, hKV⟩ := exists_compact_sublevel hP hc0 hF hg 1
    have h1 : ∀ i, ∃ θ > 0, ∀ s ∈ K, |V P c e s| < θ → |P.newInf s i - P.newInf e i| < η :=
      fun i => tendsto_of_tendsto_zero hK (P.continuous_newInf i).continuousOn
        ((continuousOn_V hP hc0 hg).mono hKs)
        (fun s hs h => newInf_eq_of_V hP hc0 hF hg (hKs hs) h i) hη
    choose θ hθ h1 using h1
    have h2 : ∀ᶠ s in 𝓝[region P c e] e, V P c e s < 1 ∧ ∀ i, V P c e s < θ i := by
      have h3 := (continuousOn_V hP hc0 hg) e (hsub hg)
      rw [ContinuousWithinAt, hVe] at h3
      exact (h3.eventually_lt_const one_pos).and
        (eventually_all.2 fun i => h3.eventually_lt_const (hθ i))
    -- close to `e`, all stages that are present at `e` are present
    have h4 : ∀ᶠ s in 𝓝 e, (∀ i, 0 < s.x i ∧ 0 < s.z i) ∧ ∀ i q, 0 < e.I i q → 0 < s.I i q := by
      refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => eventually_all.2 fun q => ?_)
      · exact (((State.continuous_x i).tendsto e).eventually_const_lt (hg.2.1 i).1).and
          (((State.continuous_z i).tendsto e).eventually_const_lt (hg.2.1 i).2)
      · by_cases h : 0 < e.I i q
        · filter_upwards [((State.continuous_I i q).tendsto e).eventually_const_lt h] with s hs _
          exact hs
        · exact Eventually.of_forall fun s h' => absurd h' h
    obtain ⟨θ', hθ', h5⟩ := Metric.eventually_nhds_iff.1 (h4.and (eventually_nhdsWithin_iff.1 h2))
    refine ⟨θ', hθ', fun u hu h0 hd t ht i => ?_⟩
    obtain ⟨h6, h7⟩ := h5 hd
    have h0g : u 0 ∈ good e := ⟨h0, h6⟩
    obtain ⟨h8, h9⟩ := h7 (hsub h0g)
    have hinf : u 0 ∈ P.infected := infected_of_stay hP (j := j₀) fun q hq =>
      (h6.2 j₀ q (by rw [hP.I_eq hF]; exact mul_pos (hpos j₀).2.2.1 hq)).ne'
    have hin : ∀ t, 0 ≤ t → u t ∈ good e := fun t ht => by
      rcases ht.eq_or_lt with rfl | ht
      · exact h0g
      · exact good_of_infected hP hF he hu h0 hinf ht
    have h10 := hanti u hu 0 le_rfl hin self_mem_Ici ht ht
    refine h1 i _ (hKV _ (hsub (hin t ht)) (h10.trans h8.le)) ?_
    rw [abs_of_nonneg (V_terms hP hc0 hF hg (hsub (hin t ht))).1]
    exact h10.trans_lt (h9 i)
  · have hin : ∀ t, 1 ≤ t → u t ∈ good e := fun t ht =>
      good_of_infected hP hF he hu h0 h1 (one_pos.trans_le ht)
    have h2 := hanti u hu 1 zero_le_one hin
    obtain ⟨K, hKs, hK, hKV⟩ := exists_compact_sublevel hP hc0 hF hg (V P c e (u 1))
    have huK : ∀ t, 1 ≤ t → u t ∈ K := fun t ht => hKV _ (hsub (hin t ht)) (h2 self_mem_Ici ht ht)
    obtain ⟨l, hl⟩ := exists_tendsto_of_antitoneOn h2 fun t ht =>
      (V_terms hP hc0 hF hg (hsub (hin t ht))).1
    -- the derivative of `V` tends to zero, hence the losses do
    have h3 := tendsto_deriv_zero P.contDiff_field.continuous hu hK zero_le_one huK
      (g := V P c e) ((continuousOn_Vdot hP hc0 hg).mono hKs)
      (fun t ht => (hasDerivWithinAt_V P c hg hu (zero_le_one.trans ht) (hin t ht)).mono
        (Ici_subset_Ici.2 zero_le_one)) hl
    have h4 : ∀ i, Tendsto (fun t => loss P e (u t) i) atTop (𝓝 0) := fun i => by
      have h5 := h3.neg.const_mul (c i)⁻¹
      rw [neg_zero, mul_zero] at h5
      refine squeeze_zero' ?_ ?_ h5
      · filter_upwards [eventually_ge_atTop 1] with t ht
        exact (hloss _ (hin t ht) i).1
      · filter_upwards [eventually_ge_atTop 1] with t ht
        have h6 := hle _ (hin t ht)
        have h7 := Finset.single_le_sum (f := fun i => c i * loss P e (u t) i)
          (fun i _ => mul_nonneg (hc0 i).le (hloss _ (hin t ht) i).1) (Finset.mem_univ i)
        rw [← div_eq_inv_mul, le_div_iff₀' (hc0 i)]
        linarith
    -- so `x i` and `z i` converge
    have hcont : ∀ i, ContinuousOn (fun s => loss P e s i) K := fun i => by
      have cx := (State.continuous_x (κ := κ) i).continuousOn (s := K)
      have cz := (State.continuous_z (κ := κ) i).continuousOn (s := K)
      have x0 : ∀ s ∈ K, s.x i ≠ 0 := fun s hs => ((hKs hs).2.1 i).1.ne'
      have z0 : ∀ s ∈ K, s.z i ≠ 0 := fun s hs => ((hKs hs).2.1 i).2.ne'
      have X0 := (hg.2.1 i).1.ne'
      have Z0 := (hg.2.1 i).2.ne'
      unfold loss hfun
      fun_prop (disch := intro s hs; simp [x0 s hs, z0 s hs, X0, Z0])
    have hxz : ∀ i, Tendsto (fun t => (u t).x i) atTop (𝓝 (e.x i)) ∧
        Tendsto (fun t => (u t).z i) atTop (𝓝 (e.z i)) := fun i => by
      have hzero : ∀ s ∈ K, loss P e s i = 0 → s.x i = e.x i ∧ s.z i = e.z i := fun s hs h =>
        (loss_nonneg hP hg (hKs hs).1 (hKs hs).2.1 i).2 h
      have key : ∀ f : State κ → ℝ, Continuous f → (∀ s ∈ K, loss P e s i = 0 → f s = f e) →
          Tendsto (fun t => f (u t)) atTop (𝓝 (f e)) := fun f hf h => by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨θ, hθ, h8⟩ := tendsto_of_tendsto_zero hK hf.continuousOn (hcont i) h hε
        filter_upwards [eventually_ge_atTop 1, (Metric.tendsto_nhds.1 (h4 i)) θ hθ] with t ht h9
        rw [Real.dist_eq, sub_zero] at h9
        exact h8 _ (huK t ht) h9
      exact ⟨key _ (State.continuous_x i) fun s hs h => (hzero s hs h).1,
        key _ (State.continuous_z i) fun s hs h => (hzero s hs h).2⟩
    -- so `x i'` tends to zero, and the new infections converge
    refine tendsto_of_newInf hP hF hu fun i => ?_
    have hcd : Continuous fun s => -(∑ q, P.dI s i q + P.dz s i) :=
      ((continuous_finsetSum _ fun q _ =>
        (State.continuous_I i q).comp P.contDiff_field.continuous).add
        ((State.continuous_z i).comp P.contDiff_field.continuous)).neg
    have h5 := tendsto_deriv_zero P.contDiff_field.continuous hu hK zero_le_one huK
      (g := fun s => s.x i) hcd.continuousOn
      (fun t ht => (State.hasDerivWithinAt_x (hu t (zero_le_one.trans ht)) i).mono
        (Ici_subset_Ici.2 zero_le_one)) (hxz i).1
    have h6 := (((hxz i).1.const_sub 1).const_mul (P.μ i)).add ((hxz i).2.const_mul (P.δ i))
    have h7 := h6.sub h5
    rw [sub_zero, ← (equilibrium_eqs hP hF i).1] at h7
    refine h7.congr fun t => ?_
    rw [P.dx_eq _ (hP.b_sum i)]
    ring

/-- If there is an equilibrium with infection, the disease-free state is not stable. -/
theorem not_stable_diseaseFree (hP : P.Valid) (he : e ∈ admissible κ) (hI : e ∈ P.infected)
    (hF : P.field e = 0) : ¬ StableIn P.field (admissible κ) (diseaseFree κ) := by
  have hne : e ≠ diseaseFree κ := fun h => by
    obtain ⟨j, q, hq, -⟩ := hI
    exact hq (by rw [h]; rfl)
  refine not_stableIn hne fun η hη => ?_
  -- a small multiple of `e`
  obtain ⟨a, ha0, ha⟩ := exists_between (lt_min one_pos (div_pos hη (norm_pos_iff.2 hne)))
  have ha1 : a ≤ 1 := ha.le.trans (min_le_left _ _)
  have hx : ∀ i, (a • e).x i = 1 - a + a * e.x i := fun i => by
    change 1 - ∑ q, a * e.I i q - a * e.z i = 1 - a + a * (1 - ∑ q, e.I i q - e.z i)
    rw [← Finset.mul_sum]
    ring
  have hs : a • e ∈ admissible κ := fun i => by
    refine ⟨?_, fun q => mul_nonneg ha0.le ((he i).2.1 q), mul_nonneg ha0.le (he i).2.2⟩
    rw [hx]
    exact add_nonneg (sub_nonneg.2 ha1) (mul_nonneg ha0.le (he i).1)
  have hsI : a • e ∈ P.infected := by
    obtain ⟨j, q, hq, hi⟩ := hI
    exact ⟨j, q, mul_ne_zero ha0.ne' hq, hi⟩
  obtain ⟨u, hu0, hu, -⟩ := exists_unique_solution hP hs
  refine ⟨u, hu, hu0 ▸ hs, ?_, (stable_and_tendsto hP he hI hF).2 u hu (hu0 ▸ hs) (hu0 ▸ hsI)⟩
  rw [hu0]
  change dist (a • e) 0 < η
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ha0.le]
  exact (lt_div_iff₀ (norm_pos_iff.2 hne)).1 (ha.trans_le (min_le_right _ _))

end SIRS.Stages
