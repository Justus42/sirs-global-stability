module

public import SIRS.Unified.LyapunovV
public import SIRS.Unordered.Model
public import SIRS.Unordered.Tools

@[expose] public section

/-!
# From functions for single cities to the network, for `1 < R0`

`CityV`: a function `v` of the numbers `x, y, z` of one city whose derivative satisfies a certain inequality
for every force of infection `f` in a set `Fs`. The weighted sum of such functions decreases along the
network (`sum_decreases`). Hence

* `stable_of_cityV`: the endemic equilibrium is stable if every city has such a function near it;
* `tendsto_of_cityV`: it attracts all solutions with infection if every city has one, with compact sublevel
  sets, on a set of states that such solutions enter and do not leave.
-/

open Set Filter Topology

namespace SIRS.Unified.Unordered

/-- `v` is a suitable function for one city with equilibrium `X, Y, Z`, on the states in `Dom` and for the
forces of infection in `Fs`. The functions `vx, vy, vz` are its partial derivatives. -/
structure CityV (γ δ ν μS μI μR X Y Z : ℝ) (Dom : Set (ℝ × ℝ × ℝ)) (Fs : Set ℝ)
    (v vx vy vz : ℝ × ℝ × ℝ → ℝ) : Prop where
  pos : ∀ p ∈ Dom, 0 < p.1 ∧ 0 < p.2.1
  cont : ContinuousOn v Dom
  contx : ContinuousOn vx Dom
  conty : ContinuousOn vy Dom
  contz : ContinuousOn vz Dom
  deriv : ∀ {x y z : ℝ → ℝ} {x' y' z' : ℝ} {S : Set ℝ} {t : ℝ}, HasDerivWithinAt x x' S t →
    HasDerivWithinAt y y' S t → HasDerivWithinAt z z' S t → (x t, y t, z t) ∈ Dom →
    HasDerivWithinAt (fun τ => v (x τ, y τ, z τ)) (vx (x t, y t, z t) * x' + vy (x t, y t, z t) * y'
      + vz (x t, y t, z t) * z') S t
  diss : ∀ x y z f : ℝ, (x, y, z) ∈ Dom → f ∈ Fs →
    vx (x, y, z) * (μS * (1 - x) - ν * x + δ * z - x * f) + vy (x, y, z) * (x * f - (γ + μI) * y)
        + vz (x, y, z) * (γ * y + ν * x - (δ + μR) * z)
      ≤ (X - x * Y / y) * f + (γ + μI) * Y * (Real.log (x / X) - y / Y + 1) ∧
    ((x, y, z) ≠ (X, Y, Z) →
      vx (x, y, z) * (μS * (1 - x) - ν * x + δ * z - x * f) + vy (x, y, z) * (x * f - (γ + μI) * y)
        + vz (x, y, z) * (γ * y + ν * x - (δ + μR) * z)
      < (X - x * Y / y) * f + (γ + μI) * Y * (Real.log (x / X) - y / Y + 1))

variable {ι : Type*}

/-- The numbers of city `i`. -/
def cityAt (s : State ι) (i : ι) : ℝ × ℝ × ℝ := (s.x i, s.y i, s.z i)

theorem continuous_cityAt (i : ι) : Continuous fun s : State ι => cityAt s i :=
  (State.continuous_x i).prodMk ((State.continuous_y i).prodMk (State.continuous_z i))

variable [Fintype ι] {P : Params ι} {e s : State ι}

/-- The force of infection on city `i`. -/
def force (P : Params ι) (s : State ι) (i : ι) : ℝ := ∑ j, P.W i j * P.g i j (s.y j)

theorem continuous_force (hP : Valid P) (i : ι) : Continuous fun s => force P s i :=
  continuous_finsetSum _ fun j _ => continuous_const.mul
    ((hP.saturating i j).lipschitz.continuous.comp (State.continuous_y j))

/-- The infection terms of one city. -/
theorem infection_sum_le (hP : Valid P) (hin : ∀ i, 0 < e.x i ∧ 0 < e.y i)
    (hF : P.field e = 0) (hs : ∀ i, 0 < s.x i ∧ 0 < s.y i) (i : ι) :
    (e.x i - s.x i * e.y i / s.y i) * force P s i
        + (P.γ i + P.μI i) * e.y i * (Real.log (s.x i / e.x i) - s.y i / e.y i + 1)
      ≤ ∑ j, e.x i * (P.W i j * P.g i j (e.y j))
          * (hfun (s.y j / e.y j) - hfun (s.y i / e.y i)) := by
  have X0 := (hin i).1
  have h2 : e.x i * ∑ j, P.W i j * P.g i j (e.y j) - (P.γ i + P.μI i) * e.y i = 0 :=
    congrFun (congrArg (fun s => s.2.1) hF) i
  have h3 : ∑ j, e.x i * (P.W i j * P.g i j (e.y j))
        * (Real.log (s.x i / e.x i) + P.g i j (s.y j) / P.g i j (e.y j)
          - s.x i / e.x i * (P.g i j (s.y j) / P.g i j (e.y j)) / (s.y i / e.y i)
          - s.y i / e.y i + 1)
      ≤ ∑ j, e.x i * (P.W i j * P.g i j (e.y j))
        * (hfun (s.y j / e.y j) - hfun (s.y i / e.y i)) := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ?_
    · have hg := hP.saturating i j
      have h4 := infection_term (div_pos (hs i).1 X0)
        (div_pos (hg.pos (hs j).2) (hg.pos (hin j).2)) (div_pos (hs i).2 (hin i).2)
      linarith [hg.hfun_le (hs j).2 (hin j).2]
    · exact mul_nonneg X0.le (mul_nonneg (hP.irreducible.nonneg i j)
        ((hP.saturating i j).pos (hin j).2).le)
  have h4 : ∑ j, e.x i * (P.W i j * P.g i j (e.y j))
        * (Real.log (s.x i / e.x i) + P.g i j (s.y j) / P.g i j (e.y j)
          - s.x i / e.x i * (P.g i j (s.y j) / P.g i j (e.y j)) / (s.y i / e.y i)
          - s.y i / e.y i + 1)
      = (e.x i * ∑ j, P.W i j * P.g i j (e.y j)) * (Real.log (s.x i / e.x i) - s.y i / e.y i + 1)
        + (e.x i - s.x i * e.y i / s.y i) * ∑ j, P.W i j * P.g i j (s.y j) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hP.saturating i j).pos (hin j).2
    have := (hin i).2
    have := (hs i).2
    field_simp
    ring
  rw [h4, sub_eq_zero.1 h2] at h3
  unfold force
  linarith

/-- The derivative of `∑ i, c i * v i` along the network. -/
def netD (P : Params ι) (c : ι → ℝ) (vx vy vz : ι → ℝ × ℝ × ℝ → ℝ) (s : State ι) : ℝ :=
  ∑ i, c i * (vx i (cityAt s i) * (P.field s).x i + vy i (cityAt s i) * (P.field s).y i
    + vz i (cityAt s i) * (P.field s).z i)

variable {Dom : ι → Set (ℝ × ℝ × ℝ)} {Fs : ι → Set ℝ} {v vx vy vz : ι → ℝ × ℝ × ℝ → ℝ} {c : ι → ℝ}

/-- **The sum decreases.** -/
theorem sum_decreases (hP : Valid P) (hin : ∀ i, 0 < e.x i ∧ 0 < e.y i) (hF : P.field e = 0)
    (hv : ∀ i, CityV (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i)
      (Dom i) (Fs i) (v i) (vx i) (vy i) (vz i)) (hc0 : ∀ i, 0 < c i)
    (hc : ∀ i, ∑ j, c i * (e.x i * (P.W i j * P.g i j (e.y j)))
      = ∑ j, c j * (e.x j * (P.W j i * P.g j i (e.y i))))
    (hs : ∀ i, cityAt s i ∈ Dom i) (hf : ∀ i, force P s i ∈ Fs i) (hne : s ≠ e) :
    netD P c vx vy vz s < 0 := by
  have hs0 : ∀ i, 0 < s.x i ∧ 0 < s.y i := fun i => (hv i).pos _ (hs i)
  have h1 := sum_balanced hc fun j => hfun (s.y j / e.y j)
  have h2 : ∑ i, c i * ((e.x i - s.x i * e.y i / s.y i) * force P s i
      + (P.γ i + P.μI i) * e.y i * (Real.log (s.x i / e.x i) - s.y i / e.y i + 1)) ≤ 0 := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (infection_sum_le hP hin hF hs0 i) (hc0 i).le).trans (le_of_eq ?_)
    simpa only [Finset.mul_sum, ← mul_assoc] using h1
  refine lt_of_lt_of_le ?_ h2
  obtain ⟨i, hi⟩ : ∃ i, cityAt s i ≠ cityAt e i := by
    by_contra! h
    exact hne (State.ext fun i => ⟨congrArg Prod.fst (h i), congrArg (fun p => p.2.1) (h i),
      congrArg (fun p => p.2.2) (h i)⟩)
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
      ((hv i).diss _ _ _ _ (hs i) (hf i)).1 (hc0 i).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (((hv i).diss _ _ _ _ (hs i) (hf i)).2 hi) (hc0 i)⟩

theorem netD_self (hF : P.field e = 0) : netD P c vx vy vz e = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (P.field e).x i = 0 := by rw [hF]; rfl
  have h2 : (P.field e).y i = 0 := by rw [hF]; rfl
  have h3 : (P.field e).z i = 0 := by rw [hF]; rfl
  rw [h1, h2, h3]; ring

theorem hasDeriv_sum
    (hv : ∀ i, CityV (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i)
      (Dom i) (Fs i) (v i) (vx i) (vy i) (vz i)) {u : ℝ → State ι} (hu : Solves P.field u) {t : ℝ}
    (ht : 0 ≤ t) (hs : ∀ i, cityAt (u t) i ∈ Dom i) :
    HasDerivWithinAt (fun τ => ∑ i, c i * v i (cityAt (u τ) i)) (netD P c vx vy vz (u t))
      (Ici 0) t :=
  HasDerivWithinAt.fun_sum fun i _ => ((hv i).deriv (State.hasDerivWithinAt_x (hu t ht) i)
    (State.hasDerivWithinAt_y (hu t ht) i) (State.hasDerivWithinAt_z (hu t ht) i) (hs i)).const_mul _

theorem continuousOn_sum
    (hv : ∀ i, CityV (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i)
      (Dom i) (Fs i) (v i) (vx i) (vy i) (vz i)) :
    ContinuousOn (fun s : State ι => ∑ i, c i * v i (cityAt s i)) {s | ∀ i, cityAt s i ∈ Dom i} :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    ((hv i).cont.comp (continuous_cityAt i).continuousOn fun _ hs => hs i)

theorem continuousOn_netD (hP : Valid P)
    (hv : ∀ i, CityV (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i)
      (Dom i) (Fs i) (v i) (vx i) (vy i) (vz i)) :
    ContinuousOn (netD P c vx vy vz) {s | ∀ i, cityAt s i ∈ Dom i} := by
  have cF := hP.continuous_field
  have hm : ∀ i, MapsTo (fun s : State ι => cityAt s i) {s | ∀ i, cityAt s i ∈ Dom i} (Dom i) :=
    fun i _ hs => hs i
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    (((((hv i).contx.comp (continuous_cityAt i).continuousOn (hm i)).mul
      ((State.continuous_x i).comp cF).continuousOn).add
      (((hv i).conty.comp (continuous_cityAt i).continuousOn (hm i)).mul
        ((State.continuous_y i).comp cF).continuousOn)).add
      (((hv i).contz.comp (continuous_cityAt i).continuousOn (hm i)).mul
        ((State.continuous_z i).comp cF).continuousOn))

/-- Weights `c i > 0` for the sum. -/
theorem exists_weights (hP : Valid P) (hin : ∀ i, 0 < e.x i ∧ 0 < e.y i) [Nonempty ι] :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ i, ∑ j, c i * (e.x i * (P.W i j * P.g i j (e.y j)))
      = ∑ j, c j * (e.x j * (P.W j i * P.g j i (e.y i))) :=
  exists_balancing_weights (A := fun i j => e.x i * (P.W i j * P.g i j (e.y j))) hP.irreducible
    (fun i j => mul_nonneg (hin i).1.le (mul_nonneg (hP.irreducible.nonneg i j)
      ((hP.saturating i j).pos (hin j).2).le))
    fun i j h => mul_pos (hin i).1 (mul_pos h ((hP.saturating i j).pos (hin j).2))

/-- **Stability** from functions for the single cities near the equilibrium. -/
theorem stable_of_cityV (hP : Valid P) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) (hv : ∀ i, ∃ Dom Fs v vx vy vz,
      CityV (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i)
        Dom Fs v vx vy vz ∧ Fs ∈ 𝓝 (force P e i) ∧
      (∀ᶠ p in 𝓝 (e.x i, e.y i, e.z i), (P.μS i = 0 → p.1 + p.2.1 + p.2.2 = 1) → p ∈ Dom) ∧
      ∀ p ∈ Dom, p ≠ (e.x i, e.y i, e.z i) → v (e.x i, e.y i, e.z i) < v p) :
    StableIn P.field P.admissible e := by
  have hin := fun i => (⟨(inner_of_equilibrium hP he hI hF i).1,
    (inner_of_equilibrium hP he hI hF i).2.1⟩ : 0 < e.x i ∧ 0 < e.y i)
  have : Nonempty ι := ⟨hI.choose⟩
  obtain ⟨c, hc0, hc⟩ := exists_weights hP hin
  choose Dom Fs v vx vy vz hv hFs hnear hpos using hv
  let U : Set (State ι) := {s | ∀ i, ((P.μS i = 0 → s.x i + s.y i + s.z i = 1) →
    cityAt s i ∈ Dom i) ∧ force P s i ∈ Fs i}
  have hU : U ∈ 𝓝 e := eventually_all.2 fun i =>
    ((continuous_cityAt i).continuousAt.eventually (hnear i)).and
      ((continuous_force hP i).continuousAt.eventually (hFs i))
  have hUD : ∀ s ∈ U ∩ P.admissible, ∀ i, cityAt s i ∈ Dom i := fun s hs i =>
    (hs.1 i).1 (hs.2 i).2.2.2
  refine stableIn_of_local (isClosed_admissible P) he hU
    (L := fun s => ∑ i, c i * v i (cityAt s i)) (D := netD P c vx vy vz)
    ((continuousOn_sum hv).mono hUD) (fun s hs hne => ?_) (fun s hs => ?_)
    (fun u hu h0 t ht => stays_admissible hP hu h0 ht)
    fun u hu t ht hs => hasDeriv_sum hv hu ht (hUD _ hs)
  · obtain ⟨i, hi⟩ : ∃ i, cityAt s i ≠ cityAt e i := by
      by_contra! h
      exact hne (State.ext fun i => ⟨congrArg Prod.fst (h i), congrArg (fun p => p.2.1) (h i),
        congrArg (fun p => p.2.2) (h i)⟩)
    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hc0 j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hpos i _ (hUD s hs i) hi) (hc0 i)⟩
    by_cases h : cityAt s j = cityAt e j
    · exact (congrArg (v j) h).ge
    · exact (hpos j _ (hUD s hs j) h).le
  · by_cases h : s = e
    · rw [h, netD_self hF]
    · exact (sum_decreases hP hin hF hv hc0 hc (hUD s hs) (fun i => (hs.1 i).2) h).le

/-- **Convergence** from functions for the single cities on all states with positive numbers. -/
theorem tendsto_of_cityV (hP : Valid P) (he : e ∈ P.admissible) (hI : e ∈ infected ι)
    (hF : P.field e = 0) (hv : ∀ i, ∃ Dom v vx vy vz,
      CityV (P.γ i) (P.δ i) (P.ν i) (P.μS i) (P.μI i) (P.μR i) (e.x i) (e.y i) (e.z i)
        Dom (Ici 0) v vx vy vz ∧
      (∀ u, Solves P.field u → u 0 ∈ P.admissible → u 0 ∈ infected ι →
        (cityAt (u 0) i ∈ Dom → ∀ t, 0 ≤ t → cityAt (u t) i ∈ Dom) ∧
        ∃ T, ∀ t, T ≤ t → cityAt (u t) i ∈ Dom) ∧
      (∀ p ∈ Dom, 0 ≤ v p) ∧ ∀ b, ∃ K ⊆ Dom, IsCompact K ∧ ∀ p ∈ Dom, v p ≤ b → p ∈ K)
    {u : ℝ → State ι} (hu : Solves P.field u) (h0 : u 0 ∈ P.admissible) (h1 : u 0 ∈ infected ι) :
    Tendsto u atTop (𝓝 e) := by
  have hin := fun i => (⟨(inner_of_equilibrium hP he hI hF i).1,
    (inner_of_equilibrium hP he hI hF i).2.1⟩ : 0 < e.x i ∧ 0 < e.y i)
  have : Nonempty ι := ⟨hI.choose⟩
  obtain ⟨c, hc0, hc⟩ := exists_weights hP hin
  choose Dom v vx vy vz hv henter hnn hcomp using hv
  let G : Set (State ι) := {s | ∀ i, cityAt s i ∈ Dom i} ∩ P.admissible
  choose T hT using fun i => (henter i u hu h0 h1).2
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, 0 ≤ t₀ ∧ ∀ i, T i ≤ t₀ :=
    ⟨∑ i, |T i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |T i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))⟩
  refine tendsto_of_strict (G := G) (L := fun s => ∑ i, c i * v i (cityAt s i))
    (D := netD P c vx vy vz) (t₀ := t₀) ((continuousOn_sum hv).mono inter_subset_left)
    ((continuousOn_netD hP hv).mono inter_subset_left) (fun b => ?_)
    (fun s hs hne => sum_decreases hP hin hF hv hc0 hc hs.1
      (fun i => force_nonneg hP (fun j => (hs.2 j).2.1) i) hne) (netD_self hF) (fun s hs => ?_)
    fun t ht => ?_
  · -- compact sublevel sets
    choose K hKD hK hKb using fun i => hcomp i (b / c i)
    let φ : (ι → ℝ × ℝ × ℝ) → State ι := fun p =>
      (fun i => (p i).1, fun i => (p i).2.1, fun i => (p i).2.2)
    have hφ : Continuous φ := by fun_prop
    refine ⟨φ '' (univ.pi K) ∩ P.admissible, ?_, ((isCompact_univ_pi hK).image hφ).inter_right
      (isClosed_admissible P), fun s hs hsb => ⟨⟨cityAt s, fun i _ => hKb i _ (hs.1 i) ?_, rfl⟩,
        hs.2⟩⟩
    · rintro s ⟨⟨p, hp, rfl⟩, hs⟩
      exact ⟨fun i => hKD i (hp i (mem_univ i)), hs⟩
    · rw [le_div_iff₀' (hc0 i)]
      exact (Finset.single_le_sum (f := fun i => c i * v i (cityAt s i))
        (fun i _ => mul_nonneg (hc0 i).le (hnn i _ (hs.1 i))) (Finset.mem_univ i)).trans hsb
  · obtain ⟨w, hw0, hw, -⟩ := exists_unique_solution hP hs.2
    have hwI : w 0 ∈ infected ι := by
      obtain ⟨i⟩ := this
      rw [hw0]
      exact ⟨i, ((hv i).pos _ (hs.1 i)).2.ne'⟩
    refine ⟨w, hw0, fun t ht => ?_⟩
    have h2 : w t ∈ G := ⟨fun i => (henter i w hw (hw0 ▸ hs.2) hwI).1 (by rw [hw0]; exact hs.1 i) t ht,
      stays_admissible hP hw (hw0 ▸ hs.2) ht⟩
    exact ⟨h2, hasDeriv_sum hv hw ht h2.1⟩
  · have ht0 : 0 ≤ t := ht₀.1.trans ht
    have h2 : u t ∈ G := ⟨fun i => hT i t ((ht₀.2 i).trans ht), stays_admissible hP hu h0 ht0⟩
    exact ⟨h2, (hasDeriv_sum hv hu ht0 h2.1).mono (Ici_subset_Ici.2 ht₀.1)⟩

end SIRS.Unified.Unordered
