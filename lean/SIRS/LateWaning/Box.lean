module

public import SIRS.LateWaning.LyapunovV

@[expose] public section

/-!
# Two states of protection: solutions enter the region where `V` is defined

In a city with `δ₂ i ≤ ε i` the function `V` needs two upper bounds, `surplus ≤ h i` and
`surplus₂ ≤ k i` with `h i, k i < x* i`. For suitable `h`, `k` every admissible solution satisfies
them from some time on (`eventually_box`), and once they hold they stay true (`stays_box`).
-/

open Set Filter Topology

namespace SIRS.LateWaning

open ImmuneStages (admissible infected fractions adm_eq mem_inner)
open ImmuneStages.State (sum_eq_one hasDerivWithinAt_y hasDerivWithinAt_z₁ hasDerivWithinAt_z₂)

/-- The numbers `h < k` for one city; `g` is less than `e`. -/
theorem exists_bounds {γ e g X : ℝ} (hγ : 0 < γ) (g0 : 0 ≤ g) (hg : g < e) (X0 : 0 < X) :
    ∃ h k, 0 < h ∧ h < k ∧ k < X ∧ γ * X < (γ + e) * h - g * k := by
  have hγe : 0 < γ + e := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = (e - g) / (4 * (γ + e)) := ⟨_, rfl⟩
  have η0 : 0 < η := hη ▸ div_pos (sub_pos.2 hg) (by positivity)
  have h1 : 4 * (γ + e) * η = e - g := by rw [hη]; field_simp
  have η1 : η < 1 / 4 := by
    rw [hη, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨X * (1 - 2 * η), X * (1 - η), mul_pos X0 (by linarith),
    mul_lt_mul_of_pos_left (by linarith) X0, by linarith [mul_pos X0 η0], ?_⟩
  have h2 : 0 < X * ((e - g) / 2 + g * η) :=
    mul_pos X0 (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg g0 η0.le))
  have h3 : (γ + e) * (X * (1 - 2 * η)) - g * (X * (1 - η)) - γ * X
      = X * ((e - g) / 2 + g * η) := by linear_combination -(X / 2) * h1
  linarith

variable {ι : Type*}

/-- The conditions on the bounds `h`, `k`. -/
structure Bounds (P : Params ι) (e : State ι) (h k : ι → ℝ) : Prop where
  pos : ∀ i, 0 < h i
  lt : ∀ i, h i < k i
  lt_x : ∀ i, k i < e.x i
  drift : ∀ i, P.δ₂ i ≤ P.ε i → P.γ i * e.x i
    < (P.γ i + P.ε i) * h i - (P.ε i - P.δ₂ i) * (P.δ₁ i / (P.δ₁ i + P.δ₂ i)) * k i

/-- The bounds hold in every city with `δ₂ i ≤ ε i`. -/
def InBox (P : Params ι) (e : State ι) (h k : ι → ℝ) (s : State ι) : Prop :=
  ∀ i, P.δ₂ i ≤ P.ε i → surplus e s i ≤ h i ∧ surplus₂ P e s i ≤ k i

variable [Fintype ι] {P : Params ι} {e : State ι} {h k : ι → ℝ}

theorem exists_Bounds (hP : P.Valid) (he : e ∈ (fractions ι).inner) :
    ∃ h k, Bounds P e h k := by
  have : ∀ i, ∃ h k, 0 < h ∧ h < k ∧ k < e.x i ∧ (P.δ₂ i ≤ P.ε i → P.γ i * e.x i
      < (P.γ i + P.ε i) * h - (P.ε i - P.δ₂ i) * (P.δ₁ i / (P.δ₁ i + P.δ₂ i)) * k) := fun i => by
    have X0 := (mem_inner.1 he i).1
    have hc := hP.δ₁_pos i
    have hd := hP.δ₂_pos i
    by_cases hi : P.δ₂ i ≤ P.ε i
    · have h1 : P.δ₁ i / (P.δ₁ i + P.δ₂ i) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hi)
      obtain ⟨h, k, a, b, c, d⟩ := exists_bounds (hP.γ_pos i)
        (mul_nonneg (sub_nonneg.2 hi) (div_pos hc (add_pos hc hd)).le)
        (show (P.ε i - P.δ₂ i) * (P.δ₁ i / (P.δ₁ i + P.δ₂ i)) < P.ε i by linarith) X0
      exact ⟨h, k, a, b, c, fun _ => d⟩
    · exact ⟨e.x i / 3, e.x i / 2, by linarith, by linarith, by linarith, fun h => absurd h hi⟩
  choose h k h1 h2 h3 h4 using this
  exact ⟨h, k, h1, h2, h3, h4⟩

/-- The bounds divided by their values, so that both read `≤ 1`. -/
noncomputable def face (P : Params ι) (e : State ι) (h k : ι → ℝ) :
    {i // P.δ₂ i ≤ P.ε i} ⊕ {i // P.δ₂ i ≤ P.ε i} → State ι → ℝ :=
  Sum.elim (fun i s => surplus e s i / h i) fun i s => surplus₂ P e s i / k i

/-- The derivatives of `face`. -/
noncomputable def faceDot (P : Params ι) (h k : ι → ℝ) :
    {i // P.δ₂ i ≤ P.ε i} ⊕ {i // P.δ₂ i ≤ P.ε i} → State ι → ℝ :=
  Sum.elim (fun i s => (P.dz₁ s i + P.dz₂ s i) / h i)
    fun i s => (P.δ₁ i + P.δ₂ i) / P.δ₁ i * P.dz₂ s i / k i

theorem hasDerivWithinAt_face {u : ℝ → State ι} (hu : Solves P.field u)
    (l : {i // P.δ₂ i ≤ P.ε i} ⊕ {i // P.δ₂ i ≤ P.ε i}) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => face P e h k l (u τ)) (faceDot P h k l (u t)) (Ici 0) t := by
  rcases l with i | i
  · exact (((hasDerivWithinAt_z₁ (hu t ht) i.1).add
      (hasDerivWithinAt_z₂ (hu t ht) i.1)).sub_const _).div_const _
  · exact (hasDerivWithinAt_surplus₂ hu ht i.1).div_const _

/-- **The larger of the two ratios decreases** as long as it is at least `1`. -/
theorem faceDot_neg (hP : P.Valid) (hF : P.field e = 0) (hb : Bounds P e h k) {s : State ι}
    (hs : s ∈ admissible ι) (l : {i // P.δ₂ i ≤ P.ε i} ⊕ {i // P.δ₂ i ≤ P.ε i})
    (h1 : 1 ≤ face P e h k l s) (hmax : ∀ j, face P e h k j s ≤ face P e h k l s) :
    faceDot P h k l s < 0 := by
  rcases l with ⟨i, hi⟩ | ⟨i, hi⟩
  all_goals
    have hc := hP.δ₁_pos i
    have hd := hP.δ₂_pos i
    have hg := hP.γ_pos i
    have h0 := hb.pos i
    have hk := hb.lt i
    have k0 := h0.trans hk
    obtain ⟨-, k1, k2⟩ := Params.field_eq_zero_iff.1 hF i
    have hz : s.z₂ i - e.z₂ i = P.δ₁ i / (P.δ₁ i + P.δ₂ i) * surplus₂ P e s i := by
      unfold surplus₂; field_simp
    have hz' : s.z₁ i - e.z₁ i
        = surplus e s i - P.δ₁ i / (P.δ₁ i + P.δ₂ i) * surplus₂ P e s i := by
      rw [← hz]; unfold surplus; ring
  · have h2 : surplus₂ P e s i / k i ≤ surplus e s i / h i := hmax (Sum.inr ⟨i, hi⟩)
    replace h1 : 1 ≤ surplus e s i / h i := h1
    change (P.dz₁ s i + P.dz₂ s i) / h i < 0
    refine div_neg_of_neg_of_pos ?_ h0
    have hdr := hb.drift i hi
    obtain ⟨g, hgd⟩ : ∃ g, g = (P.ε i - P.δ₂ i) * (P.δ₁ i / (P.δ₁ i + P.δ₂ i)) := ⟨_, rfl⟩
    have g0 : 0 ≤ g := hgd ▸ mul_nonneg (sub_nonneg.2 hi) (by positivity)
    rw [← hgd] at hdr
    obtain ⟨q, hq⟩ : ∃ q, q = surplus e s i / h i := ⟨_, rfl⟩
    have hS : surplus e s i = q * h i := by rw [hq]; field_simp
    rw [← hq] at h1 h2
    have h3 := mul_le_mul_of_nonneg_left ((div_le_iff₀ k0).1 h2) g0
    have h4 : P.dz₁ s i + P.dz₂ s i
        = P.γ i * (s.y i - e.y i) - P.ε i * surplus e s i + g * surplus₂ P e s i := by
      simp only [Params.dz₁, Params.dz₂]
      rw [hgd]
      linear_combination k1 + k2 - P.ε i * hz' - P.δ₂ i * hz
    have h5 : s.y i - e.y i ≤ e.x i - surplus e s i := by
      linarith [add_sub_eq e s i, (hs i).1]
    have h6 := mul_le_mul_of_nonneg_left h5 hg.le
    have h7 : 0 ≤ (q - 1) * ((P.γ i + P.ε i) * h i - g * k i) := by
      refine mul_nonneg (by linarith) ?_
      have := mul_nonneg hg.le (h0.trans (hk.trans (hb.lt_x i))).le
      linarith
    rw [h4]
    rw [hS] at h6 ⊢
    linarith
  · have h2 : surplus e s i / h i ≤ surplus₂ P e s i / k i := hmax (Sum.inl ⟨i, hi⟩)
    replace h1 : 1 ≤ surplus₂ P e s i / k i := h1
    change (P.δ₁ i + P.δ₂ i) / P.δ₁ i * P.dz₂ s i / k i < 0
    refine div_neg_of_neg_of_pos ?_ k0
    have h4 : (P.δ₁ i + P.δ₂ i) / P.δ₁ i * P.dz₂ s i
        = (P.δ₁ i + P.δ₂ i) * (surplus e s i - surplus₂ P e s i) := by
      have h5 : P.dz₂ s i = P.δ₁ i * (surplus e s i - surplus₂ P e s i) := by
        have h6 : (P.δ₁ i + P.δ₂ i) * (P.δ₁ i / (P.δ₁ i + P.δ₂ i)) = P.δ₁ i := by field_simp
        simp only [Params.dz₂]
        linear_combination k2 + P.δ₁ i * hz' - P.δ₂ i * hz - surplus₂ P e s i * h6
      rw [h5]; field_simp
    rw [h4]
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    obtain ⟨q, hq⟩ : ∃ q, q = surplus₂ P e s i / k i := ⟨_, rfl⟩
    have hS : surplus₂ P e s i = q * k i := by rw [hq]; field_simp
    rw [← hq] at h1 h2
    have h3 := (div_le_iff₀ h0).1 h2
    have h5 := mul_lt_mul_of_pos_left hk (one_pos.trans_le h1)
    rw [hS]
    linarith

omit [Fintype ι] in
theorem inBox_iff (hb : Bounds P e h k) {s : State ι} :
    InBox P e h k s ↔ ∀ l, face P e h k l s ≤ 1 := by
  constructor
  · rintro hs (i | i)
    · exact (div_le_one (hb.pos i.1)).2 (hs i.1 i.2).1
    · exact (div_le_one ((hb.pos i.1).trans (hb.lt i.1))).2 (hs i.1 i.2).2
  · exact fun hs i hi => ⟨(div_le_one (hb.pos i)).1 (hs (Sum.inl ⟨i, hi⟩)),
      (div_le_one ((hb.pos i).trans (hb.lt i))).1 (hs (Sum.inr ⟨i, hi⟩))⟩

/-- Once the bounds hold, they stay true. -/
theorem stays_box (hP : P.Valid) (hF : P.field e = 0) (hb : Bounds P e h k) {u : ℝ → State ι}
    (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hs : InBox P e h k (u t₀)) {t : ℝ} (ht : t₀ ≤ t) : InBox P e h k (u t) :=
  (inBox_iff hb).2 fun l => le_of_faces_neg (d := faceDot P h k)
    (fun l _ ht => (hasDerivWithinAt_face hu l (ht₀.trans ht)).mono (Ici_subset_Ici.2 ht₀))
    (fun _ ht hle l hl => faceDot_neg hP hF hb (stays_admissible hP hu h0 (ht₀.trans ht)) l hl.ge
      fun j => (hle j).trans hl.ge) ((inBox_iff hb).1 hs) ht l

/-- Every admissible solution satisfies the bounds from some time on. -/
theorem eventually_box (hP : P.Valid) (hF : P.field e = 0) (hb : Bounds P e h k)
    {u : ℝ → State ι} (hu : Solves P.field u) (h0 : u 0 ∈ admissible ι) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → InBox P e h k (u t) := by
  have hc := P.contDiff_field.continuous
  have c₁ : ∀ i, Continuous fun s => P.dz₁ s i := fun i =>
    (ImmuneStages.State.continuous_z₁ i).comp hc
  have c₂ : ∀ i, Continuous fun s => P.dz₂ s i := fun i =>
    (ImmuneStages.State.continuous_z₂ i).comp hc
  obtain ⟨T, hT, h1⟩ := exists_lt_of_faces_neg (t₀ := 0) (c := 1) (f := face P e h k)
    (d := faceDot P h k) ImmuneStages.isCompact_admissible
    (by
      rintro (i | i)
      · exact (continuous_surplus i.1).div_const _
      · exact (continuous_surplus₂ i.1).div_const _)
    (by
      rintro (i | i)
      · exact ((c₁ i).add (c₂ i)).div_const _
      · exact (continuous_const.mul (c₂ i)).div_const _)
    (fun s hs l => faceDot_neg hP hF hb hs l) (fun t ht => stays_admissible hP hu h0 ht)
    fun l t ht => hasDerivWithinAt_face hu l ht
  exact ⟨T, hT, fun t ht => stays_box hP hF hb hu h0 hT ((inBox_iff hb).2 fun l => (h1 l).le) ht⟩

/-- States with positive fractions that satisfy the bounds lie in `region`. -/
theorem mem_region {s : State ι} (hs : s ∈ (fractions ι).inner) (hB : InBox P e h k s) :
    s ∈ region P e h k := by
  have h1 := mem_inner.1 hs
  exact ⟨fun i => ⟨(h1 i).1.le, (h1 i).2.1.le, (h1 i).2.2.1.le, (h1 i).2.2.2.le⟩,
    fun i => ⟨(h1 i).1, (h1 i).2.1, hB i, fun _ => (h1 i).2.2⟩⟩

/-- States close to the equilibrium have positive fractions and satisfy the bounds. -/
theorem box_mem_nhds (he : e ∈ (fractions ι).inner) (hb : Bounds P e h k) :
    {s | s ∈ (fractions ι).inner ∧ InBox P e h k s} ∈ 𝓝 e := by
  have h1 : ∀ᶠ s in 𝓝 e, ∀ i, surplus e s i < h i ∧ surplus₂ P e s i < k i :=
    eventually_all.2 fun i => by
      refine ((continuous_surplus i).tendsto e |>.eventually_lt_const ?_).and
        ((continuous_surplus₂ i).tendsto e |>.eventually_lt_const ?_)
      · simpa [surplus] using hb.pos i
      · simpa [surplus₂] using (hb.pos i).trans (hb.lt i)
  filter_upwards [(fractions ι).isOpen_inner.mem_nhds he, h1] with s hs hs'
  exact ⟨hs, fun i _ => ⟨(hs' i).1.le, (hs' i).2.le⟩⟩

end SIRS.LateWaning
