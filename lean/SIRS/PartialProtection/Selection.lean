module

public import SIRS.PartialProtection.NotBoth

@[expose] public section

/-!
# A continuous choice of `β`

Satz B in `verallgemeinerung/schutzverlauf-zwei-schritte-lean/BEWEIS.md`: there is a continuous function `β` of the curve such that
`phi` is negative at every point except the equilibrium.
-/

open Set Filter Topology

namespace SIRS.PartialProtection

open Real

/-- The susceptibility as a function of the point. -/
def xOf (η a b : ℝ) : ℝ := (1 - η) * a + η * b

/-- The fully protected fraction as a function of the point. -/
def wOf (η μ e a b : ℝ) : ℝ := 1 - μ * ((xOf η a b - 1) + e * (b - 1))

/-- `phi` as a function of the point. -/
noncomputable def Phi (η μ e a b β : ℝ) : ℝ := phi a b (wOf η μ e a b) (xOf η a b) β

/-- The curve through a point. -/
noncomputable def curve (k a b : ℝ) : ℝ := log a - k * log b

/-- The admissible points. -/
structure Adm (η μ e a b : ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  w_nonneg : 0 ≤ wOf η μ e a b

variable {η μ e k : ℝ}

theorem Adm.pt {a b : ℝ} (H : Adm η μ e a b) : Pt η μ e a b (wOf η μ e a b) (xOf η a b) :=
  ⟨H.a_pos, H.b_pos, H.w_nonneg, rfl, rfl⟩

theorem curve_one (k : ℝ) : curve k 1 1 = 0 := by simp [curve]

/-- Two points of a curve, in the form in which `not_both` uses them. -/
theorem curve_le (hk : 1 < k) {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (h : curve k a₁ b₁ = curve k a₂ b₂) (hb : b₁ ≤ b₂) : a₁ * b₂ ≤ a₂ * b₁ := by
  have h1 := log_le_log hb₁ hb
  unfold curve at h
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul ha₁.ne' hb₂.ne', log_mul ha₂.ne' hb₁.ne']
  nlinarith [mul_nonneg (sub_pos.2 hk).le (sub_nonneg.2 h1)]

theorem Phi_affine (a b β : ℝ) : Phi η μ e a b β = Phi η μ e a b 0 + β * (Phi η μ e a b 1 - Phi η μ e a b 0) := by
  unfold Phi phi; ring

/-! ## Compactness -/

/-- The points near the curves `-R ≤ q ≤ R`, with a `β` that they exclude. -/
def excluded (η μ e k R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {v | Adm η μ e v.1 v.2.1 ∧ |curve k v.1 v.2.1| ≤ R ∧ v.2.2 ∈ Icc 0 (1 / η) ∧ 0 ≤ Phi η μ e v.1 v.2.1 v.2.2}

theorem exp_large {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (B : ℝ) : ∃ s₀ > 0, ∀ s, s₀ ≤ s → B + s < A * exp (c * s) := by
  refine ⟨max 1 (2 * (|B| + 1) / (A * c ^ 2)), lt_max_of_lt_left one_pos, fun s hs => ?_⟩
  have h1 : 1 ≤ s := (le_max_left _ _).trans hs
  have h2 := (le_max_right _ _).trans hs
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg (x := c * s) (by positivity)) hA.le
  have h4 : 0 < A * (c * s) := by positivity
  have h5 := le_abs_self B
  have h6 := abs_nonneg B
  nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ s by linarith), mul_nonneg h6 (show 0 ≤ s - 1 by linarith)]

theorem wOf_le (C : Consts η μ e) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : wOf η μ e a b ≤ 1 + μ * (1 + e) := by
  have h1 : 0 < xOf η a b := add_pos (mul_pos (sub_pos.2 C.η_lt) ha) (mul_pos C.η_pos hb)
  unfold wOf
  nlinarith [C.μ_pos, mul_pos C.μ_pos h1, mul_pos C.μ_pos (mul_pos C.e_pos hb)]

/-- On the curves `-R ≤ q ≤ R` nothing is excluded for small `b`. -/
theorem exists_b_lower (C : Consts η μ e) (hk : 1 < k) {R : ℝ} (hR : 0 ≤ R) :
    ∃ b₀ > 0, ∀ v ∈ excluded η μ e k R, b₀ ≤ v.2.1 := by
  have hη := C.η_pos
  obtain ⟨s₁, -, h₁⟩ := exp_large (A := exp (-R)) (c := k - 1) (exp_pos _) (by linarith) (1 + μ * (1 + e) - log η)
  obtain ⟨s₂, -, h₂⟩ := exp_large (A := 1 / η) (c := 1) (by positivity) one_pos
    (1 + μ * (1 + e) - log η + (1 - η) / η)
  refine ⟨exp (-(max (max s₁ s₂) R)), exp_pos _, ?_⟩
  rintro ⟨a, b, β⟩ ⟨H, hq, hβ, hΦ⟩
  have ha : 0 < a := H.a_pos
  have hb : 0 < b := H.b_pos
  simp only at hq hβ hΦ ⊢
  by_contra! hlt
  rw [← log_lt_iff_lt_exp hb] at hlt
  set s := -log b with hs
  have hs1 : s₁ ≤ s := by linarith [(le_max_left s₁ s₂).trans (le_max_left _ R)]
  have hs2 : s₂ ≤ s := by linarith [(le_max_right s₁ s₂).trans (le_max_left _ R)]
  have hs3 : R ≤ s := by linarith [le_max_right (max s₁ s₂) R]
  have hla : log a ≤ R - k * s := by
    have h := (abs_le.1 hq).2
    unfold curve at h
    rw [hs]; linarith
  have ha1 : a ≤ 1 := by
    rw [← log_nonpos_iff ha.le]; nlinarith
  have hb1 : b ≤ 1 := by
    rw [← log_nonpos_iff hb.le]; linarith
  have hX : 0 < xOf η a b := H.pt.X_pos C
  have hw := wOf_le C ha hb
  have hw1 : 1 ≤ wOf η μ e a b := by
    have h1 : xOf η a b ≤ 1 := by unfold xOf; nlinarith [C.η_lt]
    unfold wOf
    nlinarith [mul_nonneg C.μ_pos.le (sub_nonneg.2 h1), mul_nonneg C.μ_pos.le (mul_nonneg C.e_pos.le (sub_nonneg.2 hb1))]
  have hlX : -log (xOf η a b) ≤ -log η + s := by
    have h1 : log (η * b) ≤ log (xOf η a b) := log_le_log (by positivity) (by
      unfold xOf; nlinarith [mul_pos (sub_pos.2 C.η_lt) ha])
    rw [log_mul hη.ne' hb.ne'] at h1
    linarith
  have ht : exp (-R) * exp ((k - 1) * s) ≤ b / a := by
    rw [← exp_add, ← le_log_iff_exp_le (by positivity), log_div hb.ne' ha.ne']
    linarith
  have h0 : Phi η μ e a b 0 < 0 := by
    have h3 := h₁ s hs1
    have e1 : Phi η μ e a b 0 = wOf η μ e a b - b / a - log (xOf η a b) := by unfold Phi phi; ring
    linarith
  have h1 : Phi η μ e a b (1 / η) < 0 := by
    have h3 := h₂ s hs2
    have e1 : Phi η μ e a b (1 / η) = wOf η μ e a b - wOf η μ e a b * (1 / η * (1 / b)) + (1 - η) / η -
        log (xOf η a b) := by
      have h4 : b / a * (1 - 1 / η * xOf η a b / b) = -((1 - η) / η) := by unfold xOf; field_simp; ring
      unfold Phi phi; rw [h4]; ring
    have h5 : exp (1 * s) = 1 / b := by rw [one_mul, hs, exp_neg, exp_log hb, one_div]
    rw [h5] at h3
    have h6 := mul_le_mul_of_nonneg_right hw1 (show 0 ≤ 1 / η * (1 / b) by positivity)
    linarith
  have h2 := Phi_affine (η := η) (μ := μ) (e := e) a b β
  have h3 := Phi_affine (η := η) (μ := μ) (e := e) a b (1 / η)
  obtain ⟨hβ0, hβ1⟩ := hβ
  rcases le_or_gt (Phi η μ e a b 1 - Phi η μ e a b 0) 0 with h4 | h4
  · linarith [mul_nonpos_of_nonneg_of_nonpos hβ0 h4]
  · linarith [mul_le_mul_of_nonneg_right hβ1 h4.le]

theorem isCompact_excluded (C : Consts η μ e) (hk : 1 < k) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (excluded η μ e k R) ∧
      ContinuousOn (fun v : ℝ × ℝ × ℝ => curve k v.1 v.2.1) (excluded η μ e k R) := by
  obtain ⟨b₀, hb₀, hlow⟩ := exists_b_lower C hk hR
  have hη := C.η_pos
  set a₀ := exp (-R + k * log b₀) with ha₀
  have ha₀0 : 0 < a₀ := exp_pos _
  set B := 1 / μ + 1 + e with hB
  have hB0 : 0 < B := by have := C.μ_pos; have := C.e_pos; positivity
  set box : Set (ℝ × ℝ × ℝ) := Icc a₀ (B / (1 - η)) ×ˢ Icc b₀ (B / η) ×ˢ Icc 0 (1 / η) with hbox
  have hboxc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : excluded η μ e k R ⊆ box := by
    rintro ⟨a, b, β⟩ h
    have hbl : b₀ ≤ b := hlow _ h
    obtain ⟨H, hq, hβ, hΦ⟩ := h
    have ha : 0 < a := H.a_pos
    have hb : 0 < b := H.b_pos
    have hsum : (1 - η) * a + η * b + e * b ≤ B := by
      have h1 := H.w_nonneg
      simp only [wOf, xOf] at h1
      have h2 : μ * ((1 - η) * a + η * b - 1 + e * (b - 1)) ≤ μ * (1 / μ) := by
        rw [mul_one_div_cancel C.μ_pos.ne']; linarith
      have h3 := le_of_mul_le_mul_left h2 C.μ_pos
      rw [hB]; linarith
    have h1 := mul_pos (sub_pos.2 C.η_lt) ha
    have h2 := mul_pos hη hb
    have h3 := mul_pos C.e_pos hb
    refine ⟨⟨?_, ?_⟩, ⟨hbl, ?_⟩, hβ⟩
    · change a₀ ≤ a
      rw [ha₀, ← le_log_iff_exp_le ha]
      have h4 := (abs_le.1 hq).1
      simp only [curve] at h4
      have h5 := mul_le_mul_of_nonneg_left (log_le_log hb₀ hbl) (show 0 ≤ k by linarith)
      linarith
    · change a ≤ B / (1 - η)
      rw [le_div_iff₀ (sub_pos.2 C.η_lt)]; linarith
    · change b ≤ B / η
      rw [le_div_iff₀ hη]; linarith
  have hpos : ∀ v ∈ box, 0 < v.1 ∧ 0 < v.2.1 := fun v hv => ⟨ha₀0.trans_le hv.1.1, hb₀.trans_le hv.2.1.1⟩
  have hXpos : ∀ v ∈ box, xOf η v.1 v.2.1 ≠ 0 := fun v hv =>
    (add_pos (mul_pos (sub_pos.2 C.η_lt) (hpos v hv).1) (mul_pos hη (hpos v hv).2)).ne'
  have ca : ContinuousOn (fun v : ℝ × ℝ × ℝ => v.1) box := by fun_prop
  have cb : ContinuousOn (fun v : ℝ × ℝ × ℝ => v.2.1) box := by fun_prop
  have cβ : ContinuousOn (fun v : ℝ × ℝ × ℝ => v.2.2) box := by fun_prop
  have cX : ContinuousOn (fun v : ℝ × ℝ × ℝ => xOf η v.1 v.2.1) box := by unfold xOf; fun_prop
  have cw : ContinuousOn (fun v : ℝ × ℝ × ℝ => wOf η μ e v.1 v.2.1) box := by unfold wOf xOf; fun_prop
  have cq : ContinuousOn (fun v : ℝ × ℝ × ℝ => curve k v.1 v.2.1) box :=
    (ca.log fun v hv => (hpos v hv).1.ne').sub (continuousOn_const.mul (cb.log fun v hv => (hpos v hv).2.ne'))
  have cΦ : ContinuousOn (fun v : ℝ × ℝ × ℝ => Phi η μ e v.1 v.2.1 v.2.2) box :=
    ((cw.mul (continuousOn_const.sub (cβ.div cb fun v hv => (hpos v hv).2.ne'))).sub
      ((cb.div ca fun v hv => (hpos v hv).1.ne').mul
        (continuousOn_const.sub ((cβ.mul cX).div cb fun v hv => (hpos v hv).2.ne')))).sub (cX.log hXpos)
  have e1 : excluded η μ e k R = (box ∩ (fun v => wOf η μ e v.1 v.2.1) ⁻¹' Ici 0) ∩
      ((box ∩ (fun v => |curve k v.1 v.2.1|) ⁻¹' Iic R) ∩ (box ∩ (fun v => Phi η μ e v.1 v.2.1 v.2.2) ⁻¹' Ici 0)) := by
    ext v
    constructor
    · intro h
      exact ⟨⟨hsub h, h.1.w_nonneg⟩, ⟨hsub h, h.2.1⟩, hsub h, h.2.2.2⟩
    · rintro ⟨⟨h1, h2⟩, ⟨-, h3⟩, -, h4⟩
      exact ⟨⟨(hpos v h1).1, (hpos v h1).2, h2⟩, h3, h1.2.2, h4⟩
  refine ⟨?_, cq.mono hsub⟩
  refine hboxc.of_isClosed_subset ?_ hsub
  rw [e1]
  exact (cw.preimage_isClosed_of_isClosed hboxc.isClosed isClosed_Ici).inter
    ((cq.abs.preimage_isClosed_of_isClosed hboxc.isClosed isClosed_Iic).inter
      (cΦ.preimage_isClosed_of_isClosed hboxc.isClosed isClosed_Ici))

/-! ## The admissible values of `β` -/

/-- `β` is strictly admissible on the whole curve `q`. -/
def Good (η μ e k q β : ℝ) : Prop :=
  β ∈ Icc 0 (1 / η) ∧ ∀ a b, Adm η μ e a b → curve k a b = q → Phi η μ e a b β < 0

theorem Good.convex (q : ℝ) : Convex ℝ {β | Good η μ e k q β} := by
  intro β hβ γ hγ s t hs ht hst
  refine ⟨convex_Icc _ _ hβ.1 hγ.1 hs ht hst, fun a b H hq => ?_⟩
  have h1 := hβ.2 a b H hq
  have h2 := hγ.2 a b H hq
  have e1 : Phi η μ e a b (s • β + t • γ) = s * Phi η μ e a b β + t * Phi η μ e a b γ := by
    rw [Phi_affine a b (s • β + t • γ), Phi_affine a b β, Phi_affine a b γ]
    simp only [smul_eq_mul]
    linear_combination (Phi η μ e a b 0) * (-hst)
  rw [e1]
  rcases hs.eq_or_lt with h | h
  · rw [← h] at hst ⊢
    nlinarith
  · nlinarith [mul_neg_of_pos_of_neg h h1, mul_nonpos_of_nonneg_of_nonpos ht h2.le]

/-- A strictly admissible value stays admissible on the neighbouring curves. -/
theorem Good.eventually (C : Consts η μ e) (hk : 1 < k) {q β : ℝ} (h : Good η μ e k q β) :
    ∀ᶠ q' in 𝓝 q, Good η μ e k q' β := by
  obtain ⟨hc, hcq⟩ := isCompact_excluded C hk (R := |q| + 1) (by positivity)
  have hN : IsClosed ((fun v : ℝ × ℝ × ℝ => (curve k v.1 v.2.1, v.2.2)) '' excluded η μ e k (|q| + 1)) :=
    (hc.image_of_continuousOn (hcq.prodMk (by fun_prop))).isClosed
  have h1 : (q, β) ∉ (fun v : ℝ × ℝ × ℝ => (curve k v.1 v.2.1, v.2.2)) '' excluded η μ e k (|q| + 1) := by
    rintro ⟨⟨a, b, γ⟩, ⟨H, -, -, hΦ⟩, heq⟩
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 heq
    simp only at h2 h3 hΦ H
    subst h3
    linarith [h.2 a b H h2]
  have h2 : ∀ᶠ q' in 𝓝 q, (q', β) ∉ (fun v : ℝ × ℝ × ℝ => (curve k v.1 v.2.1, v.2.2)) '' excluded η μ e k (|q| + 1) :=
    (by fun_prop : Continuous fun q' : ℝ => (q', β)).continuousAt.eventually_mem (hN.isOpen_compl.mem_nhds h1)
  have h3 : ∀ᶠ q' in 𝓝 q, |q'| < |q| + 1 := continuous_abs.continuousAt.eventually_lt_const (by linarith)
  filter_upwards [h2, h3] with q' h4 h5
  refine ⟨h.1, fun a b H hq => ?_⟩
  by_contra! h6
  exact h4 ⟨(a, b, β), ⟨H, by simp only [hq]; exact h5.le, h.1, h6⟩, by simp only [hq]⟩

theorem not_one {q a b : ℝ} (hq : q ≠ 0) (h : curve k a b = q) : ¬(a = 1 ∧ b = 1) := by
  rintro ⟨rfl, rfl⟩
  exact hq (h.symm.trans (curve_one k))

/-- Lower and upper points do not exclude everything between them. -/
theorem exists_good (C : Consts η μ e) (hk : 1 < k) {q β₀ β₁ : ℝ} (hq : q ≠ 0) (h0 : 0 ≤ β₀) (h01 : β₀ ≤ β₁)
    (h1 : β₁ ≤ 1 / η)
    (hu : ∀ a b, Adm η μ e a b → curve k a b = q → wOf η μ e a b ≤ b / a * xOf η a b → Phi η μ e a b β₀ < 0)
    (hl : ∀ a b, Adm η μ e a b → curve k a b = q → b / a * xOf η a b ≤ wOf η μ e a b → Phi η μ e a b β₁ < 0) :
    ∃ β ∈ Icc β₀ β₁, Good η μ e k q β := by
  by_contra! hno
  obtain ⟨hc, hcq⟩ := isCompact_excluded C hk (abs_nonneg q)
  have hpos : ∀ v ∈ excluded η μ e k |q|, 0 < v.1 ∧ 0 < v.2.1 := fun v hv => ⟨hv.1.a_pos, hv.1.b_pos⟩
  have cX : ContinuousOn (fun v : ℝ × ℝ × ℝ => xOf η v.1 v.2.1) (excluded η μ e k |q|) := by unfold xOf; fun_prop
  have cw : ContinuousOn (fun v : ℝ × ℝ × ℝ => wOf η μ e v.1 v.2.1) (excluded η μ e k |q|) := by
    unfold wOf xOf; fun_prop
  have ct : ContinuousOn (fun v : ℝ × ℝ × ℝ => v.2.1 / v.1 * xOf η v.1 v.2.1 - wOf η μ e v.1 v.2.1)
      (excluded η μ e k |q|) :=
    (((by fun_prop : ContinuousOn (fun v : ℝ × ℝ × ℝ => v.2.1) _).div (by fun_prop) fun v hv => (hpos v hv).1.ne').mul
      cX).sub cw
  have hcl : ∀ s : Set ℝ, IsClosed s → IsClosed ((fun v : ℝ × ℝ × ℝ => v.2.2) ''
      ((excluded η μ e k |q| ∩ (fun v => curve k v.1 v.2.1) ⁻¹' {q}) ∩
        (excluded η μ e k |q| ∩ (fun v => v.2.1 / v.1 * xOf η v.1 v.2.1 - wOf η μ e v.1 v.2.1) ⁻¹' s))) := by
    intro s hs
    refine IsCompact.isClosed ((hc.of_isClosed_subset ((hcq.preimage_isClosed_of_isClosed hc.isClosed
      isClosed_singleton).inter (ct.preimage_isClosed_of_isClosed hc.isClosed hs)) ?_).image (by fun_prop))
    exact fun v hv => hv.1.1
  have hmem : ∀ β ∈ Icc β₀ β₁, ∃ a b, Adm η μ e a b ∧ curve k a b = q ∧ 0 ≤ Phi η μ e a b β := by
    intro β hβ
    by_contra! h
    exact hno β hβ ⟨⟨h0.trans hβ.1, hβ.2.trans h1⟩, h⟩
  have hex : ∀ β ∈ Icc β₀ β₁, ∀ a b, Adm η μ e a b → curve k a b = q → 0 ≤ Phi η μ e a b β →
      (a, b, β) ∈ excluded η μ e k |q| ∩ (fun v => curve k v.1 v.2.1) ⁻¹' {q} := fun β hβ a b H h3 h4 =>
    ⟨⟨H, by simp only [h3, le_refl], ⟨h0.trans hβ.1, hβ.2.trans h1⟩, h4⟩, h3⟩
  have hcover := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := β₀) (b := β₁)) _ _
    (hcl (Iic 0) isClosed_Iic) (hcl (Ici 0) isClosed_Ici) (fun β hβ => by
      obtain ⟨a, b, H, h3, h4⟩ := hmem β hβ
      have h5 := hex β hβ a b H h3 h4
      rcases le_total (b / a * xOf η a b - wOf η μ e a b) 0 with h6 | h6
      · exact Or.inl ⟨(a, b, β), ⟨h5, h5.1, h6⟩, rfl⟩
      · exact Or.inr ⟨(a, b, β), ⟨h5, h5.1, h6⟩, rfl⟩) ?_ ?_
  · obtain ⟨β, -, ⟨⟨a₁, b₁, γ₁⟩, ⟨⟨h3, h4⟩, -, h5⟩, h6⟩, ⟨a₂, b₂, γ₂⟩, ⟨⟨h3', h4'⟩, -, h5'⟩, h6'⟩ := hcover
    simp only [mem_preimage, mem_Iic, mem_Ici, mem_singleton_iff, sub_nonpos, sub_nonneg] at h4 h5 h6 h4' h5' h6'
    subst h6; subst h6'
    exact not_both h3.1.pt h3'.1.pt C
      (curve_le hk h3.1.a_pos h3.1.b_pos h3'.1.a_pos h3'.1.b_pos (h4.trans h4'.symm))
      (curve_le hk h3'.1.a_pos h3'.1.b_pos h3.1.a_pos h3.1.b_pos (h4'.trans h4.symm))
      (not_one hq h4) (not_one hq h4') h5 h5' h3.2.2.2 h3'.2.2.2
  · refine ⟨β₀, left_mem_Icc.2 h01, ?_⟩
    obtain ⟨a, b, H, h3, h4⟩ := hmem β₀ (left_mem_Icc.2 h01)
    have h5 := hex β₀ (left_mem_Icc.2 h01) a b H h3 h4
    refine ⟨(a, b, β₀), ⟨h5, h5.1, ?_⟩, rfl⟩
    by_contra h6
    simp only [mem_preimage, mem_Iic, not_le, sub_pos] at h6
    linarith [hu a b H h3 h6.le]
  · refine ⟨β₁, right_mem_Icc.2 h01, ?_⟩
    obtain ⟨a, b, H, h3, h4⟩ := hmem β₁ (right_mem_Icc.2 h01)
    have h5 := hex β₁ (right_mem_Icc.2 h01) a b H h3 h4
    refine ⟨(a, b, β₁), ⟨h5, h5.1, ?_⟩, rfl⟩
    by_contra h6
    simp only [mem_preimage, mem_Ici, not_le, sub_neg] at h6
    linarith [hl a b H h3 h6.le]

theorem one_lt_inv (C : Consts η μ e) : 1 < 1 / η := (one_lt_div C.η_pos).2 C.η_lt

theorem exists_good_all (C : Consts η μ e) (hk : 1 < k) {q : ℝ} (hq : q ≠ 0) : ∃ β, Good η μ e k q β := by
  have h1 := one_lt_inv C
  obtain ⟨β, -, h⟩ := exists_good C hk hq le_rfl (by linarith) le_rfl
    (fun a b H hc hu => by
      by_contra! h
      linarith [(H.pt.of_upper C (not_one hq hc) hu zero_le_one h).1, H.b_pos])
    (fun a b H hc hl => by
      by_contra! h
      obtain ⟨h2, -, h3, -⟩ := H.pt.of_lower C (not_one hq hc) hl h1.le h
      rw [div_lt_iff₀ C.η_pos] at h2
      have h4 : xOf η a b = (1 - η) * a + η * b := rfl
      nlinarith [mul_pos (sub_pos.2 C.η_lt) H.a_pos])
  exact ⟨β, h⟩

/-- On the curve of the equilibrium, `β = 1` is admissible. -/
theorem Phi_one_neg (C : Consts η μ e) (hk : 1 < k) {a b : ℝ} (H : Adm η μ e a b) (hq : curve k a b = 0)
    (hne : ¬(a = 1 ∧ b = 1)) : Phi η μ e a b 1 < 0 := by
  have h1 : log a = k * log b := by unfold curve at hq; linarith
  have hw : wOf η μ e a b = 1 - μ * (((1 - η) * a + η * b - 1) + e * (b - 1)) := rfl
  have hη := C.η_pos
  have hη1 := sub_pos.2 C.η_lt
  refine H.pt.phi_one C ?_ hne
  rcases le_total b 1 with h | h
  · have h2 : a ≤ 1 := by
      rw [← log_nonpos_iff H.a_pos.le, h1]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (log_nonpos H.b_pos.le h)
    refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
    rw [hw]
    nlinarith [mul_nonneg C.μ_pos.le (mul_nonneg C.e_pos.le (sub_nonneg.2 h)),
      mul_nonneg C.μ_pos.le (mul_nonneg hη1.le (sub_nonneg.2 h2)), mul_nonneg C.μ_pos.le (mul_nonneg hη.le (sub_nonneg.2 h))]
  · have h2 : 1 ≤ a := by
      rw [← log_nonneg_iff H.a_pos, h1]
      exact mul_nonneg (by linarith) (log_nonneg h)
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
    rw [hw]
    nlinarith [mul_nonneg C.μ_pos.le (mul_nonneg C.e_pos.le (sub_nonneg.2 h)),
      mul_nonneg C.μ_pos.le (mul_nonneg hη1.le (sub_nonneg.2 h2)), mul_nonneg C.μ_pos.le (mul_nonneg hη.le (sub_nonneg.2 h))]

/-- Near the curve of the equilibrium, values near `1` are admissible. -/
theorem exists_good_near (C : Consts η μ e) (hk : 1 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ q, q ≠ 0 → |q| < r → ∃ β, Good η μ e k q β ∧ |β - 1| ≤ ε := by
  have h1 := one_lt_inv C
  set δ := min ε (min 1 (1 / η - 1)) with hδ
  have hδ0 : 0 < δ := lt_min hε (lt_min one_pos (by linarith))
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / η - 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hc, hcq⟩ := isCompact_excluded C hk zero_le_one
  set T := excluded η μ e k 1 ∩ {v | v.2.2 = 1 ∧ δ ≤ |v.2.1 - 1|} with hT
  have hTc : IsCompact T := hc.inter_right
    ((isClosed_eq (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ => v.2.2) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop : Continuous fun v : ℝ × ℝ × ℝ => |v.2.1 - 1|)))
  have hex : ∃ r > 0, ∀ v ∈ T, r ≤ |curve k v.1 v.2.1| := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨v, hv, hmin⟩ := hTc.exists_isMinOn h (hcq.mono inter_subset_left).abs
      refine ⟨_, abs_pos.2 fun h0 => ?_, fun u hu => hmin hu⟩
      obtain ⟨⟨H, -, -, hΦ⟩, h2, h3⟩ := hv
      rw [h2] at hΦ
      refine absurd (Phi_one_neg C hk H h0 fun h4 => ?_) (not_lt.2 hΦ)
      rw [h4.2, sub_self, abs_zero] at h3
      linarith
  obtain ⟨r, hr, hrT⟩ := hex
  refine ⟨min r 1, lt_min hr one_pos, fun q hq hqr => ?_⟩
  have key : ∀ a b, Adm η μ e a b → curve k a b = q → 0 ≤ Phi η μ e a b 1 → δ ≤ |b - 1| → False := by
    intro a b H h3 h4 h5
    have h6 := hrT (a, b, 1) ⟨⟨H, by simp only [h3]; exact (hqr.trans_le (min_le_right _ _)).le, ⟨zero_le_one, h1.le⟩,
      h4⟩, rfl, h5⟩
    simp only [h3] at h6
    linarith [hqr.trans_le (min_le_left r 1)]
  obtain ⟨β, hβ, h⟩ := exists_good C hk (β₀ := 1 - δ) (β₁ := 1 + δ) hq (by linarith) (by linarith) (by linarith)
    (fun a b H hc hu => by
      by_contra! h
      have h3 := (H.pt.of_upper C (not_one hq hc) hu (by linarith) h).1
      refine key a b H hc (h.trans (phi_le_of_upper H.b_pos hu (by linarith))) ?_
      rw [abs_sub_comm]; exact (by linarith : δ ≤ 1 - b).trans (le_abs_self _))
    (fun a b H hc hl => by
      by_contra! h
      have h3 := (H.pt.of_lower C (not_one hq hc) hl (by linarith) h).1
      refine key a b H hc (h.trans (phi_le_of_lower H.b_pos hl (by linarith))) ?_
      exact (by linarith : δ ≤ b - 1).trans (le_abs_self _))
  refine ⟨β, h, (abs_le.2 ⟨by linarith [hβ.1], by linarith [hβ.2]⟩ : |β - 1| ≤ δ).trans (min_le_left _ _)⟩

/-! ## The choice -/

/-- `ε` is large enough for all curves with `|q| ≤ s`. -/
def Enough (η μ e k s ε : ℝ) : Prop := ∀ q, q ≠ 0 → |q| ≤ s → ∃ β, Good η μ e k q β ∧ |β - 1| ≤ ε

/-- Satz B -/
theorem exists_choice (C : Consts η μ e) (hk : 1 < k) : ∃ β : ℝ → ℝ, Continuous β ∧ (∀ q, β q ∈ Icc 0 (1 / η)) ∧
    ∀ a b, Adm η μ e a b → ¬(a = 1 ∧ b = 1) → Phi η μ e a b (β (curve k a b)) < 0 := by
  have h1 := one_lt_inv C
  let t : {q : ℝ // q ≠ 0} → Set ℝ := fun q =>
    {β | Good η μ e k q β} ∩ {β | ∀ ε, Enough η μ e k (2 * |(q : ℝ)|) ε → |β - 1| ≤ ε + |(q : ℝ)|}
  have hconv : ∀ q, Convex ℝ (t q) := fun q => by
    refine (Good.convex _).inter ?_
    have e1 : {β : ℝ | ∀ ε, Enough η μ e k (2 * |(q : ℝ)|) ε → |β - 1| ≤ ε + |(q : ℝ)|} =
        ⋂ (ε : ℝ) (_ : Enough η μ e k (2 * |(q : ℝ)|) ε), Metric.closedBall 1 (ε + |(q : ℝ)|) := by
      ext β
      simp only [mem_ofPred_eq, mem_iInter, Metric.mem_closedBall, Real.dist_eq]
    rw [e1]
    exact convex_iInter₂ fun ε _ => convex_closedBall _ _
  have hloc : ∀ q₀ : {q : ℝ // q ≠ 0}, ∃ c : ℝ, ∀ᶠ q in 𝓝 q₀, c ∈ t q := by
    rintro ⟨q₀, hq₀⟩
    have hq0 : 0 < |q₀| := abs_pos.2 hq₀
    have hS : {ε | Enough η μ e k |q₀| ε}.Nonempty := ⟨1 / η, fun q hq _ => by
      obtain ⟨β, hβ⟩ := exists_good_all C hk hq
      exact ⟨β, hβ, abs_le.2 ⟨by linarith [hβ.1.1], by linarith [hβ.1.2]⟩⟩⟩
    have hSb : BddBelow {ε | Enough η μ e k |q₀| ε} := ⟨0, fun ε hε => by
      obtain ⟨β, -, hβ⟩ := hε q₀ hq₀ le_rfl
      exact (abs_nonneg _).trans hβ⟩
    obtain ⟨ε₁, hε₁, hlt⟩ := exists_lt_of_csInf_lt hS (show sInf {ε | Enough η μ e k |q₀| ε} <
      sInf {ε | Enough η μ e k |q₀| ε} + |q₀| / 2 by linarith)
    obtain ⟨c, hc, hc1⟩ := hε₁ q₀ hq₀ le_rfl
    refine ⟨c, ?_⟩
    have h2 : ∀ᶠ q : {q : ℝ // q ≠ 0} in 𝓝 ⟨q₀, hq₀⟩, Good η μ e k q c :=
      (continuous_subtypeVal.tendsto (⟨q₀, hq₀⟩ : {q : ℝ // q ≠ 0})).eventually (hc.eventually C hk)
    have h3 : ∀ᶠ q : {q : ℝ // q ≠ 0} in 𝓝 ⟨q₀, hq₀⟩, |q₀| / 2 < |(q : ℝ)| :=
      (continuous_abs.comp continuous_subtypeVal).continuousAt.eventually_const_lt
        (show |q₀| / 2 < |q₀| by linarith)
    filter_upwards [h2, h3] with q h4 h5
    refine ⟨h4, fun ε hε => ?_⟩
    have h6 : sInf {ε | Enough η μ e k |q₀| ε} ≤ ε := csInf_le hSb fun q' hq' h7 => hε q' hq' (by linarith)
    linarith
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hloc
  let β : ℝ → ℝ := fun q => if h : q ≠ 0 then g ⟨q, h⟩ else 1
  have hβ : ∀ q (h : q ≠ 0), β q = g ⟨q, h⟩ := fun q h => dite_eq_left h
  have hβ0 : β 0 = 1 := dite_eq_right (by simp)
  refine ⟨β, continuous_iff_continuousAt.2 fun q₀ => ?_, fun q => ?_, fun a b H hne => ?_⟩
  · by_cases hq₀ : q₀ = 0
    · subst hq₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨r, hr, h2⟩ := exists_good_near C hk (half_pos hε)
      refine ⟨min (r / 2) (ε / 2), lt_min (by positivity) (by positivity), fun {q} hq => ?_⟩
      rw [Real.dist_eq, sub_zero] at hq
      rw [Real.dist_eq, hβ0]
      by_cases h : q = 0
      · subst h; rw [hβ0, sub_self, abs_zero]; exact hε
      · rw [hβ q h]
        have h3 := (hg ⟨q, h⟩).2 (ε / 2) fun q' hq' h4 => h2 q' hq' (by
          simp only at h4
          linarith [hq.trans_le (min_le_left _ _)])
        simp only at h3
        linarith [hq.trans_le (min_le_right _ _)]
    · have ho : IsOpen {q : ℝ | q ≠ 0} := isOpen_ne
      have h2 : ContinuousOn β {q | q ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine g.continuous.congr fun q => ?_
        exact (hβ q q.2).symm
      exact h2.continuousAt (ho.mem_nhds hq₀)
  · by_cases h : q = 0
    · subst h; rw [hβ0]; exact ⟨zero_le_one, h1.le⟩
    · rw [hβ q h]; exact (hg ⟨q, h⟩).1.1
  · by_cases h : curve k a b = 0
    · rw [h, hβ0]; exact Phi_one_neg C hk H h hne
    · rw [hβ _ h]; exact (hg ⟨_, h⟩).1.2 a b H rfl

end SIRS.PartialProtection
