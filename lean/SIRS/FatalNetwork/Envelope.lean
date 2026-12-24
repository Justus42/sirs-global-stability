module

public import SIRS.FatalNetwork.Slope
public import SIRS.FatalNetwork.Dini
public import SIRS.VaccinatedNetwork.Reserve

@[expose] public section

/-!
# The rescaled function of a city

Section 5 of the hand proof, Lemma 2. `parts` is the expression whose supremum over the scale `A > 0` is the
function of a city with deaths. `S` stands for the weighted size of the city, `ζ` for the immune people divided
by their number at the equilibrium. `exists_envelope`: the supremum is attained, it is continuous, and its left
derivative along a path is the derivative with the best scale held fixed.
-/

open Set Filter Topology Real

namespace SIRS.FatalNetwork

/-- The expression for the scale `A`. `Ss` is the weighted size at the equilibrium, `G` the storage function. -/
noncomputable def parts (Ss zs ψ : ℝ) (G : ℝ → ℝ) (A S ζ : ℝ) : ℝ :=
  (1 - A) * S / ψ + Ss / ψ * log A + zs * G (A * ζ)

variable {ℓ n zs ψ Ss : ℝ} {G : ℝ → ℝ}

theorem abs_slope_le (hℓ : 0 < ℓ) (hn : 0 ≤ n) {ζ : ℝ} (hζ : 0 < ζ) : |slope ℓ n ζ| ≤ 1 + 1 / ζ := by
  have h0 : 0 < 1 / ζ := by positivity
  rcases lt_trichotomy ζ 1 with h | h | h
  · obtain ⟨a, h1, h2, h3, -⟩ := slope_below hℓ hn hζ h
    rw [h1, abs_neg, abs_of_pos (by positivity), div_le_iff₀ hζ]
    have : (1 + 1 / ζ) * ζ = ζ + 1 := by field_simp
    linarith
  · rw [h, slope_one]; norm_num
  · obtain ⟨h1, h2⟩ := slope_above hℓ hn h
    rw [abs_of_pos h1]; linarith

/-- The storage function: a primitive of the slope. -/
theorem exists_storage (hℓ : 0 < ℓ) (hn : 0 ≤ n) : ∃ G : ℝ → ℝ, (∀ ζ, 0 < ζ → HasDerivAt G (slope ℓ n ζ) ζ) ∧
    G 1 = 0 ∧ (∀ ζ, 0 < ζ → 0 ≤ G ζ) ∧ ∀ ζ, 0 < ζ → G ζ ≤ hfun ζ := by
  have hneg : ∀ ζ, 0 < ζ → ζ < 1 → slope ℓ n ζ < 0 := fun ζ h0 h1 => by
    obtain ⟨a, h2, h3, -⟩ := slope_below hℓ hn h0 h1
    rw [h2, neg_neg_iff_pos]; positivity
  obtain ⟨G, hG, hG1, hGp⟩ := VaccinatedNetwork.exists_primitive one_pos (continuousOn_slope hn) hneg
    fun ζ h => (slope_above hℓ hn h).1
  refine ⟨G, hG, hG1, fun ζ h0 => ?_, fun ζ h0 => ?_⟩
  · by_cases h : ζ = 1
    · rw [h, hG1]
    · exact (hGp ζ h0 h).le
  · -- the difference is monotone on both sides of `1`
    have hd : ∀ x, 0 < x → HasDerivAt (fun x => hfun x - G x) (1 - 1 / x - slope ℓ n x) x := fun x hx => by
      have h1 := ((hasDerivAt_id x).sub_const 1).fun_sub (Real.hasDerivAt_log hx.ne')
      rw [← one_div] at h1
      exact HasDerivAt.fun_sub (f := hfun) h1 (hG x hx)
    have hc : ContinuousOn (fun x => hfun x - G x) (Ioi 0) := fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt
    have h1 : hfun 1 - G 1 = 0 := by rw [hG1]; simp [hfun]
    rcases le_total ζ 1 with h | h
    · have : AntitoneOn (fun x => hfun x - G x) (Icc ζ 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono fun x hx => h0.trans_le hx.1)
          (fun x hx => (hd x ?_).differentiableAt.differentiableWithinAt) fun x hx => ?_
        · rw [interior_Icc] at hx; exact h0.trans hx.1
        · rw [interior_Icc] at hx
          have hx0 := h0.trans hx.1
          rw [(hd x hx0).deriv]
          obtain ⟨a, h2, h3, h4, -⟩ := slope_below hℓ hn hx0 hx.2
          have : 1 - 1 / x - slope ℓ n x = -((1 - x - a) / x) := by rw [h2]; field_simp; ring
          rw [this, neg_nonpos]
          exact div_nonneg (by linarith) hx0.le
      have := this (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      simp only [h1] at this
      linarith
    · have : MonotoneOn (fun x => hfun x - G x) (Icc 1 ζ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.mono fun x hx => one_pos.trans_le hx.1)
          (fun x hx => (hd x ?_).differentiableAt.differentiableWithinAt) fun x hx => ?_
        · rw [interior_Icc] at hx; exact one_pos.trans hx.1
        · rw [interior_Icc] at hx
          rw [(hd x (one_pos.trans hx.1)).deriv]
          linarith [(slope_above hℓ hn hx.1).2]
      have := this (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      simp only [h1] at this
      linarith

/-- A continuous function on the line that tends to `-∞` like `c + Q * b - P * exp b` has a maximum. -/
theorem exists_max {H : ℝ → ℝ} (hH : Continuous H) {P Q c : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (h : ∀ b, H b ≤ c + Q * b - P * exp b) : ∃ b, ∀ b', H b' ≤ H b := by
  refine hH.exists_forall_ge' 0 ?_
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  constructor
  · filter_upwards [eventually_le_atBot ((H 0 - c) / Q)] with b hb
    have h1 := (le_div_iff₀ hQ).1 hb
    have h2 := mul_pos hP (exp_pos b)
    linarith [h b]
  · filter_upwards [eventually_ge_atTop (max 1 (2 * (Q + |c - H 0|) / P))] with b hb
    have h1 : 1 ≤ b := (le_max_left _ _).trans hb
    have h2 := (div_le_iff₀ hP).1 ((le_max_right _ _).trans hb)
    have h3 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ b)
    have h4 := mul_le_mul_of_nonneg_left h3 hP.le
    have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ b)
    have h6 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (c - H 0))
    have h7 := le_abs_self (c - H 0)
    have h8 : 0 < P * (1 + b) := by positivity
    linarith [h b]

/-- The states where the function makes sense. -/
def envSet (zs : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ zs * p.2 < p.1}

theorem isOpen_envSet : IsOpen (envSet zs) :=
  (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_const.mul continuous_snd) continuous_fst)

section

variable (hℓ : 0 < ℓ) (hn : 0 ≤ n) (hzs : 0 < zs) (hSs : zs < Ss) (hψ : 0 < ψ) (hψ1 : ψ < 1)
  (hG : ∀ ζ, 0 < ζ → HasDerivAt G (slope ℓ n ζ) ζ)

include hψ hψ1 hzs hSs hG

theorem parts_max (hGh : ∀ ζ, 0 < ζ → G ζ ≤ hfun ζ) {S ζ : ℝ} (hp : (S, ζ) ∈ envSet zs) :
    ∃ A, 0 < A ∧ ∀ A', 0 < A' → parts Ss zs ψ G A' S ζ ≤ parts Ss zs ψ G A S ζ := by
  obtain ⟨hζ, hS⟩ := hp
  simp only at hζ hS
  have hS0 : 0 < S := (by positivity : 0 < zs * ζ).trans hS
  have hdiv : ∀ {r : ℝ}, 0 < r → r < r / ψ := fun {r} hr => by
    rw [lt_div_iff₀ hψ]; nlinarith
  have hc : Continuous fun b => parts Ss zs ψ G (exp b) S ζ := by
    have : Continuous fun b => G (exp b * ζ) := continuous_iff_continuousAt.2 fun b =>
      ContinuousAt.comp (f := fun b => exp b * ζ) (hG _ (by positivity)).continuousAt (by fun_prop)
    unfold parts
    simp only [log_exp]
    exact (by fun_prop : Continuous fun b => (1 - exp b) * S / ψ + Ss / ψ * b).add
      (continuous_const.mul this)
  have hle : ∀ b, parts Ss zs ψ G (exp b) S ζ
      ≤ S / ψ - zs - zs * log ζ + (Ss / ψ - zs) * b - (S / ψ - zs * ζ) * exp b := fun b => by
    have h1 := mul_le_mul_of_nonneg_left (hGh _ (mul_pos (exp_pos b) hζ)) hzs.le
    unfold hfun at h1
    rw [log_mul (exp_pos b).ne' hζ.ne', log_exp] at h1
    simp only [parts, log_exp]
    have e1 : (1 - exp b) * S / ψ = S / ψ - S / ψ * exp b := by ring
    rw [e1]
    linarith
  obtain ⟨b, hb⟩ := exists_max hc (by linarith [hdiv hS0]) (by linarith [hdiv (hzs.trans hSs)]) hle
  refine ⟨exp b, exp_pos b, fun A' hA' => ?_⟩
  have := hb (log A')
  simpa only [exp_log hA'] using this

omit hψ1 hzs hSs in
/-- The condition at the best scale. -/
theorem parts_first_order {A S ζ : ℝ} (hA : 0 < A) (hζ : 0 < ζ)
    (hmax : ∀ A', 0 < A' → parts Ss zs ψ G A' S ζ ≤ parts Ss zs ψ G A S ζ) :
    A * S = Ss + ψ * (zs * (A * ζ)) * slope ℓ n (A * ζ) := by
  have h1 : HasDerivAt (fun A => parts Ss zs ψ G A S ζ)
      (-1 * S / ψ + Ss / ψ * A⁻¹ + zs * (slope ℓ n (A * ζ) * (1 * ζ))) A := by
    refine ((((hasDerivAt_id A).const_sub 1).mul_const S).div_const ψ |>.add
      ((Real.hasDerivAt_log hA.ne').const_mul _)).add
      (((hG _ (mul_pos hA hζ)).comp A ((hasDerivAt_id A).mul_const ζ)).const_mul zs)
  have h2 : IsLocalMax (fun A => parts Ss zs ψ G A S ζ) A := by
    filter_upwards [lt_mem_nhds hA] with A' h using hmax A' h
  have h3 := h2.hasDerivAt_eq_zero h1
  field_simp at h3
  linarith

include hℓ hn

omit hψ hψ1 hzs hSs in
theorem storage_lipschitz {A m x y : ℝ} (hA : 0 < A) (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |G (A * x) - G (A * y)| ≤ (A + 1 / m) * |x - y| := by
  have h1 : ∀ z ∈ Ici m, HasDerivWithinAt (fun z => G (A * z)) (slope ℓ n (A * z) * (A * 1)) (Ici m) z :=
    fun z hz => ((hG _ (mul_pos hA (hm.trans_le hz))).comp z
      ((hasDerivAt_id z).const_mul A)).hasDerivWithinAt
  have h2 : ∀ z ∈ Ici m, ‖slope ℓ n (A * z) * (A * 1)‖ ≤ A + 1 / m := fun z hz => by
    have hz0 : 0 < z := hm.trans_le hz
    rw [mul_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hA]
    have h3 := mul_le_mul_of_nonneg_right (abs_slope_le hℓ hn (mul_pos hA hz0)) hA.le
    have h4 : (1 + 1 / (A * z)) * A = A + 1 / z := by field_simp
    have h5 : 1 / z ≤ 1 / m := one_div_le_one_div_of_le hm hz
    linarith
  have := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 (show y ∈ Ici m from hy)
    (show x ∈ Ici m from hx)
  simpa [Real.norm_eq_abs] using this

/-- **Lemma 2.** The supremum `Φ` over all scales. -/
theorem exists_envelope (hG1 : G 1 = 0) (hG0 : ∀ ζ, 0 < ζ → 0 ≤ G ζ) (hGh : ∀ ζ, 0 < ζ → G ζ ≤ hfun ζ) :
    ∃ Φ : ℝ × ℝ → ℝ, ContinuousOn Φ (envSet zs) ∧ (∀ p ∈ envSet zs, 0 ≤ Φ p) ∧ Φ (Ss, 1) = 0 ∧
      ∀ p ∈ envSet zs, ∃ A, 0 < A ∧ A * p.1 = Ss + ψ * (zs * (A * p.2)) * slope ℓ n (A * p.2) ∧
        ∀ (S ζ : ℝ → ℝ) (t S' ζ' : ℝ), HasDerivWithinAt S S' (Iic t) t → HasDerivWithinAt ζ ζ' (Iic t) t →
          (S t, ζ t) = p →
          LDini (fun τ => Φ (S τ, ζ τ)) t ((1 - A) / ψ * S' + A * slope ℓ n (A * p.2) * (zs * ζ')) := by
  classical
  have hSs0 : 0 < Ss := hzs.trans hSs
  have hex : ∀ p : ℝ × ℝ, p ∈ envSet zs → ∃ A, 0 < A ∧ ∀ A', 0 < A' →
      parts Ss zs ψ G A' p.1 p.2 ≤ parts Ss zs ψ G A p.1 p.2 := fun p hp =>
    parts_max hzs hSs hψ hψ1 hG hGh hp
  choose! B hB0 hBm using hex
  let Φ : ℝ × ℝ → ℝ := fun p => parts Ss zs ψ G (B p) p.1 p.2
  have hfo : ∀ p ∈ envSet zs, B p * p.1 = Ss + ψ * (zs * (B p * p.2)) * slope ℓ n (B p * p.2) :=
    fun p hp => parts_first_order hψ hG (hB0 p hp) hp.1 (hBm p hp)
  have hslope1 : ∀ ζ, 0 < ζ → slope ℓ n ζ ≤ 1 := fun ζ h0 => by
    rcases lt_trichotomy ζ 1 with h | h | h
    · obtain ⟨a, h1, h2, -⟩ := slope_below hℓ hn h0 h
      rw [h1]; have : 0 < a / ζ := by positivity
      linarith
    · rw [h, slope_one]; norm_num
    · have := (slope_above hℓ hn h).2
      have : 0 < 1 / ζ := by positivity
      linarith
  have hBle : ∀ p ∈ envSet zs, B p * (p.1 - zs * p.2) ≤ Ss := fun p hp => by
    have h1 := hfo p hp
    have h2 := hB0 p hp
    have h3 : 0 < zs * (B p * p.2) := mul_pos hzs (mul_pos h2 hp.1)
    have h4 := mul_le_mul_of_nonneg_left (hslope1 _ (mul_pos h2 hp.1)) (mul_pos hψ h3).le
    nlinarith
  refine ⟨Φ, fun p₀ hp₀ => ?_, fun p hp => ?_, ?_, fun p hp => ⟨B p, hB0 p hp, hfo p hp, ?_⟩⟩
  · -- continuity
    obtain ⟨hζ₀, hS₀⟩ := hp₀
    obtain ⟨m, hm⟩ : ∃ m, m = p₀.2 / 2 := ⟨_, rfl⟩
    obtain ⟨η, hη⟩ : ∃ η, η = (p₀.1 - zs * p₀.2) / 2 := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have hη0 : 0 < η := by rw [hη]; linarith
    obtain ⟨M, hM⟩ : ∃ M, M = Ss / η := ⟨_, rfl⟩
    have hM0 : 0 < M := by rw [hM]; positivity
    -- near `p₀` the best scales are bounded
    have hnear : ∀ᶠ p in 𝓝 p₀, m ≤ p.2 ∧ η ≤ p.1 - zs * p.2 := by
      have c1 : ContinuousAt (fun p : ℝ × ℝ => p.2) p₀ := continuousAt_snd
      have c2 : ContinuousAt (fun p : ℝ × ℝ => p.1 - zs * p.2) p₀ := by fun_prop
      filter_upwards [c1.eventually (lt_mem_nhds (show m < p₀.2 by linarith)),
        c2.eventually (lt_mem_nhds (show η < p₀.1 - zs * p₀.2 by linarith))] with p h1 h2
      exact ⟨h1.le, h2.le⟩
    have hmem : ∀ p : ℝ × ℝ, m ≤ p.2 → η ≤ p.1 - zs * p.2 → p ∈ envSet zs ∧ B p ≤ M := fun p h1 h2 => by
      have hp : p ∈ envSet zs := ⟨hm0.trans_le h1, by linarith⟩
      refine ⟨hp, ?_⟩
      rw [hM, le_div_iff₀ hη0]
      exact (mul_le_mul_of_nonneg_left h2 (hB0 p hp).le).trans (hBle p hp)
    have hdiff : ∀ A, 0 < A → A ≤ M → ∀ p q : ℝ × ℝ, m ≤ p.2 → m ≤ q.2 →
        parts Ss zs ψ G A p.1 p.2 ≤ parts Ss zs ψ G A q.1 q.2
          + ((1 + M) / ψ * |p.1 - q.1| + zs * ((M + 1 / m) * |p.2 - q.2|)) := fun A hA hAM p q hp hq => by
      have h1 := storage_lipschitz hℓ hn hG hA hm0 hp hq
      have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hzs.le
      have h3 : zs * ((A + 1 / m) * |p.2 - q.2|) ≤ zs * ((M + 1 / m) * |p.2 - q.2|) := by gcongr
      have h4 : (1 - A) / ψ * (p.1 - q.1) ≤ (1 + M) / ψ * |p.1 - q.1| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_div, abs_of_pos hψ]
        gcongr
        rw [abs_le]; constructor <;> linarith
      unfold parts
      have e1 : (1 - A) * p.1 / ψ = (1 - A) * q.1 / ψ + (1 - A) / ψ * (p.1 - q.1) := by ring
      rw [e1]
      linarith
    have hbound : ∀ᶠ p in 𝓝 p₀, |Φ p - Φ p₀|
        ≤ (1 + M) / ψ * |p.1 - p₀.1| + zs * ((M + 1 / m) * |p.2 - p₀.2|) := by
      filter_upwards [hnear] with p hp
      obtain ⟨h1, h2⟩ := hmem p hp.1 hp.2
      obtain ⟨h3, h4⟩ := hmem p₀ (by linarith) (by linarith)
      have k1 := hdiff (B p) (hB0 p h1) h2 p p₀ hp.1 (by linarith)
      have k2 := hdiff (B p₀) (hB0 p₀ h3) h4 p₀ p (by linarith) hp.1
      have k3 := hBm p₀ h3 (B p) (hB0 p h1)
      have k4 := hBm p h1 (B p₀) (hB0 p₀ h3)
      rw [abs_sub_comm p₀.1, abs_sub_comm p₀.2] at k2
      change |parts Ss zs ψ G (B p) p.1 p.2 - parts Ss zs ψ G (B p₀) p₀.1 p₀.2| ≤ _
      rw [abs_le]
      constructor <;> linarith
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
    have c : Continuous fun p : ℝ × ℝ => (1 + M) / ψ * |p.1 - p₀.1| + zs * ((M + 1 / m) * |p.2 - p₀.2|) := by
      fun_prop
    have := c.tendsto p₀
    simpa using this
  · have h1 := hBm p hp 1 one_pos
    refine le_trans ?_ h1
    have := mul_nonneg hzs.le (hG0 p.2 hp.1)
    simpa [parts] using this
  · have hp : ((Ss, 1) : ℝ × ℝ) ∈ envSet zs := ⟨one_pos, by simpa using hSs⟩
    refine le_antisymm ?_ ?_
    · have h0 := hB0 _ hp
      change parts Ss zs ψ G (B (Ss, 1)) Ss 1 ≤ 0
      generalize B (Ss, 1) = A at h0
      have h1 := mul_le_mul_of_nonneg_left (hGh A h0) hzs.le
      have h2 : zs * hfun A ≤ Ss / ψ * hfun A := by
        refine mul_le_mul_of_nonneg_right ?_ (hfun_nonneg h0)
        rw [le_div_iff₀ hψ]; nlinarith
      have e1 : parts Ss zs ψ G A Ss 1 = -(Ss / ψ * hfun A) + zs * G A := by
        unfold parts hfun; rw [mul_one]; ring
      rw [e1]; linarith
    · have h1 := hBm _ hp 1 one_pos
      change 0 ≤ parts Ss zs ψ G (B (Ss, 1)) Ss 1
      refine le_trans (le_of_eq ?_) h1
      simp [parts, hG1]
  · intro S ζ t S' ζ' hS hζ hpt
    have hp1 : S t = p.1 := congrArg Prod.fst hpt
    have hp2 : ζ t = p.2 := congrArg Prod.snd hpt
    have hA := hB0 p hp
    have h1 : HasDerivWithinAt (fun τ => parts Ss zs ψ G (B p) (S τ) (ζ τ))
        ((1 - B p) / ψ * S' + B p * slope ℓ n (B p * p.2) * (zs * ζ')) (Iic t) t := by
      have h2 := (hG _ (mul_pos hA hp.1)).comp_hasDerivWithinAt_of_eq t (hζ.const_mul (B p)) (by rw [hp2])
      refine ((((hS.const_mul (1 - B p)).div_const ψ).add_const (Ss / ψ * log (B p))).add
        (h2.const_mul zs)).congr_deriv ?_
      ring
    refine (LDini.of_deriv h1).of_touch ?_ ?_
    · have h3 : ContinuousWithinAt (fun τ => (S τ, ζ τ)) (Iio t) t :=
        (hS.continuousWithinAt.mono Iio_subset_Iic_self).prodMk
          (hζ.continuousWithinAt.mono Iio_subset_Iic_self)
      have h4 : ∀ᶠ τ in 𝓝[<] t, (S τ, ζ τ) ∈ envSet zs :=
        h3 (isOpen_envSet.mem_nhds (by change (S t, ζ t) ∈ _; rw [hpt]; exact hp))
      filter_upwards [h4] with τ hτ
      exact hBm _ hτ _ hA
    · rw [hpt]; simp only [Φ, hp1, hp2]

end

end SIRS.FatalNetwork
