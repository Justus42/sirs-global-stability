module

public import SIRS.InfectionNetwork.Existence
public import SIRS.PartialProtection.Existence
public import SIRS.PartialProtectionNetwork.Statement

@[expose] public section

/-!
# Every start of the network has exactly one course

`Regular N A p z F J M`: `p`, `z`, `F` is a course, `J j` is the rate of all infections in city `j`, no fraction is negative,
`F ≤ M`, and all functions are regular on the whole real line. Every single city is then a course for one population in the sense
of `SIRS/PartialProtection/Existence.lean`, whose people infect nobody, with the whole force of infection coming from outside.
`exists_regular` constructs it, `IsCourse.eqOn` is uniqueness.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtectionNetwork

open SIRS.AgeStructure SIRS.InfectionAge SIRS.PartialProtection

variable {n : ℕ} {N : Net (Fin n)} {A : Start (Fin n)}

/-- The infectivity of the people of city `j` decays with the rate `c j`, with the same constant for all cities. -/
theorem Net.Valid.exists_decay (hN : N.Valid) :
    ∃ C, 0 ≤ C ∧ ∀ i j, (N.link i j).toAge.Decay C (N.c j) := by
  choose C H using fun i j => (hN i j).exists_decay
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (H i j).C_nonneg,
    fun i j => (H i j).mono ?_ (hN i j).c_pos le_rfl⟩
  exact (Finset.single_le_sum (fun j _ => (H i j).C_nonneg) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, C i j)
      (fun i _ => Finset.sum_nonneg fun j _ => (H i j).C_nonneg) (Finset.mem_univ i))

/-- City `i` as one population whose people infect nobody. -/
def Net.city (N : Net (Fin n)) (i : Fin n) : PartialProtection.Params := ⟨N.c i, N.d i, N.σ i, fun _ => 0⟩

theorem Net.Valid.city (hN : N.Valid) (i : Fin n) : (N.city i).Valid :=
  ⟨(hN i i).c_pos, (hN i i).d_pos, (hN i i).σ_pos, (hN i i).σ_lt_one, measurable_const, fun _ _ => le_rfl, 0,
    fun a _ => by simp [Net.city]⟩

/-- A course that is regular on the whole real line. -/
structure Regular (N : Net (Fin n)) (A : Start (Fin n)) (p z F J : Fin n → ℝ → ℝ) (M : ℝ) : Prop where
  city : ∀ i, PartialProtection.Regular (N.city i) ⟨(A i).p₀, (A i).z₀, F i⟩ (p i) (z i) (F i) (J i) M
  F_eq : ∀ i t, 0 ≤ t → F i t = (A i).F₀ t + ∑ j, ∫ s in 0..t, (N.link i j).toAge.past (t - s) * J j s

/-- The regular course is a course. -/
theorem Regular.course {p z F J : Fin n → ℝ → ℝ} {M : ℝ} (R : Regular N A p z F J M) (hN : N.Valid) :
    IsCourse N A p z F := by
  obtain ⟨C, -, H⟩ := hN.exists_decay
  refine ⟨fun i => (R.city i).course.p_continuous, fun i => (R.city i).course.z_continuous,
    fun i => (R.city i).course.F_measurable, fun i => (R.city i).course.F_bounded, fun i => (R.city i).course.p_eq,
    fun i => (R.city i).course.z_eq, fun i t ht => ?_⟩
  rw [R.F_eq i t ht]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := (H i j).past_integral (J j) ht
  simp only [PartialProtection.Params.toAge_kernel] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  simp only [(R.city j).J_eq s hs.1]
  rfl

theorem exists_regular (hN : N.Valid) (hA : ∀ i, (A i).Valid) :
    ∃ p z F J : Fin n → ℝ → ℝ, ∃ M, Regular N A p z F J M := by
  obtain ⟨C, hC, H⟩ := hN.exists_decay
  choose C₀ hC₀ using fun i => (hA i).F₀_bounded
  have hc : ∀ i, 0 < N.c i := fun i => (hN i i).c_pos
  have hd : ∀ i, 0 < N.d i := fun i => (hN i i).d_pos
  have hσ : ∀ i, 0 < N.σ i := fun i => (hN i i).σ_pos
  have hσ1 : ∀ i, N.σ i < 1 := fun i => (hN i i).σ_lt_one
  have hb0 : ∀ i, 0 ≤ C * (1 + N.c i / N.c i) := fun i => by have := hc i; positivity
  set M := ∑ i, |C₀ i| + ∑ i, C * (1 + N.c i / N.c i) with hM
  have hM0 : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun i _ => hb0 i)
  let T : (ℝ → ℝ × ℝ) → ℝ → ℝ := fun v t => (v t).1 + (v t).2
  let Z : Fin n → (ℝ → ℝ × ℝ) → ℝ → ℝ := fun i v => relax (N.c i) (A i).z₀ (T v)
  let Y : Fin n → (ℝ → ℝ × ℝ) → ℝ → ℝ := fun i v => relax (N.d i) (A i).p₀ fun t => N.c i * Z i v t - (v t).2
  let V : Fin n → Fin n → (ℝ → ℝ × ℝ) → ℝ → ℝ := fun i j v t =>
    ∫ s, (N.link i j).toAge.past (t - s) * (Ioi 0).indicator (T v) s
  let G : (ℝ → Fin n → ℝ × ℝ) → Fin n → ℝ → ℝ := fun v i t => (A i).F₀ t + ∑ j, V i j (fun s => v s j) t
  let Ψ : (ℝ → Fin n → ℝ × ℝ) → ℝ → Fin n → ℝ × ℝ := fun v t i =>
    (clip 1 (1 - Y i (fun s => v s i) t - Z i (fun s => v s i) t) * clip M (G v i t),
      N.σ i * (clip 1 (Y i (fun s => v s i) t) * clip M (G v i t)))
  have hvm : ∀ {v : ℝ → Fin n → ℝ × ℝ}, Measurable v → ∀ i, Measurable fun s => v s i := fun hv i =>
    measurable_pi_iff.1 hv i
  have hvb : ∀ {v : ℝ → Fin n → ℝ × ℝ}, (∀ t, ‖v t‖ ≤ M) → ∀ i t, ‖v t i‖ ≤ M := fun hb i t =>
    (norm_le_pi_norm _ i).trans (hb t)
  have hv1 : ∀ {v : ℝ → ℝ × ℝ}, (∀ t, ‖v t‖ ≤ M) → ∀ t, |(v t).1| ≤ M := fun hb t => (norm_fst_le _).trans (hb t)
  have hv2 : ∀ {v : ℝ → ℝ × ℝ}, (∀ t, ‖v t‖ ≤ M) → ∀ t, |(v t).2| ≤ M := fun hb t => (norm_snd_le _).trans (hb t)
  have hTm : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → Measurable (T v) := fun hv => hv.fst.add hv.snd
  have hTb : ∀ {v : ℝ → ℝ × ℝ}, (∀ t, ‖v t‖ ≤ M) → ∀ t, |T v t| ≤ 2 * M := fun hb t => by
    have := (abs_add_le _ _).trans (add_le_add (hv1 hb t) (hv2 hb t))
    simp only [T]; linarith
  have hii : ∀ {J : ℝ → ℝ} {B : ℝ}, Measurable J → (∀ t, |J t| ≤ B) → ∀ a b, IntervalIntegrable J volume a b := by
    intro J B hJ hb a b
    rcases le_total a b with h | h
    · exact intervalIntegrable_of_bounded hJ h fun t _ => hb t
    · exact (intervalIntegrable_of_bounded hJ h fun t _ => hb t).symm
  have hTi : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → ∀ a b, IntervalIntegrable (T v) volume a b :=
    fun hv hb => hii (hTm hv) (hTb hb)
  have hIi : ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → ∀ a b, IntervalIntegrable (fun t => (v t).2) volume a b :=
    fun hv hb => hii hv.snd (hv2 hb)
  have hZc : ∀ i, ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → Continuous (Z i v) := fun i _ hv hb =>
    relax_continuous (hTi hv hb)
  have hYi : ∀ i, ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → ∀ a b,
      IntervalIntegrable (fun t => N.c i * Z i v t - (v t).2) volume a b := fun i _ hv hb a b =>
    (((hZc i hv hb).const_mul (N.c i)).intervalIntegrable a b).sub (hIi hv hb a b)
  have hYc : ∀ i, ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → Continuous (Y i v) := fun i _ hv hb =>
    relax_continuous (hYi i hv hb)
  have hVc : ∀ i j, ∀ {v : ℝ → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → Continuous (V i j v) := fun i j {v} hv hb =>
    (uniformContinuous_conv (H i j).integrable ((hTm hv).indicator measurableSet_Ioi).aestronglyMeasurable (M := 2 * M)
      fun s => by
        by_cases hs : s ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hs]; exact hTb hb s
        · rw [indicator_of_notMem hs, abs_zero]; positivity).continuous
  have hVe : ∀ i j (v : ℝ → ℝ × ℝ) {t : ℝ}, 0 ≤ t → V i j v t = ∫ s in 0..t, (N.link i j).toAge.past (t - s) * T v s :=
    fun i j v t ht => (conv_eq (H i j).neg (T v) ht).symm
  have hGm : ∀ {v : ℝ → Fin n → ℝ × ℝ}, Measurable v → (∀ t, ‖v t‖ ≤ M) → ∀ i, Measurable (G v i) := fun hv hb i =>
    (hA i).F₀_measurable.add (Finset.measurable_fun_sum _ fun j _ => (hVc i j (hvm hv j) (hvb hb j)).measurable)
  have hclip : ∀ M' : ℝ, Continuous (clip M') := fun M' => by unfold clip; fun_prop
  have hcl : ∀ (x y : ℝ), 0 ≤ clip 1 x * clip M y ∧ clip 1 x * clip M y ≤ M := fun x y => by
    have h4 := clip_mem hM0 y
    have h5 := clip_mem zero_le_one x
    exact ⟨mul_nonneg h5.1 h4.1, (mul_le_of_le_one_left h4.1 h5.2).trans h4.2⟩
  have hcl' : ∀ i (x y : ℝ), 0 ≤ N.σ i * (clip 1 x * clip M y) ∧ N.σ i * (clip 1 x * clip M y) ≤ M := fun i x y =>
    ⟨mul_nonneg (hσ i).le (hcl x y).1, (mul_le_of_le_one_left (hcl x y).1 (hσ1 i).le).trans (hcl x y).2⟩
  have hcd : ∀ x y x' y' : ℝ, |clip 1 x * clip M y - clip 1 x' * clip M y'| ≤ M * |x - x'| + |y - y'| := fun x y x' y' => by
    have h4 := clip_mem hM0 y
    have h5 := clip_mem zero_le_one x'
    exact (abs_mul_sub_mul_le (M := M) (by rw [abs_of_nonneg h4.1]; exact h4.2) (by rw [abs_of_nonneg h5.1]; exact h5.2)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (clip_lip _ _ _) hM0) (clip_lip _ _ _))
  -- the difference of two courses
  set L := ∑ i, M * (2 + N.c i / N.d i) + ∑ _i : Fin n, C with hL
  have hq0 : ∀ i, 0 ≤ M * (2 + N.c i / N.d i) := fun i => by have := hc i; have := hd i; positivity
  have hL0 : 0 ≤ L := add_nonneg (Finset.sum_nonneg fun i _ => hq0 i) (Finset.sum_nonneg fun _ _ => hC)
  have hlip : ∀ v v' : ℝ → Fin n → ℝ × ℝ, Measurable v → Measurable v' → (∀ t, ‖v t‖ ≤ M) → (∀ t, ‖v' t‖ ≤ M) →
      ∀ t, 0 ≤ t → ‖Ψ v t - Ψ v' t‖ ≤ 2 * L * ∫ s in 0..t, ‖v s - v' s‖ := by
    intro v v' hv hv' hb hb' t ht
    set D := 2 * ∫ s in 0..t, ‖v s - v' s‖ with hD
    have hn : IntervalIntegrable (fun s => ‖v s - v' s‖) volume 0 t :=
      (intervalIntegrable_of_bounded (hv.sub hv') ht (M := M + M) fun s _ =>
        (norm_sub_le _ _).trans (add_le_add (hb s) (hb' s))).norm
    have hn0 : 0 ≤ ∫ s in 0..t, ‖v s - v' s‖ := intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
    have hD0 : 0 ≤ D := by positivity
    have g0 : ∀ i s, ‖v s i - v' s i‖ ≤ ‖v s - v' s‖ := fun i s => norm_le_pi_norm (v s - v' s) i
    have g1 : ∀ i s, |(v s i).1 - (v' s i).1| ≤ ‖v s - v' s‖ := fun i s => (norm_fst_le (v s i - v' s i)).trans (g0 i s)
    have g2 : ∀ i s, |(v s i).2 - (v' s i).2| ≤ ‖v s - v' s‖ := fun i s => (norm_snd_le (v s i - v' s i)).trans (g0 i s)
    have iT := fun i => hTi (hvm hv i) (hvb hb i) 0 t
    have iT' := fun i => hTi (hvm hv' i) (hvb hb' i) 0 t
    have iI := fun i => hIi (hvm hv i) (hvb hb i) 0 t
    have iI' := fun i => hIi (hvm hv' i) (hvb hb' i) 0 t
    have h1 : ∀ i, ∫ s in 0..t, |T (fun s => v s i) s - T (fun s => v' s i) s| ≤ D := fun i => by
      rw [hD, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht ((iT i).sub (iT' i)).abs (hn.const_mul 2) fun s _ => ?_
      have e : T (fun s => v s i) s - T (fun s => v' s i) s = ((v s i).1 - (v' s i).1) + ((v s i).2 - (v' s i).2) := by
        simp only [T]; ring
      rw [e]
      linarith [abs_add_le ((v s i).1 - (v' s i).1) ((v s i).2 - (v' s i).2), g1 i s, g2 i s]
    have h2 : ∀ i, ∫ s in 0..t, |(v s i).2 - (v' s i).2| ≤ D := fun i => by
      refine (intervalIntegral.integral_mono_on ht ((iI i).sub (iI' i)).abs hn fun s _ => g2 i s).trans ?_
      linarith
    have e : 2 * L * ∫ s in 0..t, ‖v s - v' s‖ = L * D := by rw [hD]; ring
    rw [e]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL0 hD0)).2 fun i => ?_
    obtain ⟨h3, h4⟩ := stages_sub_le (z₀ := (A i).z₀) (p₀ := (A i).p₀) (hc i) (hd i) ht (iT i) (iT' i) (iI i) (iI' i)
      (h1 i) (h2 i)
    have h5 : |G v i t - G v' i t| ≤ (∑ _j : Fin n, C) * D := by
      simp only [G]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [hVe i j _ ht, hVe i j _ ht]
      exact force_sub_le (H i j) ht (iT j) (iT' j) (h1 j)
    have h6 : |1 - Y i (fun s => v s i) t - Z i (fun s => v s i) t - (1 - Y i (fun s => v' s i) t - Z i (fun s => v' s i) t)| ≤
        N.c i * D / N.d i + D + D := by
      have e : 1 - Y i (fun s => v s i) t - Z i (fun s => v s i) t - (1 - Y i (fun s => v' s i) t - Z i (fun s => v' s i) t) =
          -(Y i (fun s => v s i) t - Y i (fun s => v' s i) t) - (Z i (fun s => v s i) t - Z i (fun s => v' s i) t) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      exact add_le_add h4 h3
    have h7 : M * (N.c i * D / N.d i + D + D) + (∑ _j : Fin n, C) * D ≤ L * D := by
      have h8 := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hq0 i) (Finset.mem_univ i)) hD0
      have e : M * (N.c i * D / N.d i + D + D) = M * (2 + N.c i / N.d i) * D := by ring
      have e' : L * D = (∑ i, M * (2 + N.c i / N.d i)) * D + (∑ _i : Fin n, C) * D := add_mul _ _ _
      rw [e', e]
      exact add_le_add_left h8 _
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact ((hcd _ _ _ _).trans (add_le_add (mul_le_mul_of_nonneg_left h6 hM0) h5)).trans h7
    · change |N.σ i * _ - N.σ i * _| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos (hσ i)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hσ1 i).le).trans (((hcd _ _ _ _).trans
        (add_le_add (mul_le_mul_of_nonneg_left (h4.trans ?_) hM0) h5)).trans h7)
      linarith
  obtain ⟨v, hv, hb, hfix⟩ := exists_volterra (E := Fin n → ℝ × ℝ) (Ψ := Ψ) (M := M) (by positivity)
    (fun v hv hb => measurable_pi_iff.2 fun i => by
      have a1 := hYc i (hvm hv i) (hvb hb i)
      have m1 := ((hclip 1).measurable.comp
        ((continuous_const (y := (1 : ℝ))).sub a1 |>.sub (hZc i (hvm hv i) (hvb hb i))).measurable)
      have m2 := (hclip 1).measurable.comp a1.measurable
      have m3 := (hclip M).measurable.comp (hGm hv hb i)
      exact (m1.mul m3).prodMk ((m2.mul m3).const_mul (N.σ i)))
    (fun v _ _ t => (pi_norm_le_iff_of_nonneg hM0).2 fun i => norm_prod_le_iff.2 ⟨by
      rw [Real.norm_of_nonneg (hcl _ _).1]; exact (hcl _ _).2, by
      rw [Real.norm_of_nonneg (hcl' i _ _).1]; exact (hcl' i _ _).2⟩) hlip hM0
  -- nothing was cut off
  let u : Fin n → ℝ → ℝ × ℝ := fun i s => v s i
  have hum : ∀ i, Measurable (u i) := hvm hv
  have hub : ∀ i t, ‖u i t‖ ≤ M := hvb hb
  have f1 : ∀ i t, 0 ≤ t → (u i t).1 = clip 1 (1 - Y i (u i) t - Z i (u i) t) * clip M (G v i t) := fun i t ht =>
    congrArg Prod.fst (congrFun (hfix t ht) i)
  have f2 : ∀ i t, 0 ≤ t → (u i t).2 = N.σ i * (clip 1 (Y i (u i) t) * clip M (G v i t)) := fun i t ht =>
    congrArg Prod.snd (congrFun (hfix t ht) i)
  have hT0 : ∀ i t, 0 ≤ t → 0 ≤ T (u i) t := fun i t ht => by
    simp only [T]; rw [f1 i t ht, f2 i t ht]; exact add_nonneg (hcl _ _).1 (hcl' i _ _).1
  have hz0 : ∀ i t, 0 ≤ t → 0 ≤ Z i (u i) t := fun i t ht => relax_nonneg ht (hA i).z₀_nonneg fun s hs => hT0 i s hs.1
  have hdz : ∀ i S, 0 ≤ S → AEDeriv (Z i (u i)) (fun t => T (u i) t - N.c i * Z i (u i) t) 0 S := fun i S hS =>
    relax_deriv hS (hTi (hum i) (hub i) _ _)
  have hdy : ∀ i S, 0 ≤ S → AEDeriv (Y i (u i)) (fun t => N.c i * Z i (u i) t - (u i t).2 - N.d i * Y i (u i) t) 0 S :=
    fun i S hS => relax_deriv hS (hYi i (hum i) (hub i) _ _)
  have hy0 : ∀ i t, 0 ≤ t → 0 ≤ Y i (u i) t := fun i t ht => by
    refine AEDeriv.nonneg_of_neg (hdy i t ht) ht (K := 0) (ae_of_all _ fun s hs hneg => ?_) ?_
    · have h1 : (u i s).2 = 0 := by rw [f2 i s hs.1.le, clip_neg hneg.le, zero_mul, mul_zero]
      have h2 := mul_nonneg (hc i).le (hz0 i s hs.1.le)
      have h3 := mul_neg_of_pos_of_neg (hd i) hneg
      rw [h1]; linarith
    · simp only [Y, relax_zero]; exact (hA i).p₀_nonneg
  have hS0 : ∀ i t, 0 ≤ t → 0 ≤ 1 - Y i (u i) t - Z i (u i) t := fun i t ht => by
    have hdS := ((AEDeriv.const 1 0 t).sub (hdy i t ht)).sub (hdz i t ht)
    refine AEDeriv.nonneg_of_neg (f := fun t => 1 - Y i (u i) t - Z i (u i) t) hdS ht (K := 0)
      (ae_of_all _ fun s hs hneg => ?_) ?_
    · have h1 : (u i s).1 = 0 := by rw [f1 i s hs.1.le, clip_neg hneg.le, zero_mul]
      have h3 := mul_nonneg (hd i).le (hy0 i s hs.1.le)
      simp only [T]
      rw [h1]
      linarith
    · simp only [Y, Z, relax_zero]; linarith [(hA i).sum_le_one]
  have hG : ∀ i t, 0 ≤ t → 0 ≤ G v i t ∧ G v i t ≤ M := fun i t ht => by
    simp only [G, hVe i _ _ ht]
    refine ⟨add_nonneg ((hA i).F₀_nonneg t ht) (Finset.sum_nonneg fun j _ => intervalIntegral.integral_nonneg ht
      fun s hs => mul_nonneg ((H i j).nonneg _) (hT0 j s hs.1)), add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)⟩
    · exact ((hC₀ i t ht).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (C₀ i)) (Finset.mem_univ i))
    · exact force_bound (H i j) ht (hc j).le (hTi (hum j) (hub j) _ _) (fun s hs => hT0 j s hs.1) (hdz j t ht)
        (fun s hs => ⟨hz0 j s hs.1, by linarith [hS0 j s hs.1, hy0 j s hs.1]⟩)
        (past_mul_integrable (H i j) (hTm (hum j)) ht fun s _ => hTb (hub j) s)
  have e2 : ∀ i t, 0 ≤ t → (u i t).2 = N.σ i * G v i t * Y i (u i) t := fun i t ht => by
    rw [f2 i t ht, clip_eq (hy0 i t ht) (by linarith [hS0 i t ht, hz0 i t ht]), clip_eq (hG i t ht).1 (hG i t ht).2]; ring
  have hJeq : ∀ i t, 0 ≤ t → T (u i) t = (N.city i).susceptibility (Y i (u i) t) (Z i (u i) t) * G v i t := fun i t ht => by
    simp only [T]
    rw [e2 i t ht, f1 i t ht, clip_eq (hS0 i t ht) (by linarith [hy0 i t ht, hz0 i t ht]),
      clip_eq (hG i t ht).1 (hG i t ht).2, PartialProtection.Params.susceptibility, Net.city]
    ring
  have hdy' : ∀ i S, 0 ≤ S → AEDeriv (Y i (u i))
      (fun t => N.c i * Z i (u i) t - N.d i * Y i (u i) t - N.σ i * G v i t * Y i (u i) t) 0 S := fun i S hS =>
    (hdy i S hS).congr' (ae_of_all _ fun t ht => by rw [e2 i t ht.1.le]; ring)
  refine ⟨fun i => Y i (u i), fun i => Z i (u i), G v, fun i => T (u i), 2 * M, fun i =>
    ⟨⟨(hYc i (hum i) (hub i)).continuousOn, (hZc i (hum i) (hub i)).continuousOn, hGm hv hb i,
      fun T => ⟨M, fun t ht => by rw [abs_of_nonneg (hG i t ht.1).1]; exact (hG i t ht.1).2⟩, fun t ht => ?_,
      fun t ht => ?_, fun t _ => ?_⟩, hYc i (hum i) (hub i), hZc i (hum i) (hub i), hTm (hum i), hTb (hub i), hJeq i,
      hy0 i, hz0 i, hS0 i, fun t ht => (hG i t ht).1, fun t ht => (hG i t ht).2.trans (by linarith), hdy' i, hdz i⟩,
    fun i t ht => ?_⟩
  · change _ = (A i).p₀ + ∫ s in 0..t, (N.c i * Z i (u i) s - N.d i * Y i (u i) s - N.σ i * G v i s * Y i (u i) s)
    rw [(hdy' i t ht).integral_eq ht]
    simp only [Y, relax_zero]; ring
  · have h1 := (hdz i t ht).integral_eq ht
    have h2 : ∫ s in 0..t, ((N.city i).susceptibility (Y i (u i) s) (Z i (u i) s) * G v i s - N.c i * Z i (u i) s) =
        ∫ s in 0..t, (T (u i) s - N.c i * Z i (u i) s) := intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht] at hs
      simp only [hJeq i s hs.1]
    change _ = (A i).z₀ + ∫ s in 0..t, ((N.city i).susceptibility (Y i (u i) s) (Z i (u i) s) * G v i s - N.c i * Z i (u i) s)
    rw [h2, h1]
    simp only [Z, relax_zero]; ring
  · simp [Net.city]
  · simp only [G, hVe i _ _ ht]; rfl

/-- Facts about the fractions of one city of a course, in terms of its force of infection. -/
theorem IsCourse.city_facts {p z F : Fin n → ℝ → ℝ} (h : IsCourse N A p z F) (i : Fin n) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s => N.susceptibility i (p i s) (z i s) * F i s) volume 0 T ∧
    IntervalIntegrable (fun s => N.σ i * F i s * p i s) volume 0 T ∧
    z i T = relax (N.c i) (A i).z₀ (fun s => N.susceptibility i (p i s) (z i s) * F i s) T ∧
    p i T = relax (N.d i) (A i).p₀ (fun s => N.c i * relax (N.c i) (A i).z₀
      (fun s => N.susceptibility i (p i s) (z i s) * F i s) s - N.σ i * F i s * p i s) T ∧
    ∃ B ≥ 0, ∀ s ∈ Icc 0 T, |N.susceptibility i (p i s) (z i s)| ≤ B ∧ |p i s| ≤ B := by
  have hz' : ∀ T, 0 ≤ T → IntervalIntegrable (fun s => N.susceptibility i (p i s) (z i s) * F i s) volume 0 T ∧
      IntervalIntegrable (fun s => N.σ i * F i s * p i s) volume 0 T ∧ ContinuousOn (p i) (uIcc 0 T) ∧
      ContinuousOn (z i) (uIcc 0 T) ∧
      z i T = relax (N.c i) (A i).z₀ (fun s => N.susceptibility i (p i s) (z i s) * F i s) T := by
    intro T hT
    have hsub : uIcc 0 T ⊆ Ici 0 := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
    have hy := (h.p_continuous i).mono hsub
    have hz := (h.z_continuous i).mono hsub
    obtain ⟨B, hB⟩ := h.F_bounded i T
    have hF : IntervalIntegrable (F i) volume 0 T := intervalIntegrable_of_bounded (h.F_measurable i) hT hB
    have hJ : IntervalIntegrable (fun s => N.susceptibility i (p i s) (z i s) * F i s) volume 0 T :=
      hF.continuousOn_mul (((continuousOn_const.sub hy).sub hz).add (continuousOn_const.mul hy))
    have hI : IntervalIntegrable (fun s => N.σ i * F i s * p i s) volume 0 T := (hF.const_mul (N.σ i)).mul_continuousOn hy
    have hz1 : IntervalIntegrable (fun s => N.c i * z i s) volume 0 T := (hz.intervalIntegrable).const_mul _
    refine ⟨hJ, hI, hy, hz, eq_relax hT hJ ?_ ?_⟩
    · refine (((AEDeriv.const (A i).z₀ 0 T).add (AEDeriv.integral (hJ.sub hz1) hT)).congr_fun hT fun t ht =>
        (h.z_eq i t ht.1).symm).congr_deriv fun t => by simp
    · simpa using h.z_eq i 0 le_rfl
  obtain ⟨hJ, hI, hy, hz, e1⟩ := hz' T hT
  have hy1 : IntervalIntegrable (fun s => N.d i * p i s) volume 0 T := (hy.intervalIntegrable).const_mul _
  have hz1 : IntervalIntegrable (fun s => N.c i * z i s) volume 0 T := (hz.intervalIntegrable).const_mul _
  have e3 : ∀ s ∈ uIcc 0 T, N.c i * z i s - N.σ i * F i s * p i s = N.c i * relax (N.c i) (A i).z₀
      (fun s => N.susceptibility i (p i s) (z i s) * F i s) s - N.σ i * F i s * p i s := fun s hs => by
    rw [uIcc_of_le hT] at hs
    rw [(hz' s hs.1).2.2.2.2]
  have e2 : p i T = relax (N.d i) (A i).p₀ (fun s => N.c i * z i s - N.σ i * F i s * p i s) T := by
    refine eq_relax hT (hz1.sub hI) ?_ ?_
    · refine (((AEDeriv.const (A i).p₀ 0 T).add (AEDeriv.integral ((hz1.sub hy1).sub hI) hT)).congr_fun hT fun t ht =>
        (h.p_eq i t ht.1).symm).congr_deriv fun t => by ring
    · simpa using h.p_eq i 0 le_rfl
  refine ⟨hJ, hI, e1, ?_, ?_⟩
  · rw [e2, relax, relax]
    congr 2
    exact intervalIntegral.integral_congr fun s hs => by simp only [e3 s hs]
  · rw [uIcc_of_le hT] at hy hz
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuousOn_const (c := (1 : ℝ))).sub hy |>.sub hz).add ((continuousOn_const (c := N.σ i)).mul hy))
    obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
    refine ⟨max (max B B') 0, le_max_right _ _, fun s hs => ⟨(hB s hs).trans ?_, (hB' s hs).trans ?_⟩⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)

/-- Uniqueness. -/
theorem IsCourse.eqOn (hN : N.Valid) {p z F p' z' F' : Fin n → ℝ → ℝ} (h : IsCourse N A p z F)
    (h' : IsCourse N A p' z' F') (i : Fin n) :
    EqOn (p' i) (p i) (Ici 0) ∧ EqOn (z' i) (z i) (Ici 0) ∧ EqOn (F' i) (F i) (Ici 0) := by
  obtain ⟨C, hC, H⟩ := hN.exists_decay
  have hc : ∀ i, 0 < N.c i := fun i => (hN i i).c_pos
  have hd : ∀ i, 0 < N.d i := fun i => (hN i i).d_pos
  have hσ : ∀ i, 0 < N.σ i := fun i => (hN i i).σ_pos
  have hσ1 : ∀ i, N.σ i < 1 := fun i => (hN i i).σ_lt_one
  set w₁ : Fin n → ℝ → ℝ := fun i t =>
    |N.susceptibility i (p i t) (z i t) * F i t - N.susceptibility i (p' i t) (z' i t) * F' i t| with hw₁
  set w₂ : Fin n → ℝ → ℝ := fun i t => |N.σ i * F i t * p i t - N.σ i * F' i t * p' i t| with hw₂
  have h10 : ∀ i t, 0 ≤ w₁ i t := fun _ _ => abs_nonneg _
  have h20 : ∀ i t, 0 ≤ w₂ i t := fun _ _ => abs_nonneg _
  have hzero : ∀ T, 0 ≤ T → ∀ t ∈ Icc 0 T, ∑ i, (w₁ i t + w₂ i t) = 0 := by
    intro T hT
    choose B hB using fun i => h.F_bounded i T
    choose B' hB'0 hB' using fun i => (h'.city_facts i hT).2.2.2.2
    have hB0 : ∀ i, 0 ≤ B i := fun i => (abs_nonneg _).trans (hB i 0 ⟨le_rfl, hT⟩)
    have d1 : ∀ i, IntervalIntegrable (w₁ i) volume 0 T := fun i =>
      ((h.city_facts i hT).1.sub (h'.city_facts i hT).1).abs
    have d2 : ∀ i, IntervalIntegrable (w₂ i) volume 0 T := fun i =>
      ((h.city_facts i hT).2.1.sub (h'.city_facts i hT).2.1).abs
    have hdS : IntervalIntegrable (fun t => ∑ i, (w₁ i t + w₂ i t)) volume 0 T := by
      have := IntervalIntegrable.sum Finset.univ fun i _ => (d1 i).add (d2 i)
      simpa only [Finset.sum_fn] using this
    refine fun t ht => eq_zero_of_le_integral (w := fun t => ∑ i, (w₁ i t + w₂ i t))
      (L := ∑ i, 2 * ((N.c i / N.d i + 2) * B i + B' i * C)) hdS
      (fun _ _ => Finset.sum_nonneg fun i _ => add_nonneg (h10 i _) (h20 i _)) (fun t ht => ?_) ht
    set D := ∫ s in 0..t, ∑ i, (w₁ i s + w₂ i s) with hD
    have hst : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hdt := hdS.mono_set hst
    have le1 : ∀ i s, w₁ i s ≤ ∑ i, (w₁ i s + w₂ i s) := fun i s => (le_add_of_nonneg_right (h20 i s)).trans
      (Finset.single_le_sum (f := fun i => w₁ i s + w₂ i s) (fun i _ => add_nonneg (h10 i s) (h20 i s)) (Finset.mem_univ i))
    have le2 : ∀ i s, w₂ i s ≤ ∑ i, (w₁ i s + w₂ i s) := fun i s => (le_add_of_nonneg_left (h10 i s)).trans
      (Finset.single_le_sum (f := fun i => w₁ i s + w₂ i s) (fun i _ => add_nonneg (h10 i s) (h20 i s)) (Finset.mem_univ i))
    have h1 : ∀ i, ∫ s in 0..t, w₁ i s ≤ D := fun i =>
      intervalIntegral.integral_mono_on ht.1 ((d1 i).mono_set hst) hdt fun s _ => le1 i s
    have h2 : ∀ i, ∫ s in 0..t, w₂ i s ≤ D := fun i =>
      intervalIntegral.integral_mono_on ht.1 ((d2 i).mono_set hst) hdt fun s _ => le2 i s
    have h1s : ∑ i, ∫ s in 0..t, w₁ i s ≤ D := by
      rw [← intervalIntegral.integral_finsetSum fun j _ => (d1 j).mono_set hst]
      have i1 : IntervalIntegrable (fun s => ∑ i, w₁ i s) volume 0 t := by
        have := IntervalIntegrable.sum Finset.univ fun i _ => (d1 i).mono_set hst
        simpa only [Finset.sum_fn] using this
      exact intervalIntegral.integral_mono_on ht.1 i1 hdt fun s _ =>
        Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (h20 i s)
    have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg ht.1 fun s _ =>
      Finset.sum_nonneg fun i _ => add_nonneg (h10 i s) (h20 i s)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨j1, i1, e1, e2, -⟩ := h.city_facts i ht.1
    obtain ⟨j2, i2, e1', e2', -⟩ := h'.city_facts i ht.1
    obtain ⟨h3, h4⟩ := stages_sub_le (z₀ := (A i).z₀) (p₀ := (A i).p₀) (hc i) (hd i) ht.1 j1 j2 i1 i2 (h1 i) (h2 i)
    rw [← e1, ← e1'] at h3
    rw [← e2, ← e2'] at h4
    have h5 : |F i t - F' i t| ≤ C * D := by
      have q1 := fun j => (H i j).past_integral (fun s => N.susceptibility j (p j s) (z j s) * F j s) ht.1
      have q2 := fun j => (H i j).past_integral (fun s => N.susceptibility j (p' j s) (z' j s) * F' j s) ht.1
      simp only [PartialProtection.Params.toAge_kernel] at q1 q2
      change ∀ j, ∫ s in 0..t, N.lam i j (t - s) * _ = _ at q1 q2
      rw [h.F_eq i t ht.1, h'.F_eq i t ht.1, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left h1s hC)))
      rw [q1 j, q2 j]
      exact force_sub_le (H i j) ht.1 (h.city_facts j ht.1).1 (h'.city_facts j ht.1).1 le_rfl
    have gen : ∀ a a' E : ℝ, |a - a'| ≤ E → |a'| ≤ B' i → |a * F i t - a' * F' i t| ≤ E * B i + B' i * (C * D) := by
      intro a a' E g1 g2
      have e : a * F i t - a' * F' i t = (a - a') * F i t + a' * (F i t - F' i t) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul g1 (hB i t ht) (abs_nonneg _) ((abs_nonneg _).trans g1))
        (mul_le_mul g2 h5 (abs_nonneg _) (hB'0 i))
    have h6 : |N.susceptibility i (p i t) (z i t) - N.susceptibility i (p' i t) (z' i t)| ≤
        N.c i * D / N.d i + D + D := by
      have e : N.susceptibility i (p i t) (z i t) - N.susceptibility i (p' i t) (z' i t) =
          -((1 - N.σ i) * (p i t - p' i t)) - (z i t - z' i t) := by unfold Net.susceptibility; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (by linarith [hσ1 i] : 0 < 1 - N.σ i)]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [hσ i])).trans h4) h3
    have h7 := gen _ _ _ h6 (hB' i t ht).1
    have h8 : |N.σ i * F i t * p i t - N.σ i * F' i t * p' i t| ≤
        (N.c i * D / N.d i + D + D) * B i + B' i * (C * D) := by
      have e : N.σ i * F i t * p i t - N.σ i * F' i t * p' i t = N.σ i * (p i t * F i t - p' i t * F' i t) := by ring
      rw [e, abs_mul, abs_of_pos (hσ i)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hσ1 i).le).trans (gen _ _ _ (h4.trans (by linarith)) (hB' i t ht).2)
    calc _ ≤ _ := add_le_add h7 h8
      _ = _ := by ring
  have hJJ : ∀ i t, 0 ≤ t → ∀ s ∈ uIcc 0 t,
      N.susceptibility i (p' i s) (z' i s) * F' i s = N.susceptibility i (p i s) (z i s) * F i s ∧
      N.σ i * F' i s * p' i s = N.σ i * F i s * p i s := fun i t ht s hs => by
    rw [uIcc_of_le ht] at hs
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => add_nonneg (h10 i s) (h20 i s)).1 (hzero t ht s hs) i
      (Finset.mem_univ i)
    have h2 := (add_eq_zero_iff_of_nonneg (h10 i s) (h20 i s)).1 h1
    exact ⟨(sub_eq_zero.1 (abs_eq_zero.1 h2.1)).symm, (sub_eq_zero.1 (abs_eq_zero.1 h2.2)).symm⟩
  have hrr : ∀ t, 0 ≤ t → relax (N.c i) (A i).z₀ (fun s => N.susceptibility i (p' i s) (z' i s) * F' i s) t =
      relax (N.c i) (A i).z₀ (fun s => N.susceptibility i (p i s) (z i s) * F i s) t := fun t ht => by
    rw [relax, relax]
    congr 2
    exact intervalIntegral.integral_congr fun s hs => by simp only [(hJJ i t ht s hs).1]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [(h.city_facts i ht).2.2.2.1, (h'.city_facts i ht).2.2.2.1, relax, relax]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' := hs
    rw [uIcc_of_le ht] at hs'
    simp only [hrr s hs'.1, (hJJ i t ht s hs).2]
  · rw [(h.city_facts i ht).2.2.1, (h'.city_facts i ht).2.2.1]
    exact hrr t ht
  · rw [h.F_eq i t ht, h'.F_eq i t ht]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    exact intervalIntegral.integral_congr fun s hs => by simp only [(hJJ j t ht s hs).1]

end SIRS.PartialProtectionNetwork
