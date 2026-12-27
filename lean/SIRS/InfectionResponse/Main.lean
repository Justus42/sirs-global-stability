module

public import SIRS.InfectionResponse.Convergence
public import SIRS.InfectionNetwork.Main

@[expose] public section

/-!
# The three main statements with responses

`exactlyOneCourse`, `endemicLevel` and `settling` prove the statements of the same name in `Statement.lean`. The section on
uniqueness of the equilibrium, from `T` to `endemic_unique`, was written by the session that read the statement (report in
`pruefungen/schutzverlauf-vorsicht-lean-aussage/`), everything else by the session that wrote it.

An equilibrium with infection exists because the equations for the forces of infection have a monotone right hand side with
an upper bound, and a small multiple of the equilibrium of the network without responses, with infectivity `r i * lam i j`,
is a lower bound that the right hand side respects.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.InfectionResponse

/-- Every start has exactly one course, and in it nothing is negative. -/
theorem exactlyOneCourse : ExactlyOneCourse := by
  intro n N hN A hA
  obtain ⟨y, z, F, J, M, R⟩ := exists_regular hN hA
  exact ⟨y, z, F, R.course hN, fun i t ht => ⟨(R.city i).y_nonneg t ht, (R.city i).z_nonneg t ht,
    (R.city i).S_nonneg t ht, R.F_nonneg i t ht⟩, fun y' z' F' h' => IsCourse.eqOn hN (R.course hN) h'⟩

/-! ## At most one equilibrium -/

variable {n : ℕ} {N : Net (Fin n)} {y z F : Fin n → ℝ}

/-- Mean time of protection in city `i`, births and deaths included. -/
noncomputable def T (N : Net (Fin n)) (i : Fin n) : ℝ :=
  (N.net.c i + N.net.d i + N.net.m i) / ((N.net.c i + N.net.m i) * (N.net.d i + N.net.m i))

theorem T_pos (hN : N.Valid) (i : Fin n) : 0 < T N i := by
  have h1 : 0 < N.net.c i := (hN.net i i).c_pos
  have h2 : 0 < N.net.d i := (hN.net i i).d_pos
  have h3 : 0 ≤ N.net.m i := (hN.net i i).m_nonneg
  unfold T; positivity

/-- The susceptible fraction is `1 / (1 + T g(F))`, also with births and deaths. -/
theorem S_eq (hN : N.Valid) (H : IsEndemic N y z F) (i : Fin n) : 1 - y i - z i = 1 / (1 + T N i * N.g i (F i)) := by
  have h1 : 0 < N.net.c i := (hN.net i i).c_pos
  have h2 : 0 < N.net.d i := (hN.net i i).d_pos
  have h3 : 0 ≤ N.net.m i := (hN.net i i).m_nonneg
  have h4 : 0 < N.net.c i + N.net.m i := by linarith
  have h5 : 0 < N.net.d i + N.net.m i := by linarith
  have hg := IsResponse.nonneg (hN.response i) (H.F_nonneg i)
  have hT := T_pos hN i
  rw [eq_div_iff (by positivity)]
  have e : T N i * ((1 - y i - z i) * N.g i (F i)) = y i + z i := by
    rw [H.y_eq i]
    unfold T
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination (N.net.c i + N.net.m i) * H.z_eq i
  linear_combination e

/-- `EndemicLevel` without existence, directly, for any `R0`. -/
theorem endemic_unique (hN : N.Valid) (hK : N.net.nextGen.IsIrreducible) {y' z' F' : Fin n → ℝ}
    (H : IsEndemic N y z F) (H' : IsEndemic N y' z' F') : y' = y ∧ z' = z ∧ F' = F := by
  have K0 := InfectionNetwork.nextGen_nonneg hN.net
  -- infections per unit of time as a function of the force of infection
  let φ : Fin n → ℝ → ℝ := fun j x => N.g j x / (1 + T N j * N.g j x)
  have den : ∀ j x, 0 ≤ x → 0 < 1 + T N j * N.g j x := fun j x hx => by
    have := mul_nonneg (T_pos hN j).le (IsResponse.nonneg (hN.response j) hx); linarith
  have fix : ∀ {y z F : Fin n → ℝ}, IsEndemic N y z F → ∀ i, F i = ∑ j, N.net.nextGen i j * φ j (F j) := fun H i => by
    rw [H.F_eq i]
    exact Finset.sum_congr rfl fun j _ => by rw [S_eq hN H j]; simp only [φ]; ring
  have φ0 : ∀ j x, 0 ≤ x → 0 ≤ φ j x := fun j x hx => div_nonneg (IsResponse.nonneg (hN.response j) hx) (den j x hx).le
  have φpos : ∀ j x, 0 < x → 0 < φ j x := fun j x hx => div_pos (IsResponse.pos (hN.response j) hx) (den j x hx.le)
  have φmono : ∀ j x y, 0 ≤ x → x ≤ y → φ j x ≤ φ j y := fun j x y hx hxy => by
    have h := (hN.response j).mono hx (hx.trans hxy) hxy
    simp only [φ]
    rw [div_le_div_iff₀ (den j x hx) (den j y (hx.trans hxy))]
    linarith
  -- strictly subhomogeneous, although `g` itself need not be
  have φsub : ∀ j x t, 0 < x → 1 < t → φ j (t * x) < t * φ j x := fun j x t hx ht => by
    have htx : x < t * x := (lt_mul_iff_one_lt_left hx).2 ht
    have hp := IsResponse.pos (hN.response j) hx
    have h1 : N.g j (t * x) ≤ t * N.g j x := by
      have := (hN.response j).per_person x (t * x) hx htx.le
      exact le_of_mul_le_mul_right (by linarith) hx
    have h2 := (hN.response j).mono hx.le (hx.le.trans htx.le) htx.le
    have hT := T_pos hN j
    simp only [φ]
    rw [← mul_div_assoc, div_lt_div_iff₀ (den j _ (hx.trans htx).le) (den j x hx.le)]
    have h3 : N.g j (t * x) * N.g j x < t * N.g j x * N.g j (t * x) := by
      have := mul_pos (sub_pos.2 ht) (mul_pos hp (hp.trans_le h2)); nlinarith
    nlinarith [mul_lt_mul_of_pos_left h3 hT]
  have Fpos : ∀ {y z F : Fin n → ℝ}, IsEndemic N y z F → ∀ i, 0 < F i := by
    intro y z F H
    let _ := Matrix.toQuiver N.net.nextGen
    obtain ⟨j, hj⟩ : ∃ j, 0 < F j := by
      by_contra! h
      exact H.F_ne_zero (funext fun i => le_antisymm (h i) (H.F_nonneg i))
    have key : ∀ i j (_ : Quiver.Path i j), 0 < F j → 0 < F i := by
      intro i j q
      induction q with
      | nil => exact id
      | @cons b c q a ih =>
        intro hc
        refine ih ?_
        rw [fix H b]
        exact Finset.sum_pos' (fun k _ => mul_nonneg (K0 b k) (φ0 k _ (H.F_nonneg k)))
          ⟨c, Finset.mem_univ c, mul_pos a.down (φpos c _ hc)⟩
    exact fun i => by obtain ⟨q, -⟩ := hK.connected i j; exact key i j q hj
  have le : ∀ {y z F y' z' F' : Fin n → ℝ}, IsEndemic N y z F → IsEndemic N y' z' F' → ∀ i, F i ≤ F' i := by
    intro y z F y' z' F' H H' i₀
    have : Nonempty (Fin n) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => F i / F' i
    set t := F i / F' i with ht
    have hle : ∀ j, F j ≤ t * F' j := fun j => (div_le_iff₀ (Fpos H' j)).1 (hi j)
    have ht1 : t ≤ 1 := by
      by_contra! hlt
      have e : F i = t * F' i := by rw [ht, div_mul_cancel₀ _ (Fpos H' i).ne']
      have hlt' : F i < t * F' i := by
        rw [fix H i, fix H' i, Finset.mul_sum]
        have hterm : ∀ j, N.net.nextGen i j * φ j (F j) ≤ t * (N.net.nextGen i j * φ j (F' j)) := fun j => by
          have h1 := (φmono j _ _ (H.F_nonneg j) (hle j)).trans (φsub j (F' j) t (Fpos H' j) hlt).le
          have := mul_le_mul_of_nonneg_left h1 (K0 i j); linarith
        obtain ⟨j, hj⟩ : ∃ j, 0 < N.net.nextGen i j := by
          by_contra! h
          have h2 := Fpos H i
          rw [fix H i, Finset.sum_eq_zero fun j _ => by rw [le_antisymm (h j) (K0 i j), zero_mul]] at h2
          exact lt_irrefl _ h2
        refine Finset.sum_lt_sum (fun j _ => hterm j) ⟨j, Finset.mem_univ j, ?_⟩
        have h1 := (φmono j _ _ (H.F_nonneg j) (hle j)).trans_lt (φsub j (F' j) t (Fpos H' j) hlt)
        have := mul_lt_mul_of_pos_left h1 hj; linarith
      exact hlt'.ne e
    exact (hle i₀).trans (mul_le_of_le_one_left (Fpos H' i₀).le ht1)
  have eF : F' = F := funext fun i => le_antisymm (le H' H i) (le H H' i)
  have ey : y' = y := funext fun i => by
    have h1 := H.y_eq i
    have h2 := H'.y_eq i
    rw [S_eq hN H i] at h1
    rw [S_eq hN H' i, eF, h1] at h2
    exact (mul_left_cancel₀ (InfectionNetwork.cm_pos hN.net i).ne' h2).symm
  refine ⟨ey, funext fun i => ?_, eF⟩
  have h1 := H.z_eq i
  have h2 := H'.z_eq i
  rw [ey, h1] at h2
  exact (mul_left_cancel₀ (InfectionNetwork.dm_pos hN.net i).ne' h2).symm

/-! ## An equilibrium exists -/

/-- A solution of the equations for the forces of infection gives an equilibrium. -/
theorem endemic_of_fix (hn : Nonempty (Fin n)) (hN : N.Valid) (hF : ∀ i, 0 < F i)
    (h : ∀ i, F i = ∑ j, N.net.nextGen i j * (N.g j (F j) / (1 + T N j * N.g j (F j)))) :
    ∃ y z : Fin n → ℝ, IsEndemic N y z F ∧ ∀ i, 0 < y i ∧ 0 < z i ∧ 0 < 1 - y i - z i := by
  have hc : ∀ i, 0 < N.net.c i := fun i => (hN.net i i).c_pos
  have h1 : ∀ i, 0 < N.net.c i + N.net.m i := InfectionNetwork.cm_pos hN.net
  have h2 : ∀ i, 0 < N.net.d i + N.net.m i := InfectionNetwork.dm_pos hN.net
  have hg : ∀ i, 0 < N.g i (F i) := fun i => (hN.response i).pos (hF i)
  have hT := T_pos hN
  have hD : ∀ i, 0 < 1 + T N i * N.g i (F i) := fun i => by have := mul_pos (hT i) (hg i); linarith
  set q : Fin n → ℝ := fun i => N.g i (F i) / (1 + T N i * N.g i (F i)) with hq
  have hq0 : ∀ i, 0 < q i := fun i => div_pos (hg i) (hD i)
  set y : Fin n → ℝ := fun i => q i / (N.net.c i + N.net.m i) with hy
  set z : Fin n → ℝ := fun i => N.net.c i * q i / ((N.net.c i + N.net.m i) * (N.net.d i + N.net.m i)) with hz
  have hy0 : ∀ i, 0 < y i := fun i => div_pos (hq0 i) (h1 i)
  have hz0 : ∀ i, 0 < z i := fun i => div_pos (mul_pos (hc i) (hq0 i)) (mul_pos (h1 i) (h2 i))
  have hS : ∀ i, 1 - y i - z i = 1 / (1 + T N i * N.g i (F i)) := fun i => by
    have a1 := (h1 i).ne'
    have a2 := (h2 i).ne'
    have a3 := (hD i).ne'
    have e1 : y i + z i = T N i * q i := by
      simp only [hy, hz, T]
      field_simp
      ring
    have e2 : T N i * q i = 1 - 1 / (1 + T N i * N.g i (F i)) := by
      simp only [hq]
      field_simp
      ring
    linarith
  have hS0 : ∀ i, 0 < 1 - y i - z i := fun i => by rw [hS i]; exact one_div_pos.2 (hD i)
  have hJ : ∀ i, (1 - y i - z i) * N.g i (F i) = q i := fun i => by rw [hS i]; simp only [hq]; ring
  refine ⟨y, z, ⟨fun i => (hy0 i).le, fun i => (hz0 i).le, fun i => by linarith [hS0 i], fun i => (hF i).le,
    fun i => ?_, fun i => ?_, fun i => ?_, fun h0 => ?_⟩, fun i => ⟨hy0 i, hz0 i, hS0 i⟩⟩
  · rw [hJ i]
    exact (mul_div_cancel₀ _ (h1 i).ne').symm
  · have a1 := (h1 i).ne'
    have a2 := (h2 i).ne'
    simp only [hy, hz]
    field_simp
  · rw [h i]
    exact Finset.sum_congr rfl fun j _ => by rw [hJ j]
  · obtain ⟨i⟩ := hn
    exact (hF i).ne' (congrFun h0 i)

/-- Near `0` the number of infections per unit of time is nearly `r * x`. -/
theorem exists_small (hN : N.Valid) (j : Fin n) {s : ℝ} (hs : s < 1) :
    ∃ δ > 0, ∀ x, 0 < x → x < δ → s * (N.r j * x) ≤ N.g j x / (1 + T N j * N.g j x) := by
  have hg := hN.response j
  have h1 : Tendsto (fun x => N.g j x / x) (𝓝[>] 0) (𝓝 (N.r j)) := by
    have h2 := (hasDerivWithinAt_iff_tendsto_slope.1 hg.slope).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun y hy => ⟨le_of_lt hy, ne_of_gt hy⟩))
    refine h2.congr fun x => ?_
    rw [slope_def_field, hg.zero, sub_zero, sub_zero]
  have h2 : Tendsto (N.g j) (𝓝[>] 0) (𝓝 0) := by
    have h3 := hg.slope.continuousWithinAt.tendsto
    rw [hg.zero] at h3
    exact h3.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h3 : Tendsto (fun x => N.g j x / x / (1 + T N j * N.g j x)) (𝓝[>] 0) (𝓝 (N.r j)) := by
    have h4 := h1.div ((h2.const_mul (T N j)).const_add 1) (by simp)
    rw [mul_zero, add_zero, div_one] at h4
    exact h4
  have h4 : s * N.r j < N.r j := mul_lt_of_lt_one_left hg.slope_pos hs
  obtain ⟨δ, hδ, h5⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h3.eventually (lt_mem_nhds h4))
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  have h6 : s * N.r j < N.g j x / x / (1 + T N j * N.g j x) := h5 ⟨hx, hxδ⟩
  have h7 := mul_le_mul_of_nonneg_right h6.le hx.le
  have e : N.g j x / x / (1 + T N j * N.g j x) * x = N.g j x / (1 + T N j * N.g j x) := by
    rw [div_right_comm, div_mul_cancel₀ _ hx.ne']
  rw [e] at h7
  linarith

/-- The network without responses whose infectivity is the one for few infections. -/
def linear (N : Net (Fin n)) : InfectionNetwork.Net (Fin n) :=
  ⟨N.net.c, N.net.d, N.net.m, fun i j a => N.r i * N.net.lam i j a⟩

theorem linear_valid (hN : N.Valid) : (linear N).Valid := fun i j => by
  have h := hN.net i j
  have hr := (hN.response i).slope_pos.le
  obtain ⟨C, hC⟩ := h.lam_le
  refine ⟨h.c_pos, h.d_pos, h.m_nonneg, h.lam_measurable.const_mul _, fun a ha => mul_nonneg hr (h.lam_nonneg a ha),
    N.r i * C, fun a ha => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hC a ha) hr
  rw [← mul_assoc] at h1
  exact h1

theorem linear_nextGen (N : Net (Fin n)) : (linear N).nextGen = N.nextGen := by
  ext i j
  change ∫ a in Ioi 0, Real.exp (-N.net.m j * a) * (N.r i * N.net.lam i j a) =
    N.r i * ∫ a in Ioi 0, Real.exp (-N.net.m j * a) * N.net.lam i j a
  rw [← integral_const_mul]
  congr 1
  ext a
  ring

/-- For an irreducible network with `1 < R0` there is exactly one equilibrium with infection, and it has infection in every
city. -/
theorem endemicLevel : EndemicLevel := by
  intro n N hN hK hR
  have K0 := InfectionNetwork.nextGen_nonneg hN.net
  have hr : ∀ i, 0 < N.r i := fun i => (hN.response i).slope_pos
  have hT := T_pos hN
  -- the equilibrium of the network without responses
  obtain ⟨y', z', F', hE', hp', -⟩ := InfectionNetwork.endemicLevel n (linear N) (linear_valid hN)
    (InfectionNetwork.irreducible_of_pos_iff hK (InfectionNetwork.nextGen_nonneg (linear_valid hN)) fun i j => by
      rw [linear_nextGen]
      exact (mul_pos_iff_of_pos_left (hr i)).symm)
    (by unfold InfectionNetwork.Net.R0; rw [linear_nextGen]; exact hR)
  have hn : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact hE'.F_ne_zero (funext fun i => hn.elim i)
  have hF' : ∀ i, 0 < F' i := fun i => (hp' i).2.2.2
  -- a lower bound `a` that the right hand side `Φ` respects
  have hs1 : ∀ j, 1 - y' j - z' j < 1 := fun j => by linarith [(hp' j).1, (hp' j).2.1]
  choose δ hδ hsmall using fun j => exists_small hN j (hs1 j)
  obtain ⟨ε, hε, hεδ⟩ := InfectionNetwork.exists_pos_le fun j =>
    show 0 < δ j / (2 * (F' j / N.r j)) from div_pos (hδ j) (by have := hF' j; have := hr j; positivity)
  let φ : Fin n → ℝ → ℝ := fun j x => N.g j x / (1 + T N j * N.g j x)
  let Φ : (Fin n → ℝ) → Fin n → ℝ := fun F i => ∑ j, N.net.nextGen i j * φ j (F j)
  set a : Fin n → ℝ := fun i => ε * (F' i / N.r i) with ha
  have ha0 : ∀ i, 0 < a i := fun i => mul_pos hε (div_pos (hF' i) (hr i))
  have haδ : ∀ i, a i < δ i := fun i => by
    have h1 : 0 < F' i / N.r i := div_pos (hF' i) (hr i)
    have h2 := (le_div_iff₀ (by positivity)).1 (hεδ i)
    have h3 := ha0 i
    simp only [ha] at h3 ⊢
    linarith
  have den : ∀ j x, 0 ≤ x → 0 < 1 + T N j * N.g j x := fun j x hx => by
    have := mul_nonneg (hT j).le ((hN.response j).nonneg hx); linarith
  have φmono : ∀ j x y, 0 ≤ x → x ≤ y → φ j x ≤ φ j y := fun j x y hx hxy => by
    have h := (hN.response j).mono hx (hx.trans hxy) hxy
    simp only [φ]
    rw [div_le_div_iff₀ (den j x hx) (den j y (hx.trans hxy))]
    linarith
  have φle : ∀ j x, 0 ≤ x → φ j x ≤ 1 / T N j := fun j x hx => by
    simp only [φ]
    rw [div_le_div_iff₀ (den j x hx) (hT j)]
    linarith
  have haΦ : ∀ i, a i ≤ Φ a i := fun i => by
    have h1 : ∀ j, ε * (N.net.nextGen i j * ((1 - y' j - z' j) * F' j)) ≤ N.net.nextGen i j * φ j (a j) := fun j => by
      have h2 := mul_le_mul_of_nonneg_left (hsmall j (a j) (ha0 j) (haδ j)) (K0 i j)
      have h3 : N.r j * a j = ε * F' j := by have := (hr j).ne'; simp only [ha]; field_simp
      rw [h3] at h2
      simp only [φ]
      linarith
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
    rw [← Finset.mul_sum] at h2
    refine le_trans (le_of_eq ?_) h2
    have h3 : F' i = N.r i * ∑ j, N.net.nextGen i j * ((1 - y' j - z' j) * F' j) := by
      rw [Finset.mul_sum]
      refine (hE'.F_eq i).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [linear_nextGen]
      exact mul_assoc _ _ _
    simp only [ha]
    rw [div_eq_iff (hr i).ne' |>.2 (by rw [mul_comm]; exact h3)]
  -- an upper bound `b`
  set b : Fin n → ℝ := fun i => a i + ∑ j, N.net.nextGen i j * (1 / T N j) with hb
  have hb0 : ∀ i, 0 ≤ ∑ j, N.net.nextGen i j * (1 / T N j) := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (K0 i j) (one_div_pos.2 (hT j)).le
  have hab : a ≤ b := fun i => le_add_of_nonneg_right (hb0 i)
  have hmaps : ∀ F ∈ Icc a b, Φ F ∈ Icc a b := fun F hF => by
    have h0 : ∀ j, 0 ≤ F j := fun j => (ha0 j).le.trans (hF.1 j)
    refine ⟨fun i => (haΦ i).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (φmono j _ _ (ha0 j).le (hF.1 j)) (K0 i j)), fun i => ?_⟩
    have h1 : Φ F i ≤ ∑ j, N.net.nextGen i j * (1 / T N j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (φle j _ (h0 j)) (K0 i j)
    exact h1.trans (le_add_of_nonneg_left (ha0 i).le)
  have hΦ : ∀ F G : Fin n → ℝ, a ≤ F → F ≤ G → Φ F ≤ Φ G := fun F G h1 h2 i =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (φmono j _ _ ((ha0 j).le.trans (h1 j)) (h2 j)) (K0 i j)
  have : Fact (a ≤ b) := ⟨hab⟩
  let f : Icc a b →o Icc a b := ⟨fun F => ⟨Φ F, hmaps F F.2⟩, fun F G h => hΦ F G F.2.1 h⟩
  obtain ⟨F, hF, hfix⟩ : ∃ F : Fin n → ℝ, (∀ i, 0 < F i) ∧ ∀ i, F i = Φ F i :=
    ⟨f.lfp, fun i => (ha0 i).trans_le (f.lfp.2.1 i), fun i => (congrFun (congrArg Subtype.val f.map_lfp) i).symm⟩
  obtain ⟨y, z, hE, hp⟩ := endemic_of_fix hn hN hF hfix
  exact ⟨y, z, F, hE, fun i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2, hF i⟩, fun _ _ _ h => endemic_unique hN hK hE h⟩

/-- For an irreducible network with `1 < R0` every course with infection at the start in at least one city tends to the
equilibrium with infection in every city. -/
theorem settling : Settling := by
  intro n N hN hK hR y₁ z₁ F₁ hE A hA hI y' z' F' h' i
  obtain ⟨y, z, F, J, M, R⟩ := exists_regular hN hA
  obtain ⟨ey, ez, eF⟩ := IsCourse.eqOn hN (R.course hN) h' i
  have hpos : ∀ i, 0 < y₁ i ∧ 0 < z₁ i ∧ 0 < 1 - y₁ i - z₁ i ∧ 0 < F₁ i := by
    obtain ⟨y₂, z₂, F₂, -, h2, h3⟩ := endemicLevel n N hN hK hR
    obtain ⟨rfl, rfl, rfl⟩ := h3 y₁ z₁ F₁ hE
    exact h2
  have hs := R.state hN hA hI hK hE hpos
  have hS : ∀ i, Tendsto (fun t => 1 - y i t - z i t) atTop (𝓝 (1 - y₁ i - z₁ i)) := fun i =>
    (continuous_fst.tendsto _).comp (hs i)
  have hz : ∀ i, Tendsto (z i) atTop (𝓝 (z₁ i)) := fun i => (continuous_snd.tendsto _).comp (hs i)
  have hy : ∀ i, Tendsto (y i) atTop (𝓝 (y₁ i)) := fun i => by
    have h1 := ((hS i).const_sub 1).sub (hz i)
    rw [show 1 - (1 - y₁ i - z₁ i) - z₁ i = y₁ i by ring] at h1
    exact h1.congr fun t => by ring
  have hF : Tendsto (F i) atTop (𝓝 (F₁ i)) := by
    have h1 := R.force hN hA (fun j => R.infections hN hA (hS j) (hy j)) i
    have e : F₁ i = ∑ j, N.net.nextGen i j * ((N.net.c j + N.net.m j) * y₁ j) := by
      rw [hE.F_eq i]
      exact Finset.sum_congr rfl fun j _ => by rw [hE.y_eq j]
    rwa [← e] at h1
  have hev : ∀ᶠ t : ℝ in atTop, t ∈ Ici (0 : ℝ) := eventually_ge_atTop 0
  refine ⟨(hy i).congr' ?_, (hz i).congr' ?_, hF.congr' ?_⟩
  · filter_upwards [hev] with t ht using (ey ht).symm
  · filter_upwards [hev] with t ht using (ez ht).symm
  · filter_upwards [hev] with t ht using (eF ht).symm

end SIRS.InfectionResponse
