module

public import SIRS.InfectionNetwork.Controls
public import SIRS.InfectionResponse.Main
public import SIRS.PartialProtectionNetwork.Convergence

@[expose] public section

/-!
# The three main statements for networks

`exactlyOneCourse`, `endemicLevel` and `settling` prove the statements of the same name in `Statement.lean`.

`endemicLevel` is reduced to the theorem for responses in `SIRS/InfectionResponse/Main.lean`. In an equilibrium the infections per
unit of time `c i * z i` in city `i` satisfy `(1 - z i) * g (F i) = c i * z i` with
`g x = x * (d i + σ i * x) / (d i + x)`, and `g` is a response with slope `1` at `0`. So with protection in one step, of the
same mean time `1 / c i`, and with the response `g` there are the same infections and the same forces of infection.

`nextGen_nonneg`, `IsEndemic.F_nonneg` and `IsEndemic.pos` were written by the session that read the statement (report in
`pruefungen/schutzverlauf-zwei-schritte-netz-lean-aussage/`), everything else by the session that wrote it.
-/

open Set Filter Topology MeasureTheory

namespace SIRS.PartialProtectionNetwork

/-- Every start has exactly one course, and in it no fraction is negative. -/
theorem exactlyOneCourse : ExactlyOneCourse := by
  intro n N hN A hA
  obtain ⟨p, z, F, J, M, R⟩ := exists_regular hN hA
  exact ⟨p, z, F, R.course hN, fun i t ht => ⟨(R.city i).p_nonneg t ht, (R.city i).z_nonneg t ht,
    (R.city i).x_nonneg t ht, (R.city i).F_nonneg t ht⟩, fun p' z' F' h' => IsCourse.eqOn hN (R.course hN) h'⟩

variable {n : ℕ} {N : Net (Fin n)}

theorem nextGen_nonneg (hN : N.Valid) (i j : Fin n) : 0 ≤ N.nextGen i j :=
  setIntegral_nonneg measurableSet_Ioi fun a ha => (hN i j).lam_nonneg a (le_of_lt ha)

/-- In an equilibrium no force of infection is negative, because the fractions are not. -/
theorem IsEndemic.F_nonneg (hN : N.Valid) {p z F : Fin n → ℝ} (h : IsEndemic N p z F) (i : Fin n) : 0 ≤ F i := by
  rw [h.F_eq i]
  refine Finset.sum_nonneg fun j _ => mul_nonneg (nextGen_nonneg hN i j) ?_
  rw [h.z_eq j]; exact mul_nonneg (hN i j).c_pos.le (h.z_nonneg j)

/-- In every city with `0 < F i` all three fractions are positive, also in a network that is not irreducible. -/
theorem IsEndemic.pos (hN : N.Valid) {p z F : Fin n → ℝ} (h : IsEndemic N p z F) {i : Fin n}
    (hF : 0 < F i) : 0 < p i ∧ 0 < z i ∧ 0 < 1 - p i - z i := by
  have hc := (hN i i).c_pos; have hd := (hN i i).d_pos; have hσ := (hN i i).σ_pos; have hσ1 := (hN i i).σ_lt_one
  change 0 < N.c i at hc; change 0 < N.d i at hd; change 0 < N.σ i at hσ; change N.σ i < 1 at hσ1
  have h1 := h.p_eq i; have h2 := h.z_eq i
  have hz0 := h.z_nonneg i; have hp0 := h.p_nonneg i; have hs := h.sum_le_one i
  unfold Net.susceptibility at h2
  have hz : 0 < z i := by
    rcases hz0.lt_or_eq with hz | hz
    · exact hz
    rw [← hz] at h1 h2
    have hp : p i = 0 := by nlinarith [mul_nonneg hd.le hp0, mul_nonneg (mul_pos hσ hF).le hp0]
    rw [hp] at h2; simp at h2; exact absurd h2 hF.ne'
  have hp : 0 < p i := by
    rcases hp0.lt_or_eq with hp | hp
    · exact hp
    rw [← hp] at h1; simp at h1; rcases h1 with h1 | h1 <;> linarith
  have e : (1 - p i - z i) * F i = N.d i * p i := by linear_combination h2 + h1
  exact ⟨hp, hz, pos_of_mul_pos_left (by rw [e]; exact mul_pos hd hp) hF.le⟩

/-! ## The equilibrium -/

/-- The response that has the same equilibria. -/
noncomputable def response (d σ x : ℝ) : ℝ := x * (d + σ * x) / (d + x)

theorem isResponse {d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) (hσ1 : σ < 1) : InfectionResponse.IsResponse (response d σ) 1 where
  zero := by simp [response]
  mono := fun x hx y hy hxy => by
    have hx : 0 ≤ x := hx
    have hy : 0 ≤ y := hy
    unfold response
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ y - x := sub_nonneg.2 hxy
    have e : y * (d + σ * y) * (d + x) - x * (d + σ * x) * (d + y) =
        (y - x) * (d * d + σ * d * (x + y) + σ * (x * y)) := by ring
    have h2 : 0 ≤ (y - x) * (d * d + σ * d * (x + y) + σ * (x * y)) := by positivity
    linarith
  per_person := fun x y hx hxy => by
    have hy : 0 < y := hx.trans_le hxy
    unfold response
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : x * (d + σ * x) * y * (d + y) - y * (d + σ * y) * x * (d + x) = x * y * (d * (1 - σ) * (y - x)) := by ring
    have h1 : 0 ≤ y - x := sub_nonneg.2 hxy
    have h2 : 0 < 1 - σ := sub_pos.2 hσ1
    have h3 : 0 ≤ x * y * (d * (1 - σ) * (y - x)) := by positivity
    linarith
  slope_pos := one_pos
  slope := by
    have h1 : HasDerivAt (fun x : ℝ => x * (d + σ * x)) (1 * (d + σ * 0) + 0 * (σ * 1)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add d)
    have h2 := h1.div ((hasDerivAt_id (0 : ℝ)).const_add d) (by simpa using hd.ne')
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    field_simp
    ring

/-- A network with protection in one step and with responses, with the same next-generation matrix. -/
theorem exists_response (hN : N.Valid) : ∃ N' : InfectionResponse.Net (Fin n), N'.Valid ∧ (∀ i, N'.net.c i = 2 * N.c i) ∧
    (∀ i, N'.net.d i = 2 * N.c i) ∧ (∀ i, N'.net.m i = 0) ∧ N'.net.nextGen = N.nextGen ∧
    (∀ i, N'.g i = response (N.d i) (N.σ i)) ∧ N'.R0 = N.R0 := by
  have hc : ∀ i, 0 < 2 * N.c i := fun i => mul_pos two_pos (hN i i).c_pos
  obtain ⟨⟨N₁, h1, h2, h3, h4, h5, -⟩, -⟩ := InfectionNetwork.exampleTheorem n (fun i => 2 * N.c i) (fun i => 2 * N.c i)
    (fun _ => 0) hc hc (fun _ => le_rfl) N.nextGen (nextGen_nonneg hN) (fun _ _ => 0) fun _ _ => le_rfl
  refine ⟨⟨N₁, fun i => response (N.d i) (N.σ i), fun _ => 1⟩,
    ⟨h1, fun i => isResponse (hN i i).d_pos (hN i i).σ_pos (hN i i).σ_lt_one⟩, congrFun h2, congrFun h3, congrFun h4, h5,
    fun _ => rfl, ?_⟩
  have e : InfectionResponse.Net.nextGen ⟨N₁, fun i => response (N.d i) (N.σ i), fun _ => 1⟩ = N.nextGen := by
    ext i j
    change 1 * N₁.nextGen i j = _
    rw [h5, one_mul]
  rw [InfectionResponse.Net.R0, e, Net.R0]

/-- For an irreducible network with `1 < R0` there is exactly one equilibrium with infection, and it has infection in every
city. -/
theorem endemicLevel : EndemicLevel := by
  intro n N hN hK hR
  obtain ⟨N', hN', hc', hd', hm', hK', hg', hR'⟩ := exists_response hN
  have hc : ∀ i, 0 < N.c i := fun i => (hN i i).c_pos
  have hd : ∀ i, 0 < N.d i := fun i => (hN i i).d_pos
  have hσ : ∀ i, 0 < N.σ i := fun i => (hN i i).σ_pos
  obtain ⟨y, w, F, hE, hpos, huniq⟩ := InfectionResponse.endemicLevel n N' hN' (hK' ▸ hK) (hR'.symm ▸ hR)
  have hF : ∀ i, 0 < F i := fun i => (hpos i).2.2.2
  have hyw : ∀ i, w i = y i := fun i => by
    have h1 := hE.z_eq i
    rw [hc', hd', hm', add_zero] at h1
    exact (mul_left_cancel₀ (mul_pos two_pos (hc i)).ne' h1).symm
  have hq : ∀ i, 0 < N.d i + N.σ i * F i := fun i => add_pos (hd i) (mul_pos (hσ i) (hF i))
  have hdF : ∀ i, 0 < N.d i + F i := fun i => add_pos (hd i) (hF i)
  have hy : ∀ i, (1 - 2 * y i) * N'.g i (F i) = N.c i * (2 * y i) := fun i => by
    have h1 := hE.y_eq i
    rw [hc', hm', hyw] at h1
    linear_combination h1
  have hy' : ∀ i, (1 - 2 * y i) * (F i * (N.d i + N.σ i * F i)) = N.c i * (2 * y i) * (N.d i + F i) := fun i => by
    have h1 := hy i
    rw [hg', response, mul_div_assoc', div_eq_iff (hdF i).ne'] at h1
    exact h1
  set p : Fin n → ℝ := fun i => N.c i * (2 * y i) / (N.d i + N.σ i * F i) with hp
  have hpq : ∀ i, p i * (N.d i + N.σ i * F i) = N.c i * (2 * y i) := fun i => div_mul_cancel₀ _ (hq i).ne'
  have hy0 : ∀ i, 0 < 2 * y i := fun i => mul_pos two_pos (hpos i).1
  have hp0 : ∀ i, 0 < p i := fun i => div_pos (mul_pos (hc i) (hy0 i)) (hq i)
  have hxF : ∀ i, (1 - p i - 2 * y i) * F i = N.d i * p i := fun i => by
    refine mul_right_cancel₀ (hq i).ne' ?_
    linear_combination hy' i - (F i + N.d i) * hpq i
  have hx0 : ∀ i, 0 < 1 - p i - 2 * y i := fun i =>
    pos_of_mul_pos_left (by rw [hxF i]; exact mul_pos (hd i) (hp0 i)) (hF i).le
  have hS : ∀ i, N.susceptibility i (p i) (2 * y i) * F i = N.c i * (2 * y i) := fun i => by
    unfold Net.susceptibility
    linear_combination hxF i + hpq i
  refine ⟨p, fun i => 2 * y i, F, ⟨fun i => (hp0 i).le, fun i => (hy0 i).le, fun i => by linarith [hx0 i],
    fun i => by linear_combination -hpq i, hS, fun i => ?_, hE.F_ne_zero⟩, fun i => ⟨hp0 i, hy0 i, hx0 i, hF i⟩, ?_⟩
  · refine (hE.F_eq i).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hS j, ← hy j, hK', hyw]
    ring
  · intro p' z' F' h'
    have hF' := h'.F_nonneg hN
    have hq' : ∀ i, 0 < N.d i + N.σ i * F' i := fun i => add_pos_of_pos_of_nonneg (hd i) (mul_nonneg (hσ i).le (hF' i))
    have hg : ∀ i, (1 - z' i / 2 - z' i / 2) * N'.g i (F' i) = N.c i * z' i := fun i => by
      have h1 := h'.p_eq i
      have h2 := h'.z_eq i
      unfold Net.susceptibility at h2
      rw [hg', response, mul_div_assoc', div_eq_iff (add_pos_of_pos_of_nonneg (hd i) (hF' i)).ne']
      linear_combination (N.d i + N.σ i * F' i) * h2 - (F' i - N.σ i * F' i) * h1
    have h1 : InfectionResponse.IsEndemic N' (fun i => z' i / 2) (fun i => z' i / 2) F' := by
      refine ⟨fun i => by linarith [h'.z_nonneg i], fun i => by linarith [h'.z_nonneg i],
        fun i => by linarith [h'.sum_le_one i, h'.p_nonneg i], hF', fun i => ?_, fun i => ?_, fun i => ?_, h'.F_ne_zero⟩
      · rw [hg i, hc', hm']; ring
      · rw [hc', hd', hm', add_zero]
      · refine (h'.F_eq i).trans (Finset.sum_congr rfl fun j _ => ?_)
        rw [hg j, h'.z_eq j, hK']
    obtain ⟨e1, -, e3⟩ := huniq _ _ _ h1
    have e2 : ∀ i, z' i = 2 * y i := fun i => by
      have h2 : z' i / 2 = y i := congrFun e1 i
      linarith
    refine ⟨funext fun i => ?_, funext e2, e3⟩
    have h2 := h'.p_eq i
    have h3 := hpq i
    rw [e2 i, e3] at h2
    exact mul_right_cancel₀ (hq i).ne' (by linear_combination -h2 - h3)

/-- For an irreducible network with `1 < R0` every course with infection at the start in at least one city tends to the
equilibrium with infection in every city. -/
theorem settling : Settling := by
  intro n N hN hK hR pE zE FE hE A hA hI p' z' F' h' i
  obtain ⟨p, z, F, J, M, R⟩ := exists_regular hN hA
  obtain ⟨ep, ez, eF⟩ := IsCourse.eqOn hN (R.course hN) h' i
  have hpos : ∀ i, 0 < pE i ∧ 0 < zE i ∧ 0 < 1 - pE i - zE i ∧ 0 < FE i := by
    obtain ⟨p₂, z₂, F₂, -, h2, h3⟩ := endemicLevel n N hN hK hR
    obtain ⟨rfl, rfl, rfl⟩ := h3 pE zE FE hE
    exact h2
  have L := hE.level hN (hpos i)
  have hs := R.state hN hA hI hK hE hpos i
  have hx : Tendsto (fun t => 1 - p i t - z i t) atTop (𝓝 (1 - pE i - zE i)) := (continuous_fst.tendsto _).comp hs
  have hp : Tendsto (p i) atTop (𝓝 (pE i)) := (continuous_snd.tendsto _).comp hs
  have hz : Tendsto (z i) atTop (𝓝 (zE i)) := by
    have h1 := (hx.const_sub 1).sub hp
    rw [show 1 - (1 - pE i - zE i) - pE i = zE i by ring] at h1
    exact h1.congr fun t => by ring
  have hS : Tendsto (fun t => N.susceptibility i (p i t) (z i t)) atTop (𝓝 (N.susceptibility i (pE i) (zE i))) :=
    hx.add (hp.const_mul (N.σ i))
  have hF : Tendsto (F i) atTop (𝓝 (FE i)) := by
    have h1 := R.force hN hA L.ρ_pos hS hz
    rwa [L.z_eq, mul_div_cancel_left₀ _ L.ρ_pos.ne'] at h1
  have hev : ∀ᶠ t : ℝ in atTop, t ∈ Ici (0 : ℝ) := eventually_ge_atTop 0
  refine ⟨hp.congr' ?_, hz.congr' ?_, hF.congr' ?_⟩
  · filter_upwards [hev] with t ht using (ep ht).symm
  · filter_upwards [hev] with t ht using (ez ht).symm
  · filter_upwards [hev] with t ht using (eF ht).symm

end SIRS.PartialProtectionNetwork
