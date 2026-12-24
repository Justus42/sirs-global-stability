module

public import SIRS.FatalNetwork.Interface
public import SIRS.FatalNetwork.NetEquilibrium

@[expose] public section

/-!
# The function of the network

`Net.cityAt N e i` is the city `i` with its numbers at the equilibrium `e`. The state is extended by two variables for each
city (`Ext`). The function of the network is

`∑ i, c i * J i * (share i + U i) + ∑ i, k i * Y i * h (y i / Y i)`

with the functions `U i` of the cities (`City.Fits`) and weights `c`, `k` from the infection matrix.

* `City.Ok.share_deriv`: the derivative of the share of a city.
* `Valid.energy_decr`: the function of the network does not increase, and in case of equality every city is in its set `E i`.
-/

open Set Filter Topology Real

namespace SIRS.FatalNetwork

/-! ### Two inequalities for `h` -/

theorem hasDerivAt_hfun {p : ℝ} (hp : 0 < p) : HasDerivAt hfun (1 - 1 / p) p := by
  have h1 := ((hasDerivAt_id p).sub_const 1).sub (hasDerivAt_log hp.ne')
  exact (h1.congr_deriv (by rw [one_div])).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

/-- `h` lies above its tangents. -/
theorem hfun_tangent {p f : ℝ} (hp : 0 < p) (hf : 0 < f) : hfun f + (1 - 1 / f) * (p - f) ≤ hfun p := by
  have h1 := hfun_nonneg (div_pos hp hf)
  have h2 : hfun (p / f) = hfun p - hfun f - (1 - 1 / f) * (p - f) := by
    unfold hfun
    rw [log_div hp.ne' hf.ne']
    field_simp
    ring
  linarith

theorem two_stage_le {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : a - y - a / y + 1 ≤ hfun a - hfun y := by
  have h1 := hfun_nonneg (div_pos ha hy)
  unfold hfun at *
  rw [log_div ha.ne' hy.ne'] at h1
  linarith

/-! ### The share of a city -/

namespace City.Ok

variable {C : City} (h : C.Ok)

include h

/-- **The derivative of the share of a city.** -/
theorem share_deriv {p₁ p₂ : ℝ} {q : ℝ → Pt} {j t : ℝ} (hq : C.Moves p₁ p₂ q j t) (hx : 0 < (q t).1)
    (ha : 0 < (q t).2.1) (hj : 0 < j) : HasDerivWithinAt (fun s => C.share (q s))
      (hfun (j / C.J / ((q t).1 / C.X)) - hfun ((q t).2.1 / C.A) - C.gain (q t) j) (Iic t) t := by
  have hX := h.X_pos
  have hA := h.A_pos
  have hJ := h.J_pos
  have h1 := (hasDerivAt_hfun (div_pos hx hX)).comp_hasDerivWithinAt t (hq.x.div_const C.X)
  have h2 := (hasDerivAt_hfun (div_pos ha hA)).comp_hasDerivWithinAt t (hq.a.div_const C.A)
  refine (((h1.const_mul C.X).add (h2.const_mul C.A)).div_const C.J).congr_deriv ?_
  obtain ⟨s, hs⟩ : ∃ s, s = (q t).1 / C.X := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (q t).2.1 / C.A := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = j / C.J := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = C.μ * (1 - (q t).1) + C.δ * (q t).2.2.2.1 - C.ν * (q t).1 := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ div_pos hx hX
  have hp0 : 0 < p := hp ▸ div_pos ha hA
  have hl0 : 0 < l := hl ▸ div_pos hj hJ
  have hj' : j = C.J * l := by rw [hl, mul_div_cancel₀ _ hJ.ne']
  have ha' : (C.α + C.κ + C.μ + C.dA) * (q t).2.1 = C.J * p := by
    rw [h.eqA, hp]; field_simp
  unfold City.gain
  rw [← hs, ← hp, ← hl, ← hm, ha', hj']
  unfold hfun
  rw [log_div hl0.ne' hs0.ne', log_div hl0.ne' hp0.ne', log_div one_ne_zero hs0.ne', log_one]
  field_simp
  ring

end City.Ok

/-! ### The extended state -/

/-- A state with two additional variables for each city. -/
abbrev Ext (ι : Type*) := State ι × (ι → ℝ) × (ι → ℝ)

/-- The point of city `i`. -/
def Ext.pt {ι : Type*} (w : Ext ι) (i : ι) : City.Pt :=
  (w.1.x i, w.1.a i, w.1.y i, w.1.z i, w.2.1 i, w.2.2 i)

@[fun_prop]
theorem Ext.continuous_pt {ι : Type*} (i : ι) : Continuous fun w : Ext ι => w.pt i := by
  unfold Ext.pt; fun_prop

namespace Net

variable {ι : Type*} [Fintype ι]

/-- City `i` with its numbers at the equilibrium `e`. -/
def cityAt (N : Net ι) (e : State ι) (i : ι) : City :=
  ⟨N.α i, N.κ i, N.γ i, N.δ i, N.ν i, N.μ i, N.dA i, N.dY i, N.dZ i, e.x i, e.a i, e.y i, e.z i, e.x i * N.force e i⟩

/-- The vector field on the extended states. -/
noncomputable def extField (N : Net ι) (e : State ι) (p₁ p₂ : ι → ℝ) (w : Ext ι) : Ext ι :=
  (N.field w.1, fun i => p₁ i * (w.1.x i / e.x i - w.2.1 i), fun i => p₂ i * (w.1.x i / e.x i - w.2.2 i))

/-- The function of the network. -/
noncomputable def energy (N : Net ι) (e : State ι) (c k : ι → ℝ) (U : ι → City.Pt → ℝ) (w : Ext ι) : ℝ :=
  ∑ i, (c i * (e.x i * N.force e i) * ((N.cityAt e i).share (w.pt i) + U i (w.pt i))
    + k i * (e.y i * hfun (w.1.y i / e.y i)))

/-- The weights. -/
structure Weights (N : Net ι) (e : State ι) (c k : ι → ℝ) : Prop where
  c_pos : ∀ i, 0 < c i
  k_nonneg : ∀ i, 0 ≤ k i
  bal : ∀ j, ∑ i, c i * (e.x i * (N.WA i j * e.a j + N.WI i j * e.y j)) = c j * (e.x j * N.force e j)
  k_eq : ∀ j, k j * N.g j = ∑ i, c i * (e.x i * N.WI i j)

variable {N : Net ι}

namespace Valid

variable (hN : N.Valid)

include hN

theorem cityAt_ok {e : State ι} (he : N.IsEndemic e) (i : ι) : (N.cityAt e i).Ok := by
  obtain ⟨h1, h2, h3, h4⟩ := field_eq_zero_iff.1 he.eq i
  have hd := hN.pos_of_isEndemic he
  exact
  { α_pos := hN.α_pos i
    κ_nonneg := hN.κ_nonneg i
    γ_nonneg := hN.γ_nonneg i
    δ_nonneg := hN.δ_nonneg i
    ν_nonneg := hN.ν_nonneg i
    μ_nonneg := hN.μ_nonneg i
    dA_nonneg := hN.dA_nonneg i
    dY_nonneg := hN.dY_nonneg i
    dZ_nonneg := hN.dZ_nonneg i
    γμ_pos := hN.γμ_pos i
    δμ_pos := hN.δμ_pos i
    closed := hN.closed i
    X_pos := (hd i).1
    A_pos := (hd i).2.1
    Y_pos := (hd i).2.2.1
    J_pos := mul_pos (hd i).1 (hN.force_pos (fun j => (hd j).2.1) (fun j => (hd j).2.2.1) i)
    Z_nonneg := (hd i).2.2.2
    eqX := h1
    eqA := h2
    eqY := h3
    eqZ := h4
    size := (he.mem i).2.2.2.2 }

theorem exists_weights {e : State ι} (he : N.IsEndemic e) : ∃ c k, N.Weights e c k := by
  have hd := hN.pos_of_isEndemic he
  obtain ⟨i₀, -⟩ := he.infected
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨c, hc, hbal⟩ := exists_balancing_weights
    (A := fun i j => e.x i * (N.WA i j * e.a j + N.WI i j * e.y j)) hN.irreducible
    (fun i j => mul_nonneg (hd i).1.le (add_nonneg (mul_nonneg (hN.WA_nonneg i j) (hd j).2.1.le)
      (mul_nonneg (hN.WI_nonneg i j) (hd j).2.2.1.le))) fun i j h => mul_pos (hd i).1 (by
        replace h : 0 < N.WA i j + N.WI i j := h
        have h1 := hN.WA_nonneg i j
        have h2 := hN.WI_nonneg i j
        have h3 := (hd j).2.1
        have h4 := (hd j).2.2.1
        rcases h1.eq_or_lt with h5 | h5
        · rw [← h5, zero_mul, zero_add]
          exact mul_pos (by linarith) h4
        · exact add_pos_of_pos_of_nonneg (mul_pos h5 h3) (mul_nonneg h2 h4.le))
  refine ⟨c, fun j => (∑ i, c i * (e.x i * N.WI i j)) / N.g j, hc, fun j => ?_, fun j => ?_, fun j =>
    div_mul_cancel₀ _ (hN.g_pos j).ne'⟩
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le
      (mul_nonneg (hd i).1.le (hN.WI_nonneg i j))) (hN.g_pos j).le
  · rw [← hbal j, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl

/-- **The sum over the network is not positive.** -/
theorem balance_nonpos {e s : State ι} (he : N.IsEndemic e) {c k : ι → ℝ} (hw : N.Weights e c k)
    (ha : ∀ i, 0 < s.a i) (hy : ∀ i, 0 < s.y i) :
    ∑ i, (c i * (e.x i * N.force e i) * (hfun (N.force s i / N.force e i) - hfun (s.a i / e.a i))
      + k i * (N.g i * e.y i * (hfun (s.a i / e.a i) - hfun (s.y i / e.y i)))) ≤ 0 := by
  have hd := hN.pos_of_isEndemic he
  have hFe := hN.force_pos (fun j => (hd j).2.1) fun j => (hd j).2.2.1
  have hFs := hN.force_pos ha hy
  -- convexity in every city
  have h1 : ∀ i, N.force e i * hfun (N.force s i / N.force e i)
      ≤ ∑ j, (N.WA i j * e.a j * hfun (s.a j / e.a j) + N.WI i j * e.y j * hfun (s.y j / e.y j)) := fun i => by
    obtain ⟨f, hf⟩ : ∃ f, f = N.force s i / N.force e i := ⟨_, rfl⟩
    have hf0 : 0 < f := hf ▸ div_pos (hFs i) (hFe i)
    have h2 : ∀ j, N.WA i j * e.a j * (hfun f + (1 - 1 / f) * (s.a j / e.a j - f))
        + N.WI i j * e.y j * (hfun f + (1 - 1 / f) * (s.y j / e.y j - f))
        ≤ N.WA i j * e.a j * hfun (s.a j / e.a j) + N.WI i j * e.y j * hfun (s.y j / e.y j) := fun j =>
      add_le_add
        (mul_le_mul_of_nonneg_left (hfun_tangent (div_pos (ha j) (hd j).2.1) hf0)
          (mul_nonneg (hN.WA_nonneg i j) (hd j).2.1.le))
        (mul_le_mul_of_nonneg_left (hfun_tangent (div_pos (hy j) (hd j).2.2.1) hf0)
          (mul_nonneg (hN.WI_nonneg i j) (hd j).2.2.1.le))
    rw [← hf]
    refine (le_of_eq ?_).trans (Finset.sum_le_sum fun j _ => h2 j)
    have h3 : ∀ j, N.WA i j * e.a j * (hfun f + (1 - 1 / f) * (s.a j / e.a j - f))
        + N.WI i j * e.y j * (hfun f + (1 - 1 / f) * (s.y j / e.y j - f))
        = (N.WA i j * e.a j + N.WI i j * e.y j) * (hfun f - (1 - 1 / f) * f)
          + (N.WA i j * s.a j + N.WI i j * s.y j) * (1 - 1 / f) := fun j => by
      have := (hd j).2.1.ne'
      have := (hd j).2.2.1.ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    change _ = N.force e i * _ + N.force s i * _
    have h4 : N.force s i = N.force e i * f := by rw [hf, mul_div_cancel₀ _ (hFe i).ne']
    rw [h4]; ring
  have h2 : ∀ i, c i * (e.x i * N.force e i) * (hfun (N.force s i / N.force e i) - hfun (s.a i / e.a i))
      + k i * (N.g i * e.y i * (hfun (s.a i / e.a i) - hfun (s.y i / e.y i)))
      ≤ (∑ j, c i * (e.x i * (N.WA i j * e.a j * hfun (s.a j / e.a j) + N.WI i j * e.y j * hfun (s.y j / e.y j))))
        + (-(c i * (e.x i * N.force e i) * hfun (s.a i / e.a i))
          + k i * N.g i * e.y i * (hfun (s.a i / e.a i) - hfun (s.y i / e.y i))) := fun i => by
    have := mul_le_mul_of_nonneg_left (h1 i) (mul_pos (hw.c_pos i) (hd i).1).le
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← hw.bal j, hw.k_eq j]
  simp only [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by ring

/-! ### Solutions of the extended model -/

variable {e : State ι} (he : N.IsEndemic e) {p₁ p₂ : ι → ℝ} {w : ℝ → Ext ι}

omit hN in
theorem solves_fst (hw : Solves (N.extField e p₁ p₂) w) : Solves N.field fun t => (w t).1 := fun t ht =>
  (hasFDerivAt_fst (𝕜 := ℝ) (p := w t)).comp_hasDerivWithinAt t (hw t ht)

omit hN in
theorem deriv_clock (hw : Solves (N.extField e p₁ p₂) w) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => (w τ).2.1 i) (p₁ i * ((w t).1.x i / e.x i - (w t).2.1 i)) (Ici 0) t ∧
    HasDerivWithinAt (fun τ => (w τ).2.2 i) (p₂ i * ((w t).1.x i / e.x i - (w t).2.2 i)) (Ici 0) t := by
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivWithinAt t (hw t ht)
  exact ⟨hasDerivWithinAt_pi.1 ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivWithinAt t h1) i,
    hasDerivWithinAt_pi.1 ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivWithinAt t h1) i⟩

omit hN in
theorem moves (hw : Solves (N.extField e p₁ p₂) w) (i : ι) {t : ℝ} (ht : 0 < t) :
    (N.cityAt e i).Moves (p₁ i) (p₂ i) (fun τ => (w τ).pt i) ((w t).1.x i * N.force (w t).1 i) t := by
  have h1 := solves_fst hw t ht.le
  have h2 := deriv_clock hw i ht.le
  exact ⟨left_deriv (State.deriv_x h1 i) ht, left_deriv (State.deriv_a h1 i) ht, left_deriv (State.deriv_y h1 i) ht,
    left_deriv (State.deriv_z h1 i) ht, left_deriv h2.1 ht, left_deriv h2.2 ht⟩

include he

/-- **The function of the network does not increase.** -/
theorem energy_decr {c k : ι → ℝ} (hck : N.Weights e c k) {R E : ι → Set City.Pt} {U : ι → City.Pt → ℝ}
    (hU : ∀ i, (N.cityAt e i).Fits (p₁ i) (p₂ i) (R i) (E i) (U i)) (hw : Solves (N.extField e p₁ p₂) w) {t : ℝ}
    (ht : 0 < t) (hpos : ∀ i, 0 < (w t).1.x i ∧ 0 < (w t).1.a i ∧ 0 < (w t).1.y i)
    (hR : ∀ i, (w t).pt i ∈ R i) (hRl : ∀ i, ∀ᶠ s in 𝓝[<] t, (w s).pt i ∈ R i) :
    ∃ D ≤ 0, LDini (fun τ => N.energy e c k U (w τ)) t D ∧ (D = 0 → ∀ i, (w t).pt i ∈ E i) := by
  have hd := hN.pos_of_isEndemic he
  have hok := hN.cityAt_ok he
  have hFe := hN.force_pos (fun j => (hd j).2.1) fun j => (hd j).2.2.1
  have hFs := hN.force_pos (fun j => (hpos j).2.1) fun j => (hpos j).2.2
  have hj : ∀ i, 0 < (w t).1.x i * N.force (w t).1 i := fun i => mul_pos (hpos i).1 (hFs i)
  choose d hd1 hd2 hd3 using fun i => (hU i).decr _ _ t (hj i) (moves hw i ht) (hR i) (hRl i)
  let G : ι → ℝ := fun i => (N.cityAt e i).gain ((w t).pt i) ((w t).1.x i * N.force (w t).1 i)
  have hcJ : ∀ i, 0 < c i * (e.x i * N.force e i) := fun i => mul_pos (hck.c_pos i) (hok i).J_pos
  refine ⟨∑ i, c i * (e.x i * N.force e i) * (d i - G i), Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hcJ i).le (sub_nonpos.2 (hd2 i)), ?_, fun hD i => ?_⟩
  · -- the second stage
    have hY : ∀ i, HasDerivWithinAt (fun τ => e.y i * hfun ((w τ).1.y i / e.y i))
        (N.g i * e.y i * ((w t).1.a i / e.a i - (w t).1.y i / e.y i
          - (w t).1.a i / e.a i / ((w t).1.y i / e.y i) + 1)) (Iic t) t := fun i => by
      have h1 := left_deriv (State.deriv_y (solves_fst hw t ht.le) i) ht
      have h2 := (hasDerivAt_hfun (div_pos (hpos i).2.2 (hd i).2.2.1)).comp_hasDerivWithinAt t (h1.div_const (e.y i))
      refine (h2.const_mul (e.y i)).congr_deriv ?_
      have h3 : N.α i * e.a i = N.g i * e.y i := (hok i).eqY
      have h4 := (hd i).2.2.1.ne'
      have h5 := (hd i).2.1.ne'
      have h6 := (hpos i).2.2.ne'
      have h7 : N.α i = N.g i * e.y i / e.a i := by rw [← h3, mul_div_cancel_right₀ _ h5]
      rw [field_y, h7]
      field_simp
      ring
    have hS := fun i => (hok i).share_deriv (moves hw i ht) (hpos i).1 (hpos i).2.1 (hj i)
    have h1 := LDini.sum (s := Finset.univ) (t := t) fun i _ =>
      (((LDini.of_deriv (hS i)).add (hd1 i)).const_mul (hcJ i).le).add
        ((LDini.of_deriv (hY i)).const_mul (hck.k_nonneg i))
    refine h1.mono ?_
    have h2 := hN.balance_nonpos he hck (s := (w t).1) (fun i => (hpos i).2.1) fun i => (hpos i).2.2
    have h3 : ∀ i, hfun ((w t).1.x i * N.force (w t).1 i / (e.x i * N.force e i) / ((w t).1.x i / e.x i))
        = hfun (N.force (w t).1 i / N.force e i) := fun i => by
      congr 1
      have := (hpos i).1.ne'
      have := (hd i).1.ne'
      have := (hFe i).ne'
      field_simp
    have h4 : ∀ i, c i * (e.x i * N.force e i) * (hfun (N.force (w t).1 i / N.force e i)
        - hfun ((w t).1.a i / e.a i) - G i + d i) + k i * (N.g i * e.y i * ((w t).1.a i / e.a i - (w t).1.y i / e.y i
          - (w t).1.a i / e.a i / ((w t).1.y i / e.y i) + 1))
        ≤ c i * (e.x i * N.force e i) * (d i - G i)
          + (c i * (e.x i * N.force e i) * (hfun (N.force (w t).1 i / N.force e i) - hfun ((w t).1.a i / e.a i))
            + k i * (N.g i * e.y i * (hfun ((w t).1.a i / e.a i) - hfun ((w t).1.y i / e.y i)))) := fun i => by
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (two_stage_le
        (div_pos (hpos i).2.1 (hd i).2.1) (div_pos (hpos i).2.2 (hd i).2.2.1))
          (mul_pos (hN.g_pos i) (hd i).2.2.1).le) (hck.k_nonneg i)
      linarith
    have h5 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i).trans_eq Finset.sum_add_distrib
    refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans (h5.trans (by linarith))
    rw [← h3 i]
    rfl
  · have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hcJ i).le
      (sub_nonpos.2 (hd2 i))).1 hD i (Finset.mem_univ i)
    exact hd3 i (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hcJ i).ne'))

end Valid

end Net

end SIRS.FatalNetwork
