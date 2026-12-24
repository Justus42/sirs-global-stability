module

public import SIRS.Unordered.Counterexample.Limit

/-!
# The fast variables stay small

The network of the counterexample is a ring of pairs of cities. After division by the equilibrium values its
state is described by two slow numbers and three fast numbers per pair. Slow are `v`, the infected of the first city
of the pair, and `P`, the susceptible of the second one. The fast numbers are stored after multiplication with the large
rate `K`:

  `Y = K (q φ - v)`, `G = K (V - P v)`, `Z = K (u - q)`,

where `V` are the infected of the second city, `φ` is `V` of the preceding pair `pr i`, `u` are the immune of the first
city and `q` are its susceptible and immune together. This file contains the equations in these coordinates, and the
box that the fast numbers do not leave (`fast_stays`).

The limit model and its constants `m` and `c` are those of `SIRS/Unordered/Counterexample`, where the susceptible die
at a higher rate and nobody is vaccinated.
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.FatalNetwork.Counterexample

open SIRS.Unified.Unordered.Counterexample (m c small mul_bd first_exit)

/-- A state in fast and slow coordinates; `q` is the scaled number of susceptible and immune people of the first
city of each pair. -/
structure Pt (ι : Type*) where
  (v P Y G Z q : ι → ℝ)

namespace Pt

variable {ι : Type*} (K : ℝ) (pr : ι → ι) (x : Pt ι) (i : ι)

noncomputable def V : ℝ := x.P i * x.v i + x.G i / K
/-- What the first city of pair `i` receives from the preceding pair. -/
noncomputable def φ : ℝ := x.V K (pr i)
/-- The immune of the first city. -/
noncomputable def u : ℝ := x.q i + x.Z i / K
/-- The susceptible of the first city. -/
noncomputable def p : ℝ := x.q i - x.Z i / (K * (K - 1))
/-- `K * (ζ - v)`. -/
def E : ℝ := x.q i - x.v i
/-- The size of the first city, divided by its size at the equilibrium. -/
noncomputable def ζ : ℝ := x.v i + x.E i / K
/-- `v' = τ * W`. -/
noncomputable def W : ℝ := x.Y i - x.φ K pr i * x.Z i / (K - 1)
/-- `P' = τ * fP`. -/
noncomputable def fP : ℝ := c * (1 - x.P i * x.v i) + (1 - x.P i) / K
/-- `q' = τ * (K * H)`. -/
noncomputable def H : ℝ := m * (1 - x.u K i) + (1 - x.ζ K i) / K - (1 - 1 / K) * x.W K pr i
/-- `Y' = τ * (K * bY)`, and in the same way for the other two. -/
noncomputable def bY : ℝ := K * (x.φ K pr i * x.H K pr i) - x.W K pr i - x.G (pr i) * x.q i
noncomputable def bG : ℝ := -x.G i - x.v i * x.fP K i - x.P i * x.W K pr i
noncomputable def bZ : ℝ :=
  -(K ^ 4 + K ^ 2 - 1) * x.Z i + (K ^ 2 - 1) * (K - 1) * (x.v i - x.p K i) - K * x.H K pr i

/-- The range of the slow variables. -/
structure Range : Prop where
  v_ge : ∀ i, 75 / 1000 ≤ x.v i
  v_le : ∀ i, x.v i ≤ 16 / 10
  P_ge : ∀ i, 9 / 10 ≤ x.P i
  P_le : ∀ i, x.P i ≤ 11 / 10

/-- The range of the slow variables, and the relation that ties `q` to the coordinates. -/
structure Slow : Prop extends x.Range where
  rel : ∀ i, x.q i * x.φ K pr i = x.v i + x.Y i / K

/-- The box for the fast variables. -/
structure Fast : Prop where
  Y : ∀ i, |x.Y i| ≤ 5
  G : ∀ i, |x.G i| ≤ 6
  Z : ∀ i, |x.Z i| ≤ 1

end Pt

variable {ι : Type*} {K : ℝ} {pr : ι → ι} {x : Pt ι}

/-- Division by `K - 1` instead of `K`. -/
theorem small' (hK : 10 ^ 32 ≤ K) {a : ℝ} (ha : |a| ≤ 10 ^ 7) : |a / (K - 1)| ≤ 1 / 10 ^ 24 := by
  have h : (0 : ℝ) < K - 1 := by linarith [show (1 : ℝ) < 10 ^ 32 by norm_num]
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  linarith [show (1 : ℝ) ≤ 10 ^ 7 by norm_num]

/-- Division by `K * (K - 1)`. -/
theorem small'' (hK : 10 ^ 32 ≤ K) {a : ℝ} (ha : |a| ≤ 10 ^ 7) : |a / (K * (K - 1))| ≤ 1 / 10 ^ 24 := by
  have h : (1 : ℝ) ≤ K := by linarith [show (1 : ℝ) < 10 ^ 32 by norm_num]
  have h1 := small' hK ha
  rw [mul_comm, ← div_div, abs_div, abs_of_pos (a := K) (by linarith)]
  exact (div_le_self (abs_nonneg _) h).trans h1

namespace Pt

theorem Pv_bd (h : x.Range) (i : ι) : 675 / 10000 ≤ x.P i * x.v i ∧ x.P i * x.v i ≤ 176 / 100 := by
  have := h.P_ge i; have := h.P_le i; have := h.v_ge i; have := h.v_le i
  constructor <;> nlinarith

theorem V_bd (hK : 10 ^ 32 ≤ K) (h : x.Range) (hf : x.Fast) (i : ι) :
    67 / 1000 ≤ x.V K i ∧ x.V K i ≤ 177 / 100 := by
  have := abs_le.1 (small hK ((hf.G i).trans (by norm_num)))
  have := Pv_bd h i
  unfold V; constructor <;> linarith

theorem φ_bd (hK : 10 ^ 32 ≤ K) (h : x.Range) (hf : x.Fast) (i : ι) :
    67 / 1000 ≤ x.φ K pr i ∧ x.φ K pr i ≤ 177 / 100 := V_bd hK h hf (pr i)

theorem q_bd (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : 42 / 1000 ≤ x.q i ∧ x.q i ≤ 24 := by
  have := abs_le.1 (small hK ((hf.Y i).trans (by norm_num)))
  have h1 := φ_bd (pr := pr) hK h.toRange hf i; have h2 := h.rel i; have := h.v_ge i; have := h.v_le i
  constructor
  · by_contra hc; nlinarith
  · by_contra hc; nlinarith

theorem u_bd (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    41 / 1000 ≤ x.u K i ∧ x.u K i ≤ 2401 / 100 := by
  have := abs_le.1 (small hK ((hf.Z i).trans (by norm_num))); have := q_bd hK h hf i
  unfold u; constructor <;> linarith

theorem p_bd (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    41 / 1000 ≤ x.p K i ∧ x.p K i ≤ 2401 / 100 := by
  have := abs_le.1 (small'' hK ((hf.Z i).trans (by norm_num))); have := q_bd hK h hf i
  unfold p; constructor <;> linarith

theorem E_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.E i| ≤ 24 := by
  have := q_bd hK h hf i; have := h.v_ge i; have := h.v_le i
  unfold E; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem ζ_bd (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    7499 / 100000 ≤ x.ζ K i ∧ x.ζ K i ≤ 160001 / 100000 := by
  have := abs_le.1 (small hK ((E_le hK h hf i).trans (by norm_num)))
  have := h.v_ge i; have := h.v_le i
  unfold ζ; constructor <;> linarith

/-- `W` is `Y`, up to almost nothing. -/
theorem W_near (hK : 10 ^ 32 ≤ K) (h : x.Range) (hf : x.Fast) (i : ι) : |x.W K pr i - x.Y i| ≤ 1 / 10 ^ 24 := by
  have h1 := φ_bd (pr := pr) hK h hf i
  have h2 := mul_bd (a := x.φ K pr i) (abs_le.2 ⟨by linarith, h1.2⟩) (hf.Z i)
  have h3 := small' hK (a := x.φ K pr i * x.Z i) (abs_le.2 ⟨by linarith, by linarith⟩)
  rwa [show x.W K pr i - x.Y i = -(x.φ K pr i * x.Z i / (K - 1)) by unfold W; ring, abs_neg]

theorem W_le (hK : 10 ^ 32 ≤ K) (h : x.Range) (hf : x.Fast) (i : ι) : |x.W K pr i| ≤ 5001 / 1000 := by
  have h1 := abs_le.1 (W_near (pr := pr) hK h hf i); have h2 := abs_le.1 (hf.Y i)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem fP_bd (hK : 10 ^ 32 ≤ K) (h : x.Range) (i : ι) : |x.fP K i| ≤ 3 / 1000 := by
  have := h.P_ge i; have := h.P_le i
  have h2 := abs_le.1 (small hK (a := 1 - x.P i) (abs_le.2 ⟨by linarith, by linarith⟩))
  have := Pv_bd h i
  unfold fP c; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `H` without its small parts. -/
theorem H_near (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    |x.H K pr i - (m * (1 - x.q i) - x.Y i)| ≤ 1 / 10 ^ 20 := by
  have h1 := abs_le.1 (small hK ((hf.Z i).trans (by norm_num)))
  have h2 := ζ_bd hK h hf i
  have h3 := abs_le.1 (small hK (a := 1 - x.ζ K i) (abs_le.2 ⟨by linarith, by linarith⟩))
  have h4 := abs_le.1 (small hK ((W_le (pr := pr) hK h.toRange hf i).trans (by norm_num)))
  have h5 := abs_le.1 (W_near (pr := pr) hK h.toRange hf i)
  have e : x.H K pr i - (m * (1 - x.q i) - x.Y i) = -m * (x.Z i / K) + (1 - x.ζ K i) / K -
      (x.W K pr i - x.Y i) + x.W K pr i / K := by unfold H u; ring
  rw [e]; unfold m; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem H_le (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.H K pr i| ≤ 98 / 10 := by
  have h1 := abs_le.1 (H_near hK h hf i); have h2 := abs_le.1 (hf.Y i); have h3 := q_bd hK h hf i
  unfold m at h1; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The part of `bY` without the factor `K`. -/
theorem lowY (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    |x.W K pr i + x.G (pr i) * x.q i| ≤ 150 := by
  have h1 := abs_le.1 (W_le (pr := pr) hK h.toRange hf i); have h2 := q_bd hK h hf i
  have h3 := mul_bd (hf.G (pr i)) (abs_le.2 ⟨by linarith, h2.2⟩)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem bY_neg (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) (hY : x.Y i = 5) :
    x.bY K pr i < 0 := by
  have h1 := φ_bd (pr := pr) hK h.toRange hf i; have h2 := abs_le.1 (lowY hK h hf i)
  have h3 := abs_le.1 (H_near hK h hf i); have h4 := q_bd hK h hf i
  have h5 : x.H K pr i ≤ -4 := by rw [hY] at h3; unfold m at h3; linarith
  have h6 : x.φ K pr i * x.H K pr i ≤ -(1 / 10) := by nlinarith
  unfold bY; nlinarith

theorem bY_pos (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) (hY : x.Y i = -5) :
    0 < x.bY K pr i := by
  have h1 := φ_bd (pr := pr) hK h.toRange hf i; have h2 := abs_le.1 (lowY hK h hf i)
  have h3 := abs_le.1 (H_near hK h hf i); have h4 := q_bd hK h hf i
  have h5 : 3 / 10 ≤ x.H K pr i := by rw [hY] at h3; unfold m at h3; linarith
  have h6 : 1 / 100 ≤ x.φ K pr i * x.H K pr i := by nlinarith
  unfold bY; nlinarith

/-- What `P` and `W` do to `G`. -/
theorem restG (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    |-(x.v i * x.fP K i) - x.P i * x.W K pr i| ≤ 56 / 10 := by
  have := h.P_ge i; have := h.P_le i; have := h.v_ge i
  have h3 := mul_bd (abs_le.2 ⟨by linarith, h.v_le i⟩) (fP_bd hK h.toRange i)
  have h4 := mul_bd (a := x.P i) (A := 11 / 10) (abs_le.2 ⟨by linarith, by linarith⟩)
    (W_le (pr := pr) hK h.toRange hf i)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- What the other variables do to `Z`. -/
theorem restZ (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    |(K ^ 2 - 1) * (K - 1) * (x.v i - x.p K i) - K * x.H K pr i| ≤ (K ^ 4 + K ^ 2 - 1) / 10 ^ 20 := by
  have k1 : (1 : ℝ) ≤ K := by linarith [show (1 : ℝ) < 10 ^ 32 by norm_num]
  have h1 := p_bd hK h hf i; have := h.v_ge i; have := h.v_le i
  have h2 : 0 ≤ (K ^ 2 - 1) * (K - 1) := by nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k1)]
  have h3 : (K ^ 2 - 1) * (K - 1) ≤ K ^ 3 := by nlinarith
  have h4 := mul_bd (a := (K ^ 2 - 1) * (K - 1)) (A := K ^ 3) (b := x.v i - x.p K i) (B := 25)
    (abs_le.2 ⟨by linarith [pow_pos (by linarith : 0 < K) 3], h3⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h5 := mul_bd (a := K) (A := K) (abs_of_pos (by linarith)).le (H_le hK h hf i)
  have h6 : 10 ^ 32 * K ^ 3 ≤ K ^ 4 := by
    rw [pow_succ K 3, mul_comm]; exact mul_le_mul_of_nonneg_left hK (by positivity)
  have h7 : K ≤ K ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k1)]
  have h8 : 1 ≤ K ^ 2 := one_le_pow₀ k1
  rw [abs_le, le_div_iff₀ (by norm_num), neg_le_iff_add_nonneg]
  constructor
  · have : 0 ≤ (K ^ 4 + K ^ 2 - 1) / 10 ^ 20 - 26 * K ^ 3 - 10 * K := by
      rw [sub_nonneg, le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; nlinarith
    linarith
  · nlinarith

end Pt

/-- A solution of the true model on `[0, 1]` in fast and slow coordinates. -/
structure IsTraj (K : ℝ) (pr : ι → ι) (τ : ℝ) (x : ℝ → Pt ι) : Prop where
  rel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, (x s).q i * (x s).φ K pr i = (x s).v i + (x s).Y i / K
  v : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).v i) (τ * (x s).W K pr i) (Ici 0) s
  P : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).P i) (τ * (x s).fP K i) (Ici 0) s
  Y : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).Y i) (τ * (K * (x s).bY K pr i)) (Ici 0) s
  G : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).G i) (τ * (K * (x s).bG K pr i)) (Ici 0) s
  Z : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).Z i) (τ * (K * (x s).bZ K pr i)) (Ici 0) s
  ζ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).ζ K i)
    (τ * (m * (1 - (x s).u K i) + (1 - (x s).ζ K i) / K)) (Ici 0) s

/-- The three families of fast variables as one family. -/
def Pt.fast (x : Pt ι) : ι × Fin 3 → ℝ
  | (i, 0) => x.Y i
  | (i, 1) => x.G i
  | (i, 2) => x.Z i

/-- The derivatives of `Pt.fast`, up to the factor `τ * K`. -/
noncomputable def Pt.bFast (K : ℝ) (pr : ι → ι) (x : Pt ι) : ι × Fin 3 → ℝ
  | (i, 0) => x.bY K pr i
  | (i, 1) => x.bG K pr i
  | (i, 2) => x.bZ K pr i

/-- Size of the box. -/
def boxSize : Fin 3 → ℝ := ![5, 6, 1]

theorem Pt.fast_iff : x.Fast ↔ ∀ k, |x.fast k| ≤ boxSize k.2 := by
  refine ⟨fun h => ?_, fun h => ⟨fun i => h (i, 0), fun i => h (i, 1), fun i => h (i, 2)⟩⟩
  rintro ⟨i, k⟩; fin_cases k
  exacts [h.Y i, h.G i, h.Z i]

theorem IsTraj.fast {τ : ℝ} {x : ℝ → Pt ι} (hx : IsTraj K pr τ x) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (fun s => (x s).fast k) (τ * (K * (x s).bFast K pr k)) (Ici 0) s := by
  rintro s hs ⟨i, k⟩; fin_cases k
  exacts [hx.Y s hs i, hx.G s hs i, hx.Z s hs i]

/-- **The fast variables do not leave their box** as long as the slow ones stay in their range. -/
theorem fast_stays [Finite ι] {τ T : ℝ} {x : ℝ → Pt ι} (hK : 10 ^ 32 ≤ K) (hτ : 0 < τ) (hT : T ≤ 1)
    (hx : IsTraj K pr τ x) (hs : ∀ s ∈ Icc 0 T, (x s).Slow K pr) (h0 : (x 0).Fast) :
    ∀ s ∈ Icc 0 T, (x s).Fast := by
  have k1 : (1 : ℝ) ≤ K := by linarith [show (1 : ℝ) < 10 ^ 32 by norm_num]
  have hK0 : (0 : ℝ) < K := by linarith
  have hA : 0 < K ^ 4 + K ^ 2 - 1 := by
    have := pow_pos hK0 4; have := one_le_pow₀ (n := 2) k1; linarith
  have hsub : ∀ s, s ∈ Icc 0 T → s ∈ Icc (0 : ℝ) 1 := fun s h => ⟨h.1, h.2.trans hT⟩
  have key := first_exit (f := fun k s => (x s).fast k) (b := fun k _ => boxSize k.2) (b' := fun _ _ => 0) (T := T)
    (fun k s h => ((hx.fast s (hsub s h) k).continuousWithinAt).mono fun t ht => ht.1)
    (fun k => continuousOn_const)
    (fun k s h => (hx.fast s (hsub s (Ico_subset_Icc_self h)) k).mono fun t ht => h.1.trans ht)
    (fun k s h => hasDerivWithinAt_const _ _ _) (Pt.fast_iff.1 h0) ?_
  · exact fun s h => Pt.fast_iff.2 (key s h)
  · rintro s h hf
    have hf := Pt.fast_iff.2 hf
    have hsl := hs s (Ico_subset_Icc_self h)
    have down : ∀ a : ℝ, a < 0 → τ * (K * a) < 0 := fun a ha => by
      have := mul_neg_of_pos_of_neg hK0 ha; exact mul_neg_of_pos_of_neg hτ this
    have up : ∀ a : ℝ, 0 < a → -0 < τ * (K * a) := fun a ha => by simpa using by positivity
    rintro ⟨i, k⟩
    have hr := abs_le.1 (Pt.restG hK hsl hf i)
    have hz := abs_le.1 (Pt.restZ hK hsl hf i)
    fin_cases k
    · exact ⟨fun h => down _ (Pt.bY_neg hK hsl hf i h), fun h => up _ (Pt.bY_pos hK hsl hf i h)⟩
    · refine ⟨fun h => down _ ?_, fun h => up _ ?_⟩ <;> change (x s).G i = _ at h <;>
        simp only [boxSize] at h <;> simp only [Pt.bFast, Pt.bG] <;> norm_num at h <;> linarith
    · refine ⟨fun h => down _ ?_, fun h => up _ ?_⟩ <;> change (x s).Z i = _ at h <;>
        simp only [boxSize] at h <;> simp only [Pt.bFast, Pt.bZ] <;> norm_num at h <;> rw [h] <;> linarith

end SIRS.FatalNetwork.Counterexample
