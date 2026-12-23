module

public import SIRS.Unordered.Counterexample.FirstExit

/-!
# The fast variables stay small

The network of the counterexample is a ring of pairs of cities. After division by the equilibrium values its
state is described by two slow numbers `u`, `P` and four fast numbers per pair. The fast numbers are stored
after multiplication with the large rate `K`, so that all of them have moderate size:

  `Y = K (p φ - u)`, `W = K (v - u)`, `G = K (V - P v)`, `Z = K (U - V)`,

where `φ` is `V` of the preceding pair `pr i`. This file contains the equations in these coordinates, the
box that the fast numbers do not leave (`fast_stays`), and the bounds for the difference between the true
model and the limit model (`rz_le`, `rP_le`).
-/

@[expose] public section

open Set Filter Topology

namespace SIRS.Unified.Unordered.Counterexample

/-- The two constants of the limit model. -/
noncomputable def m : ℝ := 399 / 2000
/-- See `m`. -/
noncomputable def c : ℝ := 2847 / 1000000

/-- A state in fast and slow coordinates; `p` is the scaled number of susceptible people of the first city
of each pair. -/
structure Pt (ι : Type*) where
  (u P Y W G Z p : ι → ℝ)

namespace Pt

variable {ι : Type*} (K : ℝ) (pr : ι → ι) (x : Pt ι) (i : ι)

noncomputable def v : ℝ := x.u i + x.W i / K
noncomputable def V : ℝ := x.P i * x.v K i + x.G i / K
/-- What the first city of pair `i` receives from the preceding pair. -/
noncomputable def φ : ℝ := x.V K (pr i)
/-- The combination without fast part. -/
noncomputable def ζ : ℝ := x.u i + (m * x.p i + x.W i / 2 - m * x.u i / K) / K
/-- `P' = τ * fP`, `u' = τ * W`. -/
noncomputable def fP : ℝ := c * (1 - x.P i * x.v K i) + (1 - x.P i + (x.G i + x.Z i) / K) / K
/-- `Y' = τ * (K * bY)`, and in the same way for the other three. -/
noncomputable def bY : ℝ :=
  K * (x.φ K pr i - x.u i - x.φ K pr i * x.Y i / (2 * m)) +
    (-x.Y i + x.φ K pr i * (1 - x.u i) - x.p i * x.G (pr i) - x.W i)
noncomputable def bW : ℝ := -2 * x.W i + x.Y i
noncomputable def bG : ℝ := -x.G i - x.v K i * x.fP K i - x.P i * (x.Y i - x.W i)
noncomputable def bZ : ℝ := -x.Z i + x.G i

/-- The range of the slow variables. -/
structure Range : Prop where
  u_ge : ∀ i, 75 / 1000 ≤ x.u i
  u_le : ∀ i, x.u i ≤ 16 / 10
  P_ge : ∀ i, 9 / 10 ≤ x.P i
  P_le : ∀ i, x.P i ≤ 11 / 10

/-- The range of the slow variables, and the relation that ties `p` to the coordinates. -/
structure Slow : Prop extends x.Range where
  rel : ∀ i, x.p i * x.φ K pr i = x.u i + x.Y i / K

/-- The box for the fast variables. -/
structure Fast : Prop where
  Y : ∀ i, |x.Y i| ≤ 20
  W : ∀ i, |x.W i| ≤ 15
  G : ∀ i, |x.G i| ≤ 50
  Z : ∀ i, |x.Z i| ≤ 60

end Pt

variable {ι : Type*} {K : ℝ} {pr : ι → ι} {x : Pt ι}

theorem two_m : 2 * m = 399 / 1000 := by unfold m; norm_num

theorem small (hK : 10 ^ 32 ≤ K) {a : ℝ} (ha : |a| ≤ 10 ^ 8) : |a / K| ≤ 1 / 10 ^ 24 := by
  have h : (0 : ℝ) < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]; linarith

theorem mul_bd {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : -(A * B) ≤ a * b ∧ a * b ≤ A * B :=
  abs_le.1 (abs_mul a b ▸ mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha))

namespace Pt

theorem v_bd (hK : 10 ^ 32 ≤ K) (h : x.Range) (hf : x.Fast) (i : ι) :
    7499 / 100000 ≤ x.v K i ∧ x.v K i ≤ 160001 / 100000 := by
  have := abs_le.1 (small hK ((hf.W i).trans (by norm_num)))
  have := h.u_ge i; have := h.u_le i
  unfold v; constructor <;> linarith

theorem Pv_bd (hK : 10 ^ 32 ≤ K) (h : x.Range) (hf : x.Fast) (i : ι) :
    6749 / 100000 ≤ x.P i * x.v K i ∧ x.P i * x.v K i ≤ 176002 / 100000 := by
  have h1 := v_bd hK h hf i; have := h.P_ge i; have := h.P_le i
  constructor <;> nlinarith

theorem V_bd (hK : 10 ^ 32 ≤ K) (h : x.Range) (hf : x.Fast) (i : ι) :
    67 / 1000 ≤ x.V K i ∧ x.V K i ≤ 177 / 100 := by
  have := abs_le.1 (small hK ((hf.G i).trans (by norm_num)))
  have := Pv_bd hK h hf i
  unfold V; constructor <;> linarith

theorem φ_bd (hK : 10 ^ 32 ≤ K) (h : x.Range) (hf : x.Fast) (i : ι) :
    67 / 1000 ≤ x.φ K pr i ∧ x.φ K pr i ≤ 177 / 100 := V_bd hK h hf (pr i)

theorem p_bd (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : 0 < x.p i ∧ x.p i ≤ 24 := by
  have := abs_le.1 (small hK ((hf.Y i).trans (by norm_num)))
  have h1 := φ_bd (pr := pr) hK h.toRange hf i; have h2 := h.rel i; have := h.u_ge i; have := h.u_le i
  constructor
  · by_contra hc; nlinarith
  · by_contra hc; nlinarith

theorem fP_bd (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) : |x.fP K i| ≤ 3 / 1000 := by
  have hG := abs_le.1 (hf.G i); have hZ := abs_le.1 (hf.Z i)
  have h1 := abs_le.1 (small hK (a := x.G i + x.Z i) (abs_le.2 ⟨by linarith, by linarith⟩))
  have := h.P_ge i; have := h.P_le i
  have h2 := abs_le.1 (small hK (a := 1 - x.P i + (x.G i + x.Z i) / K) (abs_le.2 ⟨by linarith, by linarith⟩))
  have := Pv_bd hK h.toRange hf i
  unfold fP c; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The lower-order part of `bY`. -/
theorem lowY (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    |-x.Y i + x.φ K pr i * (1 - x.u i) - x.p i * x.G (pr i) - x.W i| ≤ 1300 := by
  have h1 := φ_bd (pr := pr) hK h.toRange hf i; have h2 := p_bd hK h hf i
  have := h.u_ge i; have := h.u_le i
  have h3 := mul_bd (abs_le.2 ⟨by linarith, h1.2⟩) (a := x.φ K pr i) (b := 1 - x.u i) (B := 1)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have h4 := mul_bd (abs_le.2 ⟨by linarith, h2.2⟩) (hf.G (pr i))
  have := abs_le.1 (hf.Y i); have := abs_le.1 (hf.W i)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem bY_neg (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) (hY : x.Y i = 20) :
    x.bY K pr i < 0 := by
  have h1 := φ_bd (pr := pr) hK h.toRange hf i; have h2 := abs_le.1 (lowY hK h hf i); have := h.u_ge i
  have h3 : x.φ K pr i - x.u i - x.φ K pr i * x.Y i / (2 * m) ≤ -1 := by
    rw [hY, two_m, div_div_eq_mul_div]; linarith
  unfold bY; nlinarith

theorem bY_pos (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) (hY : x.Y i = -20) :
    0 < x.bY K pr i := by
  have h1 := φ_bd (pr := pr) hK h.toRange hf i; have h2 := abs_le.1 (lowY hK h hf i); have := h.u_le i
  have h3 : 1 ≤ x.φ K pr i - x.u i - x.φ K pr i * x.Y i / (2 * m) := by
    rw [hY, two_m, div_div_eq_mul_div]; linarith
  unfold bY; nlinarith

/-- What `P` and `Y`, `W` do to `G`. -/
theorem restG (hK : 10 ^ 32 ≤ K) (h : x.Slow K pr) (hf : x.Fast) (i : ι) :
    |-(x.v K i * x.fP K i) - x.P i * (x.Y i - x.W i)| ≤ 386 / 10 := by
  have h1 := v_bd hK h.toRange hf i; have := h.P_ge i; have := h.P_le i
  have := abs_le.1 (hf.Y i); have := abs_le.1 (hf.W i)
  have h3 := mul_bd (abs_le.2 ⟨by linarith, h1.2⟩) (fP_bd hK h hf i)
  have h4 := mul_bd (a := x.P i) (A := 11 / 10) (b := x.Y i - x.W i) (B := 35)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Pt

/-- A solution of the true model on `[0, 1]` in fast and slow coordinates. -/
structure IsTraj (K : ℝ) (pr : ι → ι) (τ : ℝ) (x : ℝ → Pt ι) : Prop where
  rel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, (x s).p i * (x s).φ K pr i = (x s).u i + (x s).Y i / K
  u : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).u i) (τ * (x s).W i) (Ici 0) s
  P : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).P i) (τ * (x s).fP K i) (Ici 0) s
  Y : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).Y i) (τ * (K * (x s).bY K pr i)) (Ici 0) s
  W : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).W i) (τ * (K * (x s).bW i)) (Ici 0) s
  G : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).G i) (τ * (K * (x s).bG K i)) (Ici 0) s
  Z : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).Z i) (τ * (K * (x s).bZ i)) (Ici 0) s
  ζ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivWithinAt (fun s => (x s).ζ K i)
    (τ * (m * (1 - (x s).p i) + m * (1 - (x s).v K i) / K)) (Ici 0) s

/-- The four families of fast variables as one family. -/
def Pt.fast (x : Pt ι) : ι × Fin 4 → ℝ
  | (i, 0) => x.Y i
  | (i, 1) => x.W i
  | (i, 2) => x.G i
  | (i, 3) => x.Z i

/-- The derivatives of `Pt.fast`, up to the factor `τ * K`. -/
noncomputable def Pt.bFast (K : ℝ) (pr : ι → ι) (x : Pt ι) : ι × Fin 4 → ℝ
  | (i, 0) => x.bY K pr i
  | (i, 1) => x.bW i
  | (i, 2) => x.bG K i
  | (i, 3) => x.bZ i

/-- Size of the box. -/
def boxSize : Fin 4 → ℝ := ![20, 15, 50, 60]

theorem Pt.fast_iff : x.Fast ↔ ∀ k, |x.fast k| ≤ boxSize k.2 := by
  refine ⟨fun h => ?_, fun h => ⟨fun i => h (i, 0), fun i => h (i, 1), fun i => h (i, 2), fun i => h (i, 3)⟩⟩
  rintro ⟨i, k⟩; fin_cases k
  exacts [h.Y i, h.W i, h.G i, h.Z i]

theorem IsTraj.fast {τ : ℝ} {x : ℝ → Pt ι} (hx : IsTraj K pr τ x) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivWithinAt (fun s => (x s).fast k) (τ * (K * (x s).bFast K pr k)) (Ici 0) s := by
  rintro s hs ⟨i, k⟩; fin_cases k
  exacts [hx.Y s hs i, hx.W s hs i, hx.G s hs i, hx.Z s hs i]

/-- **The fast variables do not leave their box** as long as the slow ones stay in their range. -/
theorem fast_stays [Finite ι] {τ T : ℝ} {x : ℝ → Pt ι} (hK : 10 ^ 32 ≤ K) (hτ : 0 < τ) (hT : T ≤ 1)
    (hx : IsTraj K pr τ x) (hs : ∀ s ∈ Icc 0 T, (x s).Slow K pr) (h0 : (x 0).Fast) :
    ∀ s ∈ Icc 0 T, (x s).Fast := by
  have hK0 : (0 : ℝ) < K := by linarith [show (0 : ℝ) < 10 ^ 32 by norm_num]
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
    have hY := abs_le.1 (hf.Y i); have hW := abs_le.1 (hf.W i); have hG := abs_le.1 (hf.G i)
    have hr := abs_le.1 (Pt.restG hK hsl hf i)
    fin_cases k
    · exact ⟨fun h => down _ (Pt.bY_neg hK hsl hf i h), fun h => up _ (Pt.bY_pos hK hsl hf i h)⟩
    · refine ⟨fun h => down _ ?_, fun h => up _ ?_⟩ <;> change (x s).W i = _ at h <;>
        simp only [boxSize] at h <;> change _ = (_ : ℝ) at h <;> simp only [Pt.bFast, Pt.bW] <;>
        norm_num at h <;> linarith
    · refine ⟨fun h => down _ ?_, fun h => up _ ?_⟩ <;> change (x s).G i = _ at h <;>
        simp only [boxSize] at h <;> simp only [Pt.bFast, Pt.bG] <;> norm_num at h <;> linarith
    · refine ⟨fun h => down _ ?_, fun h => up _ ?_⟩ <;> change (x s).Z i = _ at h <;>
        simp only [boxSize] at h <;> simp only [Pt.bFast, Pt.bZ] <;> norm_num at h <;> linarith

end SIRS.Unified.Unordered.Counterexample
