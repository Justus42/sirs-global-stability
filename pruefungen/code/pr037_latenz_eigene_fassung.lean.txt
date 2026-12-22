import SIRS.Latency.Main
import SIRS.Latency.Example

/-!
# Prüfung von Pull Request 37, Teil B: eigene Fassung des Satzes mit Latenzzeit

Die Aussage von `latenz_schwellensatz` benutzt keine Definition des Repos, nur Mathlib. `x` ist eine
eigene Funktion mit eigener Gleichung, `R0` kommt nur über Eigenwerte vor, `V` und `V'` sind
ausgeschrieben. Der Beweis leitet sie aus den Sätzen in `lean/SIRS/Latency/` ab. Die Definitionen im
Namensraum `Hilf` sind nur Hilfen des Beweises.

Aufruf in `lean/` nach dem Bau: `lake env lean ../pruefungen/code/pr037_latenz_eigene_fassung.lean`
-/

open Filter Topology Set

namespace SIRS.Latency.Hilf

variable {n : ℕ} {P : Params (Fin n)}

/-- Die vier Gleichungen, wie im Hauptsatz. -/
def Sol (P : Params (Fin n)) (x a y z : ℝ → Fin n → ℝ) : Prop := ∀ t, 0 ≤ t → ∀ i,
  HasDerivWithinAt (fun s => x s i)
    (P.μ i * (1 - x t i) + P.δ i * z t i - x t i * ∑ j, P.W i j * y t j) (Ici 0) t ∧
  HasDerivWithinAt (fun s => a s i)
    (x t i * ∑ j, P.W i j * y t j - (P.α i + P.μ i) * a t i) (Ici 0) t ∧
  HasDerivWithinAt (fun s => y s i) (P.α i * a t i - (P.γ i + P.μ i) * y t i) (Ici 0) t ∧
  HasDerivWithinAt (fun s => z s i) (P.γ i * y t i - (P.δ i + P.μ i) * z t i) (Ici 0) t

def Adm (x a y z : Fin n → ℝ) : Prop := ∀ i,
  0 ≤ x i ∧ 0 ≤ a i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + a i + y i + z i = 1

def Near (r : ℝ) (x a y z X A Y Z : Fin n → ℝ) : Prop := ∀ i,
  |x i - X i| < r ∧ |a i - A i| < r ∧ |y i - Y i| < r ∧ |z i - Z i| < r

def Stable (P : Params (Fin n)) (X A Y Z : Fin n → ℝ) : Prop := ∀ ε > 0, ∃ η > 0,
  ∀ x a y z, Sol P x a y z → Adm (x 0) (a 0) (y 0) (z 0) →
    Near η (x 0) (a 0) (y 0) (z 0) X A Y Z → ∀ t, 0 ≤ t → Near ε (x t) (a t) (y t) (z t) X A Y Z

/-- Die Summe bleibt 1. -/
theorem sum_one {x a y z : ℝ → Fin n → ℝ} (h : Sol P x a y z) (h0 : Adm (x 0) (a 0) (y 0) (z 0))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : x t i + a t i + y t i + z t i = 1 := by
  have hF : LocallyLipschitz fun r : ℝ => P.μ i * (1 - r) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)
  have h1 : Solves (fun r : ℝ => P.μ i * (1 - r)) fun t => x t i + a t i + y t i + z t i :=
    fun t ht => by
      obtain ⟨hx, ha, hy, hz⟩ := h t ht i
      exact (((hx.add ha).add hy).add hz).congr_deriv (by ring)
  have h2 : Solves (fun r : ℝ => P.μ i * (1 - r)) fun _ => (1 : ℝ) := solves_const (by simp)
  exact h1.eq_of_eq hF h2 (h0 i).2.2.2.2 ht

theorem x_eq {x a y z : Fin n → ℝ} (h : ∀ i, x i + a i + y i + z i = 1) :
    x = State.x (a, y, z) := by
  funext i
  change x i = 1 - a i - y i - z i
  linarith [h i]

theorem toSolves {x a y z : ℝ → Fin n → ℝ} (h : Sol P x a y z)
    (h0 : Adm (x 0) (a 0) (y 0) (z 0)) : Solves P.field fun t => (a t, y t, z t) := by
  intro t ht
  have hx : ∀ i, x t i = 1 - a t i - y t i - z t i := fun i => by linarith [sum_one h h0 ht i]
  refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_)
    (HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_)
      (hasDerivWithinAt_pi.2 fun i => ?_))
  · refine (h t ht i).2.1.congr_deriv ?_
    rw [hx]; rfl
  · exact (h t ht i).2.2.1
  · exact (h t ht i).2.2.2

theorem ofSolves {u : ℝ → State (Fin n)} (h : Solves P.field u) :
    Sol P (fun t => (u t).x) (fun t => (u t).a) (fun t => (u t).y) (fun t => (u t).z) := by
  intro t ht i
  refine ⟨(State.hasDerivWithinAt_x (h t ht) i).congr_deriv ?_, State.hasDerivWithinAt_a (h t ht) i,
    State.hasDerivWithinAt_y (h t ht) i, State.hasDerivWithinAt_z (h t ht) i⟩
  exact P.dx_eq (u t) i

theorem adm_iff {x a y z : Fin n → ℝ} :
    Adm x a y z ↔ (a, y, z) ∈ admissible (Fin n) ∧ x = State.x (a, y, z) := by
  constructor
  · intro h
    have hx := x_eq fun i => (h i).2.2.2.2
    exact ⟨fun i => ⟨by rw [← hx]; exact (h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2.1⟩, hx⟩
  · rintro ⟨h, rfl⟩ i
    exact ⟨(h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2, State.sum_eq_one _ i⟩

theorem adm_of (s : State (Fin n)) (h : s ∈ admissible (Fin n)) : Adm s.x s.a s.y s.z :=
  adm_iff.2 ⟨h, rfl⟩

theorem dist_lt_of_near {r : ℝ} (hr : 0 < r) {x a y z X A Y Z : Fin n → ℝ}
    (h : Near r x a y z X A Y Z) : dist (a, y, z) (A, Y, Z) < r := by
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt ((dist_pi_lt_iff hr).2 fun i => (h i).2.1)
    (max_lt ((dist_pi_lt_iff hr).2 fun i => (h i).2.2.1) ((dist_pi_lt_iff hr).2 fun i => (h i).2.2.2))

theorem near_of_dist {r : ℝ} (hr : 0 < r) {a y z A Y Z : Fin n → ℝ}
    (h : dist (a, y, z) (A, Y, Z) < r / 3) :
    Near r (State.x (a, y, z)) a y z (State.x (A, Y, Z)) A Y Z := by
  have hr' : 0 < r / 3 := by linarith
  rw [Prod.dist_eq, Prod.dist_eq] at h
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  obtain ⟨h2, h3⟩ := max_lt_iff.1 h2
  intro i
  have h1 : |a i - A i| < r / 3 := (dist_pi_lt_iff hr').1 h1 i
  have h2 : |y i - Y i| < r / 3 := (dist_pi_lt_iff hr').1 h2 i
  have h3 : |z i - Z i| < r / 3 := (dist_pi_lt_iff hr').1 h3 i
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  change |1 - a i - y i - z i - (1 - A i - Y i - Z i)| < r
  rw [abs_lt] at *
  constructor <;> linarith

theorem stable_iff (A Y Z : Fin n → ℝ) :
    Stable P (State.x (A, Y, Z)) A Y Z ↔ StableIn P.field (admissible (Fin n)) (A, Y, Z) := by
  constructor
  · intro h ε hε
    obtain ⟨η, hη, h⟩ := h ε hε
    refine ⟨η / 3, by linarith, fun u hu h0 hd t ht => ?_⟩
    exact dist_lt_of_near hε (h _ _ _ _ (ofSolves hu) (adm_of _ h0) (near_of_dist hη hd) t ht)
  · intro h ε hε
    obtain ⟨η, hη, h⟩ := h (ε / 3) (by linarith)
    refine ⟨η, hη, fun x a y z hs h0 hn t ht => ?_⟩
    have := h _ (toSolves hs h0) (adm_iff.1 h0).1 (dist_lt_of_near hη hn) t ht
    rw [x_eq (sum_one hs h0 ht)]
    exact near_of_dist hε this

theorem goes {x a y z : ℝ → Fin n → ℝ} (h : Sol P x a y z) (h0 : Adm (x 0) (a 0) (y 0) (z 0))
    {A Y Z : Fin n → ℝ} (ht : Tendsto (fun t => (a t, y t, z t)) atTop (𝓝 (A, Y, Z))) (i : Fin n) :
    Tendsto (fun t => x t i) atTop (𝓝 (State.x (A, Y, Z) i)) ∧
      Tendsto (fun t => a t i) atTop (𝓝 (A i)) ∧ Tendsto (fun t => y t i) atTop (𝓝 (Y i)) ∧
      Tendsto (fun t => z t i) atTop (𝓝 (Z i)) := by
  refine ⟨?_, ((State.continuous_a i).tendsto _).comp ht, ((State.continuous_y i).tendsto _).comp ht,
    ((State.continuous_z i).tendsto _).comp ht⟩
  refine (((State.continuous_x i).tendsto _).comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (congrFun (x_eq (sum_one h h0 ht)) i).symm

theorem R0_le_one_iff_eig : P.R0 ≤ 1 ↔ ∀ l : ℂ, (∃ w : Fin n → ℂ, w ≠ 0 ∧ ∀ i,
    ∑ j, ((P.W i j * P.α j / ((P.α j + P.μ j) * (P.γ j + P.μ j)) : ℝ) : ℂ) * w j = l * w i) →
      ‖l‖ ≤ 1 := by
  rw [Params.R0, spectralRadius_eq_of_unital, iSup₂_le_iff]
  refine forall_congr' fun l => ?_
  have h1 : l ∈ spectrum ℂ (P.nextGen.map (algebraMap ℝ ℂ)) ↔ ∃ w : Fin n → ℂ, w ≠ 0 ∧ ∀ i,
      ∑ j, ((P.W i j * P.α j / ((P.α j + P.μ j) * (P.γ j + P.μ j)) : ℝ) : ℂ) * w j = l * w i := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero, funext_iff]
    exact forall_congr' fun i => eq_comm
  have h2 : ‖l‖ₑ ≤ 1 ↔ ‖l‖ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
  rw [h1, h2]

theorem equi_iff {X A Y Z : Fin n → ℝ} (h : Adm X A Y Z) :
    (∀ i, P.μ i * (1 - X i) + P.δ i * Z i - X i * ∑ j, P.W i j * Y j = 0 ∧
      X i * ∑ j, P.W i j * Y j - (P.α i + P.μ i) * A i = 0 ∧
      P.α i * A i - (P.γ i + P.μ i) * Y i = 0 ∧ P.γ i * Y i - (P.δ i + P.μ i) * Z i = 0) ↔
    P.field (A, Y, Z) = 0 := by
  obtain ⟨-, rfl⟩ := adm_iff.1 h
  rw [Params.field_eq_zero_iff]
  refine forall_congr' fun i => ?_
  simp only [sub_eq_zero]
  refine ⟨fun h => h.2, fun h' => ⟨?_, h'⟩⟩
  have h1 := P.dx_eq (A, Y, Z) i
  have e1 : P.da (A, Y, Z) i = 0 := sub_eq_zero.2 h'.1
  have e2 : P.dy (A, Y, Z) i = 0 := sub_eq_zero.2 h'.2.1
  have e3 : P.dz (A, Y, Z) i = 0 := sub_eq_zero.2 h'.2.2
  rw [e1, e2, e3] at h1
  change P.μ i * (1 - State.x (A, Y, Z) i) + P.δ i * State.z (A, Y, Z) i
    = State.x (A, Y, Z) i * ∑ j, P.W i j * State.y (A, Y, Z) j
  linarith

theorem Vdot_written (c : Fin n → ℝ) (e s : State (Fin n)) :
    (fractions (Fin n)).Vdot P.field (weight P c e) e s = ∑ i, c i *
        ((1 - e.x i / s.x i) * (P.μ i * (1 - s.x i) + P.δ i * s.z i - s.x i * ∑ j, P.W i j * s.y j)
        + (1 - e.a i / s.a i) * (s.x i * ∑ j, P.W i j * s.y j - (P.α i + P.μ i) * s.a i)
        + (P.α i + P.μ i + P.δ i * e.z i) / P.α i
          * ((1 - e.y i / s.y i) * (P.α i * s.a i - (P.γ i + P.μ i) * s.y i))
        + P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i)
          * ((1 - e.z i / s.z i) * (P.γ i * s.y i - (P.δ i + P.μ i) * s.z i))) := by
  rw [Fractions.Vdot, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four, ← P.dx_eq]
  change c i * 1 * ((1 - e.x i / s.x i) * -(P.da s i + P.dy s i + P.dz s i))
    + c i * 1 * ((1 - e.a i / s.a i) * P.da s i)
    + c i * ((P.α i + P.μ i + P.δ i * e.z i) / P.α i) * ((1 - e.y i / s.y i) * P.dy s i)
    + c i * (P.δ i * (e.a i + e.y i) / (P.δ i + P.μ i)) * ((1 - e.z i / s.z i) * P.dz s i) = _
  simp only [Params.da, Params.dy, Params.dz]
  ring

def Inf (a y : Fin n → ℝ) : Prop := ∃ i, a i ≠ 0 ∨ y i ≠ 0

def Equi (P : Params (Fin n)) (x a y z : Fin n → ℝ) : Prop := ∀ i,
  P.μ i * (1 - x i) + P.δ i * z i - x i * ∑ j, P.W i j * y j = 0 ∧
  x i * ∑ j, P.W i j * y j - (P.α i + P.μ i) * a i = 0 ∧
  P.α i * a i - (P.γ i + P.μ i) * y i = 0 ∧ P.γ i * y i - (P.δ i + P.μ i) * z i = 0

def Goes (x a y z : ℝ → Fin n → ℝ) (X A Y Z : Fin n → ℝ) : Prop :=
  ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (X i)) ∧
    Tendsto (fun t => a t i) atTop (𝓝 (A i)) ∧ Tendsto (fun t => y t i) atTop (𝓝 (Y i)) ∧
    Tendsto (fun t => z t i) atTop (𝓝 (Z i))

def Eig (P : Params (Fin n)) (l : ℂ) : Prop := ∃ w : Fin n → ℂ, w ≠ 0 ∧ ∀ i,
  ∑ j, ((P.W i j * P.α j / ((P.α j + P.μ j) * (P.γ j + P.μ j)) : ℝ) : ℂ) * w j = l * w i

theorem part1 (hP : P.Valid) (X A Y Z : Fin n → ℝ) (h0 : Adm X A Y Z) :
    ∃ x a y z, Sol P x a y z ∧
      (x 0 = X ∧ a 0 = A ∧ y 0 = Y ∧ z 0 = Z) ∧ (∀ t, 0 ≤ t → Adm (x t) (a t) (y t) (z t)) ∧
      ∀ x' a' y' z', Sol P x' a' y' z' → (x' 0 = X ∧ a' 0 = A ∧ y' 0 = Y ∧ z' 0 = Z) →
        ∀ t, 0 ≤ t → x' t = x t ∧ a' t = a t ∧ y' t = y t ∧ z' t = z t := by
  obtain ⟨h1, h2⟩ := adm_iff.1 h0
  obtain ⟨u, hu0, hu, hadm, huniq⟩ := exists_unique_solution hP h1
  refine ⟨fun t => (u t).x, fun t => (u t).a, fun t => (u t).y, fun t => (u t).z, ofSolves hu, ?_,
    fun t ht => adm_of _ (hadm t ht), ?_⟩
  · simp only [hu0]; exact ⟨h2.symm, rfl, rfl, rfl⟩
  · rintro x' a' y' z' hs ⟨rfl, rfl, rfl, rfl⟩ t ht
    have h3 : (a' t, y' t, z' t) = u t := huniq _ rfl (toSolves hs h0) t ht
    simp only [← h3]
    exact ⟨x_eq (sum_one hs h0 ht), rfl, rfl, rfl⟩

theorem hfree : (1 : Fin n → ℝ) = State.x (0, 0, 0) := by
  funext i; change (1 : ℝ) = 1 - 0 - 0 - 0; norm_num

theorem stable_free : Stable P 1 0 0 0 ↔ StableIn P.field (admissible (Fin n)) (diseaseFree _) := by
  rw [hfree]; exact stable_iff 0 0 0

theorem part2 (hP : P.Valid) (hE : ∀ l, Eig P l → ‖l‖ ≤ 1) :
    (∀ X A Y Z, Adm X A Y Z → Inf A Y → ¬ Equi P X A Y Z) ∧ Stable P 1 0 0 0 ∧
      ∀ x a y z, Sol P x a y z → Adm (x 0) (a 0) (y 0) (z 0) → Goes x a y z 1 0 0 0 := by
  obtain ⟨h1, h2, h3⟩ := (thresholdLaw hP).2.1 (R0_le_one_iff_eig.2 hE)
  refine ⟨fun X A Y Z h0 hI hEq => h1 _ (adm_iff.1 h0).1 hI ((equi_iff h0).1 hEq),
    stable_free.2 h2, fun x a y z hs h0 => ?_⟩
  rw [hfree]
  exact goes hs h0 (h3 _ (toSolves hs h0) (adm_iff.1 h0).1)

theorem part3 (hP : P.Valid) (hE : ∃ l, Eig P l ∧ 1 < ‖l‖) :
    ¬ Stable P 1 0 0 0 ∧ ∃ X A Y Z, Adm X A Y Z ∧ Inf A Y ∧
      Equi P X A Y Z ∧ (∀ X' A' Y' Z', Adm X' A' Y' Z' → Inf A' Y' → Equi P X' A' Y' Z' →
        X' = X ∧ A' = A ∧ Y' = Y ∧ Z' = Z) ∧ Stable P X A Y Z ∧
      ∀ x a y z, Sol P x a y z → Adm (x 0) (a 0) (y 0) (z 0) → Inf (a 0) (y 0) →
        Goes x a y z X A Y Z := by
  obtain ⟨l, hl, hl1⟩ := hE
  have hR : 1 < P.R0 := by
    by_contra h
    exact absurd (R0_le_one_iff_eig.1 (not_lt.1 h) l hl) (not_le.2 hl1)
  obtain ⟨h1, -, ⟨A, Y, Z⟩, he, hI, hF, hu, hs, hc⟩ := (thresholdLaw hP).2.2 hR
  have h0 : Adm (State.x (A, Y, Z)) A Y Z := adm_of _ he
  refine ⟨fun h => h1 (stable_free.1 h), State.x (A, Y, Z), A, Y, Z, h0, hI, (equi_iff h0).2 hF, ?_,
    (stable_iff A Y Z).2 hs, fun x a y z hs h0 hI =>
      goes hs h0 (hc _ (toSolves hs h0) (adm_iff.1 h0).1 hI)⟩
  intro X' A' Y' Z' h0' hI' hE'
  have h3 := hu _ (adm_iff.1 h0').1 hI' ((equi_iff h0').1 hE')
  have h4 := (adm_iff.1 h0').2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl⟩ := h3
  exact ⟨h4, rfl, rfl, rfl⟩

noncomputable def G (q r : ℝ) : ℝ := q - r - r * Real.log (q / r)

def Bal (P : Params (Fin n)) (X Y c : Fin n → ℝ) : Prop := (∀ i, 0 < c i) ∧
  ∀ i, ∑ j, c i * X i * P.W i j * Y j = ∑ j, c j * X j * P.W j i * Y i

noncomputable def V (P : Params (Fin n)) (X A Y Z c x a y z : Fin n → ℝ) : ℝ :=
  ∑ i, c i * (G (x i) (X i)
    + G (a i) (A i) + (P.α i + P.μ i + P.δ i * Z i) / P.α i * G (y i) (Y i)
    + P.δ i * (A i + Y i) / (P.δ i + P.μ i) * G (z i) (Z i))

noncomputable def V' (P : Params (Fin n)) (X A Y Z c x a y z : Fin n → ℝ) : ℝ := ∑ i, c i *
  ((1 - X i / x i) * (P.μ i * (1 - x i) + P.δ i * z i - x i * ∑ j, P.W i j * y j)
  + (1 - A i / a i) * (x i * ∑ j, P.W i j * y j - (P.α i + P.μ i) * a i)
  + (P.α i + P.μ i + P.δ i * Z i) / P.α i
    * ((1 - Y i / y i) * (P.α i * a i - (P.γ i + P.μ i) * y i))
  + P.δ i * (A i + Y i) / (P.δ i + P.μ i)
    * ((1 - Z i / z i) * (P.γ i * y i - (P.δ i + P.μ i) * z i)))

theorem key {x a y z A Y Z : Fin n → ℝ} (h : ∀ i, x i + a i + y i + z i = 1) (c : Fin n → ℝ) :
    V P (State.x (A, Y, Z)) A Y Z c x a y z
        = (fractions (Fin n)).V (weight P c (A, Y, Z)) (A, Y, Z) (a, y, z) ∧
      V' P (State.x (A, Y, Z)) A Y Z c x a y z
        = (fractions (Fin n)).Vdot P.field (weight P c (A, Y, Z)) (A, Y, Z) (a, y, z) := by
  rw [x_eq h, V_eq, Vdot_written]
  exact ⟨rfl, rfl⟩

theorem part4 (hP : P.Valid) (X A Y Z : Fin n → ℝ) (h0 : Adm X A Y Z) (hI : Inf A Y)
    (hE : Equi P X A Y Z) : (∃ c, Bal P X Y c) ∧ ∀ c, Bal P X Y c →
      (∀ x a y z : Fin n → ℝ,
        (∀ i, 0 < x i ∧ 0 < a i ∧ 0 < y i ∧ 0 < z i ∧ x i + a i + y i + z i = 1) →
        0 ≤ V P X A Y Z c x a y z ∧ (V P X A Y Z c x a y z = 0 ↔ x = X ∧ a = A ∧ y = Y ∧ z = Z) ∧
        V' P X A Y Z c x a y z ≤ 0 ∧
        (V' P X A Y Z c x a y z = 0 ↔ x = X ∧ a = A ∧ y = Y ∧ z = Z)) ∧
      ∀ x a y z, Sol P x a y z → Adm (x 0) (a 0) (y 0) (z 0) → Inf (a 0) (y 0) → ∀ t, 0 < t →
        (∀ i, 0 < x t i ∧ 0 < a t i ∧ 0 < y t i ∧ 0 < z t i) ∧
        HasDerivAt (fun s => V P X A Y Z c (x s) (a s) (y s) (z s))
          (V' P X A Y Z c (x t) (a t) (y t) (z t)) t := by
  obtain ⟨he, rfl⟩ := adm_iff.1 h0
  have hF := (equi_iff (P := P) h0).1 hE
  have hin := inner_of_equilibrium hP he hI hF
  have hBal : ∀ c, Bal P (State.x (A, Y, Z)) Y c ↔ (∀ i, 0 < c i) ∧ ∀ i,
      ∑ j, c i * (State.x (A, Y, Z) i * P.W i j * State.y (A, Y, Z) j)
        = ∑ j, c j * (State.x (A, Y, Z) j * P.W j i * State.y (A, Y, Z) i) := fun c => by
    simp only [Bal, mul_assoc]; exact Iff.rfl
  refine ⟨?_, fun c hc => ⟨fun x a y z h => ?_, fun x a y z hs h0' hI' t ht => ?_⟩⟩
  · obtain ⟨c, hc⟩ := exists_weights hP hI hin
    exact ⟨c, (hBal c).2 hc⟩
  · obtain ⟨hc0, hc⟩ := (hBal c).1 hc
    obtain ⟨k1, k2⟩ := key (P := P) (A := A) (Y := Y) (Z := Z) (fun i => (h i).2.2.2.2) c
    have hx := x_eq fun i => (h i).2.2.2.2
    have hs' : ((a, y, z) : State (Fin n)) ∈ (fractions (Fin n)).inner :=
      mem_inner.2 fun i => ⟨by rw [← hx]; exact (h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2.1⟩
    have heq : (x = State.x (A, Y, Z) ∧ a = A ∧ y = Y ∧ z = Z) ↔
        ((a, y, z) : State (Fin n)) = (A, Y, Z) := by
      simp only [Prod.mk.injEq]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hx
    rw [k1, k2, heq]
    rcases eq_or_ne ((a, y, z) : State (Fin n)) (A, Y, Z) with h1 | hne
    · rw [h1]
      simp [Fractions.V_self hin, Fractions.Vdot_self hin]
    · have h1 := Fractions.V_pos (weight_pos hP hc0 hin) hin hs' hne
      have h2 := Vdot_neg hP hc0 hF hc hin hs' hne
      exact ⟨h1.le, iff_of_false h1.ne' hne, h2.le, iff_of_false h2.ne hne⟩
  · have hu := toSolves hs h0'
    have hut := inner_of_infected hP hu (adm_iff.1 h0').1 hI' ht
    have hx := x_eq fun i => sum_one hs h0' ht.le i
    refine ⟨fun i => ?_, ?_⟩
    · have := mem_inner.1 hut i
      rw [hx]; exact this
    · rw [(key (fun i => sum_one hs h0' ht.le i) c).2]
      refine ((Fractions.hasDerivWithinAt_V hu hin ht.le hut).hasDerivAt
        (Ici_mem_nhds ht)).congr_of_eventuallyEq ?_
      filter_upwards [Ici_mem_nhds ht] with s hs'
      exact (key (fun i => sum_one hs h0' hs' i) c).1

end SIRS.Latency.Hilf


/-- Der ganze Satz: vier getrennte Gleichungen, x eigenständig, nur Begriffe aus Mathlib. -/
theorem latenz_schwellensatz (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (α γ δ μ : Fin n → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hirr : ∀ i j, ∃ k > 0, 0 < (W ^ k) i j)
    (hα : ∀ i, 0 < α i) (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (hμ : ∀ i, 0 ≤ μ i) :
    -- `Sol x a y z`: die vier Gleichungen gelten für alle t ≥ 0
    let Sol : (x a y z : ℝ → Fin n → ℝ) → Prop := fun x a y z => ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s => x s i)
        (μ i * (1 - x t i) + δ i * z t i - x t i * ∑ j, W i j * y t j) (Ici 0) t ∧
      HasDerivWithinAt (fun s => a s i)
        (x t i * ∑ j, W i j * y t j - (α i + μ i) * a t i) (Ici 0) t ∧
      HasDerivWithinAt (fun s => y s i) (α i * a t i - (γ i + μ i) * y t i) (Ici 0) t ∧
      HasDerivWithinAt (fun s => z s i) (γ i * y t i - (δ i + μ i) * z t i) (Ici 0) t
    let Adm : (x a y z : Fin n → ℝ) → Prop := fun x a y z => ∀ i,
      0 ≤ x i ∧ 0 ≤ a i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + a i + y i + z i = 1
    let Inf : (a y : Fin n → ℝ) → Prop := fun a y => ∃ i, a i ≠ 0 ∨ y i ≠ 0
    let Equi : (x a y z : Fin n → ℝ) → Prop := fun x a y z => ∀ i,
      μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j = 0 ∧
      x i * ∑ j, W i j * y j - (α i + μ i) * a i = 0 ∧
      α i * a i - (γ i + μ i) * y i = 0 ∧ γ i * y i - (δ i + μ i) * z i = 0
    let Near : ℝ → (x a y z X A Y Z : Fin n → ℝ) → Prop := fun r x a y z X A Y Z => ∀ i,
      |x i - X i| < r ∧ |a i - A i| < r ∧ |y i - Y i| < r ∧ |z i - Z i| < r
    let Stable : (X A Y Z : Fin n → ℝ) → Prop := fun X A Y Z => ∀ ε > 0, ∃ η > 0,
      ∀ x a y z, Sol x a y z → Adm (x 0) (a 0) (y 0) (z 0) →
        Near η (x 0) (a 0) (y 0) (z 0) X A Y Z →
        ∀ t, 0 ≤ t → Near ε (x t) (a t) (y t) (z t) X A Y Z
    let Goes : (x a y z : ℝ → Fin n → ℝ) → (X A Y Z : Fin n → ℝ) → Prop :=
      fun x a y z X A Y Z => ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (X i)) ∧
        Tendsto (fun t => a t i) atTop (𝓝 (A i)) ∧ Tendsto (fun t => y t i) atTop (𝓝 (Y i)) ∧
        Tendsto (fun t => z t i) atTop (𝓝 (Z i))
    -- `λ` ist Eigenwert der Matrix W_ij α_j / ((α_j + μ_j)(γ_j + μ_j))
    let Eig : ℂ → Prop := fun l => ∃ w : Fin n → ℂ, w ≠ 0 ∧ ∀ i,
      ∑ j, ((W i j * α j / ((α j + μ j) * (γ j + μ j)) : ℝ) : ℂ) * w j = l * w i
    -- Existenz und Eindeutigkeit
    (∀ X A Y Z, Adm X A Y Z → ∃ x a y z, Sol x a y z ∧
      (x 0 = X ∧ a 0 = A ∧ y 0 = Y ∧ z 0 = Z) ∧ (∀ t, 0 ≤ t → Adm (x t) (a t) (y t) (z t)) ∧
      ∀ x' a' y' z', Sol x' a' y' z' → (x' 0 = X ∧ a' 0 = A ∧ y' 0 = Y ∧ z' 0 = Z) →
        ∀ t, 0 ≤ t → x' t = x t ∧ a' t = a t ∧ y' t = y t ∧ z' t = z t) ∧
    -- alle Eigenwerte vom Betrag ≤ 1
    ((∀ l, Eig l → ‖l‖ ≤ 1) →
      (∀ X A Y Z, Adm X A Y Z → Inf A Y → ¬ Equi X A Y Z) ∧ Stable 1 0 0 0 ∧
      ∀ x a y z, Sol x a y z → Adm (x 0) (a 0) (y 0) (z 0) → Goes x a y z 1 0 0 0) ∧
    -- ein Eigenwert vom Betrag > 1
    ((∃ l, Eig l ∧ 1 < ‖l‖) → ¬ Stable 1 0 0 0 ∧ ∃ X A Y Z, Adm X A Y Z ∧ Inf A Y ∧
      Equi X A Y Z ∧ (∀ X' A' Y' Z', Adm X' A' Y' Z' → Inf A' Y' → Equi X' A' Y' Z' →
        X' = X ∧ A' = A ∧ Y' = Y ∧ Z' = Z) ∧ Stable X A Y Z ∧
      ∀ x a y z, Sol x a y z → Adm (x 0) (a 0) (y 0) (z 0) → Inf (a 0) (y 0) →
        Goes x a y z X A Y Z) ∧
    -- die Funktion V, mit ausgeschriebener Ableitung entlang der Gleichungen
    (∀ X A Y Z, Adm X A Y Z → Inf A Y → Equi X A Y Z →
      let G : ℝ → ℝ → ℝ := fun q r => q - r - r * Real.log (q / r)
      let Bal : (Fin n → ℝ) → Prop := fun c => (∀ i, 0 < c i) ∧
        ∀ i, ∑ j, c i * X i * W i j * Y j = ∑ j, c j * X j * W j i * Y i
      let V : (c x a y z : Fin n → ℝ) → ℝ := fun c x a y z => ∑ i, c i * (G (x i) (X i)
        + G (a i) (A i) + (α i + μ i + δ i * Z i) / α i * G (y i) (Y i)
        + δ i * (A i + Y i) / (δ i + μ i) * G (z i) (Z i))
      let V' : (c x a y z : Fin n → ℝ) → ℝ := fun c x a y z => ∑ i, c i *
        ((1 - X i / x i) * (μ i * (1 - x i) + δ i * z i - x i * ∑ j, W i j * y j)
        + (1 - A i / a i) * (x i * ∑ j, W i j * y j - (α i + μ i) * a i)
        + (α i + μ i + δ i * Z i) / α i * ((1 - Y i / y i) * (α i * a i - (γ i + μ i) * y i))
        + δ i * (A i + Y i) / (δ i + μ i) * ((1 - Z i / z i) * (γ i * y i - (δ i + μ i) * z i)))
      (∃ c, Bal c) ∧ ∀ c, Bal c →
        (∀ x a y z, (∀ i, 0 < x i ∧ 0 < a i ∧ 0 < y i ∧ 0 < z i ∧ x i + a i + y i + z i = 1) →
          0 ≤ V c x a y z ∧ (V c x a y z = 0 ↔ x = X ∧ a = A ∧ y = Y ∧ z = Z) ∧
          V' c x a y z ≤ 0 ∧ (V' c x a y z = 0 ↔ x = X ∧ a = A ∧ y = Y ∧ z = Z)) ∧
        ∀ x a y z, Sol x a y z → Adm (x 0) (a 0) (y 0) (z 0) → Inf (a 0) (y 0) → ∀ t, 0 < t →
          (∀ i, 0 < x t i ∧ 0 < a t i ∧ 0 < y t i ∧ 0 < z t i) ∧
          HasDerivAt (fun s => V c (x s) (a s) (y s) (z s)) (V' c (x t) (a t) (y t) (z t)) t) := by
  have hP : (SIRS.Latency.Params.mk W α γ δ μ).Valid :=
    ⟨(Matrix.isIrreducible_iff_exists_pow_pos hW).2 hirr, hα, hγ, hδ, hμ⟩
  intro Sol Adm Inf Equi Near Stable Goes Eig
  have e1 : Sol = SIRS.Latency.Hilf.Sol ⟨W, α, γ, δ, μ⟩ := rfl
  have e2 : Adm = SIRS.Latency.Hilf.Adm := rfl
  have e3 : Inf = SIRS.Latency.Hilf.Inf := rfl
  have e4 : Equi = SIRS.Latency.Hilf.Equi ⟨W, α, γ, δ, μ⟩ := rfl
  have e6 : Stable = SIRS.Latency.Hilf.Stable ⟨W, α, γ, δ, μ⟩ := rfl
  have e7 : Goes = SIRS.Latency.Hilf.Goes := rfl
  have e8 : Eig = SIRS.Latency.Hilf.Eig ⟨W, α, γ, δ, μ⟩ := rfl
  clear_value Stable
  clear_value Near Sol Adm Inf Equi Goes Eig
  subst e1 e2 e3 e4 e6 e7 e8
  refine ⟨SIRS.Latency.Hilf.part1 hP, SIRS.Latency.Hilf.part2 hP, SIRS.Latency.Hilf.part3 hP,
    fun X A Y Z h0 hI hE => ?_⟩
  exact SIRS.Latency.Hilf.part4 hP X A Y Z h0 hI hE

#print axioms latenz_schwellensatz

/-! ### Randfälle und Beispiele -/

/-- Keine Stadt: die Voraussetzung ist erfüllt, der Satz ist dann leer wahr. -/
example : (0 : Matrix (Fin 0) (Fin 0) ℝ).IsIrreducible :=
  (Matrix.isIrreducible_iff_exists_pow_pos fun i => i.elim0).2 fun i => i.elim0

/-- Eine Stadt ohne innere Ansteckung ist ausgeschlossen. -/
example : ¬ (0 : Matrix (Fin 1) (Fin 1) ℝ).IsIrreducible := fun h => by
  obtain ⟨k, hk, h1⟩ := (Matrix.isIrreducible_iff_exists_pow_pos
    (A := (0 : Matrix (Fin 1) (Fin 1) ℝ)) fun _ _ => le_rfl).1 h 0 0
  rw [zero_pow hk.ne'] at h1
  exact lt_irrefl _ h1

/-- Eine Stadt mit Ansteckung ist erlaubt. -/
example : (!![2] : Matrix (Fin 1) (Fin 1) ℝ).IsIrreducible :=
  (Matrix.isIrreducible_iff_exists_pow_pos fun i j => by fin_cases i; fin_cases j; simp).2
    fun i j => ⟨1, one_pos, by fin_cases i; fin_cases j; simp⟩

/-- Die Beispiele des Pull Requests erfüllen alle Voraussetzungen, auf beiden Seiten der Schwelle. -/
example : SIRS.Latency.Examples.ringLatent.Valid ∧ 1 < SIRS.Latency.Examples.ringLatent.R0 ∧
    SIRS.Latency.Examples.ringLatentCritical.Valid ∧
    SIRS.Latency.Examples.ringLatentCritical.R0 = 1 :=
  ⟨SIRS.Latency.Examples.ringLatent_valid, SIRS.Latency.Examples.ringLatent_R0,
    SIRS.Latency.Examples.ringLatentCritical_valid, SIRS.Latency.Examples.ringLatentCritical_R0⟩
