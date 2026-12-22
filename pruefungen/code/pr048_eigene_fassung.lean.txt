import SIRS.TwoStage.Main
import SIRS.TwoStage.Example
import SIRS.TwoStage.ThreeStages

/-!
# Prüfung von Pull Request 48: eigene Fassung des Satzes mit zwei ansteckenden Stadien

Die Aussagen `Pruef48.schwellensatz` und `Pruef48.satz_ueber_V` benutzen nur die Definitionen in
Teil 1 dieser Datei, und diese benutzen nur Mathlib. Unterschiede zur Fassung im Pull Request:

* x ist eine eigene Funktion mit eigener Gleichung, x + a + y + z = 1 gilt nur am Start;
* irreduzibel heißt: zu i, j gibt es k > 0 mit ((WA + WI) ^ k) i j > 0;
* R0 kommt nur über Eigenwerte und Eigenvektoren vor;
* Stabilität und Konvergenz gelten für x, a, y, z einzeln;
* V' ist ausgeschrieben (Gradient mal rechte Seite), nicht nur „es gibt“.

Aufruf in `lean/` nach dem Bau: `lake env lean ../pruefungen/code/pr048_eigene_fassung.lean`
-/

open Filter Topology Set

namespace Pruef48

/-! ## 1. Definitionen, nur mit Mathlib -/

structure Raten (n : ℕ) where
  (WA WI : Matrix (Fin n) (Fin n) ℝ)
  (α κ γ δ μ : Fin n → ℝ)

variable {n : ℕ}

structure Raten.Erlaubt (P : Raten n) : Prop where
  WA0 : ∀ i j, 0 ≤ P.WA i j
  WI0 : ∀ i j, 0 ≤ P.WI i j
  irr : ∀ i j, ∃ k > 0, 0 < ((P.WA + P.WI) ^ k) i j
  α0 : ∀ i, 0 < P.α i
  κ0 : ∀ i, 0 ≤ P.κ i
  κγ : ∀ i, P.κ i ≤ P.γ i
  γ0 : ∀ i, 0 < P.γ i
  δ0 : ∀ i, 0 < P.δ i
  μ0 : ∀ i, 0 ≤ P.μ i

/-- Neuansteckungen in Stadt i. -/
def J (P : Raten n) (x a y : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i * ∑ j, (P.WA i j * a j + P.WI i j * y j)

def fx (P : Raten n) (x a y z : Fin n → ℝ) (i : Fin n) : ℝ :=
  P.μ i * (1 - x i) + P.δ i * z i - J P x a y i
def fa (P : Raten n) (x a y : Fin n → ℝ) (i : Fin n) : ℝ :=
  J P x a y i - (P.α i + P.κ i + P.μ i) * a i
def fy (P : Raten n) (a y : Fin n → ℝ) (i : Fin n) : ℝ := P.α i * a i - (P.γ i + P.μ i) * y i
def fz (P : Raten n) (a y z : Fin n → ℝ) (i : Fin n) : ℝ :=
  P.κ i * a i + P.γ i * y i - (P.δ i + P.μ i) * z i

def Loesung (P : Raten n) (x a y z : ℝ → Fin n → ℝ) : Prop := ∀ t, 0 ≤ t → ∀ i,
  HasDerivWithinAt (fun s => x s i) (fx P (x t) (a t) (y t) (z t) i) (Ici 0) t ∧
  HasDerivWithinAt (fun s => a s i) (fa P (x t) (a t) (y t) i) (Ici 0) t ∧
  HasDerivWithinAt (fun s => y s i) (fy P (a t) (y t) i) (Ici 0) t ∧
  HasDerivWithinAt (fun s => z s i) (fz P (a t) (y t) (z t) i) (Ici 0) t

def Zulaessig (x a y z : Fin n → ℝ) : Prop := ∀ i,
  0 ≤ x i ∧ 0 ≤ a i ∧ 0 ≤ y i ∧ 0 ≤ z i ∧ x i + a i + y i + z i = 1

def Infektion (P : Raten n) (a y : Fin n → ℝ) : Prop :=
  ∃ i, a i ≠ 0 ∨ (y i ≠ 0 ∧ ∃ k, 0 < P.WI k i)

def Gleichgewicht (P : Raten n) (x a y z : Fin n → ℝ) : Prop := ∀ i,
  fx P x a y z i = 0 ∧ fa P x a y i = 0 ∧ fy P a y i = 0 ∧ fz P a y z i = 0

def Nah (r : ℝ) (x a y z X A Y Z : Fin n → ℝ) : Prop := ∀ i,
  |x i - X i| < r ∧ |a i - A i| < r ∧ |y i - Y i| < r ∧ |z i - Z i| < r

def Stabil (P : Raten n) (X A Y Z : Fin n → ℝ) : Prop := ∀ ε > 0, ∃ η > 0,
  ∀ x a y z, Loesung P x a y z → Zulaessig (x 0) (a 0) (y 0) (z 0) →
    Nah η (x 0) (a 0) (y 0) (z 0) X A Y Z → ∀ t, 0 ≤ t → Nah ε (x t) (a t) (y t) (z t) X A Y Z

def LaeuftGegen (x a y z : ℝ → Fin n → ℝ) (X A Y Z : Fin n → ℝ) : Prop := ∀ i,
  Tendsto (fun t => x t i) atTop (𝓝 (X i)) ∧ Tendsto (fun t => a t i) atTop (𝓝 (A i)) ∧
  Tendsto (fun t => y t i) atTop (𝓝 (Y i)) ∧ Tendsto (fun t => z t i) atTop (𝓝 (Z i))

/-- Ansteckungen in i durch einen Neuinfizierten aus j: erstes Stadium mit mittlerer Dauer
1/(α+κ+μ), dann mit Wahrscheinlichkeit α/(α+κ+μ) zweites Stadium mit mittlerer Dauer 1/(γ+μ). -/
noncomputable def K (P : Raten n) (i j : Fin n) : ℝ :=
  P.WA i j * (1 / (P.α j + P.κ j + P.μ j))
    + P.WI i j * (P.α j / (P.α j + P.κ j + P.μ j)) * (1 / (P.γ j + P.μ j))

def Eigenwert (P : Raten n) (l : ℂ) : Prop :=
  ∃ w : Fin n → ℂ, w ≠ 0 ∧ ∀ i, ∑ j, (K P i j : ℂ) * w j = l * w i

noncomputable def G (q r : ℝ) : ℝ := q - r - r * Real.log (q / r)

noncomputable def θ (P : Raten n) (i : Fin n) : ℝ :=
  P.α i * (P.γ i - P.κ i) * (P.γ i + P.μ i) /
    ((P.α i + P.γ i + P.μ i) * (P.κ i * (P.γ i + P.μ i) + P.γ i * P.α i))

open Classical in
noncomputable def η (P : Raten n) (A Y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if P.κ i = P.γ i ∧ ∀ k, P.WI k i = 0 then A i * (A i + Y i) / 64 else 0

/-- Gewicht vor G(y_i). -/
noncomputable def wy (P : Raten n) (X A Y Z c : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, c j * X j * P.WI j i * Y i + c i * P.δ i * Z i * (θ P i * (A i + Y i) + η P A Y i))
    / (P.α i * A i)

/-- Gleiche Zeilen- und Spaltensummen. -/
def Ausgeglichen (P : Raten n) (X A Y c : Fin n → ℝ) : Prop := (∀ i, 0 < c i) ∧ ∀ i,
  ∑ j, c i * X i * (P.WA i j * A j + P.WI i j * Y j)
    = ∑ j, c j * X j * (P.WA j i * A i + P.WI j i * Y i)

noncomputable def V (P : Raten n) (X A Y Z c x a y z : Fin n → ℝ) : ℝ := ∑ i,
  (c i * (G (x i) (X i) + G (a i) (A i)) + wy P X A Y Z c i * G (y i) (Y i)
    + c i * P.δ i * (A i + Y i) / (P.δ i + P.μ i) * G (z i) (Z i)
    + c i * A i / (1 - θ P i) * (Real.log ((1 - θ P i) * y i / Y i + θ P i * a i / A i)
        - (1 - θ P i) * Real.log (y i / Y i) - θ P i * Real.log (a i / A i)))

/-- V' ausgeschrieben: partielle Ableitungen von V mal rechte Seiten des Modells. -/
noncomputable def V' (P : Raten n) (X A Y Z c x a y z : Fin n → ℝ) : ℝ := ∑ i,
  (c i * ((1 - X i / x i) * fx P x a y z i + (1 - A i / a i) * fa P x a y i)
    + wy P X A Y Z c i * ((1 - Y i / y i) * fy P a y i)
    + c i * P.δ i * (A i + Y i) / (P.δ i + P.μ i) * ((1 - Z i / z i) * fz P a y z i)
    + c i * A i / (1 - θ P i) *
      (((1 - θ P i) * fy P a y i / Y i + θ P i * fa P x a y i / A i)
          / ((1 - θ P i) * y i / Y i + θ P i * a i / A i)
        - (1 - θ P i) * fy P a y i / y i - θ P i * fa P x a y i / a i))

/-! ## 2. Übersetzung in die Definitionen des Pull Requests -/

open SIRS SIRS.TwoStage
open SIRS.Latency (admissible fractions mem_inner diseaseFree)

abbrev S (n : ℕ) := SIRS.Latency.State (Fin n)

def Raten.zu (P : Raten n) : TwoStage.Params (Fin n) := ⟨P.WA, P.WI, P.α, P.κ, P.γ, P.δ, P.μ⟩

variable {P : Raten n}

theorem Raten.Erlaubt.valid (h : P.Erlaubt) : P.zu.Valid where
  WA_nonneg := h.WA0
  WI_nonneg := h.WI0
  irreducible := (Params.nextGen_isIrreducible_iff (P := P.zu) h.WA0 h.WI0
    (fun i => by have := h.α0 i; have := h.κ0 i; have := h.μ0 i; change 0 < P.α i + P.κ i + P.μ i
                 linarith) h.α0
    fun i => add_pos_of_pos_of_nonneg (h.γ0 i) (h.μ0 i)).2
      ((Matrix.isIrreducible_iff_exists_pow_pos fun i j => add_nonneg (h.WA0 i j) (h.WI0 i j)).2
        h.irr)
  α_pos := h.α0
  κ_nonneg := h.κ0
  κ_le_γ := h.κγ
  γ_pos := h.γ0
  δ_pos := h.δ0
  μ_nonneg := h.μ0

/-- Die Summe bleibt 1. -/
theorem summe {x a y z : ℝ → Fin n → ℝ} (h : Loesung P x a y z)
    (h0 : Zulaessig (x 0) (a 0) (y 0) (z 0)) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    x t i + a t i + y t i + z t i = 1 := by
  have hF : LocallyLipschitz fun r : ℝ => P.μ i * (1 - r) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)
  have h1 : Solves (fun r : ℝ => P.μ i * (1 - r)) fun t => x t i + a t i + y t i + z t i :=
    fun t ht => by
      obtain ⟨hx, ha, hy, hz⟩ := h t ht i
      exact (((hx.add ha).add hy).add hz).congr_deriv (by simp only [fx, fa, fy, fz]; ring)
  have h2 : Solves (fun r : ℝ => P.μ i * (1 - r)) fun _ => (1 : ℝ) := solves_const (by simp)
  exact h1.eq_of_eq hF h2 (h0 i).2.2.2.2 ht

theorem x_eq {x a y z : Fin n → ℝ} (h : ∀ i, x i + a i + y i + z i = 1) :
    x = Latency.State.x (a, y, z) := by
  funext i
  change x i = 1 - a i - y i - z i
  linarith [h i]

theorem hin {x a y z : ℝ → Fin n → ℝ} (h : Loesung P x a y z)
    (h0 : Zulaessig (x 0) (a 0) (y 0) (z 0)) :
    Solves P.zu.field fun t => ((a t, y t, z t) : S n) := by
  intro t ht
  have hx := x_eq fun i => summe h h0 ht i
  refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_)
    (HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_)
      (hasDerivWithinAt_pi.2 fun i => ?_))
  · refine (h t ht i).2.1.congr_deriv ?_
    rw [hx]; rfl
  · exact (h t ht i).2.2.1
  · exact (h t ht i).2.2.2

theorem fx_eq (s : S n) (i : Fin n) :
    -(P.zu.da s i + P.zu.dy s i + P.zu.dz s i) = fx P s.x s.a s.y s.z i := P.zu.dx_eq s i

theorem her {u : ℝ → S n} (h : Solves P.zu.field u) :
    Loesung P (fun t => (u t).x) (fun t => (u t).a) (fun t => (u t).y) (fun t => (u t).z) := by
  intro t ht i
  exact ⟨(Latency.State.hasDerivWithinAt_x (h t ht) i).congr_deriv (fx_eq (u t) i),
    Latency.State.hasDerivWithinAt_a (h t ht) i, Latency.State.hasDerivWithinAt_y (h t ht) i,
    Latency.State.hasDerivWithinAt_z (h t ht) i⟩

theorem zul_iff {x a y z : Fin n → ℝ} : Zulaessig x a y z ↔
    ((a, y, z) : S n) ∈ admissible (Fin n) ∧ x = Latency.State.x (a, y, z) := by
  constructor
  · intro h
    have hx := x_eq fun i => (h i).2.2.2.2
    exact ⟨fun i => ⟨by rw [← hx]; exact (h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2.1⟩, hx⟩
  · rintro ⟨h, rfl⟩ i
    exact ⟨(h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2, Latency.State.sum_eq_one _ i⟩

theorem zul_of (s : S n) (h : s ∈ admissible (Fin n)) : Zulaessig s.x s.a s.y s.z :=
  zul_iff.2 ⟨h, rfl⟩

theorem dist_of_nah {r : ℝ} (hr : 0 < r) {x a y z X A Y Z : Fin n → ℝ}
    (h : Nah r x a y z X A Y Z) : dist ((a, y, z) : S n) (A, Y, Z) < r := by
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt ((dist_pi_lt_iff hr).2 fun i => (h i).2.1)
    (max_lt ((dist_pi_lt_iff hr).2 fun i => (h i).2.2.1) ((dist_pi_lt_iff hr).2 fun i => (h i).2.2.2))

theorem nah_of_dist {r : ℝ} (hr : 0 < r) {a y z A Y Z : Fin n → ℝ}
    (h : dist ((a, y, z) : S n) (A, Y, Z) < r / 3) :
    Nah r (Latency.State.x (a, y, z)) a y z (Latency.State.x (A, Y, Z)) A Y Z := by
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

theorem stabil_iff (A Y Z : Fin n → ℝ) : Stabil P (Latency.State.x (A, Y, Z)) A Y Z ↔
    StableIn P.zu.field (admissible (Fin n)) (A, Y, Z) := by
  constructor
  · intro h ε hε
    obtain ⟨r, hr, h⟩ := h ε hε
    exact ⟨r / 3, by linarith, fun u hu h0 hd t ht =>
      dist_of_nah hε (h _ _ _ _ (her hu) (zul_of _ h0) (nah_of_dist hr hd) t ht)⟩
  · intro h ε hε
    obtain ⟨r, hr, h⟩ := h (ε / 3) (by linarith)
    refine ⟨r, hr, fun x a y z hs h0 hn t ht => ?_⟩
    rw [x_eq (summe hs h0 ht)]
    exact nah_of_dist hε (h _ (hin hs h0) (zul_iff.1 h0).1 (dist_of_nah hr hn) t ht)

theorem laeuft {x a y z : ℝ → Fin n → ℝ} (h : Loesung P x a y z)
    (h0 : Zulaessig (x 0) (a 0) (y 0) (z 0)) {A Y Z : Fin n → ℝ}
    (ht : Tendsto (fun t => ((a t, y t, z t) : S n)) atTop (𝓝 (A, Y, Z))) :
    LaeuftGegen x a y z (Latency.State.x (A, Y, Z)) A Y Z := by
  refine fun i => ⟨?_, ((Latency.State.continuous_a i).tendsto _).comp ht,
    ((Latency.State.continuous_y i).tendsto _).comp ht,
    ((Latency.State.continuous_z i).tendsto _).comp ht⟩
  refine (((Latency.State.continuous_x i).tendsto _).comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (congrFun (x_eq (summe h h0 ht)) i).symm

theorem K_eq (h : P.Erlaubt) (i j : Fin n) : P.zu.nextGen i j = K P i j := by
  have h1 := (h.valid.r_pos j).ne'
  have h2 := (h.valid.γμ_pos j).ne'
  change P.α j + P.κ j + P.μ j ≠ 0 at h1
  change P.γ j + P.μ j ≠ 0 at h2
  change P.WA i j / (P.α j + P.κ j + P.μ j)
    + P.WI i j * P.α j / ((P.α j + P.κ j + P.μ j) * (P.γ j + P.μ j)) = _
  rw [K]
  field_simp

theorem R0_iff (h : P.Erlaubt) : P.zu.R0 ≤ 1 ↔ ∀ l, Eigenwert P l → ‖l‖ ≤ 1 := by
  rw [TwoStage.Params.R0, spectralRadius_eq_of_unital, iSup₂_le_iff]
  refine forall_congr' fun l => ?_
  have h1 : l ∈ spectrum ℂ (P.zu.nextGen.map (algebraMap ℝ ℂ)) ↔ Eigenwert P l := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero, funext_iff]
    refine forall_congr' fun i => ?_
    rw [eq_comm]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, K_eq h]
    exact Iff.rfl
  have h2 : ‖l‖ₑ ≤ 1 ↔ ‖l‖ ≤ 1 := by rw [← ofReal_norm, ENNReal.ofReal_le_one]
  rw [h1, h2]

theorem gg_iff {X A Y Z : Fin n → ℝ} (h : Zulaessig X A Y Z) :
    Gleichgewicht P X A Y Z ↔ P.zu.field ((A, Y, Z) : S n) = 0 := by
  obtain ⟨-, rfl⟩ := zul_iff.1 h
  have key : P.zu.field ((A, Y, Z) : S n) = 0 ↔ ∀ i, P.zu.da (A, Y, Z) i = 0 ∧
      P.zu.dy (A, Y, Z) i = 0 ∧ P.zu.dz (A, Y, Z) i = 0 := by
    simp only [TwoStage.Params.field, Prod.mk_eq_zero, funext_iff, Pi.zero_apply, ← forall_and]
  rw [key]
  refine forall_congr' fun i => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 := fx_eq (P := P) (A, Y, Z) i
  rw [h.1, h.2.1, h.2.2] at h1
  exact h1.symm.trans (by norm_num)

theorem frei : (1 : Fin n → ℝ) = Latency.State.x (0, 0, 0) := by
  funext i; change (1 : ℝ) = 1 - 0 - 0 - 0; norm_num

theorem stabil_frei : Stabil P 1 0 0 0 ↔
    StableIn P.zu.field (admissible (Fin n)) (diseaseFree _) := by
  rw [frei]; exact stabil_iff 0 0 0

/-! ## 3. Der Hauptsatz -/

/-- **Hauptsatz in eigenen Worten**, hergeleitet nur aus `TwoStage.thresholdTheorem`. -/
theorem schwellensatz (n : ℕ) (P : Raten n) (hP : P.Erlaubt) :
    -- genau eine Lösung zu jedem zulässigen Start, und sie bleibt zulässig
    (∀ X A Y Z, Zulaessig X A Y Z → ∃ x a y z, Loesung P x a y z ∧
      (x 0 = X ∧ a 0 = A ∧ y 0 = Y ∧ z 0 = Z) ∧
      (∀ t, 0 ≤ t → Zulaessig (x t) (a t) (y t) (z t)) ∧
      ∀ x' a' y' z', Loesung P x' a' y' z' → (x' 0 = X ∧ a' 0 = A ∧ y' 0 = Y ∧ z' 0 = Z) →
        ∀ t, 0 ≤ t → x' t = x t ∧ a' t = a t ∧ y' t = y t ∧ z' t = z t) ∧
    -- alle Eigenwerte von K vom Betrag ≤ 1
    ((∀ l, Eigenwert P l → ‖l‖ ≤ 1) →
      (∀ X A Y Z, Zulaessig X A Y Z → Infektion P A Y → ¬ Gleichgewicht P X A Y Z) ∧
      Stabil P 1 0 0 0 ∧
      ∀ x a y z, Loesung P x a y z → Zulaessig (x 0) (a 0) (y 0) (z 0) →
        LaeuftGegen x a y z 1 0 0 0) ∧
    -- ein Eigenwert von K vom Betrag > 1
    ((∃ l, Eigenwert P l ∧ 1 < ‖l‖) → ¬ Stabil P 1 0 0 0 ∧
      (∀ x a y z, Loesung P x a y z → Zulaessig (x 0) (a 0) (y 0) (z 0) →
        (LaeuftGegen x a y z 1 0 0 0 ↔ ¬ Infektion P (a 0) (y 0))) ∧
      ∃ X A Y Z, Zulaessig X A Y Z ∧ Infektion P A Y ∧ Gleichgewicht P X A Y Z ∧
        (∀ X' A' Y' Z', Zulaessig X' A' Y' Z' → Infektion P A' Y' → Gleichgewicht P X' A' Y' Z' →
          X' = X ∧ A' = A ∧ Y' = Y ∧ Z' = Z) ∧
        Stabil P X A Y Z ∧
        ∀ x a y z, Loesung P x a y z → Zulaessig (x 0) (a 0) (y 0) (z 0) →
          Infektion P (a 0) (y 0) → LaeuftGegen x a y z X A Y Z) := by
  obtain ⟨L1, L2, L3⟩ := TwoStage.thresholdTheorem n P.zu hP.valid
  refine ⟨fun X A Y Z h0 => ?_, fun hE => ?_, fun ⟨l, hl, hl1⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := zul_iff.1 h0
    obtain ⟨u, hu0, hu, hadm, huniq⟩ := L1 _ h1
    refine ⟨fun t => (u t).x, fun t => (u t).a, fun t => (u t).y, fun t => (u t).z, her hu, ?_,
      fun t ht => zul_of _ (hadm t ht), ?_⟩
    · simp only [hu0]; exact ⟨h2.symm, rfl, rfl, rfl⟩
    · rintro x' a' y' z' hs ⟨rfl, rfl, rfl, rfl⟩ t ht
      have h3 : ((a' t, y' t, z' t) : S n) = u t := huniq _ rfl (hin hs h0) t ht
      simp only [← h3]
      exact ⟨x_eq (summe hs h0 ht), rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := L2 ((R0_iff hP).2 hE)
    refine ⟨fun X A Y Z h0 hI hEq => h1 _ (zul_iff.1 h0).1 hI ((gg_iff h0).1 hEq),
      stabil_frei.2 h2, fun x a y z hs h0 => ?_⟩
    rw [frei]
    exact laeuft hs h0 (h3 _ (hin hs h0) (zul_iff.1 h0).1)
  · have hR : 1 < P.zu.R0 := by
      by_contra h
      exact absurd ((R0_iff hP).1 (not_lt.1 h) l hl) (not_le.2 hl1)
    obtain ⟨h1, h2, ⟨A, Y, Z⟩, he, hI, hF, hu, hs, hc⟩ := L3 hR
    have h0 : Zulaessig (Latency.State.x (A, Y, Z)) A Y Z := zul_of _ he
    refine ⟨fun h => h1 (stabil_frei.1 h), fun x a y z hL hz => ⟨fun hfree hinf => ?_, fun hn => ?_⟩,
      Latency.State.x (A, Y, Z), A, Y, Z, h0, hI, (gg_iff h0).2 hF, ?_, (stabil_iff A Y Z).2 hs,
      fun x a y z hs h0 hI => laeuft hs h0 (hc _ (hin hs h0) (zul_iff.1 h0).1 hI)⟩
    · -- beide Grenzwerte zugleich sind unmöglich
      have h5 := laeuft hL hz (hc _ (hin hL hz) (zul_iff.1 hz).1 hinf)
      obtain ⟨i, hi⟩ := hI
      have hA : A i = 0 := tendsto_nhds_unique (h5 i).2.1 (hfree i).2.1
      have hY : Y i = 0 := tendsto_nhds_unique (h5 i).2.2.1 (hfree i).2.2.1
      exact hi.elim (fun h => h hA) fun h => h.1 hY
    · rw [frei]
      exact laeuft hL hz (h2 _ (hin hL hz) (zul_iff.1 hz).1 hn)
    · intro X' A' Y' Z' h0' hI' hE'
      have h3 := hu _ (zul_iff.1 h0').1 hI' ((gg_iff h0').1 hE')
      have h4 := (zul_iff.1 h0').2
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨h4, rfl, rfl, rfl⟩

/-! ## 4. Der Satz über V -/

theorem θ_eq (i : Fin n) : θ P i = P.zu.θ i := by
  change _ = P.α i * (P.γ i - P.κ i) * (P.γ i + P.μ i)
    / ((P.α i + (P.γ i + P.μ i)) * (P.κ i * (P.γ i + P.μ i) + P.γ i * P.α i))
  rw [θ, add_assoc (P.α i)]

theorem θ_werte (hP : P.Erlaubt) (i : Fin n) :
    0 ≤ θ P i ∧ θ P i < 1 ∧ (θ P i = 0 ↔ P.κ i = P.γ i) := by
  rw [θ_eq]
  refine ⟨hP.valid.θ_nonneg i, hP.valid.θ_lt_one i, fun h => ?_, fun h => ?_⟩
  · by_contra hne
    exact (hP.valid.θ_pos (i := i) (lt_of_le_of_ne (hP.κγ i) hne)).ne' h
  · have h' : P.zu.κ i = P.zu.γ i := h
    simp [Params.θ, h']

theorem η_eq (A Y Z : Fin n → ℝ) (i : Fin n) : η P A Y i = extra P.zu ((A, Y, Z) : S n) i := by
  unfold η extra
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

theorem V_gleich (c : Fin n → ℝ) (A Y Z a y z : Fin n → ℝ) :
    V P (Latency.State.x (A, Y, Z)) A Y Z c (Latency.State.x (a, y, z)) a y z
      = TwoStage.V P.zu c ((A, Y, Z) : S n) (a, y, z) := by
  rw [TwoStage.V_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : ∑ j, c j * Latency.State.x (A, Y, Z) j * P.WI j i * Y i
      = ∑ j, c j * (Latency.State.x (A, Y, Z) j * P.zu.WI j i * Y i) :=
    Finset.sum_congr rfl fun j _ => by simp only [Raten.zu]; ring
  have e2 := η_eq (P := P) A Y Z i
  rw [wy, e1, e2, θ_eq, mul_div_assoc (1 - P.zu.θ i), mul_div_assoc (P.zu.θ i),
    mul_assoc (c i) (P.δ i) (Z i)]
  rfl

theorem V'_gleich (c : Fin n → ℝ) {A Y Z a y z : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hY : ∀ i, 0 < Y i) (_ : ∀ i, 0 < a i) (_ : ∀ i, 0 < y i) :
    V' P (Latency.State.x (A, Y, Z)) A Y Z c (Latency.State.x (a, y, z)) a y z
      = TwoStage.Vdot P.zu c ((A, Y, Z) : S n) (a, y, z) := by
  rw [TwoStage.Vdot, Fractions.Vdot, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  have e1 : ∑ j, c j * Latency.State.x (A, Y, Z) j * P.WI j i * Y i
      = secondStage P.zu c ((A, Y, Z) : S n) i :=
    Finset.sum_congr rfl fun j _ => by
      change _ = c j * (Latency.State.x (A, Y, Z) j * P.WI j i * Y i); ring
  have e2 := η_eq (P := P) A Y Z i
  have e3 := fx_eq (P := P) ((a, y, z) : S n) i
  have e4 : fa P (Latency.State.x (a, y, z)) a y i = P.zu.da ((a, y, z) : S n) i := rfl
  have e5 : fy P a y i = P.zu.dy ((a, y, z) : S n) i := rfl
  have e6 : fz P a y z i = P.zu.dz ((a, y, z) : S n) i := rfl
  have e7 : fx P (Latency.State.x (a, y, z)) a y z i
      = -(P.zu.da ((a, y, z) : S n) i + P.zu.dy ((a, y, z) : S n) i
        + P.zu.dz ((a, y, z) : S n) i) := e3.symm
  rw [wy, e1, e2, θ_eq, e4, e5, e6, e7]
  have m1 : P.zu.dy ((a, y, z) : S n) i / Y i / (y i / Y i)
      = P.zu.dy ((a, y, z) : S n) i / y i := div_div_div_cancel_right₀ (hY i).ne' _ _
  have m2 : P.zu.da ((a, y, z) : S n) i / A i / (a i / A i)
      = P.zu.da ((a, y, z) : S n) i / a i := div_div_div_cancel_right₀ (hA i).ne' _ _
  change _ = c i * ((1 - Latency.State.x (A, Y, Z) i / Latency.State.x (a, y, z) i)
        * -(P.zu.da ((a, y, z) : S n) i + P.zu.dy ((a, y, z) : S n) i
          + P.zu.dz ((a, y, z) : S n) i))
    + c i * ((1 - A i / a i) * P.zu.da ((a, y, z) : S n) i)
    + (secondStage P.zu c ((A, Y, Z) : S n) i + c i * (P.δ i * Z i)
        * (P.zu.θ i * (A i + Y i) + extra P.zu ((A, Y, Z) : S n) i)) / (P.α i * A i)
      * ((1 - Y i / y i) * P.zu.dy ((a, y, z) : S n) i)
    + c i * P.δ i * (A i + Y i) / (P.δ i + P.μ i)
      * ((1 - Z i / z i) * P.zu.dz ((a, y, z) : S n) i)
    + c i * A i / (1 - P.zu.θ i) *
      (((1 - P.zu.θ i) * (P.zu.dy ((a, y, z) : S n) i / Y i)
          + P.zu.θ i * (P.zu.da ((a, y, z) : S n) i / A i))
          / ((1 - P.zu.θ i) * (y i / Y i) + P.zu.θ i * (a i / A i))
        - (1 - P.zu.θ i) * (P.zu.dy ((a, y, z) : S n) i / Y i / (y i / Y i))
        - P.zu.θ i * (P.zu.da ((a, y, z) : S n) i / A i / (a i / A i)))
  rw [m1, m2]
  ring

/-- **Der Satz über V in eigenen Worten**, mit ausgeschriebenem V'. -/
theorem satz_ueber_V (n : ℕ) (P : Raten n) (hP : P.Erlaubt) (X A Y Z : Fin n → ℝ)
    (h0 : Zulaessig X A Y Z) (hI : Infektion P A Y) (hE : Gleichgewicht P X A Y Z) :
    (∃ c, Ausgeglichen P X A Y c) ∧ ∀ c, Ausgeglichen P X A Y c →
      (∀ x a y z : Fin n → ℝ,
        (∀ i, 0 < x i ∧ 0 < a i ∧ 0 < y i ∧ 0 < z i ∧ x i + a i + y i + z i = 1) →
        0 ≤ V P X A Y Z c x a y z ∧ (V P X A Y Z c x a y z = 0 ↔ x = X ∧ a = A ∧ y = Y ∧ z = Z) ∧
        V' P X A Y Z c x a y z ≤ 0 ∧
        (V' P X A Y Z c x a y z = 0 ↔ x = X ∧ a = A ∧ y = Y ∧ z = Z)) ∧
      ∀ x a y z, Loesung P x a y z → Zulaessig (x 0) (a 0) (y 0) (z 0) →
        Infektion P (a 0) (y 0) → ∀ t, 0 < t →
        (∀ i, 0 < x t i ∧ 0 < a t i ∧ 0 < y t i ∧ 0 < z t i) ∧
        HasDerivAt (fun s => V P X A Y Z c (x s) (a s) (y s) (z s))
          (V' P X A Y Z c (x t) (a t) (y t) (z t)) t := by
  have hv := hP.valid
  obtain ⟨he, rfl⟩ := zul_iff.1 h0
  have hF := (gg_iff (P := P) h0).1 hE
  have hi : ((A, Y, Z) : S n) ∈ (fractions (Fin n)).inner := inner_of_equilibrium hv he hI hF
  have hBal : ∀ c, Ausgeglichen P (Latency.State.x (A, Y, Z)) A Y c ↔ (∀ i, 0 < c i) ∧ ∀ i,
      ∑ j, c i * (Latency.State.x (A, Y, Z) i * (P.zu.WA i j * A j + P.zu.WI i j * Y j))
        = ∑ j, c j * (Latency.State.x (A, Y, Z) j * (P.zu.WA j i * A i + P.zu.WI j i * Y i)) :=
    fun c => by simp only [Ausgeglichen, mul_assoc]; exact Iff.rfl
  have hApos : ∀ i, 0 < A i := fun i => (mem_inner.1 hi i).2.1
  have hYpos : ∀ i, 0 < Y i := fun i => (mem_inner.1 hi i).2.2.1
  refine ⟨?_, fun c hc => ⟨fun x a y z h => ?_, fun x a y z hs h0' hI' t ht => ?_⟩⟩
  · obtain ⟨c, hc⟩ := exists_weights hv hI hi
    exact ⟨c, (hBal c).2 hc⟩
  · obtain ⟨hc0, hc⟩ := (hBal c).1 hc
    have hx := x_eq fun i => (h i).2.2.2.2
    have hs' : ((a, y, z) : S n) ∈ (fractions (Fin n)).inner :=
      mem_inner.2 fun i => ⟨by rw [← hx]; exact (h i).1, (h i).2.1, (h i).2.2.1, (h i).2.2.2.1⟩
    have heq : (x = Latency.State.x (A, Y, Z) ∧ a = A ∧ y = Y ∧ z = Z) ↔
        ((a, y, z) : S n) = (A, Y, Z) := by
      simp only [Prod.mk.injEq]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hx
    rw [heq, hx, V_gleich, V'_gleich c hApos hYpos (fun i => (h i).2.1) fun i => (h i).2.2.1]
    rcases eq_or_ne ((a, y, z) : S n) (A, Y, Z) with h1 | hne
    · rw [h1]
      simp [V_self hi, Vdot_self hF hi]
    · have h1 := V_pos hv hc0 hi hs' hne
      have h2 := Vdot_neg hv hc0 hF hc hi hs' hne
      exact ⟨h1.le, iff_of_false h1.ne' hne, h2.le, iff_of_false h2.ne hne⟩
  · have hu := hin hs h0'
    have hut := inner_of_infected hv hu (zul_iff.1 h0').1 hI' ht
    have hx := x_eq fun i => summe hs h0' ht.le i
    refine ⟨fun i => by rw [hx]; exact mem_inner.1 hut i, ?_⟩
    have ha : ∀ i, 0 < a t i := fun i => (mem_inner.1 hut i).2.1
    have hy : ∀ i, 0 < y t i := fun i => (mem_inner.1 hut i).2.2.1
    rw [hx, V'_gleich c hApos hYpos ha hy]
    refine ((hasDerivWithinAt_V hv hu hi ht.le hut).hasDerivAt
      (Ici_mem_nhds ht)).congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds ht] with s hs'
    rw [x_eq fun i => summe hs h0' hs' i, V_gleich]

/-! ## 5. Beispiele mit eigenen Zahlen: beide Fälle kommen vor

Eine Stadt, α = γ = δ = 1, κ = 1/2, μ = 0. Dann ist K = (WA + WI) · 2/3. -/

noncomputable def Bsp (p q : ℝ) : Raten 1 :=
  ⟨!![p], !![q], fun _ => 1, fun _ => 1 / 2, fun _ => 1, fun _ => 1, fun _ => 0⟩

theorem Bsp_erlaubt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : (Bsp p q).Erlaubt where
  WA0 i j := by fin_cases i; fin_cases j; simpa [Bsp] using hp
  WI0 i j := by fin_cases i; fin_cases j; simpa [Bsp] using hq.le
  irr i j := ⟨1, one_pos, by fin_cases i; fin_cases j; simp [Bsp]; linarith⟩
  α0 _ := one_pos
  κ0 _ := by norm_num [Bsp]
  κγ _ := by norm_num [Bsp]
  γ0 _ := one_pos
  δ0 _ := one_pos
  μ0 _ := le_rfl

theorem Bsp_K (p q : ℝ) : K (Bsp p q) 0 0 = (p + q) * (2 / 3) := by
  simp [K, Bsp]; ring

/-- WA = 1, WI = 2: der Eigenwert ist 2, also R0 = 2 > 1. -/
theorem Bsp_ueber : (Bsp 1 2).Erlaubt ∧ ∃ l, Eigenwert (Bsp 1 2) l ∧ 1 < ‖l‖ := by
  refine ⟨Bsp_erlaubt one_pos.le two_pos, 2, ⟨fun _ => 1, fun h => ?_, fun i => ?_⟩, by norm_num⟩
  · simpa using congrFun h 0
  · fin_cases i
    simp [Bsp_K]; norm_num

/-- WA = 1/2, WI = 1: R0 ist genau 1. -/
theorem Bsp_gleich : (Bsp (1 / 2) 1).Erlaubt ∧ ∀ l, Eigenwert (Bsp (1 / 2) 1) l → ‖l‖ ≤ 1 := by
  refine ⟨Bsp_erlaubt (by norm_num) one_pos, fun l ⟨w, hw, h⟩ => ?_⟩
  have h1 := h 0
  have h0 : w 0 ≠ 0 := fun h0 => hw (funext fun i => by fin_cases i; exact h0)
  simp only [Fin.sum_univ_one, Bsp_K] at h1
  have h2 : l = ((1 / 2 + 1) * (2 / 3) : ℝ) := (mul_right_cancel₀ h0 h1).symm
  rw [h2]
  norm_num

/-- Auch die Beispiele des Pull Requests erfüllen alle Voraussetzungen. -/
example : TwoStage.Examples.ringBoth.Valid ∧ 1 < TwoStage.Examples.ringBoth.R0 ∧
    TwoStage.Examples.ringFirstOnly.Valid ∧ TwoStage.Examples.ringFirstOnly.R0 = 1 :=
  ⟨TwoStage.Examples.ringBoth_valid, TwoStage.Examples.ringBoth_R0,
    TwoStage.Examples.ringFirstOnly_valid, TwoStage.Examples.ringFirstOnly_R0⟩

/-! ## 6. Der Zusatz in „mit Infektion“ ist nötig

Sind alle Angesteckten im zweiten Stadium von Städten, deren zweites Stadium niemanden ansteckt, dann
erlischt die Infektion auch bei R0 > 1. -/

theorem erlischt (hP : P.Erlaubt) (hE : ∃ l, Eigenwert P l ∧ 1 < ‖l‖)
    {x a y z : ℝ → Fin n → ℝ} (hs : Loesung P x a y z) (h0 : Zulaessig (x 0) (a 0) (y 0) (z 0))
    (ha : a 0 = 0) (hy : ∀ i, y 0 i ≠ 0 → ∀ k, P.WI k i = 0) : LaeuftGegen x a y z 1 0 0 0 :=
  (((schwellensatz n P hP).2.2 hE).2.1 x a y z hs h0).2 fun ⟨i, h⟩ =>
    h.elim (fun h => h (congrFun ha i)) fun ⟨h, k, hk⟩ => hk.ne' (hy i h k)

/-! ## 7. Drei Stadien: Instabilität in eigenen Worten -/

/-- β = 321, r₁ = 300, r₂ = r₃ = δ = 1. Fünf getrennte Gleichungen für t ≥ 0. -/
def Loesung3 (x I₁ I₂ I₃ z : ℝ → ℝ) : Prop := ∀ t, 0 ≤ t →
  HasDerivWithinAt x (1 * z t - 321 * x t * I₁ t) (Ici 0) t ∧
  HasDerivWithinAt I₁ (321 * x t * I₁ t - 300 * I₁ t) (Ici 0) t ∧
  HasDerivWithinAt I₂ (300 * I₁ t - 1 * I₂ t) (Ici 0) t ∧
  HasDerivWithinAt I₃ (1 * I₂ t - 1 * I₃ t) (Ici 0) t ∧
  HasDerivWithinAt z (1 * I₃ t - 1 * z t) (Ici 0) t

/-- Es gibt einen festen Abstand ε, sodass beliebig nah am Gleichgewicht zulässige Lösungen starten,
die sich irgendwann um mindestens ε entfernen. -/
theorem drei_stadien_instabil : ∃ ε > 0, ∀ η > 0, ∃ x I₁ I₂ I₃ z : ℝ → ℝ,
    Loesung3 x I₁ I₂ I₃ z ∧
    (∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ I₁ t ∧ 0 ≤ I₂ t ∧ 0 ≤ I₃ t ∧ 0 ≤ z t ∧
      x t + I₁ t + I₂ t + I₃ t + z t = 1) ∧
    (|I₁ 0 - 7 / 96407| < η ∧ |I₂ 0 - 2100 / 96407| < η ∧ |I₃ 0 - 2100 / 96407| < η ∧
      |z 0 - 2100 / 96407| < η) ∧
    ∃ t, 0 ≤ t ∧ (ε ≤ |I₁ t - 7 / 96407| ∨ ε ≤ |I₂ t - 2100 / 96407| ∨
      ε ≤ |I₃ t - 2100 / 96407| ∨ ε ≤ |z t - 2100 / 96407|) := by
  have h := ThreeStage.not_stable
  simp only [StableIn, not_forall, not_exists, not_and, not_lt] at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun η hη => ?_⟩
  obtain ⟨u, hu, h0, hd, t, ht, hfar⟩ := h η hη
  -- Eindeutigkeit: u ist die zulässige Lösung
  obtain ⟨v, hv0, hv, hadm⟩ := ThreeStage.exists_solution h0
  have hF : LocallyLipschitz ThreeStage.example₃.field := by
    refine ContDiff.locallyLipschitz (𝕂 := ℝ) ?_
    unfold ThreeStage.Params.field ThreeStage.State.x
    fun_prop
  have huv : ∀ t, 0 ≤ t → u t = v t := fun t ht => hu.eq_of_eq hF hv hv0.symm ht
  refine ⟨fun t => (u t).x, fun t => (u t).1, fun t => (u t).2.1, fun t => (u t).2.2.1,
    fun t => (u t).2.2.2, fun t ht => ?_, fun t ht => ?_, ?_, t, ht, ?_⟩
  · have k := hu t ht
    have k1 : HasDerivWithinAt (fun τ => (u τ).1) _ (Ici 0) t := k.fst
    have k2 : HasDerivWithinAt (fun τ => (u τ).2.1) _ (Ici 0) t := k.snd.fst
    have k3 : HasDerivWithinAt (fun τ => (u τ).2.2.1) _ (Ici 0) t := k.snd.snd.fst
    have k4 : HasDerivWithinAt (fun τ => (u τ).2.2.2) _ (Ici 0) t := k.snd.snd.snd
    refine ⟨?_, k1, k2, k3, k4⟩
    refine ((((k1.const_sub 1).sub k2).sub k3).sub k4).congr_deriv ?_
    simp only [ThreeStage.Params.field, ThreeStage.example₃]
    ring
  · have k := hadm t ht
    rw [← huv t ht] at k
    exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2, by
      change 1 - (u t).1 - (u t).2.1 - (u t).2.2.1 - (u t).2.2.2 + _ + _ + _ + _ = 1; ring⟩
  · simpa [Prod.dist_eq, Real.dist_eq, ThreeStage.endemic] using hd
  · simpa [Prod.dist_eq, Real.dist_eq, ThreeStage.endemic, le_max_iff] using hfar

end Pruef48

#print axioms Pruef48.schwellensatz
#print axioms Pruef48.satz_ueber_V
#print axioms Pruef48.Bsp_ueber
#print axioms Pruef48.Bsp_gleich
#print axioms Pruef48.erlischt
#print axioms Pruef48.drei_stadien_instabil
