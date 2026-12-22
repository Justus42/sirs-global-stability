import SIRS.Stages.Example

/-
Prüfung von Pull Request 54: die Aussage in eigenen Worten, abgeleitet aus
`SIRS.Stages.thresholdTheorem`. Abschnitte 1 und 2 benutzen in den Aussagen nur Mathlib.

1. Die Zeiten `time i p q` des Pull Requests sind das Integral über die Wahrscheinlichkeit, nach der
   Zeit `t` in Stadium `q` zu sein (Matrixexponential des Generators).
2. Modell mit `x` als eigener Größe, Wechseln nur zwischen verschiedenen Stadien, `K` als Integral,
   `R0 > 1` über Eigenwerte, „mit Infektion“ über Ketten von Wechseln.
3. Übersetzung, 4. `eigene_fassung`, 5. Beispiele und Randfälle, 6. ein Stadium, Gatti und Como.

Aufruf, aus `lean/` nach `lake build`: `lake env lean ../pruefungen/code/pr054_eigene_fassung.lean`
-/

open Set Filter Topology MeasureTheory

namespace Pruefung054

/-! ## 1. Erwartete Zeiten als Integral über Aufenthaltswahrscheinlichkeiten -/

section Zeiten

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Generator des Verlaufs einer Person: Wechsel `T p q` (nur `p ≠ q` zählt), Ausscheiden mit `c`. -/
def generator (T : Matrix α α ℝ) (c : ℝ) : Matrix α α ℝ :=
  Matrix.of fun p q => if p = q then -(c + ∑ k ∈ Finset.univ.erase p, T p k) else T p q

/-- Wahrscheinlichkeit, nach der Zeit `t` in Stadium `q` zu sein, wenn man in `p` beginnt. -/
noncomputable def wkeit (T : Matrix α α ℝ) (c t : ℝ) (p q : α) : ℝ :=
  NormedSpace.exp (t • generator T c) p q

open scoped Matrix.Norms.Operator in
theorem exp_nonneg_of_nonneg {B : Matrix α α ℝ} (hB : ∀ p q, 0 ≤ B p q) (p q : α) :
    0 ≤ NormedSpace.exp B p q := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) B
  have h1 := (Pi.hasSum.1 (Pi.hasSum.1 h p) q)
  have hpow : ∀ n : ℕ, ∀ p q, 0 ≤ (B ^ n) p q := by
    intro n
    induction n with
    | zero => intro p q; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro p q
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih p k) (hB k q)
  refine h1.nonneg fun n => ?_
  rw [NormedSpace.expSeries_apply_eq]
  exact mul_nonneg (by positivity) (hpow n p q)

variable {T : Matrix α α ℝ} {c : ℝ}

theorem wkeit_nonneg (hT : ∀ p q, 0 ≤ T p q) {t : ℝ} (ht : 0 ≤ t) (p q : α) :
    0 ≤ wkeit T c t p q := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p, c + ∑ k ∈ Finset.univ.erase p, T p k ≤ C := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun p => c + ∑ k ∈ Finset.univ.erase p, T p k).bddAbove
    exact ⟨C, fun p => hC ⟨p, rfl⟩⟩
  have h1 : t • generator T c = Matrix.diagonal (fun _ => -(t * C))
      + t • (generator T c + Matrix.diagonal fun _ => C) := by
    ext p q
    by_cases h : p = q
    · subst h; simp
    · simp [h]
  have hcomm : Commute (Matrix.diagonal fun _ : α => -(t * C))
      (t • (generator T c + Matrix.diagonal fun _ => C)) := by
    have : (Matrix.diagonal fun _ : α => -(t * C)) = (-(t * C)) • (1 : Matrix α α ℝ) := by
      rw [Matrix.smul_one_eq_diagonal]
    rw [this]
    exact (Commute.one_left _).smul_left _
  rw [wkeit, h1, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_diagonal, Matrix.diagonal_mul]
  refine mul_nonneg ?_ (exp_nonneg_of_nonneg (fun p q => ?_) p q)
  · rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    exact (Real.exp_pos _).le
  · refine mul_nonneg ht ?_
    by_cases h : p = q
    · subst h
      simp only [generator, Matrix.add_apply, Matrix.of_apply, ite_true, Matrix.diagonal_apply_eq]
      linarith [hC p]
    · simpa [generator, h] using hT p q

open scoped Matrix.Norms.Operator in
theorem hasDerivAt_wkeit (T : Matrix α α ℝ) (c t : ℝ) (p q : α) :
    HasDerivAt (fun t => wkeit T c t p q) (∑ k, wkeit T c t p k * generator T c k q) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (generator T c) t
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h p) q
  rwa [Matrix.mul_apply] at h1

theorem generator_row (T : Matrix α α ℝ) (c : ℝ) (p : α) : ∑ q, generator T c p q = -c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have : ∑ q ∈ Finset.univ.erase p, generator T c p q = ∑ q ∈ Finset.univ.erase p, T p q :=
    Finset.sum_congr rfl fun q hq => by simp [generator, (Finset.ne_of_mem_erase hq).symm]
  rw [this]
  simp only [generator, Matrix.of_apply, ite_true]
  ring

theorem wkeit_zero (T : Matrix α α ℝ) (c : ℝ) (p q : α) :
    wkeit T c 0 p q = if p = q then 1 else 0 := by
  rw [wkeit, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]

/-- Noch infiziert zu sein hat die Wahrscheinlichkeit `exp (-c t)`, egal in welchem Stadium. -/
theorem sum_wkeit (T : Matrix α α ℝ) (c t : ℝ) (p : α) :
    ∑ q, wkeit T c t p q = Real.exp (-c * t) := by
  have h1 : ∀ s, HasDerivAt (fun s => (∑ q, wkeit T c s p q) * Real.exp (c * s)) 0 s := fun s => by
    have h2 := HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) => hasDerivAt_wkeit T c s p q
    have h3 : ∑ q, ∑ k, wkeit T c s p k * generator T c k q = -c * ∑ q, wkeit T c s p q := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, generator_row]; ring
    rw [h3] at h2
    have h4 : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp
    exact (h2.mul h4).congr_deriv (by ring)
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  simp only [wkeit_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_zero, Real.exp_zero,
    mul_one] at h2
  rw [neg_mul, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_left h2

theorem wkeit_le (hT : ∀ p q, 0 ≤ T p q) {t : ℝ} (ht : 0 ≤ t) (p q : α) :
    wkeit T c t p q ≤ Real.exp (-c * t) := by
  rw [← sum_wkeit T c t p]
  exact Finset.single_le_sum (fun q _ => wkeit_nonneg hT ht p q) (Finset.mem_univ q)

theorem integrable_wkeit (hT : ∀ p q, 0 ≤ T p q) (hc : 0 < c) (p q : α) :
    IntegrableOn (fun t => wkeit T c t p q) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc) 0) ?_ ?_
  · exact (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_wkeit T c t p q).continuousAt).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (wkeit_nonneg hT (le_of_lt ht) p q)]
    exact wkeit_le hT (le_of_lt ht) p q

theorem tendsto_wkeit (hT : ∀ p q, 0 ≤ T p q) (hc : 0 < c) (p q : α) :
    Tendsto (fun t => wkeit T c t p q) atTop (𝓝 0) := by
  have h : Tendsto (fun t => Real.exp (-c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc))
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 0] with t ht using wkeit_nonneg hT ht p q
  · filter_upwards [eventually_ge_atTop 0] with t ht using wkeit_le hT ht p q

/-- Die Matrix der Integrale ist die Inverse von `-generator`. -/
theorem integral_wkeit (hT : ∀ p q, 0 ≤ T p q) (hc : 0 < c) :
    (Matrix.of fun p q => ∫ t in Ioi 0, wkeit T c t p q) = (-generator T c)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  ext p q
  have h1 : IntegrableOn (fun t => ∑ k, wkeit T c t p k * generator T c k q) (Ioi 0) :=
    integrable_finsetSum _ fun k _ => (integrable_wkeit hT hc p k).mul_const _
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_wkeit T c t p q) h1
    (tendsto_wkeit hT hc p q)
  rw [integral_finsetSum _ fun k _ => (integrable_wkeit hT hc p k).mul_const _] at h2
  simp only [integral_mul_const, wkeit_zero] at h2
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, h2]
  simp

end Zeiten


/-! ## 2. Das Modell und die Aussage in eigenen Worten (nur Mathlib) -/

/-- Raten für `n` Städte, Stadt `i` mit `m i` Stadien. -/
structure Raten (n : ℕ) (m : Fin n → ℕ) where
  /-- Ansteckungsrate: Stadium `q` der Stadt `j` steckt Menschen der Stadt `i` an. -/
  W : ∀ i j : Fin n, Fin (m j) → ℝ
  /-- Anteil der Neuinfizierten der Stadt `i`, der in Stadium `q` beginnt. -/
  b : ∀ i : Fin n, Fin (m i) → ℝ
  /-- Wechselrate von Stadium `p` nach Stadium `q`. -/
  T : ∀ i : Fin n, Fin (m i) → Fin (m i) → ℝ
  /-- Genesung. -/
  r : Fin n → ℝ
  /-- Verlust der Immunität. -/
  δ : Fin n → ℝ
  /-- Geburten und Sterbefälle. -/
  μ : Fin n → ℝ

/-- Alle Anteile, auch die Empfänglichen als eigene Größe. -/
structure Zustand (n : ℕ) (m : Fin n → ℕ) where
  x : Fin n → ℝ
  I : ∀ i : Fin n, Fin (m i) → ℝ
  z : Fin n → ℝ

variable {n : ℕ} {m : Fin n → ℕ}

/-- Anteile nichtnegativ, Summe eins in jeder Stadt. -/
def Zulaessig (s : Zustand n m) : Prop :=
  ∀ i, 0 ≤ s.x i ∧ (∀ q, 0 ≤ s.I i q) ∧ 0 ≤ s.z i ∧ s.x i + ∑ q, s.I i q + s.z i = 1

/-- Alle empfänglich. -/
def gesund (n : ℕ) (m : Fin n → ℕ) : Zustand n m := ⟨fun _ => 1, fun _ _ => 0, fun _ => 0⟩

/-- Jeder Anteil weicht um weniger als `ε` ab, auch der der Empfänglichen. -/
def Nah (ε : ℝ) (s e : Zustand n m) : Prop :=
  ∀ i, |s.x i - e.x i| < ε ∧ (∀ q, |s.I i q - e.I i q| < ε) ∧ |s.z i - e.z i| < ε

/-- Jeder Anteil konvergiert. -/
def LaeuftNach (u : ℝ → Zustand n m) (e : Zustand n m) : Prop :=
  ∀ i, Tendsto (fun t => (u t).x i) atTop (𝓝 (e.x i)) ∧
    (∀ q, Tendsto (fun t => (u t).I i q) atTop (𝓝 (e.I i q))) ∧
    Tendsto (fun t => (u t).z i) atTop (𝓝 (e.z i))

namespace Raten

variable (M : Raten n m)

/-- Neuansteckungen in Stadt `i`. -/
def neu (s : Zustand n m) (i : Fin n) : ℝ := s.x i * ∑ j, ∑ q, M.W i j q * s.I j q

def fx (s : Zustand n m) (i : Fin n) : ℝ := M.μ i - M.μ i * s.x i + M.δ i * s.z i - M.neu s i

/-- Zugang neu, Zugang aus anderen Stadien, Abgang in andere Stadien, Genesung, Tod. -/
def fI (s : Zustand n m) (i : Fin n) (q : Fin (m i)) : ℝ :=
  M.b i q * M.neu s i + ∑ p ∈ Finset.univ.erase q, M.T i p q * s.I i p
    - ∑ p ∈ Finset.univ.erase q, M.T i q p * s.I i q - M.r i * s.I i q - M.μ i * s.I i q

def fz (s : Zustand n m) (i : Fin n) : ℝ :=
  M.r i * ∑ q, s.I i q - M.δ i * s.z i - M.μ i * s.z i

/-- Alle Gleichungen gelten für `t ≥ 0`, in `t = 0` einseitig. -/
def Loest (u : ℝ → Zustand n m) : Prop := ∀ t, 0 ≤ t → ∀ i,
  HasDerivWithinAt (fun s => (u s).x i) (M.fx (u t) i) (Ici 0) t ∧
  (∀ q, HasDerivWithinAt (fun s => (u s).I i q) (M.fI (u t) i q) (Ici 0) t) ∧
  HasDerivWithinAt (fun s => (u s).z i) (M.fz (u t) i) (Ici 0) t

/-- Gleichgewicht. -/
def Ruht (e : Zustand n m) : Prop := ∀ i, M.fx e i = 0 ∧ (∀ q, M.fI e i q = 0) ∧ M.fz e i = 0

/-- Erwartete Zahl der Ansteckungen in Stadt `i` durch jemanden, der in Stadt `j` neu infiziert ist:
Integral über die Zeit seit der Ansteckung, Wahrscheinlichkeit des Stadiums mal Ansteckungsrate. -/
noncomputable def K (i j : Fin n) : ℝ :=
  ∑ p, M.b j p * ∑ q, (∫ t in Ioi 0, wkeit (Matrix.of (M.T j)) (M.r j + M.μ j) t p q) * M.W i j q

/-- Von Stadium `q` kommt man, sofort oder über Wechsel, in ein Stadium, das jemanden ansteckt. -/
def Ansteckend (j : Fin n) (q : Fin (m j)) : Prop :=
  ∃ q', Relation.ReflTransGen (fun p p' => 0 < M.T j p p') q q' ∧ ∃ i, 0 < M.W i j q'

/-- Irgendwo ist jemand, der noch ansteckt oder anstecken kann. -/
def MitInfektion (s : Zustand n m) : Prop := ∃ j q, s.I j q ≠ 0 ∧ M.Ansteckend j q

/-- Alle Voraussetzungen. -/
structure Ok : Prop where
  W : ∀ i j q, 0 ≤ M.W i j q
  b : ∀ i q, 0 ≤ M.b i q
  b1 : ∀ i, ∑ q, M.b i q = 1
  T : ∀ i p q, 0 ≤ M.T i p q
  r : ∀ i, 0 < M.r i
  δ : ∀ i, 0 < M.δ i
  μ : ∀ i, 0 ≤ M.μ i
  /-- Von jeder Stadt führt eine Kette von Ansteckungen in jede Stadt (auch zurück in dieselbe). -/
  netz : ∀ i j, Relation.TransGen (fun i j => 0 < M.K i j) i j

/-- `R0 > 1`: ein Eigenwert der Matrix `K` hat Betrag über eins. -/
def Ueber : Prop := ∃ (l : ℂ) (v : Fin n → ℂ), v ≠ 0 ∧ (∀ i, ∑ j, (M.K i j : ℂ) * v j = l * v i) ∧
  1 < ‖l‖

/-- Stabil unter zulässigen Starts. -/
def Stabil (e : Zustand n m) : Prop := ∀ ε > 0, ∃ η > 0, ∀ u, M.Loest u → Zulaessig (u 0) →
  Nah η (u 0) e → ∀ t, 0 ≤ t → Nah ε (u t) e

/-- **Die Aussage in eigenen Worten.** -/
def Aussage : Prop :=
  (∀ s, Zulaessig s → ∃ u, u 0 = s ∧ M.Loest u ∧ (∀ t, 0 ≤ t → Zulaessig (u t)) ∧
    ∀ v, v 0 = s → M.Loest v → ∀ t, 0 ≤ t → v t = u t) ∧
  (¬ M.Ueber → (∀ e, Zulaessig e → M.Ruht e → e = gesund n m) ∧ M.Stabil (gesund n m) ∧
    ∀ u, M.Loest u → Zulaessig (u 0) → LaeuftNach u (gesund n m)) ∧
  (M.Ueber → ¬ M.Stabil (gesund n m) ∧
    ∃ e, Zulaessig e ∧ M.Ruht e ∧ M.MitInfektion e ∧
      (∀ e', Zulaessig e' → M.Ruht e' → e' = e ∨ e' = gesund n m) ∧ M.Stabil e ∧
      ∀ u, M.Loest u → Zulaessig (u 0) →
        (LaeuftNach u e ↔ M.MitInfektion (u 0)) ∧
        (LaeuftNach u (gesund n m) ↔ ¬ M.MitInfektion (u 0)))

end Raten

/-! ## 3. Übersetzung in die Definitionen des Repos -/

open SIRS SIRS.Stages

/-- Dieselben Raten als `Stages.Params`. -/
def Raten.P (M : Raten n m) : Stages.Params fun i => Fin (m i) :=
  ⟨M.W, M.b, fun i => Matrix.of (M.T i), M.r, M.δ, M.μ⟩

/-- Der gespeicherte Teil eines Zustands. -/
def Zustand.st (s : Zustand n m) : Stages.State fun i => Fin (m i) := (s.I, s.z)

/-- Der volle Zustand zu einem gespeicherten. -/
def voll (s : Stages.State fun i => Fin (m i)) : Zustand n m := ⟨s.x, s.I, s.z⟩

theorem st_voll (s : Stages.State fun i => Fin (m i)) : (voll s).st = s := rfl

variable {M : Raten n m}

theorem x_eq {s : Zustand n m} (h : ∀ i, s.x i + ∑ q, s.I i q + s.z i = 1) (i : Fin n) :
    s.st.x i = s.x i := by
  have := h i
  change 1 - ∑ q, s.I i q - s.z i = _
  linarith

theorem voll_st {s : Zustand n m} (h : ∀ i, s.x i + ∑ q, s.I i q + s.z i = 1) :
    voll s.st = s := by
  cases s with
  | mk x I z =>
    have : (Zustand.st ⟨x, I, z⟩).x = x := funext fun i => x_eq h i
    simp only [voll, this]
    rfl

theorem zul_voll {s : Stages.State fun i => Fin (m i)} :
    Zulaessig (voll s) ↔ s ∈ admissible fun i => Fin (m i) := by
  refine forall_congr' fun i => ?_
  have := s.x_add_N_add_z i
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, this⟩⟩

theorem summe {s : Zustand n m} (h : Zulaessig s) (i) : s.x i + ∑ q, s.I i q + s.z i = 1 :=
  (h i).2.2.2

theorem zul_st {s : Zustand n m} (h : Zulaessig s) : s.st ∈ admissible fun i => Fin (m i) := by
  rw [← zul_voll, voll_st (summe h)]; exact h

theorem neu_eq {s : Zustand n m} (h : ∀ i, s.x i + ∑ q, s.I i q + s.z i = 1) (i : Fin n) :
    M.P.newInf s.st i = M.neu s i := by
  rw [Stages.Params.newInf, x_eq h]; rfl

theorem fI_eq {s : Zustand n m} (h : ∀ i, s.x i + ∑ q, s.I i q + s.z i = 1) (i : Fin n)
    (q : Fin (m i)) : M.P.dI s.st i q = M.fI s i q := by
  rw [Stages.Params.dI, neu_eq h, Stages.Params.outRate]
  have h1 := Finset.add_sum_erase Finset.univ (fun p => M.T i p q * s.I i p) (Finset.mem_univ q)
  have h2 := Finset.add_sum_erase Finset.univ (fun p => M.T i q p) (Finset.mem_univ q)
  change M.b i q * _ + ∑ p, M.T i p q * s.I i p - (M.r i + M.μ i + ∑ p, M.T i q p) * s.I i q = _
  rw [← h1, ← h2, Raten.fI, ← Finset.sum_mul]
  ring

theorem fz_eq (s : Zustand n m) (i : Fin n) : M.P.dz s.st i = M.fz s i := by
  change M.r i * ∑ q, s.I i q - (M.δ i + M.μ i) * s.z i = _
  rw [Raten.fz]; ring

theorem fx_eq (hM : M.Ok) {s : Zustand n m} (h : ∀ i, s.x i + ∑ q, s.I i q + s.z i = 1)
    (i : Fin n) : -(∑ q, M.P.dI s.st i q + M.P.dz s.st i) = M.fx s i := by
  rw [M.P.dx_eq s.st (hM.b1 i), x_eq h, neu_eq h]
  change M.μ i * _ + M.δ i * s.z i - _ = _
  rw [Raten.fx]; ring

/-- Die Summe bleibt eins, wenn sie am Anfang eins ist. -/
theorem summe_bleibt (hM : M.Ok) {u : ℝ → Zustand n m} (hu : M.Loest u) (h0 : Zulaessig (u 0))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : (u t).x i + ∑ q, (u t).I i q + (u t).z i = 1 := by
  let f : ℝ → ℝ := fun t => ((u t).x i + ∑ q, (u t).I i q + (u t).z i - 1)
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (-M.μ i * f t) (Ici 0) t := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hu t ht i
    refine (((h1.add (HasDerivWithinAt.fun_sum fun q (_ : q ∈ Finset.univ) => h2 q)).add
      h3).sub_const 1).congr_deriv ?_
    have h4 : ∑ q, M.fI (u t) i q = M.neu (u t) i - (M.r i + M.μ i) * ∑ q, (u t).I i q := by
      have e1 : ∀ q, M.fI (u t) i q = M.b i q * M.neu (u t) i + ∑ p, M.T i p q * (u t).I i p
          - ∑ p, M.T i q p * (u t).I i q - (M.r i + M.μ i) * (u t).I i q := fun q => by
        rw [← Finset.add_sum_erase Finset.univ (fun p => M.T i p q * (u t).I i p)
          (Finset.mem_univ q), ← Finset.add_sum_erase Finset.univ
          (fun p => M.T i q p * (u t).I i q) (Finset.mem_univ q), Raten.fI]
        ring
      simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun q p => M.T i p q * (u t).I i p), ← Finset.sum_mul, hM.b1,
        ← Finset.mul_sum]
      ring
    rw [h4]
    simp only [Raten.fx, Raten.fz, f]
    ring
  have hsq := antitoneOn_of_deriv_le (f := fun t => f t ^ 2) (f' := fun t => 2 * f t * (-M.μ i * f t))
    (t₀ := 0) (fun t ht => ((hd t ht).pow 2).congr_deriv (by push_cast; ring)) fun t _ => by
      have := mul_nonneg (hM.μ i) (sq_nonneg (f t)); nlinarith
  have h1 := hsq self_mem_Ici ht ht
  have h2 : f 0 = 0 := by simp only [f]; linarith [summe h0 i]
  simp only [h2] at h1
  have h3 : f t = 0 := by
    have : f t ^ 2 = 0 := le_antisymm (by simpa using h1) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  simp only [f] at h3; linarith

theorem loest_st (hM : M.Ok) {u : ℝ → Zustand n m} (hu : M.Loest u) (h0 : Zulaessig (u 0)) :
    Solves M.P.field fun t => (u t).st := fun t ht => by
  have hs := summe_bleibt hM hu h0 ht
  refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun q => ?_)
    (hasDerivWithinAt_pi.2 fun i => ?_)
  · rw [fI_eq hs]; exact (hu t ht i).2.1 q
  · rw [fz_eq]; exact (hu t ht i).2.2

theorem summe_voll (s : Stages.State fun i => Fin (m i)) (i : Fin n) :
    (voll s).x i + ∑ q, (voll s).I i q + (voll s).z i = 1 := s.x_add_N_add_z i

theorem loest_voll (hM : M.Ok) {u : ℝ → Stages.State fun i => Fin (m i)} (hu : Solves M.P.field u) :
    M.Loest fun t => voll (u t) := fun t ht i => by
  have hs := summe_voll (u t)
  refine ⟨?_, fun q => ?_, ?_⟩
  · rw [← fx_eq hM hs]
    exact Stages.State.hasDerivWithinAt_x (hu t ht) i
  · rw [← fI_eq hs]
    exact Stages.State.hasDerivWithinAt_I (hu t ht) i q
  · rw [← fz_eq]
    exact Stages.State.hasDerivWithinAt_z (hu t ht) i

theorem ruht_iff (hM : M.Ok) {e : Zustand n m} (h : Zulaessig e) :
    M.Ruht e ↔ M.P.field e.st = 0 := by
  have hs := summe h
  constructor
  · intro h1
    refine Prod.ext (funext fun i => funext fun q => ?_) (funext fun i => ?_)
    · exact (fI_eq hs i q).trans ((h1 i).2.1 q)
    · exact (fz_eq e i).trans (h1 i).2.2
  · intro h1 i
    have h2 : ∀ q, M.P.dI e.st i q = 0 := fun q => congrFun (congrFun (congrArg Prod.fst h1) i) q
    have h3 : M.P.dz e.st i = 0 := congrFun (congrArg Prod.snd h1) i
    refine ⟨?_, fun q => (fI_eq hs i q).symm.trans (h2 q), (fz_eq e i).symm.trans h3⟩
    rw [← fx_eq hM hs]; simp [h2, h3]

/-! ### Die Matrix, Irreduzibilität, `R0`, Infektion -/

theorem gen_eq (M : Raten n m) (j : Fin n) : -generator (Matrix.of (M.T j)) (M.r j + M.μ j)
    = Matrix.diagonal (M.P.outRate j) - M.P.T j := by
  ext p q
  by_cases h : p = q
  · subst h
    have h2 := Finset.add_sum_erase Finset.univ (fun k => M.T j p k) (Finset.mem_univ p)
    simp only [generator, Matrix.neg_apply, Matrix.of_apply, ite_true, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, Stages.Params.outRate, Raten.P]
    rw [← h2]; ring
  · simp [generator, h, Raten.P]

/-- Die Matrix `time` des Repos ist das Integral der Aufenthaltswahrscheinlichkeiten. -/
theorem time_eq (hT : ∀ i p q, 0 ≤ M.T i p q) (hr : ∀ i, 0 < M.r i) (hμ : ∀ i, 0 ≤ M.μ i)
    (j : Fin n) (p q : Fin (m j)) :
    M.P.time j p q = ∫ t in Ioi 0, wkeit (Matrix.of (M.T j)) (M.r j + M.μ j) t p q := by
  have h := integral_wkeit (T := Matrix.of (M.T j)) (hT j) (add_pos_of_pos_of_nonneg (hr j) (hμ j))
  rw [gen_eq] at h
  exact (congrFun (congrFun h p) q).symm

theorem K_eq (hT : ∀ i p q, 0 ≤ M.T i p q) (hr : ∀ i, 0 < M.r i) (hμ : ∀ i, 0 ≤ M.μ i)
    (i j : Fin n) : M.P.nextGen i j = M.K i j := by
  simp only [Stages.Params.nextGen, Stages.Params.offspring, Matrix.of_apply, Raten.K,
    time_eq hT hr hμ]
  rfl

theorem irred_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ ∀ i j, Relation.TransGen (fun i j => 0 < A i j) i j := by
  constructor
  · intro h i j
    let _ := Matrix.toQuiver A
    obtain ⟨p, hp⟩ := h.connected i j
    have key : ∀ {k} (p : Quiver.Path i k), 0 < p.length →
        Relation.TransGen (fun i j => 0 < A i j) i k := by
      intro k p
      induction p with
      | nil => intro h; exact absurd h (by simp)
      | cons p e ih =>
        intro _
        cases p with
        | nil => exact .single e.down
        | cons p' e' => exact .tail (ih (by simp)) e.down
    exact key p hp
  · intro h
    refine ⟨hA, ?_⟩
    let _ := Matrix.toQuiver A
    intro i j
    have h1 := h i j
    induction h1 with
    | single h => exact ⟨Quiver.Hom.toPath (PLift.up h), by simp⟩
    | tail _ h ih =>
      obtain ⟨p, _⟩ := ih
      exact ⟨p.cons (PLift.up h), by simp⟩

/-- Die Voraussetzungen sind genau die des Repos, in beide Richtungen. -/
theorem ok_iff : M.Ok ↔ M.P.Valid := by
  constructor
  · intro h
    have hK := K_eq h.T h.r h.μ
    have h0 : ∀ i j, 0 ≤ M.P.nextGen i j := fun i j => by
      rw [hK]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (h.b j p) (Finset.sum_nonneg fun q _ =>
        mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht =>
          wkeit_nonneg (h.T j) (le_of_lt ht) p q) (h.W i j q))
    refine ⟨h.W, h.b, h.b1, h.T, h.r, h.δ, h.μ, (irred_iff h0).2 ?_⟩
    simp only [hK]; exact h.netz
  · intro h
    have hK := K_eq (M := M) h.T_nonneg h.r_pos h.μ_nonneg
    refine ⟨h.W_nonneg, h.b_nonneg, h.b_sum, h.T_nonneg, h.r_pos, h.δ_pos, h.μ_nonneg, ?_⟩
    have := (irred_iff h.irreducible.nonneg).1 h.irreducible
    simpa only [hK] using this

theorem ueber_iff (hM : M.Ok) : M.Ueber ↔ 1 < M.P.R0 := by
  have hK := K_eq hM.T hM.r hM.μ
  rw [Stages.Params.R0, spectralRadius_eq_of_unital]
  simp only [lt_iSup_iff]
  refine exists_congr fun l => ?_
  have h1 : l ∈ spectrum ℂ (M.P.nextGen.map (algebraMap ℝ ℂ)) ↔
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i, ∑ j, (M.K i j : ℂ) * v j = l * v i := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, eq_comm,
      Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hK]
    rfl
  rw [exists_prop, h1]
  have h2 : (1 : ENNReal) < ‖l‖ₑ ↔ 1 < ‖l‖ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one
  rw [h2]
  constructor
  · rintro ⟨v, h3, h4, h5⟩; exact ⟨⟨v, h3, h4⟩, h5⟩
  · rintro ⟨⟨v, h3, h4⟩, h5⟩; exact ⟨v, h3, h4, h5⟩

/-- `offspring ≠ 0` heißt genau: Man steckt an oder kommt noch in ein Stadium, das ansteckt. -/
theorem ansteckend_iff (hP : M.P.Valid) (j : Fin n) (q : Fin (m j)) :
    M.Ansteckend j q ↔ ∃ i, M.P.offspring i j q ≠ 0 := by
  constructor
  · rintro ⟨q', hq, i, hW⟩
    refine ⟨i, ne_of_gt ?_⟩
    have hT : ∀ p, 0 ≤ ∑ k, M.P.T j p k * M.P.offspring i j k := fun p =>
      Finset.sum_nonneg fun k _ => mul_nonneg (hP.T_nonneg j p k) (hP.offspring_nonneg i j k)
    induction hq using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have h := hP.outRate_mul_offspring i j q'
      have h2 : 0 < M.P.W i j q' := hW
      exact pos_of_mul_pos_right (by linarith [hT q']) (hP.outRate_pos j q').le
    | @head p k h1 _ ih =>
      have h := hP.outRate_mul_offspring i j p
      have h2 : M.P.T j p k * M.P.offspring i j k ≤ ∑ k, M.P.T j p k * M.P.offspring i j k :=
        Finset.single_le_sum (f := fun k => M.P.T j p k * M.P.offspring i j k)
          (fun k _ => mul_nonneg (hP.T_nonneg j p k) (hP.offspring_nonneg i j k)) (Finset.mem_univ k)
      have h3 : 0 < M.P.T j p k * M.P.offspring i j k := mul_pos h1 ih
      exact pos_of_mul_pos_right (by linarith [hP.W_nonneg i j p]) (hP.outRate_pos j p).le
  · rintro ⟨i, hi⟩
    obtain ⟨q', -, hq'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have h1 : 0 < M.P.time j q q' := (hP.time_nonneg j q q').lt_of_ne' (left_ne_zero_of_mul hq')
    refine ⟨q', ?_, i, (hP.W_nonneg i j q').lt_of_ne' (right_ne_zero_of_mul hq')⟩
    exact hP.mem_of_time_pos (Z := {p | Relation.ReflTransGen (fun p p' => 0 < M.T j p p') p q'})
      (fun p k hk hT => Relation.ReflTransGen.head hT hk) Relation.ReflTransGen.refl h1

theorem infektion_iff (hP : M.P.Valid) (s : Zustand n m) :
    M.MitInfektion s ↔ s.st ∈ M.P.infected :=
  exists_congr fun j => exists_congr fun q => and_congr_right fun _ => ansteckend_iff hP j q

/-! ### Abstand und Konvergenz -/

theorem laeuft_st {u : ℝ → Zustand n m} {e : Zustand n m} (h : LaeuftNach u e) :
    Tendsto (fun t => (u t).st) atTop (𝓝 e.st) :=
  (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun q => (h i).2.1 q).prodMk_nhds
    (tendsto_pi_nhds.2 fun i => (h i).2.2)

theorem laeuft_of_st (hM : M.Ok) {u : ℝ → Zustand n m} (hu : M.Loest u) (h0 : Zulaessig (u 0))
    {e : Zustand n m} (he : Zulaessig e) (h : Tendsto (fun t => (u t).st) atTop (𝓝 e.st)) :
    LaeuftNach u e := fun i => by
  have hI : ∀ q, Tendsto (fun t => (u t).I i q) atTop (𝓝 (e.I i q)) := fun q =>
    ((Stages.State.continuous_I (κ := fun i => Fin (m i)) i q).tendsto e.st).comp h
  refine ⟨?_, hI, ((Stages.State.continuous_z (κ := fun i => Fin (m i)) i).tendsto e.st).comp h⟩
  have h1 := ((Stages.State.continuous_x i).tendsto _).comp h
  rw [x_eq (summe he)] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact x_eq (summe_bleibt hM hu h0 ht) i

theorem nah_of_dist {s e : Zustand n m} (hs : ∀ i, s.x i + ∑ q, s.I i q + s.z i = 1)
    (he : ∀ i, e.x i + ∑ q, e.I i q + e.z i = 1) {ε ε' : ℝ} (_hε : 0 < ε)
    (hε' : ∀ i, (m i + 1 : ℝ) * ε' ≤ ε) (h0 : 0 < ε')
    (h : dist s.st e.st < ε') : Nah ε s e := by
  have h1 := (dist_lt_iff h0).1 h
  intro i
  have hle : ε' ≤ ε := by
    have h3 : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
    nlinarith [hε' i]
  have hI : ∀ q, |s.I i q - e.I i q| < ε' := fun q => by
    have := (dist_pi_lt_iff h0).1 ((dist_pi_lt_iff h0).1 (lt_of_le_of_lt (le_max_left _ _) h) i) q
    rwa [Real.dist_eq] at this
  have hz : |s.z i - e.z i| < ε' := by
    have := (dist_pi_lt_iff h0).1 (lt_of_le_of_lt (le_max_right _ _) h) i
    rwa [Real.dist_eq] at this
  refine ⟨?_, fun q => (hI q).trans_le hle, hz.trans_le hle⟩
  have h2 : s.x i - e.x i = -(∑ q, (s.I i q - e.I i q)) - (s.z i - e.z i) := by
    rw [Finset.sum_sub_distrib]; linarith [hs i, he i]
  have h3 : |∑ q, (s.I i q - e.I i q)| ≤ m i * ε' := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun q _ => (hI q).le).trans ?_
    simp
  rw [h2]
  have h4 := abs_sub (-(∑ q, (s.I i q - e.I i q))) (s.z i - e.z i)
  rw [abs_neg] at h4
  linarith [hε' i]

theorem dist_of_nah {s e : Zustand n m} {ε : ℝ} (hε : 0 < ε) (h : Nah ε s e) :
    dist s.st e.st < ε := by
  refine max_lt ((dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun q => ?_)
    ((dist_pi_lt_iff hε).2 fun i => ?_)
  · rw [Real.dist_eq]; exact (h i).2.1 q
  · rw [Real.dist_eq]; exact (h i).2.2

theorem stabil_iff (hM : M.Ok) {e : Zustand n m} (he : Zulaessig e) :
    M.Stabil e ↔ StableIn M.P.field (admissible _) e.st := by
  have small : ∀ ε : ℝ, 0 < ε → ∃ ε' > 0, ∀ i, (m i + 1 : ℝ) * ε' ≤ ε := fun ε hε => by
    obtain ⟨C, hC⟩ := (Set.finite_range fun i => (m i + 1 : ℝ)).bddAbove
    have hC1 : 0 < max C 1 := lt_max_of_lt_right one_pos
    refine ⟨ε / max C 1, by positivity, fun i => ?_⟩
    have h1 : (m i + 1 : ℝ) ≤ max C 1 := (hC ⟨i, rfl⟩).trans (le_max_left _ _)
    calc (m i + 1 : ℝ) * (ε / max C 1) ≤ max C 1 * (ε / max C 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε := by field_simp
  constructor
  · intro h ε hε
    obtain ⟨η, hη, h1⟩ := h ε hε
    obtain ⟨η', hη', h2⟩ := small η hη
    refine ⟨η', hη', fun u hu h0 hd t ht => ?_⟩
    have h3 : Nah η (voll (u 0)) e :=
      nah_of_dist (s := voll (u 0)) (summe_voll (u 0)) (summe he) hη h2 hη' hd
    have h4 : Nah ε (voll (u t)) e :=
      h1 (fun t => voll (u t)) (loest_voll hM hu) (zul_voll.2 h0) h3 t ht
    exact dist_of_nah (s := voll (u t)) hε h4
  · intro h ε hε
    obtain ⟨ε', hε', h2⟩ := small ε hε
    obtain ⟨η, hη, h1⟩ := h ε' hε'
    exact ⟨η, hη, fun u hu h0 hd t ht => nah_of_dist (summe_bleibt hM hu h0 ht) (summe he) hε h2 hε'
      (h1 _ (loest_st hM hu h0) (zul_st h0) (dist_of_nah hη hd) t ht)⟩

/-! ## 4. Die eigene Fassung folgt aus `Stages.thresholdTheorem` -/

theorem gesund_st : (gesund n m).st = diseaseFree fun i => Fin (m i) := rfl

theorem gesund_zul : Zulaessig (gesund n m) := fun i => by simp [gesund]

theorem eq_of_st {s e : Zustand n m} (hs : Zulaessig s) (he : Zulaessig e) (h : s.st = e.st) :
    s = e := by rw [← voll_st (summe hs), h, voll_st (summe he)]

/-- **Hauptsatz in eigenen Worten.** -/
theorem eigene_fassung (hM : M.Ok) : M.Aussage := by
  have hP := ok_iff.1 hM
  obtain ⟨h1, h2, h3⟩ := Stages.thresholdTheorem n m M.P hP
  have hconst : ∀ {e : Zustand n m}, Zulaessig e → M.Ruht e →
      Solves M.P.field fun _ => e.st := fun he hr => solves_const ((ruht_iff hM he).1 hr)
  refine ⟨fun s hs => ?_, fun hR => ?_, fun hR => ?_⟩
  · obtain ⟨u, hu0, hu, hadm, huniq⟩ := h1 _ (zul_st hs)
    refine ⟨fun t => voll (u t), by simp only [hu0, voll_st (summe hs)], loest_voll hM hu,
      fun t ht => zul_voll.2 (hadm t ht), fun v hv0 hv t ht => ?_⟩
    have hz : Zulaessig (v 0) := hv0 ▸ hs
    have h4 := huniq _ (by simp only [hv0]) (loest_st hM hv hz) t ht
    rw [← voll_st (summe_bleibt hM hv hz ht), h4]
  · rw [ueber_iff hM, not_lt] at hR
    obtain ⟨-, h5, h6⟩ := h2 hR
    refine ⟨fun e he hr => ?_, (stabil_iff hM gesund_zul).2 h5, fun u hu h0 =>
      laeuft_of_st hM hu h0 gesund_zul (h6 _ (loest_st hM hu h0) (zul_st h0))⟩
    exact eq_of_st he gesund_zul
      (tendsto_nhds_unique tendsto_const_nhds (h6 _ (hconst he hr) (zul_st he)))
  · obtain ⟨h4, h5, e, he, hI, hF, huniq, hstab, hconv⟩ := h3 ((ueber_iff hM).1 hR)
    have he' : Zulaessig (voll e) := zul_voll.2 he
    have hne : (voll e).st ≠ (gesund n m).st := by
      obtain ⟨j, q, hq, -⟩ := hI
      intro h
      exact hq (congrFun (congrFun (congrArg Prod.fst h) j) q)
    refine ⟨fun h => h4 ((stabil_iff hM gesund_zul).1 h), voll e, he',
      (ruht_iff hM he').2 hF, (infektion_iff hP _).2 hI, fun e' hz hr => ?_,
      (stabil_iff hM he').2 hstab, fun u hu h0 => ?_⟩
    · by_cases hi : e'.st ∈ M.P.infected
      · exact .inl (eq_of_st hz he' (huniq _ (zul_st hz) hi ((ruht_iff hM hz).1 hr)))
      · exact .inr (eq_of_st hz gesund_zul
          (tendsto_nhds_unique tendsto_const_nhds (h5 _ (hconst hz hr) (zul_st hz) hi)))
    · have hs := loest_st hM hu h0
      have a1 : M.MitInfektion (u 0) → LaeuftNach u (voll e) := fun h =>
        laeuft_of_st hM hu h0 he' (hconv _ hs (zul_st h0) ((infektion_iff hP _).1 h))
      have a2 : ¬ M.MitInfektion (u 0) → LaeuftNach u (gesund n m) := fun h =>
        laeuft_of_st hM hu h0 gesund_zul
          (h5 _ hs (zul_st h0) fun h' => h ((infektion_iff hP _).2 h'))
      have a3 : ¬ (LaeuftNach u (voll e) ∧ LaeuftNach u (gesund n m)) := fun h =>
        hne (tendsto_nhds_unique (laeuft_st h.1) (laeuft_st h.2))
      exact ⟨⟨fun h => by_contra fun h' => a3 ⟨h, a2 h'⟩, a1⟩,
        ⟨fun h h' => a3 ⟨a1 h', h⟩, a2⟩⟩

/-! ## 5. Beispiele und Randfälle -/

section Beispiele

open Stages.Examples

/-- Das Beispiel des Pull Requests in der eigenen Fassung. -/
noncomputable def bsp (β : ℝ) : Raten 2 fun _ => 3 :=
  ⟨(twoCities β).W, (twoCities β).b, fun i => (twoCities β).T i, (twoCities β).r, (twoCities β).δ,
    (twoCities β).μ⟩

theorem bsp_P (β : ℝ) : (bsp β).P = twoCities β := rfl

theorem bsp_ok {β : ℝ} (hβ : 0 < β) : (bsp β).Ok := ok_iff.2 (twoCities_valid hβ)

/-- Mehrere Stadien, `R0 > 1`: alle Voraussetzungen erfüllt. -/
theorem bsp_ueber : (bsp 2).Ueber := (ueber_iff (bsp_ok two_pos)).2 twoCities_R0

/-- Mehrere Stadien, `R0 = 1`: alle Voraussetzungen erfüllt. -/
theorem bsp_genau_eins : ¬ (bsp 1).Ueber := fun h =>
  absurd ((ueber_iff (bsp_ok one_pos)).1 h) (by rw [bsp_P, twoCities_critical_R0]; simp)

/-- Start nur in einem Stadium, das nicht ansteckt: Stadt 0, Stadium 2. -/
noncomputable def startHarmlos : Zustand 2 fun _ => 3 :=
  ⟨![1 / 2, 1], ![![0, 0, 1 / 2], ![0, 0, 0]], ![0, 0]⟩

/-- Start nur in einem Stadium, das nach einer Ansteckung nie erreicht wird: Stadt 1, Stadium 2. -/
noncomputable def startUnerreicht : Zustand 2 fun _ => 3 :=
  ⟨![1, 1 / 2], ![![0, 0, 0], ![0, 0, 1 / 2]], ![0, 0]⟩

theorem startHarmlos_zul : Zulaessig startHarmlos := fun i => by
  fin_cases i <;> refine ⟨?_, fun q => ?_, ?_, ?_⟩ <;>
    first
    | (fin_cases q <;> norm_num [startHarmlos])
    | norm_num [startHarmlos, Fin.sum_univ_three]

theorem startUnerreicht_zul : Zulaessig startUnerreicht := fun i => by
  fin_cases i <;> refine ⟨?_, fun q => ?_, ?_, ?_⟩ <;>
    first
    | (fin_cases q <;> norm_num [startUnerreicht])
    | norm_num [startUnerreicht, Fin.sum_univ_three]

theorem startHarmlos_ohne : ¬ (bsp 2).MitInfektion startHarmlos := by
  rintro ⟨j, q, hq, q', h, i, hW⟩
  have hjq : j = 0 ∧ q = 2 := by
    fin_cases j <;> fin_cases q <;> simp [startHarmlos] at hq ⊢
  obtain ⟨rfl, rfl⟩ := hjq
  have h2 : q' = 2 := by
    clear hW hq
    induction h with
    | refl => rfl
    | @tail p k _ h ih =>
      subst ih
      fin_cases k <;> simp [bsp, twoCities] at h
  subst h2
  fin_cases i <;> simp [bsp, twoCities] at hW

theorem startUnerreicht_mit : (bsp 2).MitInfektion startUnerreicht :=
  ⟨1, 2, by simp [startUnerreicht], 2, .refl, 0, by simp [bsp, twoCities]⟩

/-- `R0 > 1`, aber der Start in Stadt 0, Stadium 2 löst nichts aus. -/
theorem harmlos_klingt_ab {u} (hu : (bsp 2).Loest u) (h0 : u 0 = startHarmlos) :
    LaeuftNach u (gesund 2 fun _ => 3) := by
  obtain ⟨-, e, -, -, -, -, -, h⟩ := (eigene_fassung (bsp_ok two_pos)).2.2 bsp_ueber
  exact (h u hu (h0 ▸ startHarmlos_zul)).2.2 (h0 ▸ startHarmlos_ohne)

/-- Der Start in dem nie erreichten Stadium löst die Epidemie aus, und dieses Stadium ist im
Gleichgewicht leer. -/
theorem unerreicht_bricht_aus : ∃ e, Zulaessig e ∧ (bsp 2).Ruht e ∧ (bsp 2).MitInfektion e ∧
    e.I 1 2 = 0 ∧ ∀ u, (bsp 2).Loest u → u 0 = startUnerreicht → LaeuftNach u e := by
  obtain ⟨-, e, he, hr, hI, -, -, h⟩ := (eigene_fassung (bsp_ok two_pos)).2.2 bsp_ueber
  refine ⟨e, he, hr, hI, ?_, fun u hu h0 =>
    (h u hu (h0 ▸ startUnerreicht_zul)).1.2 (h0 ▸ startUnerreicht_mit)⟩
  have h1 := (hr 1).2.1 2
  have h2 : (bsp 2).fI e 1 2 = -2 * e.I 1 2 := by
    simp only [Raten.fI, ← Finset.sum_mul]
    rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide]
    simp [bsp, twoCities]; ring
  rw [h2] at h1
  linarith

/-- Bei `R0 = 1` stirbt die Infektion aus jedem zulässigen Start aus. -/
theorem genau_eins_stirbt_aus {u} (hu : (bsp 1).Loest u) (h0 : Zulaessig (u 0)) :
    LaeuftNach u (gesund 2 fun _ => 3) :=
  ((eigene_fassung (bsp_ok one_pos)).2.1 bsp_genau_eins).2.2 u hu h0

end Beispiele

/-! ## 6. Sonderfall ein Stadium, Geburten, Gatti und Como -/

/-- Die Voraussetzungen stimmen in beide Richtungen überein. Der Pull Request zeigt nur `←`. -/
theorem oneStage_valid_iff {ι : Type*} [Fintype ι] {D : Demography.Params ι} :
    D.oneStage.Valid ↔ D.Valid := by
  refine ⟨fun h => ?_, oneStage_valid⟩
  have hpos : ∀ j, 0 < D.γ j + D.μ j := fun j => add_pos_of_pos_of_nonneg (h.r_pos j) (h.μ_nonneg j)
  refine ⟨⟨?_, h.r_pos, h.δ_pos⟩, h.μ_nonneg⟩
  have h1 := h.irreducible
  rw [oneStage_nextGen] at h1
  exact isIrreducible_of_pos_iff h1 (fun i j => h.W_nonneg i j 0)
    fun i j => div_pos_iff_of_pos_right (hpos j)

/-- Die Vermutung von Gatti und Como in der Fassung von `SIRS/Model.lean` folgt aus dem Satz mit
beliebig vielen Stadien (ein Stadium, keine Geburten). -/
theorem gatti_como_aus_stadien (h : Stages.ThresholdTheorem) : GlobalStabilityConjecture := by
  intro n P hP hR
  let D : Demography.Params (Fin n) := { P with μ := 0 }
  have hD : D.Valid := ⟨hP, fun _ => le_rfl⟩
  have h1 := demography_of_stages h n D hD
  rw [Demography.Params.field_of_μ_eq_zero rfl, Demography.Params.R0_of_μ_eq_zero hD rfl] at h1
  obtain ⟨-, -, e, he, hI, hF, huniq, -, hconv⟩ := h1.2.2 hR
  have hy : ∀ s : SIRS.State (Fin n), s.y ≠ 0 ↔ s ∈ Demography.infected (Fin n) := fun s =>
    Function.ne_iff
  have ha : ∀ s : SIRS.State (Fin n), s.Admissible ↔ s ∈ Demography.admissible (Fin n) := fun s =>
    ⟨fun h i => ⟨h.x_nonneg i, h.y_nonneg i, h.z_nonneg i⟩,
      fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩⟩
  exact ⟨e, ⟨(ha e).2 he, (hy e).2 hI, hF⟩,
    fun e' h' => huniq e' ((ha _).1 h'.1) ((hy _).1 h'.2) h'.3,
    fun u hu h0 h2 => hconv u hu ((ha _).1 h0) ((hy _).1 h2)⟩

#print axioms Stages.thresholdTheorem
#print axioms Stages.demography_of_stages
#print axioms Stages.exists_lyapunov_function
#print axioms Stages.Examples.twoCities_stable
#print axioms Stages.Examples.twoCities_critical_extinction
#print axioms eigene_fassung
#print axioms time_eq
#print axioms harmlos_klingt_ab
#print axioms unerreicht_bricht_aus
#print axioms genau_eins_stirbt_aus
#print axioms gatti_como_aus_stadien

end Pruefung054
