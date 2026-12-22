import SIRS.ImmuneStages.Example

/-!
# Prüfung von Pull Request 62: eigene Fassung

Die Aussagen `zwei_stufen`, `funktion_V` und `drei_stufen` benutzen nur die Definitionen im ersten
Abschnitt dieser Datei und Mathlib, keine Definition des Repos. Ein Zustand ist eine Tabelle
`q k i`: Gruppe `k` (0 = empfänglich, 1 = infiziert, 2 und 3 = immun), Stadt `i`. Alle vier
Gleichungen stehen getrennt da, `x` ist also nicht als `1 - y - z₁ - z₂` definiert. Die Beweise
leiten die Aussagen aus `lean/SIRS/ImmuneStages/` ab.

Aufruf in `lean/` nach dem Bau: `lake env lean ../pruefungen/code/pr062_eigene_fassung.lean`
-/

open Filter Topology Set

namespace PR62

/-! ### Die Begriffe -/

/-- Raten: Ansteckung `W i j` von `j` nach `i`, Genesung `g`, Ende der Stufen `a` und `b`. -/
structure Rates (n : ℕ) where
  W : Fin n → Fin n → ℝ
  g : Fin n → ℝ
  a : Fin n → ℝ
  b : Fin n → ℝ

/-- Voraussetzungen. `weg`: von jeder Stadt zu jeder, auch zu sich selbst, führt ein Weg mit
mindestens einem Schritt über positive Einträge von `W`. -/
structure Rates.Ok {n : ℕ} (R : Rates n) : Prop where
  nichtneg : ∀ i j, 0 ≤ R.W i j
  weg : ∀ i j, Relation.TransGen (fun k l => 0 < R.W k l) i j
  g_pos : ∀ i, 0 < R.g i
  a_pos : ∀ i, 0 < R.a i
  b_pos : ∀ i, 0 < R.b i

/-- Zustand: Gruppe, Stadt. -/
abbrev Q (n : ℕ) := Fin 4 → Fin n → ℝ

variable {n : ℕ}

/-- Die vier rechten Seiten. -/
def rhs (R : Rates n) (q : Q n) : Q n :=
  ![fun i => R.b i * q 3 i - q 0 i * ∑ j, R.W i j * q 1 j,
    fun i => q 0 i * ∑ j, R.W i j * q 1 j - R.g i * q 1 i,
    fun i => R.g i * q 1 i - R.a i * q 2 i,
    fun i => R.a i * q 2 i - R.b i * q 3 i]

/-- `u` erfüllt alle Gleichungen für alle `t ≥ 0`. -/
def Sol (R : Rates n) (u : ℝ → Q n) : Prop :=
  ∀ t, 0 ≤ t → ∀ k i, HasDerivWithinAt (fun s => u s k i) (rhs R (u t) k i) (Ici 0) t

/-- Alle Anteile sind nichtnegativ, je Stadt ist die Summe 1. -/
def Adm (q : Q n) : Prop := (∀ k i, 0 ≤ q k i) ∧ ∀ i, q 0 i + q 1 i + q 2 i + q 3 i = 1

/-- Irgendwo ist jemand infiziert. -/
def Inf (q : Q n) : Prop := ∃ i, q 1 i ≠ 0

/-- Alle empfänglich. -/
def frei : Q n := ![1, 0, 0, 0]

def Near (r : ℝ) (q p : Q n) : Prop := ∀ k i, |q k i - p k i| < r

/-- Ljapunow-stabil für zulässige Starts, alle vier Gruppen zählen. -/
def Stabil (R : Rates n) (p : Q n) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ u, Sol R u → Adm (u 0) → Near η (u 0) p → ∀ t, 0 ≤ t → Near ε (u t) p

def Gegen (u : ℝ → Q n) (p : Q n) : Prop := ∀ k i, Tendsto (fun t => u t k i) atTop (𝓝 (p k i))

/-- `l` ist Eigenwert der Matrix `W i j / g j`. -/
def Eig (R : Rates n) (l : ℂ) : Prop :=
  ∃ w : Fin n → ℂ, w ≠ 0 ∧ ∀ i, ∑ j, ((R.W i j / R.g j : ℝ) : ℂ) * w j = l * w i

/-! ### Übersetzung in das Repo -/

open SIRS SIRS.ImmuneStages

def P (R : Rates n) : ImmuneStages.Params (Fin n) := ⟨Matrix.of R.W, R.g, R.a, R.b⟩

def toS (q : Q n) : ImmuneStages.State (Fin n) := (q 1, q 2, q 3)

def ofS (s : ImmuneStages.State (Fin n)) : Q n := ![s.x, s.y, s.z₁, s.z₂]

theorem valid {R : Rates n} (h : R.Ok) : (P R).Valid := by
  refine ⟨⟨h.nichtneg, ?_⟩, h.g_pos, h.a_pos, h.b_pos⟩
  let _ := Matrix.toQuiver (P R).W
  intro i j
  induction h.weg i j with
  | single h => exact ⟨Quiver.Path.nil.cons ⟨h⟩, Nat.succ_pos _⟩
  | tail _ h ih => exact ⟨ih.choose.cons ⟨h⟩, Nat.succ_pos _⟩

theorem of_toS {q : Q n} (h : ∀ i, q 0 i + q 1 i + q 2 i + q 3 i = 1) : ofS (toS q) = q := by
  funext k i
  fin_cases k
  · change 1 - q 1 i - q 2 i - q 3 i = q 0 i
    linarith [h i]
  all_goals rfl

theorem rhs_ofS (R : Rates n) (s : ImmuneStages.State (Fin n)) :
    toS (rhs R (ofS s)) = (P R).field s := rfl

theorem sum_rhs (R : Rates n) (q : Q n) (i : Fin n) :
    rhs R q 0 i + rhs R q 1 i + rhs R q 2 i + rhs R q 3 i = 0 := by
  change (R.b i * q 3 i - q 0 i * ∑ j, R.W i j * q 1 j)
    + (q 0 i * ∑ j, R.W i j * q 1 j - R.g i * q 1 i) + (R.g i * q 1 i - R.a i * q 2 i)
    + (R.a i * q 2 i - R.b i * q 3 i) = 0
  ring

/-- Die Summe bleibt 1. -/
theorem sum_one {R : Rates n} {u : ℝ → Q n} (h : Sol R u) (h0 : Adm (u 0)) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) : u t 0 i + u t 1 i + u t 2 i + u t 3 i = 1 := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt
      (fun s => u s 0 i + u s 1 i + u s 2 i + u s 3 i) 0 (Ici 0) s := fun s hs =>
    ((((h s hs 0 i).add (h s hs 1 i)).add (h s hs 2 i)).add (h s hs 3 i)).congr_deriv
      (sum_rhs R _ i)
  have := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono fun r hr => hr.1)
    (fun s hs => (hd s hs.1).mono fun r hr => le_trans hs.1 hr) t ⟨ht, le_rfl⟩
  simpa using this.trans (h0.2 i)

theorem u_eq {R : Rates n} {u : ℝ → Q n} (h : Sol R u) (h0 : Adm (u 0)) {t : ℝ} (ht : 0 ≤ t) :
    ofS (toS (u t)) = u t := of_toS (sum_one h h0 ht)

theorem toSolves {R : Rates n} {u : ℝ → Q n} (h : Sol R u) (h0 : Adm (u 0)) :
    Solves (P R).field fun t => toS (u t) := by
  intro t ht
  have e : (P R).field (toS (u t)) = toS (rhs R (u t)) := by rw [← rhs_ofS, u_eq h h0 ht]
  change HasDerivWithinAt _ ((P R).field (toS (u t))) _ _
  rw [e]
  exact (hasDerivWithinAt_pi.2 (h t ht 1)).prodMk
    ((hasDerivWithinAt_pi.2 (h t ht 2)).prodMk (hasDerivWithinAt_pi.2 (h t ht 3)))

theorem ofSolves {R : Rates n} {u : ℝ → ImmuneStages.State (Fin n)} (h : Solves (P R).field u) :
    Sol R fun t => ofS (u t) := by
  intro t ht k i
  have h1 := State.hasDerivWithinAt_y (h t ht) i
  have h2 := State.hasDerivWithinAt_z₁ (h t ht) i
  have h3 := State.hasDerivWithinAt_z₂ (h t ht) i
  fin_cases k
  · refine (((h1.const_sub 1).sub h2).sub h3).congr_deriv ?_
    have h4 := sum_rhs R (ofS (u t)) i
    have h5 : -(rhs R (ofS (u t)) 1 i) - rhs R (ofS (u t)) 2 i - rhs R (ofS (u t)) 3 i
      = rhs R (ofS (u t)) 0 i := by linarith
    exact h5
  · exact h1
  · exact h2
  · exact h3

theorem adm_ofS {s : ImmuneStages.State (Fin n)} (h : s ∈ admissible (Fin n)) : Adm (ofS s) := by
  refine ⟨fun k i => ?_, fun i => s.sum_eq_one i⟩
  obtain ⟨h0, h1, h2, h3⟩ := h i
  fin_cases k <;> assumption

theorem adm_toS {q : Q n} (h : Adm q) : toS q ∈ admissible (Fin n) := fun i => by
  refine ⟨?_, h.1 1 i, h.1 2 i, h.1 3 i⟩
  change 0 ≤ 1 - q 1 i - q 2 i - q 3 i
  linarith [h.1 0 i, h.2 i]

theorem dist_lt {r : ℝ} (hr : 0 < r) {q p : Q n} (h : Near r q p) : dist (toS q) (toS p) < r := by
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt ((dist_pi_lt_iff hr).2 (h 1))
    (max_lt ((dist_pi_lt_iff hr).2 (h 2)) ((dist_pi_lt_iff hr).2 (h 3)))

theorem near {r : ℝ} (hr : 0 < r) {s p : ImmuneStages.State (Fin n)} (h : dist s p < r / 3) :
    Near r (ofS s) (ofS p) := by
  have hr' : 0 < r / 3 := by linarith
  rw [Prod.dist_eq, Prod.dist_eq] at h
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  obtain ⟨h2, h3⟩ := max_lt_iff.1 h2
  intro k i
  have h1 : |s.y i - p.y i| < r / 3 := (dist_pi_lt_iff hr').1 h1 i
  have h2 : |s.z₁ i - p.z₁ i| < r / 3 := (dist_pi_lt_iff hr').1 h2 i
  have h3 : |s.z₂ i - p.z₂ i| < r / 3 := (dist_pi_lt_iff hr').1 h3 i
  fin_cases k
  · change |1 - s.y i - s.z₁ i - s.z₂ i - (1 - p.y i - p.z₁ i - p.z₂ i)| < r
    rw [abs_lt] at *
    constructor <;> linarith
  · exact h1.trans (by linarith)
  · exact h2.trans (by linarith)
  · exact h3.trans (by linarith)

theorem stabil_iff (R : Rates n) (p : ImmuneStages.State (Fin n)) :
    Stabil R (ofS p) ↔ StableIn (P R).field (admissible (Fin n)) p := by
  constructor
  · intro h ε hε
    obtain ⟨η, hη, h⟩ := h ε hε
    refine ⟨η / 3, by linarith, fun u hu h0 hd t ht => ?_⟩
    have h1 : Near ε (ofS (u t)) (ofS p) :=
      h (fun t => ofS (u t)) (ofSolves hu) (adm_ofS h0) (near hη hd) t ht
    exact dist_lt (q := ofS (u t)) (p := ofS p) hε h1
  · intro h ε hε
    obtain ⟨η, hη, h⟩ := h (ε / 3) (by linarith)
    refine ⟨η, hη, fun u hu h0 hn t ht => ?_⟩
    have h1 : dist (toS (u t)) p < ε / 3 := h (fun t => toS (u t)) (toSolves hu h0) (adm_toS h0)
      (dist_lt (q := u 0) (p := ofS p) hη hn) t ht
    have h2 := near hε h1
    rwa [u_eq hu h0 ht] at h2

theorem gegen {R : Rates n} {u : ℝ → Q n} (hu : Sol R u) (h0 : Adm (u 0))
    {p : ImmuneStages.State (Fin n)} (h : Tendsto (fun t => toS (u t)) atTop (𝓝 p)) :
    Gegen u (ofS p) := by
  have hy := fun i => ((ImmuneStages.State.continuous_y (ι := Fin n) i).tendsto p).comp h
  have h1 := fun i => ((ImmuneStages.State.continuous_z₁ (ι := Fin n) i).tendsto p).comp h
  have h2 := fun i => ((ImmuneStages.State.continuous_z₂ (ι := Fin n) i).tendsto p).comp h
  intro k i
  fin_cases k
  · refine ((((hy i).const_sub 1).sub (h1 i)).sub (h2 i)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := sum_one hu h0 ht i
    change 1 - u t 1 i - u t 2 i - u t 3 i = u t 0 i
    linarith
  · exact hy i
  · exact h1 i
  · exact h2 i

theorem frei_eq : (frei : Q n) = ofS (diseaseFree (Fin n)) := by
  funext k i
  fin_cases k
  · change (1 : ℝ) = 1 - 0 - 0 - 0
    norm_num
  all_goals rfl

theorem equi {R : Rates n} {q : Q n} (h : Adm q) : rhs R q = 0 ↔ (P R).field (toS q) = 0 := by
  rw [← rhs_ofS, of_toS h.2]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    have h1 : rhs R q 1 = 0 := congrArg Prod.fst h
    have h2 : rhs R q 2 = 0 := congrArg (fun p => p.2.1) h
    have h3 : rhs R q 3 = 0 := congrArg (fun p => p.2.2) h
    funext k i
    fin_cases k
    · have := sum_rhs R q i
      rw [h1, h2, h3] at this
      simpa using this
    · exact congrFun h1 i
    · exact congrFun h2 i
    · exact congrFun h3 i

theorem R0_le_one (R : Rates n) : (P R).R0 ≤ 1 ↔ ∀ l, Eig R l → ‖l‖ ≤ 1 := by
  rw [ImmuneStages.Params.R0, spectralRadius_eq_of_unital, iSup₂_le_iff]
  refine forall_congr' fun l => ?_
  have h1 : l ∈ spectrum ℂ ((P R).nextGen.map (algebraMap ℝ ℂ)) ↔ Eig R l := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero, funext_iff]
    exact forall_congr' fun i => eq_comm
  have h2 : ‖l‖ₑ ≤ 1 ↔ ‖l‖ ≤ 1 := by rw [← ofReal_norm, ENNReal.ofReal_le_one]
  rw [h1, h2]

/-! ### Punkt 1: der Hauptsatz -/

/-- **Der Schwellensatz in eigenen Worten.** -/
theorem zwei_stufen (R : Rates n) (hR : R.Ok) :
    -- genau eine Lösung zu jedem zulässigen Start, sie bleibt zulässig
    (∀ q, Adm q → ∃ u, u 0 = q ∧ Sol R u ∧ (∀ t, 0 ≤ t → Adm (u t)) ∧
      ∀ v, v 0 = q → Sol R v → ∀ t, 0 ≤ t → v t = u t) ∧
    -- alle Eigenwerte haben Betrag höchstens 1
    ((∀ l, Eig R l → ‖l‖ ≤ 1) →
      (∀ e, Adm e → Inf e → rhs R e ≠ 0) ∧ Stabil R frei ∧
        ∀ u, Sol R u → Adm (u 0) → Gegen u frei) ∧
    -- ein Eigenwert hat Betrag größer 1
    ((∃ l, Eig R l ∧ 1 < ‖l‖) →
      ¬ Stabil R frei ∧
      (∀ u, Sol R u → Adm (u 0) → (Gegen u frei ↔ ¬ Inf (u 0))) ∧
      ∃ e, Adm e ∧ (∀ k i, 0 < e k i) ∧ rhs R e = 0 ∧
        (∀ e', Adm e' → Inf e' → rhs R e' = 0 → e' = e) ∧ Stabil R e ∧
        ∀ u, Sol R u → Adm (u 0) → Inf (u 0) → Gegen u e) := by
  obtain ⟨A, B, C⟩ := thresholdTheorem n (P R) (valid hR)
  refine ⟨fun q hq => ?_, fun hE => ?_, fun ⟨l, hl, hl1⟩ => ?_⟩
  · obtain ⟨u, hu0, hu, hadm, huniq⟩ := A _ (adm_toS hq)
    refine ⟨fun t => ofS (u t), by simp only [hu0]; exact of_toS hq.2, ofSolves hu,
      fun t ht => adm_ofS (hadm t ht), ?_⟩
    rintro v rfl hv t ht
    rw [← u_eq hv hq ht, huniq _ rfl (toSolves hv hq) t ht]
  · obtain ⟨B1, B2, B3⟩ := B ((R0_le_one R).2 hE)
    refine ⟨fun e he hI h => B1 _ (adm_toS he) hI ((equi he).1 h), ?_, fun u hu h0 => ?_⟩
    · rw [frei_eq]; exact (stabil_iff R _).2 B2
    · rw [frei_eq]; exact gegen hu h0 (B3 _ (toSolves hu h0) (adm_toS h0))
  · have h1 : 1 < (P R).R0 := by
      by_contra h
      exact absurd ((R0_le_one R).1 (not_lt.1 h) l hl) (not_le.2 hl1)
    obtain ⟨C1, C2, e, he, hI, hF, C3, C4, C5⟩ := C h1
    have hin := mem_inner.1 (inner_of_equilibrium (valid hR) he hI hF)
    have heA := adm_ofS he
    refine ⟨?_, fun u hu h0 => ⟨fun h hI' => ?_, fun h => ?_⟩, ofS e, heA, fun k i => ?_,
      (equi heA).2 hF, fun e' he' hI' hF' => ?_, (stabil_iff R e).2 C4, fun u hu h0 hI' =>
        gegen hu h0 (C5 _ (toSolves hu h0) (adm_toS h0) hI')⟩
    · rw [frei_eq, stabil_iff]; exact C1
    · obtain ⟨i, hi⟩ := hI
      have h2 := gegen hu h0 (C5 _ (toSolves hu h0) (adm_toS h0) hI')
      exact hi (tendsto_nhds_unique (h2 1 i) (h 1 i))
    · rw [frei_eq]
      exact gegen hu h0 (C2 _ (toSolves hu h0) (adm_toS h0) h)
    · obtain ⟨h0, h1, h2, h3⟩ := hin i
      fin_cases k <;> assumption
    · rw [← of_toS he'.2, C3 _ (adm_toS he') hI' ((equi he').1 hF')]

/-! ### Punkt 2: die Funktion V -/

noncomputable def G (q r : ℝ) : ℝ := q - r - r * Real.log (q / r)

/-- Die vier Gewichte des Klartexts. -/
noncomputable def gew (e : Q n) (i : Fin n) : Fin 4 → ℝ :=
  ![(e 2 i + e 3 i) / (e 1 i + (e 2 i + e 3 i)), 1, e 1 i * e 2 i / (e 2 i + e 3 i), e 2 i]

noncomputable def V (c : Fin n → ℝ) (e q : Q n) : ℝ :=
  ∑ i, c i * ∑ k, gew e i k * G (q k i) (e k i)

/-- Ableitung von `V` entlang des Modells, ausgeschrieben: Gradient mal rechte Seite. -/
noncomputable def V' (R : Rates n) (c : Fin n → ℝ) (e q : Q n) : ℝ :=
  ∑ i, c i * ∑ k, gew e i k * ((1 - e k i / q k i) * rhs R q k i)

/-- Gleiche Zeilen- und Spaltensummen. -/
def Bal (R : Rates n) (e : Q n) (c : Fin n → ℝ) : Prop :=
  ∀ i, ∑ j, c i * e 0 i * R.W i j * e 1 j = ∑ j, c j * e 0 j * R.W j i * e 1 i

/-- Die Kettenregel, unabhängig vom Repo bewiesen. -/
theorem V_deriv {R : Rates n} {u : ℝ → Q n} (hu : Sol R u) (c : Fin n → ℝ) {e : Q n}
    (he : ∀ k i, 0 < e k i) {t : ℝ} (ht : 0 < t) (hq : ∀ k i, 0 < u t k i) :
    HasDerivAt (fun s => V c e (u s)) (V' R c e (u t)) t := by
  refine HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun k _ => ?_).const_mul (c i)
  have h := (hu t ht.le k i).hasDerivAt (Ici_mem_nhds ht)
  have h1 := (h.div_const (e k i)).log (div_pos (hq k i) (he k i)).ne'
  refine (((h.sub_const (e k i)).sub (h1.const_mul (e k i))).const_mul _).congr_deriv ?_
  have := (he k i).ne'
  have := (hq k i).ne'
  field_simp

theorem funktion_V (R : Rates n) (hR : R.Ok) {e : Q n} (he : Adm e) (hI : Inf e)
    (hF : rhs R e = 0) :
    (∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ Bal R e c) ∧
    ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → Bal R e c →
      (∀ q, Adm q → (∀ k i, 0 < q k i) →
        0 ≤ V c e q ∧ (V c e q = 0 ↔ q = e) ∧ V' R c e q ≤ 0 ∧ (V' R c e q = 0 ↔ q = e)) ∧
      ∀ u, Sol R u → Adm (u 0) → Inf (u 0) → ∀ t, 0 < t →
        (∀ k i, 0 < u t k i) ∧ HasDerivAt (fun s => V c e (u s)) (V' R c e (u t)) t := by
  obtain ⟨K1, K2⟩ := exists_lyapunov_function (valid hR) (adm_toS he) hI ((equi he).1 hF)
  have hx : ∀ i, State.x (toS e) i = e 0 i := fun i => congrFun (congrFun (of_toS he.2) 0) i
  have hB : ∀ c, Bal R e c ↔ ∀ i, ∑ j, c i * ((toS e).x i * (P R).W i j * (toS e).y j)
      = ∑ j, c j * ((toS e).x j * (P R).W j i * (toS e).y i) := fun c => by
    simp only [hx, ← mul_assoc]; exact Iff.rfl
  have hepos : ∀ k i, 0 < e k i := fun k i => by
    obtain ⟨h0, h1, h2, h3⟩ := mem_inner.1
      (inner_of_equilibrium (valid hR) (adm_toS he) hI ((equi he).1 hF)) i
    rw [hx] at h0
    fin_cases k <;> assumption
  refine ⟨?_, fun c hc0 hc => ?_⟩
  · obtain ⟨c, h0, h1⟩ := K1
    exact ⟨c, h0, (hB c).2 h1⟩
  obtain ⟨v, v', hv, hsign, hder⟩ := K2 c hc0 ((hB c).1 hc)
  have hvV : ∀ q, (∀ i, q 0 i + q 1 i + q 2 i + q 3 i = 1) → v (toS q) = V c e q := fun q hq => by
    have hxq : ∀ i, State.x (toS q) i = q 0 i := fun i => congrFun (congrFun (of_toS hq) 0) i
    rw [hv, V]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_four, hx, hxq, add_assoc (State.y (toS e) i)]
    change _ = c i * ((e 2 i + e 3 i) / (e 1 i + (e 2 i + e 3 i)) * G (q 0 i) (e 0 i)
      + 1 * G (q 1 i) (e 1 i) + e 1 i * e 2 i / (e 2 i + e 3 i) * G (q 2 i) (e 2 i)
      + e 2 i * G (q 3 i) (e 3 i))
    rw [one_mul]
    rfl
  have hpos : ∀ u, Sol R u → Adm (u 0) → Inf (u 0) → ∀ t, 0 < t → ∀ k i, 0 < u t k i :=
    fun u hu h0 hI' t ht k i => by
      obtain ⟨h1, -⟩ := hder _ (toSolves hu h0) (adm_toS h0) hI' t ht
      obtain ⟨a0, a1, a2, a3⟩ := h1 i
      have : State.x (toS (u t)) i = u t 0 i := congrFun (congrFun (u_eq hu h0 ht.le) 0) i
      rw [this] at a0
      fin_cases k <;> assumption
  refine ⟨fun q hq hq0 => ?_, fun u hu h0 hI' t ht =>
    ⟨hpos u hu h0 hI' t ht, V_deriv hu c hepos ht (hpos u hu h0 hI' t ht)⟩⟩
  have hqx : ∀ i, State.x (toS q) i = q 0 i := fun i => congrFun (congrFun (of_toS hq.2) 0) i
  obtain ⟨s1, s2, -, -⟩ := hsign (toS q)
    fun i => ⟨(hqx i).symm ▸ hq0 0 i, hq0 1 i, hq0 2 i, hq0 3 i⟩
  have heq : toS q = toS e ↔ q = e :=
    ⟨fun h => by rw [← of_toS hq.2, h, of_toS he.2], fun h => by rw [h]⟩
  rw [hvV q hq.2] at s1 s2
  rw [heq] at s2
  refine ⟨s1, s2, ?_⟩
  -- die ausgeschriebene Ableitung ist die Größe aus `Vdot_neg`
  have hein : toS e ∈ (fractions (Fin n)).inner :=
    mem_inner.2 fun i => ⟨(hx i).symm ▸ hepos 0 i, hepos 1 i, hepos 2 i, hepos 3 i⟩
  have hqin : toS q ∈ (fractions (Fin n)).inner :=
    mem_inner.2 fun i => ⟨(hqx i).symm ▸ hq0 0 i, hq0 1 i, hq0 2 i, hq0 3 i⟩
  have hdot : (fractions (Fin n)).Vdot (P R).field (weight c (toS e)) (toS e) (toS q)
      = V' R c e q := by
    rw [Fractions.Vdot, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change c i * ((e 2 i + e 3 i) / (e 1 i + e 2 i + e 3 i))
          * ((1 - (toS e).x i / (toS q).x i)
            * -((P R).dy (toS q) i + (P R).dz₁ (toS q) i + (P R).dz₂ (toS q) i))
        + c i * ((1 - e 1 i / q 1 i) * (P R).dy (toS q) i)
        + c i * (e 1 i * e 2 i / (e 2 i + e 3 i)) * ((1 - e 2 i / q 2 i) * (P R).dz₁ (toS q) i)
        + c i * e 2 i * ((1 - e 3 i / q 3 i) * (P R).dz₂ (toS q) i)
      = c i * ((e 2 i + e 3 i) / (e 1 i + (e 2 i + e 3 i)) * ((1 - e 0 i / q 0 i) * rhs R q 0 i)
        + 1 * ((1 - e 1 i / q 1 i) * rhs R q 1 i)
        + e 1 i * e 2 i / (e 2 i + e 3 i) * ((1 - e 2 i / q 2 i) * rhs R q 2 i)
        + e 2 i * ((1 - e 3 i / q 3 i) * rhs R q 3 i))
    have r1 : (P R).dy (toS q) i = rhs R q 1 i := by
      change (toS q).x i * _ - _ = q 0 i * _ - _
      rw [hqx]; rfl
    have r2 : (P R).dz₁ (toS q) i = rhs R q 2 i := rfl
    have r3 : (P R).dz₂ (toS q) i = rhs R q 3 i := rfl
    have r0 : -(rhs R q 1 i + rhs R q 2 i + rhs R q 3 i) = rhs R q 0 i := by
      linarith [sum_rhs R q i]
    rw [r1, r2, r3, r0, hx, hqx]
    ring
  rw [← hdot, ← heq]
  rcases eq_or_ne (toS q) (toS e) with h | hne
  · rw [h, Fractions.Vdot_self hein]
    simp
  · have := Vdot_neg (valid hR) hc0 ((equi he).1 hF) ((hB c).1 hc) hein hqin hne
    exact ⟨this.le, iff_of_false this.ne hne⟩

/-! ### Punkt 3: drei Stufen -/

/-- Eine Stadt, fünf Gruppen: `q 0` empfänglich, `q 1` infiziert, `q 2, q 3, q 4` immun. -/
def rhs₃ (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![q 4 - 152 * q 0 * q 1, 152 * q 0 * q 1 - 133 * q 1, 133 * q 1 - q 2, q 2 - q 3, q 3 - q 4]

noncomputable def e₃ : Fin 5 → ℝ :=
  ![2800 / 3200, 1 / 3200, 133 / 3200, 133 / 3200, 133 / 3200]

/-- **Das Gegenbeispiel in eigenen Worten.** `e₃` ist unter allen Zuständen mit Summe 1 (auch
unzulässigen) das einzige Gleichgewicht mit Infektion. Es gibt einen festen Abstand `ε`, sodass
beliebig nahe an `e₃` zulässige Lösungen starten, die später in einer Gruppe um mindestens `ε`
abweichen. -/
theorem drei_stufen :
    ((∀ k, 0 < e₃ k) ∧ ∑ k, e₃ k = 1 ∧ rhs₃ e₃ = 0) ∧
    (∀ q : Fin 5 → ℝ, ∑ k, q k = 1 → q 1 ≠ 0 → rhs₃ q = 0 → q = e₃) ∧
    ∃ ε > 0, ∀ η > 0, ∃ u : ℝ → Fin 5 → ℝ,
      (∀ t, 0 ≤ t → ∀ k, HasDerivWithinAt (fun s => u s k) (rhs₃ (u t) k) (Ici 0) t) ∧
      (∀ k, 0 ≤ u 0 k) ∧ ∑ k, u 0 k = 1 ∧ (∀ k, |u 0 k - e₃ k| < η) ∧
      ∃ t, 0 ≤ t ∧ ∃ k, ε ≤ |u t k - e₃ k| := by
  have hx : ThreeStages.endemic.x = 2800 / 3200 := by
    norm_num [ThreeStages.endemic, ThreeStages.State.x]
  refine ⟨⟨fun k => ?_, ?_, ?_⟩, fun q hs hI hF => ?_, ?_⟩
  · fin_cases k <;> norm_num [e₃]
  · norm_num [e₃, Fin.sum_univ_succ]
  · funext k
    fin_cases k <;> norm_num [e₃, rhs₃]
  · have h1 : 152 * q 0 * q 1 - 133 * q 1 = 0 := congrFun hF 1
    have h2 : 133 * q 1 - q 2 = 0 := congrFun hF 2
    have h3 : q 2 - q 3 = 0 := congrFun hF 3
    have h4 : q 3 - q 4 = 0 := congrFun hF 4
    rw [Fin.sum_univ_five] at hs
    have h5 : 152 * q 0 - 133 = 0 := by
      have : (152 * q 0 - 133) * q 1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hI
    funext k
    fin_cases k
    · change q 0 = 2800 / 3200; linarith
    · change q 1 = 1 / 3200; linarith
    · change q 2 = 133 / 3200; linarith
    · change q 3 = 133 / 3200; linarith
    · change q 4 = 133 / 3200; linarith
  · have h := ThreeStages.not_stable
    simp only [StableIn, not_forall, not_exists, not_and, not_lt] at h
    obtain ⟨ε, hε, h⟩ := h
    refine ⟨ε, hε, fun η hη => ?_⟩
    obtain ⟨u, hu, h0, hd, t, ht, hfar⟩ := h (η / 4) (by linarith)
    refine ⟨fun t => ![(u t).x, (u t).1, (u t).2.1, (u t).2.2.1, (u t).2.2.2], fun t ht k => ?_,
      fun k => ?_, ?_, fun k => ?_, t, ht, ?_⟩
    · have d := hu t ht
      have d1 : HasDerivWithinAt (fun s => (u s).1) _ (Ici 0) t := d.fst
      have d2 : HasDerivWithinAt (fun s => (u s).2.1) _ (Ici 0) t := d.snd.fst
      have d3 : HasDerivWithinAt (fun s => (u s).2.2.1) _ (Ici 0) t := d.snd.snd.fst
      have d4 : HasDerivWithinAt (fun s => (u s).2.2.2) _ (Ici 0) t := d.snd.snd.snd
      fin_cases k
      · refine ((((d1.const_sub 1).sub d2).sub d3).sub d4).congr_deriv ?_
        change -(152 * (u t).x * (u t).1 - 133 * (u t).1) - (133 * (u t).1 - 1 * (u t).2.1)
          - (1 * (u t).2.1 - 1 * (u t).2.2.1) - (1 * (u t).2.2.1 - 1 * (u t).2.2.2)
          = (u t).2.2.2 - 152 * (u t).x * (u t).1
        ring
      · exact d1
      · refine d2.congr_deriv ?_
        change 133 * (u t).1 - 1 * (u t).2.1 = 133 * (u t).1 - (u t).2.1
        ring
      · refine d3.congr_deriv ?_
        change 1 * (u t).2.1 - 1 * (u t).2.2.1 = (u t).2.1 - (u t).2.2.1
        ring
      · refine d4.congr_deriv ?_
        change 1 * (u t).2.2.1 - 1 * (u t).2.2.2 = (u t).2.2.1 - (u t).2.2.2
        ring
    · obtain ⟨a0, a1, a2, a3, a4⟩ := h0
      fin_cases k <;> assumption
    · rw [Fin.sum_univ_five]
      change (1 - (u 0).1 - (u 0).2.1 - (u 0).2.2.1 - (u 0).2.2.2) + (u 0).1 + (u 0).2.1
        + (u 0).2.2.1 + (u 0).2.2.2 = 1
      ring
    · rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq] at hd
      obtain ⟨b1, hd⟩ := max_lt_iff.1 hd
      obtain ⟨b2, hd⟩ := max_lt_iff.1 hd
      obtain ⟨b3, b4⟩ := max_lt_iff.1 hd
      have b1 : |(u 0).1 - 1 / 3200| < η / 4 := b1
      have b2 : |(u 0).2.1 - 133 / 3200| < η / 4 := b2
      have b3 : |(u 0).2.2.1 - 133 / 3200| < η / 4 := b3
      have b4 : |(u 0).2.2.2 - 133 / 3200| < η / 4 := b4
      fin_cases k
      · change |1 - (u 0).1 - (u 0).2.1 - (u 0).2.2.1 - (u 0).2.2.2 - 2800 / 3200| < η
        rw [abs_lt] at *
        constructor <;> linarith
      · exact b1.trans (by linarith)
      · exact b2.trans (by linarith)
      · exact b3.trans (by linarith)
      · exact b4.trans (by linarith)
    · by_contra! hcon
      refine absurd hfar (not_le.2 ?_)
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      exact max_lt (hcon 1) (max_lt (hcon 2) (max_lt (hcon 3) (hcon 4)))

/-- `R0 = β/γ` im Gegenbeispiel ist derselbe Begriff wie im Hauptsatz: der Spektralradius der
1×1-Matrix mit dem Eintrag `152/133`, und der ist `8/7`. -/
theorem R0_drei : ThreeStages.example₃.R0
    = spectralRadius ℂ (Matrix.of fun _ _ : Fin 1 => ((152 / 133 : ℝ) : ℂ)) ∧
    ThreeStages.example₃.R0 = ENNReal.ofReal (8 / 7) := by
  have h7 : (152 / 133 : ℝ) = 8 / 7 := by norm_num
  refine ⟨?_, by rw [← h7]; rfl⟩
  have h : (Matrix.of fun _ _ : Fin 1 => ((152 / 133 : ℝ) : ℂ))
      = algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) ((152 / 133 : ℝ) : ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.algebraMap_matrix_apply]
  rw [h, spectralRadius_eq_of_unital, spectrum.scalar_eq]
  simp only [mem_singleton_iff, iSup_iSup_eq_left]
  change ENNReal.ofReal (152 / 133) = _
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

/-! ### Beispiele auf beiden Seiten der Schwelle -/

/-- Zwei Städte, alle Ansteckungsraten 1, erste Stufe Rate 1, zweite Stufe Rate 1/2. -/
noncomputable def zwei (g : ℝ) : Rates 2 := ⟨fun _ _ => 1, fun _ => g, fun _ => 1, fun _ => 1 / 2⟩

theorem zwei_ok {g : ℝ} (hg : 0 < g) : (zwei g).Ok :=
  ⟨fun _ _ => zero_le_one, fun _ _ => .single one_pos, fun _ => hg, fun _ => one_pos,
    fun _ => by norm_num [zwei]⟩

/-- `g = 2`: alle Eigenwerte sind höchstens 1, jede zulässige Lösung läuft zu „krankheitsfrei“. -/
theorem zwei_krit : ∀ u, Sol (zwei 2) u → Adm (u 0) → Gegen u frei := by
  refine ((zwei_stufen _ (zwei_ok two_pos)).2.1 fun l ⟨w, hw, h⟩ => ?_).2.2
  have h0 := h 0
  have h1 := h 1
  simp only [zwei, Fin.sum_univ_two] at h0 h1
  push_cast at h0 h1
  have h2 : l * (w 0 - w 1) = 0 := by linear_combination h1 - h0
  rcases mul_eq_zero.1 h2 with h3 | h3
  · simp [h3]
  · have h4 : w 0 = w 1 := sub_eq_zero.1 h3
    have h5 : w 1 ≠ 0 := fun h5 => hw (by
      funext i
      fin_cases i
      · exact h4.trans h5
      · exact h5)
    have h6 : (l - 1) * w 1 = 0 := by rw [h4] at h1; linear_combination -h1
    have h7 : l = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right h5)
    simp [h7]

/-- `g = 1`: 2 ist Eigenwert, und jede Lösung mit Infektion läuft gegen das von Hand berechnete
Gleichgewicht `x = 1/2`, `y = 1/8`, `z₁ = 1/8`, `z₂ = 1/4`. -/
theorem zwei_ueber : ∀ u, Sol (zwei 1) u → Adm (u 0) → Inf (u 0) →
    Gegen u ![fun _ => 1 / 2, fun _ => 1 / 8, fun _ => 1 / 8, fun _ => 1 / 4] := by
  obtain ⟨-, -, e, -, -, -, h, -, hc⟩ := (zwei_stufen _ (zwei_ok one_pos)).2.2
    ⟨2, ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), fun i => by
      norm_num [zwei, Fin.sum_univ_two]⟩, by norm_num⟩
  have h1 := h ![fun _ => 1 / 2, fun _ => 1 / 8, fun _ => 1 / 8, fun _ => 1 / 4]
    ⟨fun k i => by fin_cases k <;> norm_num, fun i => by
      change (1 / 2 : ℝ) + 1 / 8 + 1 / 8 + 1 / 4 = 1; norm_num⟩
    ⟨0, by change (1 / 8 : ℝ) ≠ 0; norm_num⟩ (by
      funext k i
      fin_cases k <;> norm_num [rhs, zwei, Fin.sum_univ_two])
  rw [h1]
  exact hc

/-- Die Beispiele des Pull Requests. -/
example : Examples.ringTwo.Valid ∧ 1 < Examples.ringTwo.R0 ∧ Examples.ringTwoCritical.Valid ∧
    Examples.ringTwoCritical.R0 = 1 :=
  ⟨Examples.ringTwo_valid, Examples.ringTwo_R0, Examples.ringTwoCritical_valid,
    Examples.ringTwoCritical_R0⟩

/-- Eine Stadt: „irreduzibel“ heißt genau `W₁₁ > 0`. -/
example (w : ℝ) : (Matrix.of fun _ _ : Fin 1 => w).IsIrreducible ↔ 0 < w := by
  constructor
  · intro h
    obtain ⟨k, hk, h1⟩ := (Matrix.isIrreducible_iff_exists_pow_pos h.nonneg).1 h 0 0
    by_contra hw
    have h0 : w = 0 := le_antisymm (not_lt.1 hw) (h.nonneg 0 0)
    have : (Matrix.of fun _ _ : Fin 1 => w) = 0 := by ext; exact h0
    rw [this, zero_pow hk.ne'] at h1
    exact lt_irrefl _ h1
  · intro hw
    refine (Matrix.isIrreducible_iff_exists_pow_pos fun _ _ => hw.le).2
      fun i j => ⟨1, one_pos, ?_⟩
    have h : ((Matrix.of fun _ _ : Fin 1 => w) ^ 1) i j = w := by rw [pow_one]; rfl
    exact h.symm ▸ hw

end PR62

#print axioms PR62.zwei_stufen
#print axioms PR62.funktion_V
#print axioms PR62.drei_stufen
#print axioms PR62.R0_drei
#print axioms PR62.zwei_krit
#print axioms PR62.zwei_ueber
#print axioms SIRS.ImmuneStages.thresholdTheorem
#print axioms SIRS.ImmuneStages.exists_lyapunov_function
#print axioms SIRS.ImmuneStages.ThreeStages.not_stable
#print axioms SIRS.ImmuneStages.ThreeStages.eq_endemic
#print axioms SIRS.ImmuneStages.ThreeStages.endemic_equilibrium
#print axioms SIRS.ImmuneStages.ThreeStages.not_thresholdLaw
#print axioms SIRS.ImmuneStages.Examples.ringTwo_stable
#print axioms SIRS.ImmuneStages.Examples.ringTwoCritical_extinction
