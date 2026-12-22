import SIRS.TwoCity.CoupledExamples
set_option autoImplicit false
open Set SIRS
namespace Pr010

/-!
# Check of pull request 10: both theorems restated with real numbers only

Written by the checker from `stufe1/gekoppelt/SATZ.md`, sections 1 to 3. `Claim` contains the derivative
of the explicit `V` along solutions of the model and the strict minimum. `satz1` and `satz2` derive it
from the theorems of the pull request; `condB_iff` shows that the twelve numbers of condition B are
equivalent to `CondB`. Not part of the Lean project. Run from `lean/`:
`lake env lean ../pruefungen/code/pr010_plain.lean`
-/

/-! ## Leading minors of a symmetric 4x4 matrix -/
theorem syl2 {a b d x y : ℝ} (h1 : 0 < a) (h2 : 0 < a*d-b^2) (h : ¬(x=0∧y=0)) :
    0 < a*x^2+2*b*x*y+d*y^2 := by
  have e : a*(a*x^2+2*b*x*y+d*y^2) = (a*x+b*y)^2+(a*d-b^2)*y^2 := by ring
  refine pos_of_mul_pos_right (a := a) ?_ h1.le
  rw [e]
  by_cases hy : y = 0
  · subst hy; have : x ≠ 0 := fun hx => h ⟨hx, rfl⟩
    have : 0 < (a*x)^2 := by positivity
    simpa using this
  · positivity

theorem syl3 {a b c d e f x y z : ℝ} (h1 : 0 < a) (h2 : 0 < a*d-b^2)
    (h3 : 0 < a*(d*f-e^2)-b*(b*f-e*c)+c*(b*e-d*c)) (h : ¬(x=0∧y=0∧z=0)) :
    0 < a*x^2+d*y^2+f*z^2+2*b*x*y+2*c*x*z+2*e*y*z := by
  have id : a*(a*x^2+d*y^2+f*z^2+2*b*x*y+2*c*x*z+2*e*y*z) = (a*x+b*y+c*z)^2 +
    ((a*d-b^2)*y^2+2*(a*e-b*c)*y*z+(a*f-c^2)*z^2) := by ring
  refine pos_of_mul_pos_right (a := a) ?_ h1.le
  rw [id]
  by_cases hh : y=0∧z=0
  · obtain ⟨rfl,rfl⟩ := hh
    have : x ≠ 0 := fun hx => h ⟨hx, rfl, rfl⟩
    have : 0 < (a*x)^2 := by positivity
    simpa using this
  · have := syl2 (x := y) (y := z) (a := a*d-b^2) (b := a*e-b*c) (d := a*f-c^2) h2
      (by have := mul_pos h1 h3; linarith) hh
    positivity

/-- Leading minors 1 to 4 of the symmetric matrix [[a,b,c,p],[b,d,e,q],[c,e,f,r],[p,q,r,s]] -/
def M1 (a : ℝ) := a
def M2 (a b d : ℝ) := a*d-b^2
def M3 (a b c d e f : ℝ) := Matrix.det !![a,b,c;b,d,e;c,e,f]
def M4 (a b c p d e q f r s : ℝ) := Matrix.det !![a,b,c,p;b,d,e,q;c,e,f,r;p,q,r,s]

theorem M3e (a b c d e f : ℝ) : M3 a b c d e f = a*(d*f-e^2)-b*(b*f-e*c)+c*(b*e-d*c) := by
  unfold M3; rw [Matrix.det_fin_three]; simp; ring

theorem M4e (a b c p d e q f r s : ℝ) : M4 a b c p d e q f r s =
   a*M3 d e q f r s - b*Matrix.det !![b,e,q;c,f,r;p,r,s] + c*Matrix.det !![b,d,q;c,e,r;p,q,s]
    - p*Matrix.det !![b,d,e;c,e,f;p,q,r] := by
  unfold M4 M3
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem syl4 {a b c p d e q f r s x y z t : ℝ} (h1 : 0 < M1 a) (h2 : 0 < M2 a b d)
    (h3 : 0 < M3 a b c d e f) (h4 : 0 < M4 a b c p d e q f r s) (h : ¬(x=0∧y=0∧z=0∧t=0)) :
    0 < a*x^2+d*y^2+f*z^2+s*t^2+2*b*x*y+2*c*x*z+2*p*x*t+2*e*y*z+2*q*y*t+2*r*z*t := by
  unfold M1 at h1; unfold M2 at h2
  rw [M4e, M3e] at h4; rw [M3e] at h3
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val] at h4
  have id : a*(a*x^2+d*y^2+f*z^2+s*t^2+2*b*x*y+2*c*x*z+2*p*x*t+2*e*y*z+2*q*y*t+2*r*z*t) =
    (a*x+b*y+c*z+p*t)^2 + ((a*d-b^2)*y^2+(a*f-c^2)*z^2+(a*s-p^2)*t^2+2*(a*e-b*c)*y*z
      +2*(a*q-b*p)*y*t+2*(a*r-c*p)*z*t) := by ring
  refine pos_of_mul_pos_right (a := a) ?_ h1.le
  rw [id]
  by_cases hh : y=0∧z=0∧t=0
  · obtain ⟨rfl,rfl,rfl⟩ := hh
    have : x ≠ 0 := fun hx => h ⟨hx, rfl, rfl, rfl⟩
    have : 0 < (a*x)^2 := by positivity
    simpa using this
  · have := syl3 (x := y) (y := z) (z := t) (a := a*d-b^2) (b := a*e-b*c) (c := a*q-b*p)
      (d := a*f-c^2) (e := a*r-c*p) (f := a*s-p^2) h2
      (by have := mul_pos h1 h3; linarith) (by have := mul_pos (mul_pos h1 h1) h4; linarith) hh
    positivity

/-- Conversely, a positive definite form has four positive leading minors. -/
theorem syl4_rev {a b c p d e q f r s : ℝ} (H : ∀ x y z t : ℝ, ¬(x=0∧y=0∧z=0∧t=0) →
    0 < a*x^2+d*y^2+f*z^2+s*t^2+2*b*x*y+2*c*x*z+2*p*x*t+2*e*y*z+2*q*y*t+2*r*z*t) :
    0 < M1 a ∧ 0 < M2 a b d ∧ 0 < M3 a b c d e f ∧ 0 < M4 a b c p d e q f r s := by
  have h1 : 0 < a := by simpa using H 1 0 0 0 (by simp)
  have h2 : 0 < a*d-b^2 := by
    have := H (-b) a 0 0 (by simp [h1.ne'])
    have : 0 < a*(a*d-b^2) := by linarith
    exact pos_of_mul_pos_right this h1.le
  have h3 : 0 < M3 a b c d e f := by
    rw [M3e]
    have := H (b*e-c*d) (b*c-a*e) (a*d-b^2) 0 (by simp [h2.ne'])
    have : 0 < (a*d-b^2)*(a*(d*f-e^2)-b*(b*f-e*c)+c*(b*e-d*c)) := by linarith
    exact pos_of_mul_pos_right this h2.le
  refine ⟨h1, h2, h3, ?_⟩
  have h3' := h3
  rw [M3e] at h3'
  -- cofactors of the last row
  have := H (-(b*(e*r-f*q)-c*(d*r-e*q)+p*(d*f-e^2))) (a*(e*r-f*q)-c*(b*r-c*q)+p*(b*f-e*c))
     (-(a*(d*r-e*q)-b*(b*r-c*q)+p*(b*e-d*c))) (a*(d*f-e^2)-b*(b*f-e*c)+c*(b*e-d*c)) (by simp [h3'.ne'])
  have h5 : 0 < (a*(d*f-e^2)-b*(b*f-e*c)+c*(b*e-d*c)) * M4 a b c p d e q f r s := by
    rw [M4e, M3e]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
    linarith
  exact pos_of_mul_pos_right h5 h3'.le

/-! ## The plain text, with real numbers only -/
/-- The data of section 1: rates and an endemic equilibrium. -/
structure Data where
  (W11 W12 W21 W22 g1 g2 d1 d2 : ℝ)
  (x1 x2 y1 y2 z1 z2 : ℝ)   -- the equilibrium
  h11 : 0 ≤ W11
  h12 : 0 < W12
  h21 : 0 < W21
  h22 : 0 ≤ W22
  hg1 : 0 < g1
  hg2 : 0 < g2
  hd1 : 0 < d1
  hd2 : 0 < d2
  s1 : x1 + y1 + z1 = 1
  s2 : x2 + y2 + z2 = 1
  nn : 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ z1 ∧ 0 ≤ z2
  ne : y1 ≠ 0 ∨ y2 ≠ 0
  e1 : x1*(W11*y1+W12*y2) - g1*y1 = 0
  e2 : x2*(W21*y1+W22*y2) - g2*y2 = 0
  f1 : g1*y1 - d1*z1 = 0
  f2 : g2*y2 - d2*z2 = 0
namespace Data
noncomputable section
variable (D : Data)
def N := D.x2*D.W21*D.y1^2 + D.x1*D.W12*D.y2^2
def p1 := D.x2*D.W21*D.y1/D.N
def p2 := D.x1*D.W12*D.y2/D.N
def I1 := D.W11*D.y1+D.W12*D.y2
def I2 := D.W21*D.y1+D.W22*D.y2
def b11 := D.W11/D.p1
def b12 := D.W12/D.p2
def b21 := D.W21/D.p1
def b22 := D.W22/D.p2
def m1 := D.b11-D.b12
def m2 := D.b21-D.b22
def P1 := D.p1*D.x1
def P2 := D.p2*D.x2
def k1 := D.d1*(D.g1+D.d1)/D.g1
def k2 := D.d2*(D.g2+D.d2)/D.g2
def th := D.p1*D.y1
/-- `V` of section 1 with `x_i = 1 - y_i - z_i`. -/
def V (mu1 mu2 y1 y2 z1 z2 : ℝ) : ℝ :=
  (1-mu1)*D.p1/(2*D.x1)*(((1-y1-z1)-D.x1)^2+D.d1/D.g1*(z1-D.z1)^2)
  + (1-mu2)*D.p2/(2*D.x2)*(((1-y2-z2)-D.x2)^2+D.d2/D.g2*(z2-D.z2)^2)
  + (D.p1*y1+D.p2*y2) - 1 - Real.log (D.p1*y1+D.p2*y2)
/-- A solution of the model for `t ≥ 0`. -/
def IsSol (y1 y2 z1 z2 : ℝ → ℝ) : Prop := ∀ t, 0 ≤ t →
  HasDerivWithinAt y1 ((1-y1 t-z1 t)*(D.W11*y1 t+D.W12*y2 t)-D.g1*y1 t) (Ici 0) t ∧
  HasDerivWithinAt y2 ((1-y2 t-z2 t)*(D.W21*y1 t+D.W22*y2 t)-D.g2*y2 t) (Ici 0) t ∧
  HasDerivWithinAt z1 (D.g1*y1 t-D.d1*z1 t) (Ici 0) t ∧
  HasDerivWithinAt z2 (D.g2*y2 t-D.d2*z2 t) (Ici 0) t
/-- `V` has a negative derivative along every solution at every state with `y ≥ 0`, `y ≠ 0`
except the equilibrium, where `V` has a strict minimum with value `0`. -/
def Claim (mu1 mu2 : ℝ) : Prop :=
  (∀ y1 y2 z1 z2 : ℝ → ℝ, D.IsSol y1 y2 z1 z2 → ∀ t, 0 ≤ t →
    0 ≤ y1 t → 0 ≤ y2 t → (y1 t ≠ 0 ∨ y2 t ≠ 0) →
    ¬(y1 t = D.y1 ∧ y2 t = D.y2 ∧ z1 t = D.z1 ∧ z2 t = D.z2) →
    ∃ v < 0, HasDerivWithinAt (fun s => D.V mu1 mu2 (y1 s) (y2 s) (z1 s) (z2 s)) v (Ici 0) t) ∧
  D.V mu1 mu2 D.y1 D.y2 D.z1 D.z2 = 0 ∧
  (∀ y1 y2 z1 z2 : ℝ, 0 ≤ y1 → 0 ≤ y2 → (y1 ≠ 0 ∨ y2 ≠ 0) →
    ¬(y1 = D.y1 ∧ y2 = D.y2 ∧ z1 = D.z1 ∧ z2 = D.z2) → 0 < D.V mu1 mu2 y1 y2 z1 z2)

/-! Translation into the objects of the pull request -/
def P : Params (Fin 2) := ⟨!![D.W11,D.W12;D.W21,D.W22], ![D.g1,D.g2], ![D.d1,D.d2]⟩
def E : State (Fin 2) := (![D.y1,D.y2], ![D.z1,D.z2])

theorem valid : D.P.Valid where
  irreducible := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [P, D.h11, D.h12.le, D.h21.le, D.h22]
    · intro i j
      let _ := Matrix.toQuiver D.P.W
      have a01 : (0 : Fin 2) ⟶ 1 := ⟨by simpa [P] using D.h12⟩
      have a10 : (1 : Fin 2) ⟶ 0 := ⟨by simpa [P] using D.h21⟩
      fin_cases i <;> fin_cases j
      · exact ⟨a01.toPath.cons a10, by simp⟩
      · exact ⟨a01.toPath, by simp⟩
      · exact ⟨a10.toPath, by simp⟩
      · exact ⟨a10.toPath.cons a01, by simp⟩
  γ_pos i := by fin_cases i <;> simp [P, D.hg1, D.hg2]
  δ_pos i := by fin_cases i <;> simp [P, D.hd1, D.hd2]

theorem x1e : 1 - D.y1 - D.z1 = D.x1 := by linarith [D.s1]
theorem x2e : 1 - D.y2 - D.z2 = D.x2 := by linarith [D.s2]

theorem endemic : D.P.IsEndemic D.E where
  admissible := by
    obtain ⟨a,b,c,d,e,f⟩ := D.nn
    constructor <;> intro i <;> fin_cases i <;> simp [E, State.x, State.y, State.z, x1e, x2e] <;> assumption
  y_ne_zero h := by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [E, State.y] at h0 h1
    exact D.ne.elim (· h0) (· h1)
  stationary := by
    have := D.e1; have := D.e2; have := D.f1; have := D.f2
    ext i <;> fin_cases i <;>
      simp [Params.field, Params.dy, Params.dz, P, E, State.x, State.y, State.z, Fin.sum_univ_two, x1e, x2e] <;> linarith

theorem N' : TwoCity.N D.P D.E = D.N := by simp [TwoCity.N, N, P, E, State.x, State.y, State.z, x1e, x2e]
theorem ex1' : D.E.x 0 = D.x1 := by simp [E, State.x, State.y, State.z, x1e]
theorem ex2' : D.E.x 1 = D.x2 := by simp [E, State.x, State.y, State.z, x2e]
theorem p1' : TwoCity.p D.P D.E 0 = D.p1 := by simp only [TwoCity.p, N', ex1', ex2']; simp [p1, P, E, State.y]
theorem p2' : TwoCity.p D.P D.E 1 = D.p2 := by simp only [TwoCity.p, N', ex1', ex2']; simp [p2, P, E, State.y]
theorem I1' : TwoCity.I D.P D.E 0 = D.I1 := by simp [TwoCity.I, I1, P, E, State.y]
theorem I2' : TwoCity.I D.P D.E 1 = D.I2 := by simp [TwoCity.I, I2, P, E, State.y]
theorem b11' : TwoCity.b D.P D.E 0 0 = D.b11 := by simp only [TwoCity.b, p1']; simp [b11, P]
theorem b12' : TwoCity.b D.P D.E 0 1 = D.b12 := by simp only [TwoCity.b, p2']; simp [b12, P]
theorem b21' : TwoCity.b D.P D.E 1 0 = D.b21 := by simp only [TwoCity.b, p1']; simp [b21, P]
theorem b22' : TwoCity.b D.P D.E 1 1 = D.b22 := by simp only [TwoCity.b, p2']; simp [b22, P]
theorem m1' : TwoCity.m D.P D.E 0 = D.m1 := by simp only [TwoCity.m, b11', b12', m1]
theorem m2' : TwoCity.m D.P D.E 1 = D.m2 := by simp only [TwoCity.m, b21', b22', m2]
theorem P1' : TwoCity.Px D.P D.E 0 = D.P1 := by simp only [TwoCity.Px, p1', ex1', P1]
theorem P2' : TwoCity.Px D.P D.E 1 = D.P2 := by simp only [TwoCity.Px, p2', ex2', P2]
theorem k1' : TwoCity.k D.P 0 = D.k1 := by simp [TwoCity.k, k1, P]
theorem k2' : TwoCity.k D.P 1 = D.k2 := by simp [TwoCity.k, k2, P]
theorem th' : TwoCity.θ D.P D.E = D.th := by simp only [TwoCity.θ, p1', th]; simp [E, State.y]

theorem V_eq (mu : Fin 2 → ℝ) (s : State (Fin 2)) :
    coupledV (TwoCity.weights D.P D.E mu) D.E s = D.V (mu 0) (mu 1) (s.y 0) (s.y 1) (s.z 0) (s.z 1) := by
  have h1 : (TwoCity.weights D.P D.E mu).h D.E = 1 := TwoCity.h_eq_one D.valid D.endemic
  have h2 : (TwoCity.weights D.P D.E mu).h s = D.p1 * s.y 0 + D.p2 * s.y 1 := by
    simp only [CoupledWeights.h, TwoCity.weights, Fin.sum_univ_two, p1', p2']
  unfold coupledV
  rw [h1, h2]
  simp only [Fin.sum_univ_two, V, TwoCity.weights, ex1', ex2', p1', p2', div_one, one_mul]
  have g1 : D.P.γ 0 = D.g1 := rfl
  have g2 : D.P.γ 1 = D.g2 := rfl
  have d1 : D.P.δ 0 = D.d1 := rfl
  have d2 : D.P.δ 1 = D.d2 := rfl
  have q1 : D.E.z 0 = D.z1 := rfl
  have q2 : D.E.z 1 = D.z2 := rfl
  rw [g1, g2, d1, d2, q1, q2]
  simp only [State.x]
  ring

theorem claim (mu : Fin 2 → ℝ) (hmu : ∀ i, mu i < 1)
    (H : CoupledStrictlyDecreasing D.P (TwoCity.weights D.P D.E mu) D.E) :
    D.Claim (mu 0) (mu 1) := by
  have he : 0 < (TwoCity.weights D.P D.E mu).h D.E := by
    rw [TwoCity.h_eq_one D.valid D.endemic]; exact one_pos
  have hp := TwoCity.p_pos D.valid D.endemic
  have hyne : ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) → (State.y ((![a,b],![c,d]) : State (Fin 2))) ≠ 0 := by
    intro a b c d h hz
    have h0 := congrFun hz 0; have h1 := congrFun hz 1
    simp [State.y] at h0 h1
    exact h.elim (· h0) (· h1)
  have hnn : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → ∀ i, 0 ≤ (State.y ((![a,b],![c,d]) : State (Fin 2))) i := by
    intro a b c d ha hb i; fin_cases i <;> simpa [State.y]
  have hneq : ∀ a b c d : ℝ, ¬(a = D.y1 ∧ b = D.y2 ∧ c = D.z1 ∧ d = D.z2) →
      ((![a,b],![c,d]) : State (Fin 2)) ≠ D.E := by
    intro a b c d h hz
    have h1 := congrArg Prod.fst hz; have h2 := congrArg Prod.snd hz
    have := congrFun h1 0; have := congrFun h1 1; have := congrFun h2 0; have := congrFun h2 1
    simp [E] at *
    tauto
  refine ⟨?_, ?_, ?_⟩
  · intro y1 y2 z1 z2 hL t ht h1 h2 hn hE
    let u : ℝ → State (Fin 2) := fun s => (![y1 s, y2 s], ![z1 s, z2 s])
    have hu : D.P.IsSolution u := by
      intro s hs
      obtain ⟨a,b,c,d⟩ := hL s hs
      refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i => ?_) (hasDerivWithinAt_pi.2 fun i => ?_)
      · fin_cases i
        · simpa [u, Params.field, Params.dy, P, State.x, State.y, State.z, Fin.sum_univ_two] using a
        · simpa [u, Params.field, Params.dy, P, State.x, State.y, State.z, Fin.sum_univ_two] using b
      · fin_cases i
        · simpa [u, Params.field, Params.dz, P, State.x, State.y, State.z] using c
        · simpa [u, Params.field, Params.dz, P, State.x, State.y, State.z] using d
    have hpos := CoupledWeights.h_pos (w := TwoCity.weights D.P D.E mu) hp (hnn _ _ (z1 t) (z2 t) h1 h2) (hyne _ _ _ _ hn)
    have hd := hasDerivWithinAt_coupledV hu he ht hpos
    refine ⟨_, H (u t) (hnn _ _ _ _ h1 h2) (hyne _ _ _ _ hn) (hneq _ _ _ _ hE), ?_⟩
    have hf : (fun τ => coupledV (TwoCity.weights D.P D.E mu) D.E (u τ)) =
        fun s => D.V (mu 0) (mu 1) (y1 s) (y2 s) (z1 s) (z2 s) := funext fun s => D.V_eq mu (u s)
    exact hf ▸ hd
  · have := coupledV_self (TwoCity.weights D.P D.E mu) he
    rw [V_eq] at this
    simpa [E, State.y, State.z] using this
  · intro a b c d h1 h2 hn hE
    have := coupledV_pos (TwoCity.weights_pos D.valid D.endemic hmu) he
      (CoupledWeights.h_pos hp (hnn a b c d h1 h2) (hyne _ _ _ _ hn)) (hneq _ _ _ _ hE)
    rw [V_eq] at this
    simpa [State.y, State.z] using this

/-- kappa = min {I_i/2, k_i/(4 P_i)} -/
def kappa := min (min (D.I1/2) (D.I2/2)) (min (D.k1/(4*D.P1)) (D.k2/(4*D.P2)))

/-- **Satz 1**, literally. -/
theorem satz1 (a1 : 18*|D.m1| < D.kappa) (a2 : 18*|D.m2| < D.kappa)
    (c111 : 24*|D.m1| * D.P1 < D.b11) (c112 : 24*|D.m2| * D.P1 < D.b11)
    (c121 : 24*|D.m1| * D.P1 < D.b12) (c122 : 24*|D.m2| * D.P1 < D.b12)
    (c211 : 24*|D.m1| * D.P2 < D.b21) (c212 : 24*|D.m2| * D.P2 < D.b21)
    (c221 : 24*|D.m1| * D.P2 < D.b22) (c222 : 24*|D.m2| * D.P2 < D.b22) :
    D.Claim (D.kappa/D.I1) (D.kappa/D.I2) := by
  have hk : TwoCity.κ D.P D.E = D.kappa := by
    simp only [TwoCity.κ, kappa, I1', I2', k1', k2', P1', P2']
  have hB : TwoCity.CondB0 D.P D.E := by
    constructor
    · intro l; rw [hk]; fin_cases l
      · simpa only [Fin.zero_eta, m1'] using a1
      · simpa only [Fin.mk_one, m2'] using a2
    · intro i j l
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp only [Fin.zero_eta, Fin.mk_one, m1', m2', P1', P2', b11', b12', b21', b22'] <;> assumption
  have hmu : ∀ i, TwoCity.κ D.P D.E / TwoCity.I D.P D.E i < 1 := fun i => by
    linarith [(TwoCity.κ_div_I_le D.valid D.endemic i).2]
  have := D.claim _ hmu (TwoCity.strictlyDecreasing_of_condB0 D.valid D.endemic hB)
  simpa only [hk, I1', I2'] using this

variable (mu1 mu2 eta : ℝ)
def A1 := (1-mu1)/D.P1
def A2 := (1-mu2)/D.P2
def K1 := D.A1 mu1*D.k1
def K2 := D.A2 mu2*D.k2
/-! Matrix of `F_j` in `(a1, a2, ζ1, ζ2)`, expanded by hand from section 3; `B1, B2 = b_1j, b_2j`. -/
def u1 (B1 : ℝ) := B1-(1-mu1)*D.I1
def u2 (B2 : ℝ) := B2-(1-mu2)*D.I2
def t1 := (1-mu1)*D.m1
def t2 := (1-mu2)*D.m2
def e11 (B1 : ℝ) := eta*D.A1 mu1*B1 + D.u1 mu1 B1 + D.t1 mu1*(D.th-1)
def e22 (B2 : ℝ) := eta*D.A2 mu2*B2 + D.u2 mu2 B2 + D.t2 mu2*D.th
def e12 (B1 B2 : ℝ) := (D.u1 mu1 B1 + D.t1 mu1*D.th + D.u2 mu2 B2 + D.t2 mu2*(D.th-1))/2
def e13 (B1 : ℝ) := (D.u1 mu1 B1 + D.t1 mu1*(D.th-1))/2
def e14 (B1 : ℝ) := (D.u1 mu1 B1 + D.t1 mu1*D.th)/2
def e23 (B2 : ℝ) := (D.u2 mu2 B2 + D.t2 mu2*(D.th-1))/2
def e24 (B2 : ℝ) := (D.u2 mu2 B2 + D.t2 mu2*D.th)/2
/-- (B1) for one `j`: four leading minors. -/
def B1cond (B1 B2 : ℝ) : Prop :=
  0 < M1 (D.e11 mu1 eta B1) ∧
  0 < M2 (D.e11 mu1 eta B1) (D.e12 mu1 mu2 B1 B2) (D.e22 mu2 eta B2) ∧
  0 < M3 (D.e11 mu1 eta B1) (D.e12 mu1 mu2 B1 B2) (D.e13 mu1 B1) (D.e22 mu2 eta B2) (D.e23 mu2 B2) (D.K1 mu1) ∧
  0 < M4 (D.e11 mu1 eta B1) (D.e12 mu1 mu2 B1 B2) (D.e13 mu1 B1) (D.e14 mu1 B1)
      (D.e22 mu2 eta B2) (D.e23 mu2 B2) (D.e24 mu2 B2) (D.K1 mu1) 0 (D.K2 mu2)
/-- (B2) for one `j` (`B1, B2 = b_1j, b_2j`) and one `l` (`C1, C2 = b_1l, b_2l`, `w = w_l`). -/
def B2cond (B1 B2 C1 C2 w : ℝ) : Prop :=
  let sg := eta/(1-eta)
  let c := max 0 ((1-mu2)*D.m2-(1-mu1)*D.m1)
  let L1 := B1-(1-mu1)*D.I1+sg*(1-mu1)*(C1-D.I1)
  let L2 := B2-(1-mu2)*D.I2+sg*(1-mu2)*(C2-D.I2)
  let r1 := D.th-sg*w
  let r2 := 1-D.th+sg*w
  (L1*r1-L1^2/(4*D.K1 mu1)) + (L2*r2-L2^2/(4*D.K2 mu2)) > c*sg^2*w^2

theorem F_eq (mu1 mu2 eta : ℝ) (j : Fin 2) (a c : Fin 2 → ℝ) (B1 B2 : ℝ)
    (h1 : TwoCity.b D.P D.E 0 j = B1) (h2 : TwoCity.b D.P D.E 1 j = B2) :
    TwoCity.F D.P D.E ![mu1,mu2] eta j a c =
      D.e11 mu1 eta B1*(a 0)^2 + D.e22 mu2 eta B2*(a 1)^2 + D.K1 mu1*(c 0)^2 + D.K2 mu2*(c 1)^2
      + 2*D.e12 mu1 mu2 B1 B2*a 0*a 1 + 2*D.e13 mu1 B1*a 0*c 0 + 2*D.e14 mu1 B1*a 0*c 1
      + 2*D.e23 mu2 B2*a 1*c 0 + 2*D.e24 mu2 B2*a 1*c 1 + 2*0*c 0*c 1 := by
  simp only [TwoCity.F, TwoCity.A, TwoCity.K, Fin.sum_univ_two, h1, h2, P1', P2', k1', k2', I1', I2',
    m1', m2', th', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  unfold e11 e22 e12 e13 e14 e23 e24 K1 K2 A1 A2 u1 u2 t1 t2
  ring

theorem form_iff (mu1 mu2 eta : ℝ) (j : Fin 2) (B1 B2 : ℝ)
    (h1 : TwoCity.b D.P D.E 0 j = B1) (h2 : TwoCity.b D.P D.E 1 j = B2) :
    (∀ a c : Fin 2 → ℝ, ¬(a = 0 ∧ c = 0) → 0 < TwoCity.F D.P D.E ![mu1,mu2] eta j a c)
      ↔ D.B1cond mu1 mu2 eta B1 B2 := by
  constructor
  · intro H
    refine syl4_rev fun x y z t h => ?_
    have := H ![x,y] ![z,t] (fun hh => h ⟨by simpa using congrFun hh.1 0, by simpa using congrFun hh.1 1,
      by simpa using congrFun hh.2 0, by simpa using congrFun hh.2 1⟩)
    rw [D.F_eq mu1 mu2 eta j _ _ B1 B2 h1 h2] at this
    simpa using this
  · rintro ⟨a1,a2,a3,a4⟩ a c h
    rw [D.F_eq mu1 mu2 eta j _ _ B1 B2 h1 h2]
    refine syl4 a1 a2 a3 a4 fun hh => h ⟨?_, ?_⟩
    · ext i; fin_cases i; exacts [hh.1, hh.2.1]
    · ext i; fin_cases i; exacts [hh.2.2.1, hh.2.2.2]

/-- Condition B, literally (twelve numbers), is equivalent to `CondB`. -/
theorem condB_iff (mu1 mu2 eta : ℝ) :
    TwoCity.CondB D.P D.E ![mu1,mu2] eta ↔
    (mu1 < 1 ∧ mu2 < 1 ∧ 0 < eta ∧ eta < 1) ∧
    (D.B1cond mu1 mu2 eta D.b11 D.b21 ∧ D.B1cond mu1 mu2 eta D.b12 D.b22) ∧
    (D.B2cond mu1 mu2 eta D.b11 D.b21 D.b11 D.b21 (1-D.th) ∧
     D.B2cond mu1 mu2 eta D.b11 D.b21 D.b12 D.b22 (-D.th) ∧
     D.B2cond mu1 mu2 eta D.b12 D.b22 D.b11 D.b21 (1-D.th) ∧
     D.B2cond mu1 mu2 eta D.b12 D.b22 D.b12 D.b22 (-D.th)) := by
  have F0 := D.form_iff mu1 mu2 eta 0 _ _ D.b11' D.b21'
  have F1 := D.form_iff mu1 mu2 eta 1 _ _ D.b12' D.b22'
  have C : ∀ (j l : Fin 2) (B1 B2 C1 C2 ω : ℝ), TwoCity.b D.P D.E 0 j = B1 → TwoCity.b D.P D.E 1 j = B2 →
      TwoCity.b D.P D.E 0 l = C1 → TwoCity.b D.P D.E 1 l = C2 → TwoCity.w D.P D.E l = ω → ((max 0 ((1 - ![mu1,mu2] 1) * TwoCity.m D.P D.E 1 - (1 - ![mu1,mu2] 0) * TwoCity.m D.P D.E 0) *
      (eta / (1 - eta) * TwoCity.w D.P D.E l) ^ 2 <
      ∑ i, (TwoCity.L D.P D.E ![mu1,mu2] eta j l i * TwoCity.r D.P D.E eta l i
        - TwoCity.L D.P D.E ![mu1,mu2] eta j l i ^ 2 / (4 * TwoCity.K D.P D.E ![mu1,mu2] i))) ↔
      D.B2cond mu1 mu2 eta B1 B2 C1 C2 ω) := by
    intro j l B1 B2 C1 C2 ω h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    simp only [B2cond, TwoCity.L, TwoCity.r, TwoCity.K, TwoCity.A, Fin.sum_univ_two, P1', P2', k1', k2', I1', I2',
      m1', m2', th', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, K1, K2, A1, A2, gt_iff_lt, mul_pow, mul_assoc]
  have w0 : TwoCity.w D.P D.E 0 = 1-D.th := by simp [TwoCity.w, th']
  have w1 : TwoCity.w D.P D.E 1 = -D.th := by simp [TwoCity.w, th']
  have C00 := C 0 0 _ _ _ _ _ D.b11' D.b21' D.b11' D.b21' w0
  have C01 := C 0 1 _ _ _ _ _ D.b11' D.b21' D.b12' D.b22' w1
  have C10 := C 1 0 _ _ _ _ _ D.b12' D.b22' D.b11' D.b21' w0
  have C11 := C 1 1 _ _ _ _ _ D.b12' D.b22' D.b12' D.b22' w1
  constructor
  · intro h
    exact ⟨⟨by simpa using h.μ_lt 0, by simpa using h.μ_lt 1, h.η_pos, h.η_lt⟩,
      ⟨F0.1 (h.form_pos 0), F1.1 (h.form_pos 1)⟩,
      C00.1 (h.corner 0 0), C01.1 (h.corner 0 1), C10.1 (h.corner 1 0), C11.1 (h.corner 1 1)⟩
  · rintro ⟨⟨a,b,c,d⟩,⟨f0,f1⟩,g0,g1,g2,g3⟩
    refine ⟨fun i => by fin_cases i <;> simpa, c, d, fun j => ?_, fun j l => ?_⟩
    · fin_cases j
      exacts [F0.2 f0, F1.2 f1]
    · fin_cases j <;> fin_cases l
      exacts [C00.2 g0, C01.2 g1, C10.2 g2, C11.2 g3]

/-- **Satz 2**, literally, with minors. -/
theorem satz2 (hmu : mu1 < 1 ∧ mu2 < 1 ∧ 0 < eta ∧ eta < 1)
    (hB1 : D.B1cond mu1 mu2 eta D.b11 D.b21 ∧ D.B1cond mu1 mu2 eta D.b12 D.b22)
    (hB2 : D.B2cond mu1 mu2 eta D.b11 D.b21 D.b11 D.b21 (1-D.th) ∧
     D.B2cond mu1 mu2 eta D.b11 D.b21 D.b12 D.b22 (-D.th) ∧
     D.B2cond mu1 mu2 eta D.b12 D.b22 D.b11 D.b21 (1-D.th) ∧
     D.B2cond mu1 mu2 eta D.b12 D.b22 D.b12 D.b22 (-D.th)) :
    D.Claim mu1 mu2 := by
  have hB := (D.condB_iff mu1 mu2 eta).2 ⟨hmu, hB1, hB2⟩
  simpa using D.claim _ hB.μ_lt (TwoCity.strictlyDecreasing_of_condB D.valid D.endemic hB)
end
end Data
#print axioms Data.satz1
#print axioms Data.satz2
#print axioms Data.condB_iff
end Pr010
