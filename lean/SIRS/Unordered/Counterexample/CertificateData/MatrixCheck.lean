module

public import SIRS.Unordered.Counterexample.CertificateData.Check

/-!
# The check of the inverse matrix

`A` is stored by columns, one number with `401` digits in base `2 ^ 48` per column, scale `2 ^ 13`, offset
`2 ^ 18`. Unknowns `0 … 199` are `log ζ`, `200 … 399` are `20 log P`, and `400` is the duration. The check
computes the columns of `1 - A M`; `M` is taken from the derivative at the end of the step, rounded to
`2 ^ -24`, and from the speed `w` at the end, rounded to `2 ^ -18`.
-/

@[expose] public section

namespace SIRS.Unified.Unordered.Counterexample.Cert

/-- Every signed digit of `E` is at most `c`. -/
noncomputable def mxOk (W n : ℕ) (E : ℤ) (c : ℕ) : Bool :=
  let o := Int.ofNat (c * rep W n)
  Int.ble' 0 (E + o) && (digOk W (W - 2) n (Int.toNat (E + o)) &&
    (Int.ble' 0 (o - E) && digOk W (W - 2) n (Int.toNat (o - E))))

/-- Digit `p` of a row of the derivative, rounded. -/
def vh (N p : ℕ) : ℤ := Int.subNatNat (N / (2 ^ 104) ^ p % 2 ^ 104 / 2 ^ 12) (2 ^ 26)

/-- A column of `A` as an integer. -/
def aI (N : ℕ) : ℤ := Int.subNatNat N (2 ^ 18 * rep 48 401)

/-- For one pair: its two columns of `A`, its two rows of the derivative. -/
structure MItem where
  (a b u v : ℕ)

/-- `∑ (a * u + b * v)` over the pairs that a column of the derivative meets; `p` is the digit. -/
def comb : ℕ → ℕ → List MItem → ℤ
  | n + 1, p, x :: t => aI x.a * vh x.u p + aI x.b * vh x.v p + comb n (p + 2) t
  | _, _, _ => 0

/-- Sum of the absolute values of the same entries. -/
def l1 : ℕ → ℕ → List MItem → ℕ
  | n + 1, p, x :: t => Int.natAbs (vh x.u p) + Int.natAbs (vh x.v p) + l1 n (p + 2) t
  | _, _, _ => 0

/-- Column `l` of `1 - A M`, and column `200 + l`; the list `L` starts with pair `l`, `y` is the pair after it,
and `e` is the last column of `A`. -/
noncomputable def colOk (e l : ℕ) (y : MItem) (L : List MItem) : Bool :=
  Nat.ble (l1 15 0 L) (2 ^ 27) && (Nat.ble (l1 15 1 L) (2 ^ 27) &&
  (mxOk 48 401 (2 ^ 37 * (2 ^ 48) ^ l - (comb 15 0 L - 2 ^ 24 * aI y.a + (if l = 199 then 2 ^ 24 else 0) * aI e))
    (2 ^ 37 / 4010) &&
  mxOk 48 401 (2 ^ 37 * (2 ^ 48) ^ (200 + l) - (comb 15 1 L - 2 ^ 24 * aI y.b)) (2 ^ 37 / 4010)))

noncomputable def colsOk (e : ℕ) : ℕ → ℕ → List MItem → Bool
  | n + 1, l, x :: y :: t => colOk e l y (x :: y :: t) && colsOk e n (l + 1) (y :: t)
  | 0, _, _ => true
  | _, _, _ => false

/-- The speed of one pair, times `2 ^ 18`, plus `2 ^ 23`; and bounds for its two columns of `A`. -/
structure WItem where
  (w w' c c' : ℕ)

/-- The rounded speed is right; `p` and `i` are the last piece of the wave. -/
noncomputable def speedOk (p i : Item × WItem) : Bool :=
  let Z := Int.subNatNat i.1.z.sum (20 * 2 ^ 71); let Q := Int.subNatNat i.1.q.sum (15 * 2 ^ 71)
  let R := Int.subNatNat p.1.q.sum (15 * 2 ^ 71) * Int.subNatNat p.1.z.sum (20 * 2 ^ 71)
  let x := 2000 * (Int.subNatNat i.2.w (2 ^ 23) * (Z * R)) - 2 ^ 18 * 399 * (2 ^ 68 * R - 2 ^ 136 * Z)
  let y := 1000000 * 2 ^ 68 * (Int.subNatNat i.2.w' (2 ^ 23) * Q) - 2 ^ 18 * 56940 * (2 ^ 136 - Z * Q)
  Int.ble' x (2000 * (Z * R)) && (Int.ble' (-(2000 * (Z * R))) x &&
    (Int.ble' y (1000000 * 2 ^ 68 * Q) && Int.ble' (-(1000000 * 2 ^ 68 * Q)) y))

/-- `∑ (a * w + b * w')` -/
def combW : List MItem → List WItem → ℤ
  | x :: l, y :: l' => aI x.a * Int.subNatNat y.w (2 ^ 23) + aI x.b * Int.subNatNat y.w' (2 ^ 23) + combW l l'
  | _, _ => 0

def l1W : List WItem → ℕ
  | y :: l => Int.natAbs (Int.subNatNat y.w (2 ^ 23)) + Int.natAbs (Int.subNatNat y.w' (2 ^ 23)) + l1W l
  | [] => 0

/-- The bounds for the columns of `A`. -/
noncomputable def boundOk (x : MItem) (y : WItem) : Bool :=
  digOk 48 19 401 x.a && (digOk 48 19 401 x.b && (mxOk 48 401 (aI x.a) y.c && mxOk 48 401 (aI x.b) y.c'))

def sumC : List WItem → ℕ
  | y :: l => y.c + y.c' + sumC l
  | [] => 0

/-- `A` without its last column, joined with the derivative at the end. -/
def mitems (A : List (ℕ × ℕ)) (S : List (ℕ × ℕ)) : List MItem := List.zipWith (fun a s => ⟨a.1, a.2, s.1, s.2⟩) A S

/-- The whole matrix; `e` is the last column of `A`, `ce` its bound. -/
noncomputable def matrixOk (R : List MItem) (w : List WItem) (e ce : ℕ) : Bool :=
  colsOk e 200 0 (R ++ R) && (all2 boundOk R w && (digOk 48 19 401 e && (mxOk 48 401 (aI e) ce &&
  (Nat.ble (sumC w + ce) (3600 * 2 ^ 13) && (Nat.ble (l1W w) (2 ^ 26) &&
  mxOk 48 401 (2 ^ 31 * (2 ^ 48) ^ 400 - combW R w) (2 ^ 31 / 50))))))

end SIRS.Unified.Unordered.Counterexample.Cert
