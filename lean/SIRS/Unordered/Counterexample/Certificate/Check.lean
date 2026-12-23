module

public import Mathlib.Data.Int.Notation
public import Mathlib.Algebra.Group.Defs

@[expose] public section

namespace SIRS.Unified.Unordered.Counterexample.Cert

/-! ## Lists and digits -/

/-- The digits `l` in base `B`, lowest first. -/
def hor (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + B * hor B l

/-- The first `n` digits of `N` in base `2 ^ w`. -/
def dec (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, N => N % 2 ^ w :: dec w n (N / 2 ^ w)

/-- The integers `d - o` in base `B`. -/
def val (B o n : ℕ) (l : List ℕ) : ℤ := Int.subNatNat (hor B l) (hor B (List.replicate n o))

/-- Index times digit, starting with index `i`. -/
def der (i : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => i * a :: der (i + 1) l

def rep (W n : ℕ) : ℕ := hor (2 ^ W) (List.replicate n 1)

/-- All `n` digits are below `2 ^ q`, and there are no more. -/
def digOk (W q n N : ℕ) : Bool := Nat.beq (Nat.land N ((2 ^ q - 1) * rep W n)) N

/-- A guess for the number whose digits are the absolute values of the signed digits of `E`. -/
def absDig (W n : ℕ) (E : ℤ) : ℕ :=
  let y := Int.toNat (Int.add E (Int.ofNat (2 ^ (W - 2) * rep W n)))
  let s := Nat.land (Nat.shiftRight y (W - 2)) (rep W n)
  2 * Nat.land y (s * (2 ^ (W - 1) - 1)) + 2 ^ (W - 2) * rep W n - 2 ^ (W - 1) * s - y

/-- The guess is right or too large. -/
def absOk (W n : ℕ) (E : ℤ) : Bool :=
  let y := Int.toNat (Int.add E (Int.ofNat (2 ^ (W - 2) * rep W n)))
  let o := 2 ^ (W - 2) * rep W n
  let M := absDig W n E
  digOk W (W - 12) n M && (Nat.ble y (M + o) && (digOk W (W - 1) n (M + o - y) &&
    (Nat.ble o (M + y) && digOk W (W - 1) n (M + y - o))))

/-- The sum of the guesses. -/
def absSum (W n : ℕ) (E : ℤ) : ℕ := absDig W n E % (2 ^ W - 1)

def absLe (W n : ℕ) (E : ℤ) (S : ℕ) : Bool := absOk W n E && Nat.ble (absSum W n E) S

def lastD {α : Type} (d : α) : List α → α
  | [] => d
  | a :: l => lastD a l

/-- `f` holds for every element and the one before it, starting with `p`. -/
def goPrev {α : Type} (f : α → α → Bool) : α → List α → Bool
  | _, [] => true
  | p, a :: l => f p a && goPrev f a l

/-! ## The wave on one piece -/

/-- One pair of cities on one piece: `z`, `q` and approximations of
`τm/(160 q z)`, `τm/(8 z)`, `τc/(8 q)`, `20 τc z/8`. All lists hold coefficients plus an offset. -/
structure Item where
  (z q g a b y : List ℕ)

/-- `z`, `q`: 72 bits, scale `2⁶⁸`; the others 36 bits, scale `2³⁶`. -/
def item (N : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Item :=
  ⟨dec 72 20 N.1, dec 72 15 N.2.1, dec 36 9 N.2.2.1, dec 36 9 N.2.2.2.1, dec 36 3 N.2.2.2.2.1, dec 36 6 N.2.2.2.2.2⟩

/-- Coefficients. -/
def cof (o : ℕ) : List ℕ → List ℤ
  | [] => []
  | a :: l => Int.subNatNat a o :: cof o l

def sumAbs : List ℤ → ℕ
  | [] => 0
  | a :: l => Int.natAbs a + sumAbs l

/-- The polynomial with these coefficients has values in `[lo, hi]` on `[0, 1]`. -/
noncomputable def quadIn (lo hi : ℤ) : List ℤ → Bool
  | a :: b :: c :: r =>
    let s : ℤ := Int.ofNat (sumAbs r)
    Int.ble' (lo + s) a && (Int.ble' (a + s) hi && (Int.ble' (2 * lo + 2 * s) (2 * a + b) &&
      (Int.ble' (2 * a + b + 2 * s) (2 * hi) && (Int.ble' (lo + s) (a + b + c) && Int.ble' (a + b + c + s) hi))))
  | _ => false

/-- `u l + v l'` -/
def lc (u v : ℤ) : List ℤ → List ℤ → List ℤ
  | a :: l, b :: l' => (u * a + v * b) :: lc u v l l'
  | _, _ => []

/-- Duration of the step times `2⁶⁸`. -/
def T : ℕ := 295161713998081779825

abbrev B₁ : ℕ := 2 ^ 256

def zv (l : List ℕ) : ℤ := val B₁ (2 ^ 71) 20 l
def qv (l : List ℕ) : ℤ := val B₁ (2 ^ 71) 15 l

/-- Coefficients of the derivative; `n` coefficients in `l`. -/
def dval (B o n : ℕ) (l : List ℕ) : ℤ :=
  Int.subNatNat (hor B (der 1 l.tail)) (hor B (der 1 (List.replicate n o).tail))

/-- The two differential equations of the wave, multiplied by the denominators. -/
def waveOk (p i : Item) : Bool :=
  let qz := qv p.q * zv p.z
  absLe 256 64 (16000 * (dval B₁ (2 ^ 71) 20 i.z * qz) - 399 * T * (qz - 2 ^ 68 * zv i.z)) (16000 * 2 ^ 204 * 7 / 10 ^ 17) &&
  absLe 256 64 (8000000 * 2 ^ 136 * dval B₁ (2 ^ 71) 15 i.q - 2847 * T * (2 ^ 136 - qv i.q * zv i.z)) (8000000 * 2 ^ 204 * 5 / 10 ^ 16)

def hv (n : ℕ) (l : List ℕ) : ℤ := val B₁ (2 ^ 35) n l

/-- The approximations of the coefficients of the linearised model. -/
def hatOk (i : Item) : Bool :=
  absLe 256 64 (320000 * (hv 9 i.g * (qv i.q * zv i.z)) - 2 ^ 104 * 399 * T) (320000 * 2 ^ 172 / 10 ^ 10) &&
  (absLe 256 64 (16000 * (hv 9 i.a * zv i.z) - 2 ^ 36 * 399 * T) (16000 * 2 ^ 104 / 10 ^ 10) &&
  (absLe 256 64 (8000000 * (hv 3 i.b * qv i.q) - 2 ^ 36 * 2847 * T) (8000000 * 2 ^ 104 / 10 ^ 9) &&
  absLe 256 64 (8000000 * 2 ^ 100 * hv 6 i.y - 56940 * T * zv i.z) (8000000 * 2 ^ 136 / 10 ^ 8)))

/-- Range, speed and growth rate. -/
noncomputable def rangeOk (p i : Item) : Bool :=
  quadIn (8 * 2 ^ 68 / 100 + 1) (155 * 2 ^ 68 / 100) (cof (2 ^ 71) i.z) &&
  (quadIn (92 * 2 ^ 68 / 100 + 1) (108 * 2 ^ 68 / 100) (cof (2 ^ 71) i.q) &&
  (quadIn (-(18 * 2 ^ 36 / 100)) (18 * 2 ^ 36 / 100) (lc 1 (-20) (cof (2 ^ 35) i.a) (cof (2 ^ 35) p.g)) &&
  quadIn (-(2 ^ 36)) (195 * 2 ^ 36 / 1000) (lc 21 (-1) (cof (2 ^ 35) p.g) (cof (2 ^ 35) i.a))))

/-! ## The derivative on one piece

A row of the derivative is one number per power of `t`: `30` digits in base `2 ^ 104`, scale `2³⁶`, plus an
offset. Digit `2 k` belongs to `log ζ` and digit `2 k + 1` to `20 log P` of the pair `k` places before. -/

def M : ℕ := 2 ^ (104 * 32)
/-- The offset of a row. -/
def O : ℕ := 2 ^ 38 * rep 104 30

/-- One row pair during the computation: powers of `t` in descending order, negative numbers modulo `M`;
`c` is `20 x + y`. -/
structure St where
  (c x y : List ℕ)

/-- `g`, `-a`, `-b`, `-y` modulo `M`. -/
structure Hat where
  (g a b y : List ℕ)

def hat (i : Item) : Hat :=
  ⟨i.g.map fun d => d + (M - 2 ^ 35), i.a.map fun d => M + 2 ^ 35 - d, i.b.map fun d => M + 2 ^ 35 - d,
    i.y.map fun d => M + 2 ^ 35 - d⟩

def dot : List ℕ → List ℕ → ℕ
  | a :: l, b :: l' => a * b + dot l l'
  | _, _ => 0

/-- Digitwise rounding of `S * r / 2 ^ 60`. -/
def rd (r S : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight ((S % M * r + (2 ^ 98 + 2 ^ 59) * rep 104 32) % M) 60) ((2 ^ 39 - 1) * rep 104 30) + (M - O)

def cons (x y : ℕ) (s : St) : St := ⟨(20 * x + y) % M :: s.c, x :: s.x, y :: s.y⟩

/-- The next power of `t` for all rows. -/
def stepGo (r : ℕ) : List ℕ → List ℕ → List Hat → List St → List St
  | g, c, h :: hs, s :: ss =>
    cons (rd r (dot g c * 2 ^ 208 + dot h.a s.x)) (rd r (dot h.b s.y + dot h.y s.x)) s :: stepGo r h.g s.c hs ss
  | _, _, _, _ => []

def run (hs : List Hat) (g : List ℕ) : ℕ → ℕ → List St → List St
  | 0, _, ss => ss
  | n + 1, i, ss => run hs g n (i + 1) (stepGo (2 ^ 24 / (i + 1)) g (lastD ⟨[], [], []⟩ ss).c hs ss)

/-- One pair on one piece: approximate coefficients and the two rows. -/
structure VItem where
  (g a b y : List ℕ)
  (u v : List ℕ)

def vitem (i : Item) (s : St) : VItem :=
  ⟨i.g, i.a, i.b, i.y, s.x.reverse.map fun N => (N + O) % M, s.y.reverse.map fun N => (N + O) % M⟩

/-- All rows on one piece, computed from the start `S`. -/
def rows (l : List Item) (S : List (ℕ × ℕ)) : List VItem :=
  let hs := l.map hat
  List.zipWith vitem l (run hs (lastD ⟨[], [], [], []⟩ hs).g 8 0
    (S.map fun s => cons (s.1 + (M - O)) (s.2 + (M - O)) ⟨[], [], []⟩))

abbrev B₂ : ℕ := 2 ^ (104 * 32)

def hw (n : ℕ) (l : List ℕ) : ℤ := val B₂ (2 ^ 35) n l
def rv (l : List ℕ) : ℤ := val B₂ O 9 l

/-- The linearised equation. -/
def varOk (p i : VItem) : Bool :=
  absLe 104 576 (2 ^ 36 * dval B₂ O 9 i.u + hw 9 i.a * rv i.u - 2 ^ 208 * (hw 9 p.g * (20 * rv p.u + rv p.v))) (2 ^ 72 / (2 * 10 ^ 6)) &&
  absLe 104 576 (2 ^ 36 * dval B₂ O 9 i.v + (hw 3 i.b * rv i.v + hw 6 i.y * rv i.u)) (2 ^ 72 / (2 * 10 ^ 6))

/-- Form of the rows, and the bound for the sum of absolute values: a parabola and a rest. -/
def rowOk : List ℕ → Bool
  | a :: b :: c :: r =>
    let x := Int.subNatNat a O; let y := Int.subNatNat b O; let z := Int.subNatNat c O
    let e := val B₂ O 6 r; let s := absSum 104 192 e
    (a :: b :: c :: r).all (digOk 104 39 30) && (absOk 104 192 e &&
      (absOk 104 30 x && (Nat.ble (absSum 104 30 x + s) (26 * 2 ^ 36 / 10) &&
      (absOk 104 30 (2 * x + y) && (Nat.ble (absSum 104 30 (2 * x + y) + 2 * s) (2 * (26 * 2 ^ 36 / 10)) &&
      (absOk 104 30 (x + y + z) && Nat.ble (absSum 104 30 (x + y + z) + s) (26 * 2 ^ 36 / 10)))))))
  | _ => false

/-- Lengths of all lists. -/
def lenOk (i : VItem) : Bool :=
  Nat.beq i.u.length 9 && Nat.beq i.v.length 9

def nextOne (l : List ℕ) : ℕ := l.sum - 8 * O
def next (l : List VItem) : List (ℕ × ℕ) := l.map fun i => (nextOne i.u, nextOne i.v)

def all2 {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | a :: l, b :: l' => f a b && all2 f l l'
  | [], [] => true
  | _, _ => false

/-- Everything about the derivative on one piece. -/
def pieceV (l : List VItem) (S S' : List (ℕ × ℕ)) : Bool :=
  goPrev varOk (lastD ⟨[], [], [], [], [], []⟩ l) l &&
  (l.all (fun i => lenOk i && (rowOk i.u && rowOk i.v)) &&
  (all2 (fun i s => Nat.beq (i.u.headD 0) s.1 && Nat.beq (i.v.headD 0) s.2) l S &&
  all2 (fun i s => Nat.beq i.u.sum (s.1 + 8 * O) && Nat.beq i.v.sum (s.2 + 8 * O)) l S'))

/-- Everything about the wave on one piece; `l'` is the next piece. -/
noncomputable def pieceW (l : List Item) : Bool :=
  goPrev (fun p i => waveOk p i && (hatOk i && rangeOk p i)) (lastD ⟨[], [], [], [], [], []⟩ l) l

/-! ## From piece to piece -/

/-- The next piece starts where this one ends. -/
def linkOk (i i' : Item) : Bool :=
  Nat.beq i.z.sum (i'.z.headD 0 + 19 * 2 ^ 71) && Nat.beq i.q.sum (i'.q.headD 0 + 14 * 2 ^ 71)

/-- After the step a pair (second component of `a`) is where the preceding pair started, up to `10⁶ / 2⁶⁸`. -/
def closeOk (p a : Item × Item) : Bool :=
  Nat.ble a.2.z.sum (p.1.z.headD 0 + 19 * 2 ^ 71 + 10 ^ 6) && (Nat.ble (p.1.z.headD 0 + 19 * 2 ^ 71) (a.2.z.sum + 10 ^ 6) &&
  (Nat.ble a.2.q.sum (p.1.q.headD 0 + 14 * 2 ^ 71 + 10 ^ 6) && Nat.ble (p.1.q.headD 0 + 14 * 2 ^ 71) (a.2.q.sum + 10 ^ 6)))

/-- The derivative at the start is the identity. -/
def start : List (ℕ × ℕ) := List.replicate 200 (O + 2 ^ 36, O + 2 ^ 36 * 2 ^ 104)

/-- The start of a later piece is stored with `40` bits per digit. -/
def spread (s : ℕ × ℕ) : ℕ × ℕ := (hor (2 ^ 104) (dec 40 30 s.1), hor (2 ^ 104) (dec 40 30 s.2))

end SIRS.Unified.Unordered.Counterexample.Cert
