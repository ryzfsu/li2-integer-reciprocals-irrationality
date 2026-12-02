module
public import Li2Lean.P0.CA.Frequency.FixArith

@[expose] public section

namespace Li2Lean.P0.CA.Frequency.NatCheck

/-- The signed integer represented by the difference of two natural numbers. -/
structure Signed where
  positive : Nat
  negative : Nat

def pos (n : Nat) : Signed := ⟨n, 0⟩
def neg (a : Signed) : Signed := ⟨a.negative, a.positive⟩
def add (a b : Signed) : Signed := ⟨a.positive + b.positive, a.negative + b.negative⟩
def mul (a b : Signed) : Signed :=
  ⟨a.positive * b.positive + a.negative * b.negative,
   a.positive * b.negative + a.negative * b.positive⟩
def scale (a : Signed) (n : Nat) : Signed := ⟨a.positive * n, a.negative * n⟩
def le (a b : Signed) : Bool := decide (a.positive + b.negative ≤ b.positive + a.negative)
def lt (a b : Signed) : Bool := decide (a.positive + b.negative < b.positive + a.negative)
def minS (a b : Signed) : Signed := if le a b then a else b
def maxS (a b : Signed) : Signed := if le a b then b else a
def absN (a : Signed) : Nat :=
  if a.negative ≤ a.positive then a.positive - a.negative else a.negative - a.positive
def floorDiv (a : Signed) (d : Nat) : Signed :=
  if a.negative ≤ a.positive then pos ((a.positive - a.negative) / d)
  else neg (pos (cdiv (a.negative - a.positive) d))
def ceilDiv (a : Signed) (d : Nat) : Signed := neg (floorDiv (neg a) d)

def logN (a b : Nat) : Signed × Signed :=
  if b ≤ a then
    let bounds := logMantGe a b
    (pos bounds.1, pos bounds.2)
  else
    let bounds := logMantGe b a
    (neg (pos bounds.2), neg (pos bounds.1))

structure Term where
  coeff : Signed
  den : Nat
  offset : Signed
  offsetDen : Nat

structure Row where
  p : Nat
  q : Nat
  r : Nat
  h : Nat
  n : Nat
  d : Nat
  lowRoot : Nat
  highRoot : Nat

/-- The generated pages contain at most eight records each. -/
inductive Pages (α : Type) where
  | leaf (data : List α)
  | branch (left right : Pages α)

def Pages.count {α : Type} : Pages α → Nat
  | .leaf data => data.length
  | .branch left right => left.count + right.count

def Pages.sum {α : Type} (f : α → Signed) : Pages α → Signed
  | .leaf data => data.foldr (fun item acc => add (f item) acc) (pos 0)
  | .branch left right => add (left.sum f) (right.sum f)

def shifted (p q : Nat) (term : Term) : Signed :=
  add (pos (p * term.offsetDen)) (scale term.offset q)

def endN (p q : Nat) (term : Term) : Signed :=
  let a := shifted p q term
  let b := q * term.offsetDen
  if a.positive == a.negative then pos 0
  else
    let bounds := logN (absN a) b
    if le (pos 0) term.coeff then
      let bound := if lt (pos 0) a then bounds.1 else bounds.2
      floorDiv (mul a (add bound (neg (pos twoE)))) b
    else
      let bound := if lt (pos 0) a then bounds.2 else bounds.1
      ceilDiv (mul a (add bound (neg (pos twoE)))) b

def termN (row : Row) (term : Term) (left right : Signed) : Signed :=
  let a := shifted row.p row.q term
  let b := pos (row.q * term.offsetDen)
  let c := shifted row.r row.h term
  let d := pos (row.h * term.offsetDen)
  let hull :=
    if le (pos 0) term.coeff then
      let v := minS left right
      if lt a b && lt d c then minS v (neg (pos twoE)) else v
    else
      let v := maxS left right
      if lt a (neg b) && lt (neg d) c then maxS v (pos twoE) else v
  floorDiv (mul term.coeff hull) term.den

/-- The previous right endpoint supplies the next left endpoint when adjacent. -/
def termColumn (term : Term) (p q : Nat) (left : Signed) : List Row → List Signed
  | [] => []
  | row :: rest =>
    let current := if row.p == p && row.q == q then left else endN row.p row.q term
    let right := endN row.r row.h term
    termN row term current right :: termColumn term row.r row.h right rest

def addColumns : List Signed → List Signed → List Signed
  | a :: as, b :: bs => add a b :: addColumns as bs
  | _, _ => []

def termTotals (rows : List Row) (p q : Nat) : Pages Term → List Signed
  | .leaf terms => terms.foldr
      (fun term sums => addColumns (termColumn term p q (endN p q term) rows) sums)
      (rows.map (fun _ => pos 0))
  | .branch left right => addColumns (termTotals rows p q left) (termTotals rows p q right)

abbrev Beta := Nat × Signed

def sigmaScale : Nat := 281474976710656

def sigmaTerm (low high : Nat) (beta : Beta) : Signed :=
  if beta.1 == 0 then pos 0
  else
    let b := if le (pos 0) beta.2 then low else high
    floorDiv (scale beta.2 (b ^ beta.1)) (sigmaScale ^ beta.1)

def centerNum (row : Row) : Nat := 10000 * row.r + 11281 * row.h
def centerDen (row : Row) : Nat := 10000 * row.h
def discCut (row : Row) : Nat := 32302589 * row.h * row.h
def discNum (row : Row) : Nat := (centerNum row ^ 2 - discCut row) * sigmaScale ^ 2

def squareBound (value root : Nat) : Bool :=
  decide (root ^ 2 ≤ value) && decide (value < (root + 1) ^ 2)

def radiusNum (row : Row) (root : Nat) : Nat :=
  sigmaScale * centerNum row + centerDen row * root
def radiusDen (row : Row) : Nat := 2 * centerDen row * sigmaScale

def sigmaLow (row : Row) : Nat :=
  (24233 * radiusDen row * sigmaScale) / (20000 * radiusNum row (row.highRoot + 1))
def sigmaHigh (row : Row) : Nat :=
  cdiv (24233 * radiusDen row * sigmaScale) (20000 * radiusNum row row.lowRoot)

def rowCompare (beta : Pages Beta) (row : Row) (total : Signed) : Bool :=
  let massDen := 1000000000000
  let logHigh := (logN (radiusNum row (row.highRoot + 1)) (radiusDen row)).2
  let sigma := beta.sum (sigmaTerm (sigmaLow row) (sigmaHigh row))
  let positiveLinear := pos (2 * row.p * 693147180559 * twoE)
  let negativeLinear := pos ((massDen + 693147180560) * row.q * twoE)
  let contour := scale logHigh (2 * row.q * 267885951940)
  let rhs := add (scale (add total sigma) (2 * massDen * row.q))
    (add positiveLinear (neg (add negativeLinear contour)))
  le (pos (2 * massDen * row.q * twoE * row.n)) (scale rhs row.d)

def checkRow (beta : Pages Beta) (row : Row) (total : Signed) (p q : Nat) : Bool :=
  let denom := centerDen row ^ 2
  (row.p == p) && (row.q == q) && decide (0 < row.q) && decide (0 < row.h) &&
  decide (row.q ≤ 2 * row.p) && decide (0 < row.d) &&
  decide (discCut row ≤ centerNum row ^ 2) &&
  squareBound (discNum row / denom) row.lowRoot &&
  squareBound (cdiv (discNum row) denom) row.highRoot &&
  decide (0 < radiusNum row row.lowRoot) &&
  decide (0 < radiusNum row (row.highRoot + 1)) &&
  rowCompare beta row total

def checkRows (beta : Pages Beta) : List Row → List Signed → Nat → Nat → Bool
  | [], [], _, _ => true
  | row :: rows, total :: totals, p, q =>
    checkRow beta row total p q && checkRows beta rows totals row.r row.h
  | _, _, _, _ => false

def check (terms : Pages Term) (beta : Pages Beta) (rows : List Row) (p q : Nat) : Bool :=
  (terms.count == 143) && (beta.count == 49) && (rows.length == 8) && checkRows beta rows (termTotals rows p q terms) p q

end Li2Lean.P0.CA.Frequency.NatCheck
end
