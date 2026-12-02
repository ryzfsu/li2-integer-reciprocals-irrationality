module
public import Li2Lean.P0.CA.Frequency.NatCheck.Tables
public import Li2Lean.P0.CA.Frequency.NatCheck.LogTable

@[expose] public section
set_option Elab.async false
namespace Li2Lean.P0.CA.Frequency.NatCheck

private theorem cond_if {α : Type} (b : Bool) (x y : α) :
    cond b x y = (if b then x else y) := by cases b <;> rfl

private theorem primitive_beq (a b : Nat) : Nat.beq a b = (a == b) := rfl
private theorem primitive_pow (a b : Nat) : Nat.pow a b = a ^ b := rfl
private theorem primitive_mul (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem primitive_sub (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem primitive_div (a b : Nat) : Nat.div a b = a / b := rfl
private theorem primitive_add (a b : Nat) : Nat.add a b = a + b := rfl

def fastLe (a b : Signed) : Bool :=
  Nat.ble (Nat.add a.positive b.negative) (Nat.add b.positive a.negative)
def fastLt (a b : Signed) : Bool :=
  Nat.blt (Nat.add a.positive b.negative) (Nat.add b.positive a.negative)
def fastAbs (a : Signed) : Nat :=
  cond (Nat.ble a.negative a.positive)
    (Nat.sub a.positive a.negative) (Nat.sub a.negative a.positive)
def fastFloor (a : Signed) (d : Nat) : Signed :=
  cond (Nat.ble a.negative a.positive) (pos (Nat.div (Nat.sub a.positive a.negative) d))
    (neg (pos (LogTable.ceilN (Nat.sub a.negative a.positive) d)))
def fastCeil (a : Signed) (d : Nat) : Signed := neg (fastFloor (neg a) d)
def fastLog (a b : Nat) : Signed × Signed :=
  cond (Nat.ble b a)
    (match LogTable.ge a b with | (lo,hi) => (pos lo, pos hi))
    (match LogTable.ge b a with | (lo,hi) => (neg (pos hi), neg (pos lo)))

private theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp
private theorem blt_dec (a b : Nat) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp
theorem fastLe_eq (a b : Signed) : fastLe a b = le a b := ble_dec _ _
theorem fastLt_eq (a b : Signed) : fastLt a b = lt a b := blt_dec _ _
theorem fastAbs_eq (a : Signed) : fastAbs a = absN a := by
  simp [fastAbs, absN, cond_if, primitive_sub]
theorem fastFloor_eq (a : Signed) (d : Nat) : fastFloor a d = floorDiv a d := by
  simp [fastFloor, floorDiv, cond_if, LogTable.ceilN, cdiv, primitive_div, primitive_add, primitive_sub]
theorem fastCeil_eq (a : Signed) (d : Nat) : fastCeil a d = ceilDiv a d := by
  simp only [fastCeil, ceilDiv, fastFloor_eq]
theorem fastLog_eq (a b : Nat) : fastLog a b = logN a b := by
  simp only [fastLog, logN, cond_if, Nat.ble_eq, LogTable.ge_eq]
  all_goals cases logMantGe a b <;> cases logMantGe b a <;> rfl

def fastEnd (p q : Nat) (term : Term) : Signed :=
  let a := shifted p q term
  let d := Nat.mul q term.offsetDen
  cond (Nat.beq a.positive a.negative) (pos 0)
    (match fastLog (fastAbs a) d with
     | (lo,hi) =>
       cond (fastLe (pos 0) term.coeff)
         (fastFloor (mul a (add (cond (fastLt (pos 0) a) lo hi) (neg (pos twoE)))) d)
         (fastCeil (mul a (add (cond (fastLt (pos 0) a) hi lo) (neg (pos twoE)))) d))

theorem fastEnd_eq (p q : Nat) (term : Term) : fastEnd p q term = endN p q term := by
  simp only [fastEnd, endN, cond_if, fastAbs_eq, fastLog_eq, fastLe_eq, fastLt_eq,
    fastFloor_eq, fastCeil_eq, primitive_beq, primitive_mul]
  all_goals cases logN (absN (shifted p q term)) (q * term.offsetDen) <;> rfl

def fastTerm (row : Row) (term : Term) (left right : Signed) : Signed :=
  let a := shifted row.p row.q term
  let b := pos (Nat.mul row.q term.offsetDen)
  let c := shifted row.r row.h term
  let d := pos (Nat.mul row.h term.offsetDen)
  let mn := fun x y => cond (fastLe x y) x y
  let mx := fun x y => cond (fastLe x y) y x
  let hull := cond (fastLe (pos 0) term.coeff)
    (let v := mn left right
     cond (fastLt a b && fastLt d c) (mn v (neg (pos twoE))) v)
    (let v := mx left right
     cond (fastLt a (neg b) && fastLt (neg d) c) (mx v (pos twoE)) v)
  fastFloor (mul term.coeff hull) term.den

theorem fastTerm_eq (row : Row) (term : Term) (left right : Signed) :
    fastTerm row term left right = termN row term left right := by
  simp only [fastTerm, termN, fastFloor_eq, fastLe_eq, fastLt_eq, minS, maxS, cond_if, primitive_mul] <;> rfl

def fastColumn (term : Term) (p q : Nat) (left : Signed) : List Row → List Signed
  | [] => []
  | row :: rest =>
    let current := cond (Nat.beq row.p p && Nat.beq row.q q) left (fastEnd row.p row.q term)
    let right := fastEnd row.r row.h term
    fastTerm row term current right :: fastColumn term row.r row.h right rest

theorem fastColumn_eq (term : Term) (p q : Nat) (left : Signed) (rows : List Row) :
    fastColumn term p q left rows = termColumn term p q left rows := by
  induction rows generalizing p q left with
  | nil => rfl
  | cons row rest ih => simp only [fastColumn, termColumn, cond_if, fastEnd_eq, fastTerm_eq, ih, primitive_beq]

def fastTotals (rows : List Row) (p q : Nat) : Pages Term → List Signed
  | .leaf terms => terms.foldr
      (fun term sums => addColumns (fastColumn term p q (fastEnd p q term) rows) sums)
      (rows.map (fun _ => pos 0))
  | .branch left right => addColumns (fastTotals rows p q left) (fastTotals rows p q right)

theorem fastTotals_eq (rows : List Row) (p q : Nat) (terms : Pages Term) :
    fastTotals rows p q terms = termTotals rows p q terms := by
  induction terms with
  | leaf data => simp only [fastTotals, termTotals, fastEnd_eq, fastColumn_eq]
  | branch left right ihl ihr => simp only [fastTotals, termTotals, ihl, ihr]

def fastSigma (low high : Nat) (beta : Beta) : Signed :=
  cond (Nat.beq beta.1 0) (pos 0)
    (let b := cond (fastLe (pos 0) beta.2) low high
     fastFloor (scale beta.2 (Nat.pow b beta.1)) (Nat.pow sigmaScale beta.1))

theorem fastSigma_eq (low high : Nat) (beta : Beta) :
    fastSigma low high beta = sigmaTerm low high beta := by
  simp only [fastSigma, sigmaTerm, cond_if, fastFloor_eq, fastLe_eq, primitive_beq, primitive_pow]

def fastCompare (beta : Pages Beta) (row : Row) (total : Signed) : Bool :=
  let massDen := 1000000000000
  let hi := (fastLog (radiusNum row (row.highRoot + 1)) (radiusDen row)).2
  let sigma := beta.sum (fastSigma (sigmaLow row) (sigmaHigh row))
  let positiveLinear := pos (2 * row.p * 693147180559 * twoE)
  let negativeLinear := pos ((massDen + 693147180560) * row.q * twoE)
  let contour := scale hi (2 * row.q * 267885951940)
  let rhs := add (scale (add total sigma) (2 * massDen * row.q))
    (add positiveLinear (neg (add negativeLinear contour)))
  fastLe (pos (2 * massDen * row.q * twoE * row.n)) (scale rhs row.d)

theorem fastCompare_eq (beta : Pages Beta) (row : Row) (total : Signed) :
    fastCompare beta row total = rowCompare beta row total := by
  have hs (a b : Nat) : fastSigma a b = sigmaTerm a b := funext (fastSigma_eq a b)
  simp only [fastCompare, rowCompare, hs, fastLog_eq, fastLe_eq]

def fastSquare (n r : Nat) : Bool :=
  Nat.ble (Nat.pow r 2) n && Nat.blt n (Nat.pow (Nat.succ r) 2)

def fastRow (beta : Pages Beta) (row : Row) (total : Signed) (p q : Nat) : Bool :=
  let denom := Nat.pow (centerDen row) 2
  Nat.beq row.p p && Nat.beq row.q q && Nat.blt 0 row.q && Nat.blt 0 row.h &&
  Nat.ble row.q (Nat.mul 2 row.p) && Nat.blt 0 row.d &&
  Nat.ble (discCut row) (Nat.pow (centerNum row) 2) &&
  fastSquare (Nat.div (discNum row) denom) row.lowRoot &&
  fastSquare (LogTable.ceilN (discNum row) denom) row.highRoot &&
  Nat.blt 0 (radiusNum row row.lowRoot) && Nat.blt 0 (radiusNum row (row.highRoot + 1)) &&
  fastCompare beta row total

theorem fastRow_eq (beta : Pages Beta) (row : Row) (total : Signed) (p q : Nat) :
    fastRow beta row total p q = checkRow beta row total p q := by
  simp only [fastRow, checkRow, fastSquare, squareBound, ble_dec, blt_dec, fastCompare_eq,
    cdiv, LogTable.ceilN]
  <;> rfl

def fastRows (beta : Pages Beta) : List Row → List Signed → Nat → Nat → Bool
  | [], [], _, _ => true
  | row :: rest, total :: totals, p, q =>
    fastRow beta row total p q && fastRows beta rest totals row.r row.h
  | _, _, _, _ => false

theorem fastRows_eq (beta : Pages Beta) (rows : List Row) (totals : List Signed) (p q : Nat) :
    fastRows beta rows totals p q = checkRows beta rows totals p q := by
  induction rows generalizing totals p q with
  | nil => cases totals <;> rfl
  | cons row rest ih =>
    cases totals with
    | nil => rfl
    | cons total totals => simp only [fastRows, checkRows, fastRow_eq, ih]

/-- Both eight-row subcertificates use one sixteen-row column per term. -/
def checkPair (left right : List Row) (p q r h : Nat) : Bool :=
  let totals := fastTotals (left ++ right) p q terms
  fastRows betas left (totals.take left.length) p q &&
    fastRows betas right (totals.drop left.length) r h

theorem pairSound (left right : List Row) (p q r h : Nat) (hc : checkPair left right p q r h = true) :
    chainCheck (left.map Row.decode) (p : Int) q (endVals (p : Int) q) = true ∧
    chainCheck (right.map Row.decode) (r : Int) h (endVals (r : Int) h) = true := by
  simp only [checkPair, fastTotals_eq, fastRows_eq, Bool.and_eq_true] at hc
  have hl := checkRows_endpoints _ _ _ _ _ hc.1
  have hr := checkRows_endpoints _ _ _ _ _ hc.2
  have ht := totals_eq terms (left ++ right) p q terms_valid (by
    intro row hm
    rcases List.mem_append.mp hm with m | m
    · exact hl row m
    · exact hr row m)
  have binding : rowTerms terms.flatten = rowTermsFor := by
    funext row
    unfold rowTerms rowTermsFor
    rw [terms_match]
  rw [binding, List.map_append] at ht
  have l := congrArg (List.take left.length) ht
  have t := congrArg (List.drop left.length) ht
  have len : (left.map rowTermsFor).length = left.length := List.length_map _
  exact ⟨checkRows_sound _ betas_match _ _ _ _ hc.1
    (by simpa only [List.map_take, List.take_left' len] using l),
    checkRows_sound _ betas_match _ _ _ _ hc.2
    (by simpa only [List.map_drop, List.drop_left' len] using t)⟩

end Li2Lean.P0.CA.Frequency.NatCheck
end
