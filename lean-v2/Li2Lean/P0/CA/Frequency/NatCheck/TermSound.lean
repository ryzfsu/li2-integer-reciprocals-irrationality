module
public import Li2Lean.P0.CA.Frequency.NatCheck.Defs
public import Li2Lean.P0.CA.Frequency.Checker

@[expose] public section
set_option Elab.async false

namespace Li2Lean.P0.CA.Frequency.NatCheck

def value (a : Signed) : Int := (a.positive : Int) - a.negative

@[simp] theorem value_pos (n : Nat) : value (pos n) = (n : Int) := by simp [value, pos]
@[simp] theorem value_neg (a : Signed) : value (neg a) = -value a := by
  simp only [value, neg]
  omega
@[simp] theorem value_add (a b : Signed) : value (add a b) = value a + value b := by
  simp only [value, add, Int.natCast_add]
  omega
@[simp] theorem value_mul (a b : Signed) : value (mul a b) = value a * value b := by
  simp only [value, mul, Int.natCast_add, Int.natCast_mul]
  ring
@[simp] theorem value_scale (a : Signed) (n : Nat) : value (scale a n) = value a * n := by
  simp only [value, scale, Int.natCast_mul]
  ring

@[simp] theorem le_true (a b : Signed) : le a b = true ↔ value a ≤ value b := by
  simp only [le, decide_eq_true_eq, value]
  omega
@[simp] theorem lt_true (a b : Signed) : lt a b = true ↔ value a < value b := by
  simp only [lt, decide_eq_true_eq, value]
  omega
@[simp] theorem value_min (a b : Signed) : value (minS a b) = min (value a) (value b) := by
  simp only [minS, le_true]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm
@[simp] theorem value_max (a b : Signed) : value (maxS a b) = max (value a) (value b) := by
  simp only [maxS, le_true]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

theorem absN_eq (a : Signed) : absN a = (value a).natAbs := by
  unfold absN
  split_ifs with h
  · rw [← Int.natAbs_natCast (a.positive - a.negative), Int.ofNat_sub h]
    rfl
  · rw [← Int.natAbs_natCast (a.negative - a.positive),
        Int.ofNat_sub (by omega : a.positive ≤ a.negative)]
    have eq : (a.negative : Int) - a.positive = -value a := by unfold value; omega
    rw [eq, Int.natAbs_neg]

theorem cdiv_succ (n d : Nat) (hd : 0 < d) :
    cdiv (n + 1) d = n / d + 1 := by
  unfold cdiv
  rw [show n + 1 + d - 1 = n + 1 * d by omega, Nat.add_mul_div_right _ _ hd]

theorem negSucc_div_nat (a d : Nat) (hd : 0 < d) :
    (Int.negSucc a) / (d : Int) = -((a : Int) / (d : Int) + 1) := by
  cases d with
  | zero => omega
  | succ d => rfl

theorem value_floorDiv (a : Signed) (d : Nat) (hd : 0 < d) :
    value (floorDiv a d) = fdiv (value a) d := by
  unfold floorDiv fdiv
  split_ifs with h
  · rw [value_pos, Int.natCast_ediv, Int.ofNat_sub h]
    rfl
  · obtain ⟨k, hk⟩ : ∃ k : Nat, a.negative - a.positive = k + 1 :=
      ⟨a.negative - a.positive - 1, by omega⟩
    have eq : value a = Int.negSucc k := by
      rw [Int.negSucc_eq]
      unfold value
      omega
    rw [hk, eq, value_neg, value_pos, cdiv_succ _ _ hd,
      negSucc_div_nat _ _ hd, Int.natCast_add, Int.natCast_ediv]
    rfl

theorem value_ceilDiv (a : Signed) (d : Nat) (hd : 0 < d) :
    value (ceilDiv a d) = cdivI (value a) d := by
  rw [ceilDiv, value_neg, value_floorDiv _ _ hd, value_neg]
  rfl

theorem value_log (a b : Nat) :
    (value (logN a b).1, value (logN a b).2) = logMant a b := by
  unfold logN logMant
  split_ifs <;> simp

theorem value_log_low (a b : Nat) : value (logN a b).1 = (logMant a b).1 :=
  congrArg Prod.fst (value_log a b)
theorem value_log_high (a b : Nat) : value (logN a b).2 = (logMant a b).2 :=
  congrArg Prod.snd (value_log a b)

def Term.toTermI (term : Term) : TermI :=
  (value term.coeff, term.den, value term.offset, term.offsetDen)

theorem value_shifted (p q : Nat) (term : Term) :
    value (shifted p q term) = (p : Int) * term.offsetDen + value term.offset * q := by
  simp [shifted]

theorem value_endN (p q : Nat) (term : Term) (hd : 0 < q * term.offsetDen) :
    value (endN p q term) = endVal (p : Int) q term.toTermI := by
  have zero : ((shifted p q term).positive == (shifted p q term).negative) = true ↔
      value (shifted p q term) = 0 := by
    simp only [beq_iff_eq, value]
    omega
  unfold endN
  simp only [zero, le_true, lt_true, value_pos, Int.natCast_zero, absN_eq, value_shifted]
  unfold endVal Term.toTermI pLoM pHiM
  dsimp only
  split_ifs <;> simp_all only [value_pos, value_floorDiv _ _ hd, value_ceilDiv _ _ hd,
    value_mul, value_add, value_neg, value_log_low, value_log_high, value_shifted, sub_eq_add_neg, Int.natCast_zero]

theorem value_termN (row : Row) (term : Term) (left right : Signed) (hd : 0 < term.den) :
    value (termN row term left right) =
      termLowV (row.p : Int) row.q (row.r : Int) row.h term.toTermI (value left) (value right) := by
  unfold termN termLowV hullLoV hullHiV Term.toTermI
  dsimp only
  simp only [value_floorDiv _ _ hd, value_mul, value_pos, value_neg,
    Bool.and_eq_true, le_true, lt_true, value_shifted, Int.natCast_zero]
  split_ifs <;> simp_all only [value_min, value_max, value_neg, value_pos]

def Pages.flatten {α : Type} : Pages α → List α
  | .leaf data => data
  | .branch left right => left.flatten ++ right.flatten

theorem value_sum {α : Type} (f : α → Signed) (table : Pages α) :
    value (table.sum f) = table.flatten.foldr (fun item acc => value (f item) + acc) 0 := by
  induction table with
  | leaf data =>
    induction data with
    | nil => simp [Pages.sum, Pages.flatten]
    | cons item rest ih =>
      simp only [Pages.sum, Pages.flatten, List.foldr_cons, value_add] at ih ⊢
      rw [ih]
  | branch left right hl hr =>
    simp only [Pages.sum, Pages.flatten, value_add, hl, hr, List.foldr_append]
    generalize right.flatten.foldr (fun item acc => value (f item) + acc) 0 = initial
    generalize left.flatten = items
    induction items with
    | nil => simp
    | cons item rest ih => simp [ih, Int.add_assoc]

def Term.valid (term : Term) : Prop := 0 < term.den ∧ 0 < term.offsetDen
def Row.validEndpoints (row : Row) : Prop := 0 < row.q ∧ 0 < row.h

def plainTerm (term : Term) (row : Row) : Int :=
  termLowM (row.p : Int) row.q (row.r : Int) row.h term.toTermI

theorem column_eq (term : Term) (ht : term.valid) (p q : Nat) (left : Signed)
    (rows : List Row) (hl : left = endN p q term)
    (hrows : ∀ row ∈ rows, row.validEndpoints) :
    (termColumn term p q left rows).map value = rows.map (plainTerm term) := by
  induction rows generalizing p q left with
  | nil => rfl
  | cons row rows ih =>
    have hr := hrows row (List.mem_cons_self ..)
    have hp : 0 < row.q * term.offsetDen := Nat.mul_pos hr.1 ht.2
    have hh : 0 < row.h * term.offsetDen := Nat.mul_pos hr.2 ht.2
    have hcurrent : (if row.p == p && row.q == q then left else endN row.p row.q term) =
        endN row.p row.q term := by
      split_ifs with heq
      · simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rw [hl, heq.1, heq.2]
      · rfl
    simp only [termColumn, List.map_cons]
    rw [hcurrent, value_termN _ _ _ _ ht.1, value_endN _ _ _ hp, value_endN _ _ _ hh,
      termLowV_eq]
    congr 1
    exact ih row.r row.h _ rfl (fun r h => hrows r (List.mem_cons_of_mem _ h))

theorem map_addColumns {rows : List Row} {a b : List Signed} {f g : Row → Int}
    (ha : a.map value = rows.map f) (hb : b.map value = rows.map g) :
    (addColumns a b).map value = rows.map (fun row => f row + g row) := by
  induction rows generalizing a b with
  | nil =>
    cases a <;> cases b <;> simp_all [addColumns]
  | cons row rows ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at ha hb
        simp only [addColumns, List.map_cons, value_add, ha.1, hb.1, ih ha.2 hb.2]

def rowTerms (terms : List Term) (row : Row) : Int :=
  termsLowM (row.p : Int) row.q (row.r : Int) row.h (terms.map Term.toTermI)

theorem rowTerms_append (left right : List Term) (row : Row) :
    rowTerms (left ++ right) row = rowTerms left row + rowTerms right row := by
  induction left with
  | nil => simp [rowTerms, termsLowM]
  | cons term left ih =>
    simp only [rowTerms, List.cons_append, List.map_cons, termsLowM] at ih ⊢
    rw [ih, Int.add_assoc]

theorem totals_eq (terms : Pages Term) (rows : List Row) (p q : Nat)
    (ht : ∀ term ∈ terms.flatten, term.valid)
    (hr : ∀ row ∈ rows, row.validEndpoints) :
    (termTotals rows p q terms).map value = rows.map (rowTerms terms.flatten) := by
  induction terms with
  | leaf data =>
    simp only [termTotals, Pages.flatten] at ht ⊢
    induction data with
    | nil =>
      simp only [List.foldr_nil, List.map_map]
      apply congrArg (fun f => rows.map f)
      funext row
      rfl
    | cons term data ih =>
      simp only [List.foldr_cons]
      have hterm := column_eq term (ht term (List.mem_cons_self ..)) p q _ rows rfl hr
      have hdata := ih (fun t h => ht t (List.mem_cons_of_mem _ h))
      rw [map_addColumns hterm hdata]
      rfl
  | branch left right ihl ihr =>
    have hl := ihl (fun t h => ht t (List.mem_append_left _ h))
    have hh := ihr (fun t h => ht t (List.mem_append_right _ h))
    rw [termTotals, map_addColumns hl hh]
    simp only [Pages.flatten, show rowTerms (left.flatten ++ right.flatten) =
      (fun row => rowTerms left.flatten row + rowTerms right.flatten row) from
        funext (rowTerms_append left.flatten right.flatten)]

end Li2Lean.P0.CA.Frequency.NatCheck
end
