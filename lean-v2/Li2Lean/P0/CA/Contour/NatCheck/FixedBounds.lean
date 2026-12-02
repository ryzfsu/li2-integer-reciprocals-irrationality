/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.NatCheck.FixedArctan
public import Li2Lean.P0.CA.Contour.Checker

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

open TickInterval

/-- A signed fraction used for the final Taylor comparison. -/
structure Frac where
  n : Z
  d : Nat

namespace Frac

def val (x : Frac) : ℚ := (x.n.val : ℚ) / x.d
def integer (x : Nat) : Frac := ⟨Z.nat x, 1⟩
def neg (x : Frac) : Frac := ⟨x.n.neg, x.d⟩
def add (x y : Frac) : Frac := ⟨(x.n.mulNat y.d).add (y.n.mulNat x.d), Nat.mul x.d y.d⟩
def sub (x y : Frac) : Frac := x.add y.neg
def mul (x y : Frac) : Frac := ⟨x.n.mul y.n, Nat.mul x.d y.d⟩
def sq (x : Frac) : Frac := x.mul x
def le (x y : Frac) : Bool := (x.n.mulNat y.d).le (y.n.mulNat x.d)
def eq (x y : Frac) : Bool := x.le y && y.le x
def min (x y : Frac) : Frac := cond (x.le y) x y
def max (x y : Frac) : Frac := cond (x.le y) y x

@[simp] theorem integer_val (x : Nat) : (integer x).val = x := by simp [integer, val]
theorem pos_int (x : Nat) : 0 < (integer x).d := Nat.one_pos
theorem pos_mul {x y : Frac} (hx : 0 < x.d) (hy : 0 < y.d) : 0 < (x.mul y).d :=
  Nat.mul_pos hx hy
theorem pos_add {x y : Frac} (hx : 0 < x.d) (hy : 0 < y.d) : 0 < (x.add y).d :=
  Nat.mul_pos hx hy
theorem pos_sub {x y : Frac} (hx : 0 < x.d) (hy : 0 < y.d) : 0 < (x.sub y).d :=
  Nat.mul_pos hx hy

@[simp] theorem neg_val (x : Frac) : x.neg.val = -x.val := by
  rw [neg, val, Z.val_neg, Int.cast_neg, neg_div]
  rfl

@[simp] theorem mul_val (x y : Frac) : (x.mul y).val = x.val * y.val :=
  val_div_mul x.n y.n x.d y.d

@[simp] theorem sq_val (x : Frac) : x.sq.val = x.val ^ 2 := by simp [sq, pow_two]

theorem add_val {x y : Frac} (hx : 0 < x.d) (hy : 0 < y.d) :
    (x.add y).val = x.val + y.val := by
  have h := congrArg QI.lo
    (sumAt_val (pt x.n) (pt y.n) x.d y.d hx.ne' hy.ne')
  simpa only [sumAt, extend, TickInterval.add, decode, QI.add, pt, Frac.add, val] using h

theorem sub_val {x y : Frac} (hx : 0 < x.d) (hy : 0 < y.d) :
    (x.sub y).val = x.val - y.val := by
  rw [sub, add_val hx (show 0 < y.neg.d from hy), neg_val, sub_eq_add_neg]

theorem le_val {x y : Frac} (hx : 0 < x.d) (hy : 0 < y.d) :
    x.le y = true ↔ x.val ≤ y.val := by
  unfold le val
  rw [Z.le_true, Z.val_mulNat, Z.val_mulNat, div_le_div_iff₀ (divNat_pos hx) (divNat_pos hy)]
  exact_mod_cast (Iff.rfl :
    x.n.val * (y.d : Int) ≤ y.n.val * (x.d : Int) ↔ x.n.val * (y.d : Int) ≤ y.n.val * (x.d : Int))

theorem eq_val {x y : Frac} (hx : 0 < x.d) (hy : 0 < y.d) :
    x.eq y = true ↔ x.val = y.val := by
  rw [eq, Bool.and_eq_true, le_val hx hy, le_val hy hx]
  exact le_antisymm_iff.symm

theorem min_spec {x y : Frac} (hx : 0 < x.d) (hy : 0 < y.d) :
    0 < (x.min y).d ∧ (x.min y).val = Min.min x.val y.val := by
  unfold min
  by_cases h : x.le y = true
  · rw [h, Bool.cond_true, min_eq_left ((le_val hx hy).mp h)]
    exact ⟨hx, rfl⟩
  · have hf : x.le y = false := Bool.eq_false_iff.mpr h
    have hn : ¬ x.val ≤ y.val := fun he => h ((le_val hx hy).mpr he)
    rw [hf, Bool.cond_false, min_eq_right (le_of_lt (lt_of_not_ge hn))]
    exact ⟨hy, rfl⟩

theorem max_spec {x y : Frac} (hx : 0 < x.d) (hy : 0 < y.d) :
    0 < (x.max y).d ∧ (x.max y).val = Max.max x.val y.val := by
  unfold max
  by_cases h : x.le y = true
  · rw [h, Bool.cond_true, max_eq_right ((le_val hx hy).mp h)]
    exact ⟨hy, rfl⟩
  · have hf : x.le y = false := Bool.eq_false_iff.mpr h
    have hn : ¬ x.val ≤ y.val := fun he => h ((le_val hx hy).mpr he)
    rw [hf, Bool.cond_false, max_eq_left (le_of_lt (lt_of_not_ge hn))]
    exact ⟨hx, rfl⟩

end Frac

structure CellTicks where
  lo : Frac
  hi : Frac
  lower : Frac

def CellTicks.decode (c : CellTicks) : Cell := ⟨c.lo.val, c.hi.val, c.lower.val⟩

def cellRange (t : TickInterval) (c : CellTicks) : Frac × Frac :=
  let a := (Frac.mul ⟨piTicks.lo, piDen⟩ c.lo).sub ⟨t.hi, grid⟩
  let b := (Frac.mul ⟨piTicks.hi, piDen⟩ c.hi).sub ⟨t.lo, grid⟩
  (a, b)

def cellLowerTicks (w d t : TickInterval) (wd dd : Nat) (c : CellTicks) : Frac :=
  let (a, b) := cellRange t c
  let l : Frac := ⟨d.lo, dd⟩
  let u : Frac := ⟨d.hi, dd⟩
  let prod := ((l.mul a).min (l.mul b)).min ((u.mul a).min (u.mul b))
  (Frac.add ⟨w.lo, wd⟩ prod).sub ((Frac.integer 1100).mul (a.sq.max b.sq))

theorem cellLowerTicks_spec (w d t : TickInterval) (wd dd : Nat) (c : CellTicks)
    (hw : 0 < wd) (hd : 0 < dd) (hl : 0 < c.lo.d) (hh : 0 < c.hi.d) :
    0 < (cellLowerTicks w d t wd dd c).d ∧
      (cellLowerTicks w d t wd dd c).val =
        cellLower (w.decode wd) (d.decode dd) (t.decode grid) c.decode := by
  let a := (cellRange t c).1
  let b := (cellRange t c).2
  let l : Frac := ⟨d.lo, dd⟩
  let u : Frac := ⟨d.hi, dd⟩
  let v : Frac := ⟨w.lo, wd⟩
  let p := ((l.mul a).min (l.mul b)).min ((u.mul a).min (u.mul b))
  let q := (Frac.integer 1100).mul (a.sq.max b.sq)
  have hp : 0 < piDen := by decide
  have hg : 0 < grid := by decide
  have ha : 0 < a.d := Frac.pos_sub (Frac.pos_mul hp hl) hg
  have hb : 0 < b.d := Frac.pos_sub (Frac.pos_mul hp hh) hg
  have aVal : a.val = PI.lo * c.lo.val - (t.decode grid).hi := by
    change ((Frac.mul ⟨piTicks.lo, piDen⟩ c.lo).sub ⟨t.hi, grid⟩).val = _
    rw [Frac.sub_val (Frac.pos_mul hp hl) hg, Frac.mul_val, ← piTicks_val]
    rfl
  have bVal : b.val = PI.hi * c.hi.val - (t.decode grid).lo := by
    change ((Frac.mul ⟨piTicks.hi, piDen⟩ c.hi).sub ⟨t.lo, grid⟩).val = _
    rw [Frac.sub_val (Frac.pos_mul hp hh) hg, Frac.mul_val, ← piTicks_val]
    rfl
  have pL := Frac.min_spec (Frac.pos_mul (x := l) hd ha) (Frac.pos_mul (x := l) hd hb)
  have pU := Frac.min_spec (Frac.pos_mul (x := u) hd ha) (Frac.pos_mul (x := u) hd hb)
  have pSpec := Frac.min_spec pL.1 pU.1
  have qSpec := Frac.max_spec (Frac.pos_mul ha ha) (Frac.pos_mul hb hb)
  have qPos : 0 < q.d := Frac.pos_mul Nat.one_pos qSpec.1
  change 0 < ((v.add p).sub q).d ∧ ((v.add p).sub q).val = _
  refine ⟨Frac.pos_sub (Frac.pos_add hw pSpec.1) qPos, ?_⟩
  rw [Frac.sub_val (Frac.pos_add hw pSpec.1) qPos, Frac.add_val hw pSpec.1, pSpec.2, pL.2, pU.2]
  dsimp only [q]
  have hq : ((Frac.integer 1100).mul (a.sq.max b.sq)).val =
      1100 * Max.max (a.val ^ 2) (b.val ^ 2) := by
    rw [Frac.mul_val, Frac.integer_val, Frac.sq, Frac.sq, qSpec.2]
    simp only [Frac.mul_val, pow_two, Nat.cast_ofNat]
  rw [hq]
  simp only [Frac.mul_val, aVal, bVal]
  simp [cellLower, QI.mul, CellTicks.decode, Frac.val, TickInterval.decode, l, u, v]

def checkEndpoint (trigger condition : Bool) : Bool := cond trigger condition true

def checkCellTicks (w d t : TickInterval) (wd dd : Nat) (edge0 edge1 : Frac) (c : CellTicks) : Bool :=
  Nat.blt 0 c.lo.d && Nat.blt 0 c.hi.d && Nat.blt 0 c.lower.d &&
  (Frac.integer 0).le c.lo && c.lo.le c.hi && c.hi.le (Frac.integer 1) &&
  c.lower.le (cellLowerTicks w d t wd dd c) &&
  checkEndpoint (c.lo.eq (Frac.integer 0)) (c.lower.le edge0) &&
  checkEndpoint (c.hi.eq (Frac.integer 1)) (c.lower.le edge1)

private theorem checkEndpoint_sound (x y x' : Frac) (hx : 0 < x.d) (hy : 0 < y.d)
    (hx' : 0 < x'.d) (z : Nat) (h : checkEndpoint (x'.eq (Frac.integer z)) (x.le y) = true) :
    (if x'.val = z then decide (x.val ≤ y.val) else true) = true := by
  by_cases he : x'.val = (z : ℚ)
  · have hb : x'.eq (Frac.integer z) = true :=
      (Frac.eq_val hx' (Frac.pos_int z)).mpr (by simpa only [Frac.integer_val] using he)
    rw [checkEndpoint, hb, Bool.cond_true] at h
    rw [ite_eq_left he]
    exact decide_eq_true ((Frac.le_val hx hy).mp h)
  · rw [ite_eq_right he]

theorem checkCellTicks_sound (w d t : TickInterval) (wd dd : Nat) (edge0 edge1 : Frac) (c : CellTicks)
    (hw : 0 < wd) (hd : 0 < dd) (h0d : 0 < edge0.d) (h1d : 0 < edge1.d)
    (h0 : edge0.val = (WI 1 0).lo) (h1 : edge1.val = (WI (-1) 0).lo)
    (h : checkCellTicks w d t wd dd edge0 edge1 c = true) :
    checkCell (w.decode wd) (d.decode dd) (t.decode grid) c.decode = true := by
  simp only [checkCellTicks, Bool.and_eq_true, Nat.blt_eq, and_assoc] at h
  obtain ⟨hl, hh, hlow, hlo, hOrd, hHi, hLower, he0, he1⟩ := h
  have hValue := cellLowerTicks_spec w d t wd dd c hw hd hl hh
  have hp : 0 ≤ c.lo.val := by simpa only [Frac.integer_val, Nat.cast_zero] using
    (Frac.le_val (Frac.pos_int 0) hl).mp hlo
  have hq : c.hi.val ≤ 1 := by simpa only [Frac.integer_val, Nat.cast_one] using
    (Frac.le_val hh (Frac.pos_int 1)).mp hHi
  have hr := (Frac.le_val hlow hValue.1).mp hLower
  rw [hValue.2] at hr
  have e0 := checkEndpoint_sound _ _ _ hlow h0d hl 0 he0
  have e1 := checkEndpoint_sound _ _ _ hlow h1d hh 1 he1
  rw [h0, Nat.cast_zero] at e0
  rw [h1, Nat.cast_one] at e1
  simp only [checkCell, Bool.and_eq_true, CellTicks.decode]
  exact ⟨⟨decide_eq_true ⟨hp, (Frac.le_val hl hh).mp hOrd, hq, hr⟩, e0⟩, e1⟩

def checkCellsTicks (w d t : TickInterval) (wd dd : Nat) (edge0 edge1 : Frac) : List CellTicks → Bool
  | [] => true
  | c :: cs => checkCellTicks w d t wd dd edge0 edge1 c && checkCellsTicks w d t wd dd edge0 edge1 cs

theorem checkCellsTicks_sound (w d t : TickInterval) (wd dd : Nat) (edge0 edge1 : Frac)
    (hw : 0 < wd) (hd : 0 < dd) (h0d : 0 < edge0.d) (h1d : 0 < edge1.d)
    (h0 : edge0.val = (WI 1 0).lo) (h1 : edge1.val = (WI (-1) 0).lo)
    (cs : List CellTicks) (h : checkCellsTicks w d t wd dd edge0 edge1 cs = true) :
    allCells (w.decode wd) (d.decode dd) (t.decode grid) (cs.map CellTicks.decode) = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases andTrue.mp h with ⟨ha, hb⟩
    exact andTrue.mpr ⟨checkCellTicks_sound w d t wd dd edge0 edge1 c hw hd h0d h1d h0 h1 ha, ih hb⟩

end Li2Lean.P0.CA.Contour.NatCheck
end
