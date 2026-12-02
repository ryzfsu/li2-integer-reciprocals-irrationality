/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Li2Lean.P0.CA.Contour.NatCheck.FixedValue
public import Li2Lean.P0.CA.Contour.NatCheck.FixedBounds

@[expose] public section
namespace Li2Lean.P0.CA.Contour.NatCheck

open TickInterval

def validateValue (c s : Z) (d : Nat) (t : ValueTables) (w : ValueWitness) : Bool :=
  let q := Coordinates.ofCircle c s d
  valueWitnessOK q (edgeInputs q t w) w

def evalValue (c s : Z) (d : Nat) (t : ValueTables) (w : ValueWitness) : ScaledInterval × ScaledInterval :=
  let q := Coordinates.ofCircle c s d
  valuesOf q t (edgeInputs q t w) (runFourier c s d t.coeffs)

def ScaledInterval.lower (x : ScaledInterval) : Frac := ⟨x.ticks.lo, x.den⟩

structure EndpointWitnesses where
  atZero : ValueWitness
  atOne : ValueWitness

def EndpointWitnesses.lowZero (e : EndpointWitnesses) (t : ValueTables) : Frac :=
  (evalValue (Z.nat 1) (Z.nat 0) 1 t e.atZero).1.lower

def EndpointWitnesses.lowOne (e : EndpointWitnesses) (t : ValueTables) : Frac :=
  (evalValue (Z.negNat 1) (Z.nat 0) 1 t e.atOne).1.lower

def EndpointWitnesses.Sound (e : EndpointWitnesses) (t : ValueTables) : Prop :=
  validateValue (Z.nat 1) (Z.nat 0) 1 t e.atZero = true ∧
  validateValue (Z.negNat 1) (Z.nat 0) 1 t e.atOne = true

private theorem endpointZero_spec {t : ValueTables} (ht : t.Sound) {e : EndpointWitnesses} (he : e.Sound t) :
    0 < (e.lowZero t).d ∧ (e.lowZero t).val = (WI 1 0).lo := by
  obtain ⟨h, hv⟩ := valuesOf_val (Z.nat 1) (Z.nat 0) 1 Nat.one_pos t ht e.atZero he.1
  have h' := congrArg (fun x : QI × QI => x.1.lo) hv
  refine ⟨h.1, ?_⟩
  simpa [WDI_eq, EndpointWitnesses.lowZero, ScaledInterval.lower, ScaledInterval.decode,
    TickInterval.decode, Frac.val, evalValue] using h'

private theorem endpointOne_spec {t : ValueTables} (ht : t.Sound) {e : EndpointWitnesses} (he : e.Sound t) :
    0 < (e.lowOne t).d ∧ (e.lowOne t).val = (WI (-1) 0).lo := by
  obtain ⟨h, hv⟩ := valuesOf_val (Z.negNat 1) (Z.nat 0) 1 Nat.one_pos t ht e.atOne he.2
  have h' := congrArg (fun x : QI × QI => x.1.lo) hv
  refine ⟨h.1, ?_⟩
  simpa [WDI_eq, EndpointWitnesses.lowOne, ScaledInterval.lower, ScaledInterval.decode,
    TickInterval.decode, Frac.val, evalValue] using h'

/-- The reduced fraction of one edge's logarithm input, computed in the kernel. -/
def edgeWitness (q : Coordinates) (u : Z) : ReductionWitness :=
  ReductionWitness.ofGcd (edgeSquare u q.y) (Nat.mul q.den q.den)

def restWitness (q : Coordinates) (point : Nat → Z) : Nat → List Nat → List ReductionWitness
  | _, [] => []
  | j, _ :: ms => edgeWitness q (point j) :: restWitness q point (Nat.succ j) ms

def segmentWitness (q : Coordinates) (point : Nat → Z) (masses : List Nat) : SegmentWitness :=
  ⟨edgeWitness q (point 0), restWitness q point 1 masses⟩

/-- All edge reductions of one evaluation point; nothing is stored in the source. -/
def valueWitnessOf (q : Coordinates) (t : ValueTables) : ValueWitness :=
  ⟨segmentWitness q q.pinned t.pinnedMass, segmentWitness q q.frequency t.frequencyMass,
   edgeWitness q q.x, edgeWitness q q.minusTwo⟩

structure GroupTicks where
  tangentNum : Nat
  tangentDen : Nat
  cells : List CellTicks
  witnesses : ValueWitness

def GroupTicks.decode (g : GroupTicks) : Grp :=
  ⟨ReductionWitness.decode g.tangentNum g.tangentDen, g.cells.map CellTicks.decode⟩

def circleCos (n d : Nat) : Z := Z.diff (Nat.mul d d) (Nat.mul n n)
def circleSin (n d : Nat) : Z := Z.nat (Nat.mul 2 (Nat.mul d n))
def circleDen (n d : Nat) : Nat := Nat.add (Nat.mul d d) (Nat.mul n n)

def tangentTicks (n d : Nat) : TickInterval := (atanTicks (Z.nat n) (Z.nat d)).extend 2

def checkGroupTicks (t : ValueTables) (e : EndpointWitnesses) (g : GroupTicks) : Bool :=
  Nat.blt 0 g.tangentNum && Nat.blt 0 g.tangentDen &&
    let c := circleCos g.tangentNum g.tangentDen
    let s := circleSin g.tangentNum g.tangentDen
    let d := circleDen g.tangentNum g.tangentDen
    let q := Coordinates.ofCircle c s d
    let inputs := edgeInputs q t g.witnesses
    let v := valuesOf q t inputs (runFourier c s d t.coeffs)
    valueWitnessOK q inputs g.witnesses &&
    checkCellsTicks v.1.ticks v.2.ticks (tangentTicks g.tangentNum g.tangentDen) v.1.den v.2.den
      (e.lowZero t) (e.lowOne t) g.cells

private theorem circle_coords (n d : Nat) (hd : 0 < d) :
    let t := ReductionWitness.decode n d
    ((circleCos n d).val : ℚ) / circleDen n d = ContourKit.weierstrassCos t ∧
    ((circleSin n d).val : ℚ) / circleDen n d = ContourKit.weierstrassSin t := by
  have hd' := (divNat_pos hd).ne'
  have hdq := divNat_pos hd
  have hh : (d : ℚ) * d + (n : ℚ) * n ≠ 0 := by positivity
  dsimp only
  constructor <;> simp only [circleCos, circleSin, circleDen, ReductionWitness.decode, Z.val_diff,
    Z.val_nat, Int.cast_sub, Int.cast_natCast, cast_natMul, cast_natAdd, Nat.cast_ofNat,
    ContourKit.weierstrassCos, ContourKit.weierstrassSin] <;> (field_simp [hd', hh] <;> ring)

private theorem tangent_val (n d : Nat) :
    (tangentTicks n d).decode grid = QI.smul 2 (atanI (ReductionWitness.decode n d)) := by
  have h2 : (0 : ℚ) ≤ 2 := by norm_num
  have h := atanTicks_val (Z.nat n) (Z.nat d)
  rw [tangentTicks, QI.smul, ite_eq_left h2]
  simp only [Z.val_nat, Int.cast_natCast] at h
  change (atanTicks (Z.nat n) (Z.nat d)).decode grid = atanI (ReductionWitness.decode n d) at h
  rw [← h]
  simp only [TickInterval.extend, TickInterval.decode, Z.val_mulNat, Int.cast_mul,
    Int.cast_natCast, Nat.cast_ofNat]
  congr 1 <;> ring

/-- Transfer the natural-number decision to the existing rational checker proposition. -/
theorem checkGroupTicks_sound (t : ValueTables) (ht : t.Sound) (e : EndpointWitnesses) (he : e.Sound t)
    (g : GroupTicks) (h : checkGroupTicks t e g = true) : checkGrp g.decode = true := by
  let n := g.tangentNum
  let p := g.tangentDen
  let c := circleCos n p
  let s := circleSin n p
  let d := circleDen n p
  let q := Coordinates.ofCircle c s d
  let inputs := edgeInputs q t g.witnesses
  let v := valuesOf q t inputs (runFourier c s d t.coeffs)
  have hh : (Nat.blt 0 n && Nat.blt 0 p &&
      (valueWitnessOK q inputs g.witnesses &&
        checkCellsTicks v.1.ticks v.2.ticks (tangentTicks n p) v.1.den v.2.den
          (e.lowZero t) (e.lowOne t) g.cells)) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hh
  obtain ⟨hn, hp, hw, hc⟩ := hh
  have hd : 0 < d := Nat.lt_of_lt_of_le (Nat.mul_pos hp hp) (Nat.le_add_right _ _)
  obtain ⟨⟨hv1, hv2⟩, hv⟩ := valuesOf_val c s d hd t ht g.witnesses hw
  have h0 := endpointZero_spec ht he
  have h1 := endpointOne_spec ht he
  have hCells := checkCellsTicks_sound v.1.ticks v.2.ticks (tangentTicks n p)
    v.1.den v.2.den (e.lowZero t) (e.lowOne t) hv1 hv2 h0.1 h1.1 h0.2 h1.2 g.cells hc
  change allCells v.1.decode v.2.decode (TickInterval.decode _ _) _ = true at hCells
  have hcoords := circle_coords n p hp
  have hW : v.1.decode = (WDI (ContourKit.weierstrassCos g.decode.t)
      (ContourKit.weierstrassSin g.decode.t)).1 := by
    have hh := congrArg Prod.fst hv
    rw [hcoords.1, hcoords.2] at hh
    exact hh
  have hD : v.2.decode = (WDI (ContourKit.weierstrassCos g.decode.t)
      (ContourKit.weierstrassSin g.decode.t)).2 := by
    have hh := congrArg Prod.snd hv
    rw [hcoords.1, hcoords.2] at hh
    exact hh
  have hT : (tangentTicks n p).decode grid = QI.smul 2 (atanI g.decode.t) := tangent_val n p
  have htPos : 0 < g.decode.t := div_pos (divNat_pos hn) (divNat_pos hp)
  unfold checkGrp grpCheckAt
  rw [Bool.and_eq_true, ← hW, ← hD, ← hT]
  exact ⟨decide_eq_true htPos, hCells⟩

end Li2Lean.P0.CA.Contour.NatCheck
end
