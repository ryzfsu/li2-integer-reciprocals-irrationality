/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.FourierState081
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11LiteralS005G038082T : Rat := ((13575085333 : Rat) / 500000000)
def q11LiteralS005G038082C : Rat := ((-184032941798231720889 : Rat) / 184532941798231720889)
def q11LiteralS005G038082S : Rat := ((13575085333000000000 : Rat) / 184532941798231720889)
def q11LiteralS005G038082OriginalCells : List Cell := [
      { lo := (31 / 32 : ℚ), hi := (125 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (125 / 128 : ℚ), hi := (63 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G038082OriginalGroup : Grp :=
  { t := ((27150170666 / 1000000000 : ℚ)), cells := q11LiteralS005G038082OriginalCells }
theorem q11LiteralS005G038082OriginalGroup_t : q11LiteralS005G038082OriginalGroup.t = q11LiteralS005G038082T := by
  have hBridge1 : q11LiteralS005G038082OriginalGroup.t = N3.frac (27150170666) (1000000000) := by simp only [q11LiteralS005G038082OriginalGroup, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G038082T = N3.frac (13575085333) (500000000) := by simp only [q11LiteralS005G038082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27150170666 : Int) * 500000000 = (13575085333 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G038082OriginalGroup.t = q11LiteralS005G038082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11LiteralS005G038082OriginalGroup_cells : q11LiteralS005G038082OriginalGroup.cells = q11LiteralS005G038082OriginalCells := rfl
theorem q11LiteralS005G038082C_exact : ContourKit.weierstrassCos q11LiteralS005G038082T = q11LiteralS005G038082C := by
  have hN3T : q11LiteralS005G038082T = Li2Lean.P0.Q11Data.N3.frac (13575085333) (500000000) := by
    unfold q11LiteralS005G038082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G038082C = Li2Lean.P0.Q11Data.N3.frac (-184032941798231720889) (184532941798231720889) := by
    unfold q11LiteralS005G038082C Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (250000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (13575085333 : Int) * (13575085333) * (250000000000000000) = (184282941798231720889) * (500000000) * (500000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (13575085333) (500000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (184282941798231720889) (250000000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (250000000000000000) + (184282941798231720889) * 1) * (250000000000000000) = (184532941798231720889) * 1 * (250000000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (184282941798231720889) (250000000000000000) = Li2Lean.P0.Q11Data.N3.frac (184532941798231720889) (250000000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : ((1 : Int) * (250000000000000000) - (184282941798231720889) * 1) * (250000000000000000) = (-184032941798231720889) * 1 * (250000000000000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (1) (1) - Li2Lean.P0.Q11Data.N3.frac (184282941798231720889) (250000000000000000) = Li2Lean.P0.Q11Data.N3.frac (-184032941798231720889) (250000000000000000) := Li2Lean.P0.Q11Data.N3.sub hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf05
  have hN3Leaf06 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (-184032941798231720889 : Int) * (250000000000000000) * (184532941798231720889) = (-184032941798231720889) * (250000000000000000) * (184532941798231720889) := by decide +kernel
  unfold ContourKit.weierstrassCos
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf01 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07
theorem q11LiteralS005G038082S_exact : ContourKit.weierstrassSin q11LiteralS005G038082T = q11LiteralS005G038082S := by
  have hN3T : q11LiteralS005G038082T = Li2Lean.P0.Q11Data.N3.frac (13575085333) (500000000) := by
    unfold q11LiteralS005G038082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G038082S = Li2Lean.P0.Q11Data.N3.frac (13575085333000000000) (184532941798231720889) := by
    unfold q11LiteralS005G038082S Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (250000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (13575085333 : Int) * (13575085333) * (250000000000000000) = (184282941798231720889) * (500000000) * (500000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (13575085333) (500000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (184282941798231720889) (250000000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (250000000000000000) + (184282941798231720889) * 1) * (250000000000000000) = (184532941798231720889) * 1 * (250000000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (184282941798231720889) (250000000000000000) = Li2Lean.P0.Q11Data.N3.frac (184532941798231720889) (250000000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : (2 : Int) * (13575085333) * (500000000) = (27150170666) * 1 * (500000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (2) (1) * Li2Lean.P0.Q11Data.N3.frac (13575085333) (500000000) = Li2Lean.P0.Q11Data.N3.frac (27150170666) (500000000) := Li2Lean.P0.Q11Data.N3.mul hN3Leaf03 hN3Leaf00 hN3Leaf00 hN3Leaf05
  have hN3Leaf06 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (27150170666 : Int) * (250000000000000000) * (184532941798231720889) = (13575085333000000000) * (500000000) * (184532941798231720889) := by decide +kernel
  unfold ContourKit.weierstrassSin
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [show (2 : Rat) = Li2Lean.P0.Q11Data.N3.frac (2) (1) from Li2Lean.P0.Q11Data.N3.ofInt 2]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf00 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07

end Li2Lean.P0.Q11Data
end
