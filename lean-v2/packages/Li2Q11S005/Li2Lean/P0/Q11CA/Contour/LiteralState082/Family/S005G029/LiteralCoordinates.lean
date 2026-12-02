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
def q11LiteralS005G029082T : Rat := ((18970317 : Rat) / 5000000)
def q11LiteralS005G029082C : Rat := ((-334872927080489 : Rat) / 384872927080489)
def q11LiteralS005G029082S : Rat := ((189703170000000 : Rat) / 384872927080489)
def q11LiteralS005G029082OriginalCells : List Cell := [
      { lo := (53 / 64 : ℚ), hi := (107 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (107 / 128 : ℚ), hi := (27 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G029082OriginalGroup : Grp :=
  { t := ((3794063400 / 1000000000 : ℚ)), cells := q11LiteralS005G029082OriginalCells }
theorem q11LiteralS005G029082OriginalGroup_t : q11LiteralS005G029082OriginalGroup.t = q11LiteralS005G029082T := by
  have hBridge1 : q11LiteralS005G029082OriginalGroup.t = N3.frac (3794063400) (1000000000) := by simp only [q11LiteralS005G029082OriginalGroup, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G029082T = N3.frac (18970317) (5000000) := by simp only [q11LiteralS005G029082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3794063400 : Int) * 5000000 = (18970317 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G029082OriginalGroup.t = q11LiteralS005G029082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11LiteralS005G029082OriginalGroup_cells : q11LiteralS005G029082OriginalGroup.cells = q11LiteralS005G029082OriginalCells := rfl
theorem q11LiteralS005G029082C_exact : ContourKit.weierstrassCos q11LiteralS005G029082T = q11LiteralS005G029082C := by
  have hN3T : q11LiteralS005G029082T = Li2Lean.P0.Q11Data.N3.frac (18970317) (5000000) := by
    unfold q11LiteralS005G029082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G029082C = Li2Lean.P0.Q11Data.N3.frac (-334872927080489) (384872927080489) := by
    unfold q11LiteralS005G029082C Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (25000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (18970317 : Int) * (18970317) * (25000000000000) = (359872927080489) * (5000000) * (5000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (18970317) (5000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (359872927080489) (25000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (25000000000000) + (359872927080489) * 1) * (25000000000000) = (384872927080489) * 1 * (25000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (359872927080489) (25000000000000) = Li2Lean.P0.Q11Data.N3.frac (384872927080489) (25000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : ((1 : Int) * (25000000000000) - (359872927080489) * 1) * (25000000000000) = (-334872927080489) * 1 * (25000000000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (1) (1) - Li2Lean.P0.Q11Data.N3.frac (359872927080489) (25000000000000) = Li2Lean.P0.Q11Data.N3.frac (-334872927080489) (25000000000000) := Li2Lean.P0.Q11Data.N3.sub hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf05
  have hN3Leaf06 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (-334872927080489 : Int) * (25000000000000) * (384872927080489) = (-334872927080489) * (25000000000000) * (384872927080489) := by decide +kernel
  unfold ContourKit.weierstrassCos
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf01 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07
theorem q11LiteralS005G029082S_exact : ContourKit.weierstrassSin q11LiteralS005G029082T = q11LiteralS005G029082S := by
  have hN3T : q11LiteralS005G029082T = Li2Lean.P0.Q11Data.N3.frac (18970317) (5000000) := by
    unfold q11LiteralS005G029082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G029082S = Li2Lean.P0.Q11Data.N3.frac (189703170000000) (384872927080489) := by
    unfold q11LiteralS005G029082S Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (25000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (18970317 : Int) * (18970317) * (25000000000000) = (359872927080489) * (5000000) * (5000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (18970317) (5000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (359872927080489) (25000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (25000000000000) + (359872927080489) * 1) * (25000000000000) = (384872927080489) * 1 * (25000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (359872927080489) (25000000000000) = Li2Lean.P0.Q11Data.N3.frac (384872927080489) (25000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : (2 : Int) * (18970317) * (5000000) = (37940634) * 1 * (5000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (2) (1) * Li2Lean.P0.Q11Data.N3.frac (18970317) (5000000) = Li2Lean.P0.Q11Data.N3.frac (37940634) (5000000) := Li2Lean.P0.Q11Data.N3.mul hN3Leaf03 hN3Leaf00 hN3Leaf00 hN3Leaf05
  have hN3Leaf06 : (384872927080489 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (37940634 : Int) * (25000000000000) * (384872927080489) = (189703170000000) * (5000000) * (384872927080489) := by decide +kernel
  unfold ContourKit.weierstrassSin
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [show (2 : Rat) = Li2Lean.P0.Q11Data.N3.frac (2) (1) from Li2Lean.P0.Q11Data.N3.ofInt 2]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf00 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07

end Li2Lean.P0.Q11Data
end
