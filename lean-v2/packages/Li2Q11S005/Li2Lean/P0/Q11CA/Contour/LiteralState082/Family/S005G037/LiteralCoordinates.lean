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
def q11LiteralS005G037082T : Rat := ((406925199 : Rat) / 25000000)
def q11LiteralS005G037082C : Rat := ((-164963117581189601 : Rat) / 166213117581189601)
def q11LiteralS005G037082S : Rat := ((20346259950000000 : Rat) / 166213117581189601)
def q11LiteralS005G037082OriginalCells : List Cell := [
      { lo := (61 / 64 : ℚ), hi := (123 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (123 / 128 : ℚ), hi := (31 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G037082OriginalGroup : Grp :=
  { t := ((16277007960 / 1000000000 : ℚ)), cells := q11LiteralS005G037082OriginalCells }
theorem q11LiteralS005G037082OriginalGroup_t : q11LiteralS005G037082OriginalGroup.t = q11LiteralS005G037082T := by
  have hBridge1 : q11LiteralS005G037082OriginalGroup.t = N3.frac (16277007960) (1000000000) := by simp only [q11LiteralS005G037082OriginalGroup, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G037082T = N3.frac (406925199) (25000000) := by simp only [q11LiteralS005G037082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16277007960 : Int) * 25000000 = (406925199 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G037082OriginalGroup.t = q11LiteralS005G037082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11LiteralS005G037082OriginalGroup_cells : q11LiteralS005G037082OriginalGroup.cells = q11LiteralS005G037082OriginalCells := rfl
theorem q11LiteralS005G037082C_exact : ContourKit.weierstrassCos q11LiteralS005G037082T = q11LiteralS005G037082C := by
  have hN3T : q11LiteralS005G037082T = Li2Lean.P0.Q11Data.N3.frac (406925199) (25000000) := by
    unfold q11LiteralS005G037082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G037082C = Li2Lean.P0.Q11Data.N3.frac (-164963117581189601) (166213117581189601) := by
    unfold q11LiteralS005G037082C Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (625000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (406925199 : Int) * (406925199) * (625000000000000) = (165588117581189601) * (25000000) * (25000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (406925199) (25000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (165588117581189601) (625000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (625000000000000) + (165588117581189601) * 1) * (625000000000000) = (166213117581189601) * 1 * (625000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (165588117581189601) (625000000000000) = Li2Lean.P0.Q11Data.N3.frac (166213117581189601) (625000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : ((1 : Int) * (625000000000000) - (165588117581189601) * 1) * (625000000000000) = (-164963117581189601) * 1 * (625000000000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (1) (1) - Li2Lean.P0.Q11Data.N3.frac (165588117581189601) (625000000000000) = Li2Lean.P0.Q11Data.N3.frac (-164963117581189601) (625000000000000) := Li2Lean.P0.Q11Data.N3.sub hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf05
  have hN3Leaf06 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (-164963117581189601 : Int) * (625000000000000) * (166213117581189601) = (-164963117581189601) * (625000000000000) * (166213117581189601) := by decide +kernel
  unfold ContourKit.weierstrassCos
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf01 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07
theorem q11LiteralS005G037082S_exact : ContourKit.weierstrassSin q11LiteralS005G037082T = q11LiteralS005G037082S := by
  have hN3T : q11LiteralS005G037082T = Li2Lean.P0.Q11Data.N3.frac (406925199) (25000000) := by
    unfold q11LiteralS005G037082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G037082S = Li2Lean.P0.Q11Data.N3.frac (20346259950000000) (166213117581189601) := by
    unfold q11LiteralS005G037082S Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (625000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (406925199 : Int) * (406925199) * (625000000000000) = (165588117581189601) * (25000000) * (25000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (406925199) (25000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (165588117581189601) (625000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (625000000000000) + (165588117581189601) * 1) * (625000000000000) = (166213117581189601) * 1 * (625000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (165588117581189601) (625000000000000) = Li2Lean.P0.Q11Data.N3.frac (166213117581189601) (625000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : (2 : Int) * (406925199) * (25000000) = (813850398) * 1 * (25000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (2) (1) * Li2Lean.P0.Q11Data.N3.frac (406925199) (25000000) = Li2Lean.P0.Q11Data.N3.frac (813850398) (25000000) := Li2Lean.P0.Q11Data.N3.mul hN3Leaf03 hN3Leaf00 hN3Leaf00 hN3Leaf05
  have hN3Leaf06 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (813850398 : Int) * (625000000000000) * (166213117581189601) = (20346259950000000) * (25000000) * (166213117581189601) := by decide +kernel
  unfold ContourKit.weierstrassSin
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [show (2 : Rat) = Li2Lean.P0.Q11Data.N3.frac (2) (1) from Li2Lean.P0.Q11Data.N3.ofInt 2]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf00 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07

end Li2Lean.P0.Q11Data
end
