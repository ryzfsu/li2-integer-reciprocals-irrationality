/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.FourierState081
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
public import N3IntBridge
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11LiteralS005G020082T : Rat := ((1927394157 : Rat) / 1000000000)
def q11LiteralS005G020082C : Rat := ((-2714848236437740649 : Rat) / 4714848236437740649)
def q11LiteralS005G020082S : Rat := ((3854788314000000000 : Rat) / 4714848236437740649)
def q11LiteralS005G020082OriginalCells : List Cell := [
      { lo := (11 / 16 : ℚ), hi := (89 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (89 / 128 : ℚ), hi := (45 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G020082OriginalGroup : Grp :=
  { t := ((1927394157 / 1000000000 : ℚ)), cells := q11LiteralS005G020082OriginalCells }
theorem q11LiteralS005G020082OriginalGroup_t : q11LiteralS005G020082OriginalGroup.t = q11LiteralS005G020082T := by
  have hCoord0 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hCoord1 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hCoord2 : (1927394157 : Int) * (1000000000) = (1927394157) * (1000000000) := by decide +kernel
  have hCoordEq : Li2Lean.P0.Q11Data.N3.frac (1927394157) (1000000000) = Li2Lean.P0.Q11Data.N3.frac (1927394157) (1000000000) := Li2Lean.P0.Q11Data.N3.eq hCoord0 hCoord1 hCoord2
  simpa only [q11LiteralS005G020082OriginalGroup, q11LiteralS005G020082T, Li2Lean.P0.Q11Data.N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using hCoordEq
theorem q11LiteralS005G020082OriginalGroup_cells : q11LiteralS005G020082OriginalGroup.cells = q11LiteralS005G020082OriginalCells := rfl
theorem q11LiteralS005G020082C_exact : ContourKit.weierstrassCos q11LiteralS005G020082T = q11LiteralS005G020082C := by
  have hN3T : q11LiteralS005G020082T = Li2Lean.P0.Q11Data.N3.frac (1927394157) (1000000000) := by
    unfold q11LiteralS005G020082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G020082C = Li2Lean.P0.Q11Data.N3.frac (-2714848236437740649) (4714848236437740649) := by
    unfold q11LiteralS005G020082C Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (1927394157 : Int) * (1927394157) * (1000000000000000000) = (3714848236437740649) * (1000000000) * (1000000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (1927394157) (1000000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (3714848236437740649) (1000000000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (1000000000000000000) + (3714848236437740649) * 1) * (1000000000000000000) = (4714848236437740649) * 1 * (1000000000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (3714848236437740649) (1000000000000000000) = Li2Lean.P0.Q11Data.N3.frac (4714848236437740649) (1000000000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : ((1 : Int) * (1000000000000000000) - (3714848236437740649) * 1) * (1000000000000000000) = (-2714848236437740649) * 1 * (1000000000000000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (1) (1) - Li2Lean.P0.Q11Data.N3.frac (3714848236437740649) (1000000000000000000) = Li2Lean.P0.Q11Data.N3.frac (-2714848236437740649) (1000000000000000000) := Li2Lean.P0.Q11Data.N3.sub hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf05
  have hN3Leaf06 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (-2714848236437740649 : Int) * (1000000000000000000) * (4714848236437740649) = (-2714848236437740649) * (1000000000000000000) * (4714848236437740649) := by decide +kernel
  unfold ContourKit.weierstrassCos
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf01 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07
theorem q11LiteralS005G020082S_exact : ContourKit.weierstrassSin q11LiteralS005G020082T = q11LiteralS005G020082S := by
  have hN3T : q11LiteralS005G020082T = Li2Lean.P0.Q11Data.N3.frac (1927394157) (1000000000) := by
    unfold q11LiteralS005G020082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G020082S = Li2Lean.P0.Q11Data.N3.frac (3854788314000000000) (4714848236437740649) := by
    unfold q11LiteralS005G020082S Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (1927394157 : Int) * (1927394157) * (1000000000000000000) = (3714848236437740649) * (1000000000) * (1000000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (1927394157) (1000000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (3714848236437740649) (1000000000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (1000000000000000000) + (3714848236437740649) * 1) * (1000000000000000000) = (4714848236437740649) * 1 * (1000000000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (3714848236437740649) (1000000000000000000) = Li2Lean.P0.Q11Data.N3.frac (4714848236437740649) (1000000000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : (2 : Int) * (1927394157) * (1000000000) = (3854788314) * 1 * (1000000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (2) (1) * Li2Lean.P0.Q11Data.N3.frac (1927394157) (1000000000) = Li2Lean.P0.Q11Data.N3.frac (3854788314) (1000000000) := Li2Lean.P0.Q11Data.N3.mul hN3Leaf03 hN3Leaf00 hN3Leaf00 hN3Leaf05
  have hN3Leaf06 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (3854788314 : Int) * (1000000000000000000) * (4714848236437740649) = (3854788314000000000) * (1000000000) * (4714848236437740649) := by decide +kernel
  unfold ContourKit.weierstrassSin
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [show (2 : Rat) = Li2Lean.P0.Q11Data.N3.frac (2) (1) from Li2Lean.P0.Q11Data.N3.ofInt 2]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf00 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07

end Li2Lean.P0.Q11Data
end
