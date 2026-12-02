/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.FourierState081
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
import Li2Lean.P0.Q11CA.Contour.LiteralState082.N3CoordinateBridge
public import N3IntBridge
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11LiteralS001G023082T : Rat := ((12185609 : Rat) / 250000000)
def q11LiteralS001G023082C : Rat := ((62351510933299119 : Rat) / 62648489066700881)
def q11LiteralS001G023082S : Rat := ((6092804500000000 : Rat) / 62648489066700881)
def q11LiteralS001G023082OriginalCells : List Cell := [
      { lo := (63 / 2048 : ℚ), hi := (1 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G023082OriginalGroup : Grp :=
  { t := ((48742436 / 1000000000 : ℚ)), cells := q11LiteralS001G023082OriginalCells }
theorem q11LiteralS001G023082OriginalGroup_t : q11LiteralS001G023082OriginalGroup.t = q11LiteralS001G023082T := by
  have hBridge1 : q11LiteralS001G023082OriginalGroup.t = N3.frac (48742436) 1000000000 := by simp only [q11LiteralS001G023082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G023082T = N3.frac (12185609) 250000000 := by simp only [q11LiteralS001G023082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (48742436 : Int) * 250000000 = (12185609 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G023082OriginalGroup.t = q11LiteralS001G023082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G023082OriginalGroup_cells : q11LiteralS001G023082OriginalGroup.cells = q11LiteralS001G023082OriginalCells := rfl
theorem q11LiteralS001G023082C_exact : ContourKit.weierstrassCos q11LiteralS001G023082T = q11LiteralS001G023082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62648489066700881 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (12185609 : Int) * (12185609 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (12185609 : Int) * (12185609 : Int)) * 62648489066700881 = (62351510933299119 : Int) * (250000000 * 250000000 + (12185609 : Int) * (12185609 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G023082T, q11LiteralS001G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 12185609) (d := 250000000) (e := 62351510933299119) (f := 62648489066700881) hd hf hq hCross)
theorem q11LiteralS001G023082S_exact : ContourKit.weierstrassSin q11LiteralS001G023082T = q11LiteralS001G023082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62648489066700881 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (12185609 : Int) * (12185609 : Int)) := by decide +kernel
  have hCross : (2 * (12185609 : Int) * 250000000) * 62648489066700881 = (6092804500000000 : Int) * (250000000 * 250000000 + (12185609 : Int) * (12185609 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G023082T, q11LiteralS001G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 12185609) (d := 250000000) (e := 6092804500000000) (f := 62648489066700881) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
