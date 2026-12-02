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
def q11LiteralS001G022082T : Rat := ((11993413 : Rat) / 250000000)
def q11LiteralS001G022082C : Rat := ((62356158044611431 : Rat) / 62643841955388569)
def q11LiteralS001G022082S : Rat := ((5996706500000000 : Rat) / 62643841955388569)
def q11LiteralS001G022082OriginalCells : List Cell := [
      { lo := (31 / 1024 : ℚ), hi := (63 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G022082OriginalGroup : Grp :=
  { t := ((47973652 / 1000000000 : ℚ)), cells := q11LiteralS001G022082OriginalCells }
theorem q11LiteralS001G022082OriginalGroup_t : q11LiteralS001G022082OriginalGroup.t = q11LiteralS001G022082T := by
  have hBridge1 : q11LiteralS001G022082OriginalGroup.t = N3.frac (47973652) 1000000000 := by simp only [q11LiteralS001G022082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G022082T = N3.frac (11993413) 250000000 := by simp only [q11LiteralS001G022082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (47973652 : Int) * 250000000 = (11993413 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G022082OriginalGroup.t = q11LiteralS001G022082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G022082OriginalGroup_cells : q11LiteralS001G022082OriginalGroup.cells = q11LiteralS001G022082OriginalCells := rfl
theorem q11LiteralS001G022082C_exact : ContourKit.weierstrassCos q11LiteralS001G022082T = q11LiteralS001G022082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62643841955388569 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (11993413 : Int) * (11993413 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (11993413 : Int) * (11993413 : Int)) * 62643841955388569 = (62356158044611431 : Int) * (250000000 * 250000000 + (11993413 : Int) * (11993413 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G022082T, q11LiteralS001G022082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 11993413) (d := 250000000) (e := 62356158044611431) (f := 62643841955388569) hd hf hq hCross)
theorem q11LiteralS001G022082S_exact : ContourKit.weierstrassSin q11LiteralS001G022082T = q11LiteralS001G022082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62643841955388569 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (11993413 : Int) * (11993413 : Int)) := by decide +kernel
  have hCross : (2 * (11993413 : Int) * 250000000) * 62643841955388569 = (5996706500000000 : Int) * (250000000 * 250000000 + (11993413 : Int) * (11993413 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G022082T, q11LiteralS001G022082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 11993413) (d := 250000000) (e := 5996706500000000) (f := 62643841955388569) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
