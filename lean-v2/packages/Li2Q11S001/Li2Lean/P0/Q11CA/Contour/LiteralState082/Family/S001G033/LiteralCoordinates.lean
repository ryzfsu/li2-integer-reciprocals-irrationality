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
def q11LiteralS001G033082T : Rat := ((56433589 : Rat) / 1000000000)
def q11LiteralS001G033082C : Rat := ((996815250032579079 : Rat) / 1003184749967420921)
def q11LiteralS001G033082S : Rat := ((112867178000000000 : Rat) / 1003184749967420921)
def q11LiteralS001G033082OriginalCells : List Cell := [
      { lo := (73 / 2048 : ℚ), hi := (37 / 1024 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G033082OriginalGroup : Grp :=
  { t := ((56433589 / 1000000000 : ℚ)), cells := q11LiteralS001G033082OriginalCells }
theorem q11LiteralS001G033082OriginalGroup_t : q11LiteralS001G033082OriginalGroup.t = q11LiteralS001G033082T := by
  have hBridge1 : q11LiteralS001G033082OriginalGroup.t = N3.frac (56433589) 1000000000 := by simp only [q11LiteralS001G033082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G033082T = N3.frac (56433589) 1000000000 := by simp only [q11LiteralS001G033082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (56433589 : Int) * 1000000000 = (56433589 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS001G033082OriginalGroup.t = q11LiteralS001G033082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS001G033082OriginalGroup_cells : q11LiteralS001G033082OriginalGroup.cells = q11LiteralS001G033082OriginalCells := rfl
theorem q11LiteralS001G033082C_exact : ContourKit.weierstrassCos q11LiteralS001G033082T = q11LiteralS001G033082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1003184749967420921 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (56433589 : Int) * (56433589 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (56433589 : Int) * (56433589 : Int)) * 1003184749967420921 = (996815250032579079 : Int) * (1000000000 * 1000000000 + (56433589 : Int) * (56433589 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G033082T, q11LiteralS001G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 56433589) (d := 1000000000) (e := 996815250032579079) (f := 1003184749967420921) hd hf hq hCross)
theorem q11LiteralS001G033082S_exact : ContourKit.weierstrassSin q11LiteralS001G033082T = q11LiteralS001G033082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1003184749967420921 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (56433589 : Int) * (56433589 : Int)) := by decide +kernel
  have hCross : (2 * (56433589 : Int) * 1000000000) * 1003184749967420921 = (112867178000000000 : Int) * (1000000000 * 1000000000 + (56433589 : Int) * (56433589 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G033082T, q11LiteralS001G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 56433589) (d := 1000000000) (e := 112867178000000000) (f := 1003184749967420921) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
