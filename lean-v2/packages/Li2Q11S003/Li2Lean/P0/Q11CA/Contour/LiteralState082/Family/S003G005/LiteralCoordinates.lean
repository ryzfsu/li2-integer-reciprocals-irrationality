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
def q11LiteralS003G005082T : Rat := ((9655569 : Rat) / 100000000)
def q11LiteralS003G005082C : Rat := ((9906769987286239 : Rat) / 10093230012713761)
def q11LiteralS003G005082S : Rat := ((1931113800000000 : Rat) / 10093230012713761)
def q11LiteralS003G005082OriginalCells : List Cell := [
      { lo := (125 / 2048 : ℚ), hi := (63 / 1024 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G005082OriginalGroup : Grp :=
  { t := ((96555690 / 1000000000 : ℚ)), cells := q11LiteralS003G005082OriginalCells }
theorem q11LiteralS003G005082OriginalGroup_t : q11LiteralS003G005082OriginalGroup.t = q11LiteralS003G005082T := by
  have hBridge1 : q11LiteralS003G005082OriginalGroup.t = N3.frac (96555690) 1000000000 := by simp only [q11LiteralS003G005082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G005082T = N3.frac (9655569) 100000000 := by simp only [q11LiteralS003G005082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (96555690 : Int) * 100000000 = (9655569 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G005082OriginalGroup.t = q11LiteralS003G005082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G005082OriginalGroup_cells : q11LiteralS003G005082OriginalGroup.cells = q11LiteralS003G005082OriginalCells := rfl
theorem q11LiteralS003G005082C_exact : ContourKit.weierstrassCos q11LiteralS003G005082T = q11LiteralS003G005082C := by
  have hd : (0 : Int) < 100000000 := by decide +kernel
  have hf : (0 : Int) < 10093230012713761 := by decide +kernel
  have hq : (0 : Int) < (100000000 * 100000000 + (9655569 : Int) * (9655569 : Int)) := by decide +kernel
  have hCross : (100000000 * 100000000 - (9655569 : Int) * (9655569 : Int)) * 10093230012713761 = (9906769987286239 : Int) * (100000000 * 100000000 + (9655569 : Int) * (9655569 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G005082T, q11LiteralS003G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 9655569) (d := 100000000) (e := 9906769987286239) (f := 10093230012713761) hd hf hq hCross)
theorem q11LiteralS003G005082S_exact : ContourKit.weierstrassSin q11LiteralS003G005082T = q11LiteralS003G005082S := by
  have hd : (0 : Int) < 100000000 := by decide +kernel
  have hf : (0 : Int) < 10093230012713761 := by decide +kernel
  have hq : (0 : Int) < (100000000 * 100000000 + (9655569 : Int) * (9655569 : Int)) := by decide +kernel
  have hCross : (2 * (9655569 : Int) * 100000000) * 10093230012713761 = (1931113800000000 : Int) * (100000000 * 100000000 + (9655569 : Int) * (9655569 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G005082T, q11LiteralS003G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 9655569) (d := 100000000) (e := 1931113800000000) (f := 10093230012713761) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
