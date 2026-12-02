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
def q11LiteralS003G032082T : Rat := ((101051837 : Rat) / 500000000)
def q11LiteralS003G032082C : Rat := ((239788526238925431 : Rat) / 260211473761074569)
def q11LiteralS003G032082S : Rat := ((101051837000000000 : Rat) / 260211473761074569)
def q11LiteralS003G032082OriginalCells : List Cell := [
      { lo := (1 / 8 : ℚ), hi := (65 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (65 / 512 : ℚ), hi := (33 / 256 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G032082OriginalGroup : Grp :=
  { t := ((202103674 / 1000000000 : ℚ)), cells := q11LiteralS003G032082OriginalCells }
theorem q11LiteralS003G032082OriginalGroup_t : q11LiteralS003G032082OriginalGroup.t = q11LiteralS003G032082T := by
  have hBridge1 : q11LiteralS003G032082OriginalGroup.t = N3.frac (202103674) 1000000000 := by simp only [q11LiteralS003G032082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G032082T = N3.frac (101051837) 500000000 := by simp only [q11LiteralS003G032082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (202103674 : Int) * 500000000 = (101051837 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G032082OriginalGroup.t = q11LiteralS003G032082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G032082OriginalGroup_cells : q11LiteralS003G032082OriginalGroup.cells = q11LiteralS003G032082OriginalCells := rfl
theorem q11LiteralS003G032082C_exact : ContourKit.weierstrassCos q11LiteralS003G032082T = q11LiteralS003G032082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 260211473761074569 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (101051837 : Int) * (101051837 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (101051837 : Int) * (101051837 : Int)) * 260211473761074569 = (239788526238925431 : Int) * (500000000 * 500000000 + (101051837 : Int) * (101051837 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G032082T, q11LiteralS003G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 101051837) (d := 500000000) (e := 239788526238925431) (f := 260211473761074569) hd hf hq hCross)
theorem q11LiteralS003G032082S_exact : ContourKit.weierstrassSin q11LiteralS003G032082T = q11LiteralS003G032082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 260211473761074569 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (101051837 : Int) * (101051837 : Int)) := by decide +kernel
  have hCross : (2 * (101051837 : Int) * 500000000) * 260211473761074569 = (101051837000000000 : Int) * (500000000 * 500000000 + (101051837 : Int) * (101051837 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G032082T, q11LiteralS003G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 101051837) (d := 500000000) (e := 101051837000000000) (f := 260211473761074569) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
