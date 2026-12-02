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
def q11LiteralS003G018082T : Rat := ((131132343 : Rat) / 1000000000)
def q11LiteralS003G018082C : Rat := ((982804308619330351 : Rat) / 1017195691380669649)
def q11LiteralS003G018082S : Rat := ((262264686000000000 : Rat) / 1017195691380669649)
def q11LiteralS003G018082OriginalCells : List Cell := [
      { lo := (21 / 256 : ℚ), hi := (43 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G018082OriginalGroup : Grp :=
  { t := ((131132343 / 1000000000 : ℚ)), cells := q11LiteralS003G018082OriginalCells }
theorem q11LiteralS003G018082OriginalGroup_t : q11LiteralS003G018082OriginalGroup.t = q11LiteralS003G018082T := by
  have hBridge1 : q11LiteralS003G018082OriginalGroup.t = N3.frac (131132343) 1000000000 := by simp only [q11LiteralS003G018082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G018082T = N3.frac (131132343) 1000000000 := by simp only [q11LiteralS003G018082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (131132343 : Int) * 1000000000 = (131132343 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS003G018082OriginalGroup.t = q11LiteralS003G018082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS003G018082OriginalGroup_cells : q11LiteralS003G018082OriginalGroup.cells = q11LiteralS003G018082OriginalCells := rfl
theorem q11LiteralS003G018082C_exact : ContourKit.weierstrassCos q11LiteralS003G018082T = q11LiteralS003G018082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1017195691380669649 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (131132343 : Int) * (131132343 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (131132343 : Int) * (131132343 : Int)) * 1017195691380669649 = (982804308619330351 : Int) * (1000000000 * 1000000000 + (131132343 : Int) * (131132343 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G018082T, q11LiteralS003G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 131132343) (d := 1000000000) (e := 982804308619330351) (f := 1017195691380669649) hd hf hq hCross)
theorem q11LiteralS003G018082S_exact : ContourKit.weierstrassSin q11LiteralS003G018082T = q11LiteralS003G018082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1017195691380669649 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (131132343 : Int) * (131132343 : Int)) := by decide +kernel
  have hCross : (2 * (131132343 : Int) * 1000000000) * 1017195691380669649 = (262264686000000000 : Int) * (1000000000 * 1000000000 + (131132343 : Int) * (131132343 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G018082T, q11LiteralS003G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 131132343) (d := 1000000000) (e := 262264686000000000) (f := 1017195691380669649) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
