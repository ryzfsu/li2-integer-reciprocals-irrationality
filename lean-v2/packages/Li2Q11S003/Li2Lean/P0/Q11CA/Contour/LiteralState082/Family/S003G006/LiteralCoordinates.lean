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
def q11LiteralS003G006082T : Rat := ((97329889 : Rat) / 1000000000)
def q11LiteralS003G006082C : Rat := ((990526892707247679 : Rat) / 1009473107292752321)
def q11LiteralS003G006082S : Rat := ((194659778000000000 : Rat) / 1009473107292752321)
def q11LiteralS003G006082OriginalCells : List Cell := [
      { lo := (63 / 1024 : ℚ), hi := (127 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G006082OriginalGroup : Grp :=
  { t := ((97329889 / 1000000000 : ℚ)), cells := q11LiteralS003G006082OriginalCells }
theorem q11LiteralS003G006082OriginalGroup_t : q11LiteralS003G006082OriginalGroup.t = q11LiteralS003G006082T := by
  have hBridge1 : q11LiteralS003G006082OriginalGroup.t = N3.frac (97329889) 1000000000 := by simp only [q11LiteralS003G006082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G006082T = N3.frac (97329889) 1000000000 := by simp only [q11LiteralS003G006082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (97329889 : Int) * 1000000000 = (97329889 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS003G006082OriginalGroup.t = q11LiteralS003G006082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS003G006082OriginalGroup_cells : q11LiteralS003G006082OriginalGroup.cells = q11LiteralS003G006082OriginalCells := rfl
theorem q11LiteralS003G006082C_exact : ContourKit.weierstrassCos q11LiteralS003G006082T = q11LiteralS003G006082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1009473107292752321 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (97329889 : Int) * (97329889 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (97329889 : Int) * (97329889 : Int)) * 1009473107292752321 = (990526892707247679 : Int) * (1000000000 * 1000000000 + (97329889 : Int) * (97329889 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G006082T, q11LiteralS003G006082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 97329889) (d := 1000000000) (e := 990526892707247679) (f := 1009473107292752321) hd hf hq hCross)
theorem q11LiteralS003G006082S_exact : ContourKit.weierstrassSin q11LiteralS003G006082T = q11LiteralS003G006082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1009473107292752321 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (97329889 : Int) * (97329889 : Int)) := by decide +kernel
  have hCross : (2 * (97329889 : Int) * 1000000000) * 1009473107292752321 = (194659778000000000 : Int) * (1000000000 * 1000000000 + (97329889 : Int) * (97329889 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G006082T, q11LiteralS003G006082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 97329889) (d := 1000000000) (e := 194659778000000000) (f := 1009473107292752321) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
