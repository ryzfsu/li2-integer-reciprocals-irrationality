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
def q11LiteralS003G038082T : Rat := ((240727813 : Rat) / 1000000000)
def q11LiteralS003G038082C : Rat := ((942050120048237031 : Rat) / 1057949879951762969)
def q11LiteralS003G038082S : Rat := ((481455626000000000 : Rat) / 1057949879951762969)
def q11LiteralS003G038082OriginalCells : List Cell := [
      { lo := (19 / 128 : ℚ), hi := (77 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (77 / 512 : ℚ), hi := (39 / 256 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G038082OriginalGroup : Grp :=
  { t := ((240727813 / 1000000000 : ℚ)), cells := q11LiteralS003G038082OriginalCells }
theorem q11LiteralS003G038082OriginalGroup_t : q11LiteralS003G038082OriginalGroup.t = q11LiteralS003G038082T := by
  have hBridge1 : q11LiteralS003G038082OriginalGroup.t = N3.frac (240727813) 1000000000 := by simp only [q11LiteralS003G038082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G038082T = N3.frac (240727813) 1000000000 := by simp only [q11LiteralS003G038082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (240727813 : Int) * 1000000000 = (240727813 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS003G038082OriginalGroup.t = q11LiteralS003G038082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS003G038082OriginalGroup_cells : q11LiteralS003G038082OriginalGroup.cells = q11LiteralS003G038082OriginalCells := rfl
theorem q11LiteralS003G038082C_exact : ContourKit.weierstrassCos q11LiteralS003G038082T = q11LiteralS003G038082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1057949879951762969 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (240727813 : Int) * (240727813 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (240727813 : Int) * (240727813 : Int)) * 1057949879951762969 = (942050120048237031 : Int) * (1000000000 * 1000000000 + (240727813 : Int) * (240727813 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G038082T, q11LiteralS003G038082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 240727813) (d := 1000000000) (e := 942050120048237031) (f := 1057949879951762969) hd hf hq hCross)
theorem q11LiteralS003G038082S_exact : ContourKit.weierstrassSin q11LiteralS003G038082T = q11LiteralS003G038082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1057949879951762969 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (240727813 : Int) * (240727813 : Int)) := by decide +kernel
  have hCross : (2 * (240727813 : Int) * 1000000000) * 1057949879951762969 = (481455626000000000 : Int) * (1000000000 * 1000000000 + (240727813 : Int) * (240727813 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G038082T, q11LiteralS003G038082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 240727813) (d := 1000000000) (e := 481455626000000000) (f := 1057949879951762969) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
