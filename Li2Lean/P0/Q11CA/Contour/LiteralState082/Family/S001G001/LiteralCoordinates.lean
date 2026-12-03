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
def q11LiteralS001G001082T : Rat := ((6368171 : Rat) / 200000000)
def q11LiteralS001G001082C : Rat := ((39959446398114759 : Rat) / 40040553601885241)
def q11LiteralS001G001082S : Rat := ((2547268400000000 : Rat) / 40040553601885241)
def q11LiteralS001G001082OriginalCells : List Cell := [
      { lo := (41 / 2048 : ℚ), hi := (21 / 1024 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G001082OriginalGroup : Grp :=
  { t := ((31840855 / 1000000000 : ℚ)), cells := q11LiteralS001G001082OriginalCells }
theorem q11LiteralS001G001082OriginalGroup_t : q11LiteralS001G001082OriginalGroup.t = q11LiteralS001G001082T := by
  have hBridge1 : q11LiteralS001G001082OriginalGroup.t = N3.frac (31840855) 1000000000 := by simp only [q11LiteralS001G001082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G001082T = N3.frac (6368171) 200000000 := by simp only [q11LiteralS001G001082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (31840855 : Int) * 200000000 = (6368171 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G001082OriginalGroup.t = q11LiteralS001G001082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G001082OriginalGroup_cells : q11LiteralS001G001082OriginalGroup.cells = q11LiteralS001G001082OriginalCells := rfl
theorem q11LiteralS001G001082C_exact : ContourKit.weierstrassCos q11LiteralS001G001082T = q11LiteralS001G001082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40040553601885241 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (6368171 : Int) * (6368171 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (6368171 : Int) * (6368171 : Int)) * 40040553601885241 = (39959446398114759 : Int) * (200000000 * 200000000 + (6368171 : Int) * (6368171 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G001082T, q11LiteralS001G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 6368171) (d := 200000000) (e := 39959446398114759) (f := 40040553601885241) hd hf hq hCross)
theorem q11LiteralS001G001082S_exact : ContourKit.weierstrassSin q11LiteralS001G001082T = q11LiteralS001G001082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40040553601885241 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (6368171 : Int) * (6368171 : Int)) := by decide +kernel
  have hCross : (2 * (6368171 : Int) * 200000000) * 40040553601885241 = (2547268400000000 : Int) * (200000000 * 200000000 + (6368171 : Int) * (6368171 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G001082T, q11LiteralS001G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 6368171) (d := 200000000) (e := 2547268400000000) (f := 40040553601885241) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
