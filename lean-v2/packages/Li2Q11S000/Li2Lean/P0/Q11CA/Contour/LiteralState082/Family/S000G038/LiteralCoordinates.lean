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
def q11LiteralS000G038082T : Rat := ((7384429 : Rat) / 250000000)
def q11LiteralS000G038082C : Rat := ((62445470208343959 : Rat) / 62554529791656041)
def q11LiteralS000G038082S : Rat := ((3692214500000000 : Rat) / 62554529791656041)
def q11LiteralS000G038082OriginalCells : List Cell := [
      { lo := (19 / 1024 : ℚ), hi := (39 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS000G038082OriginalGroup : Grp :=
  { t := ((29537716 / 1000000000 : ℚ)), cells := q11LiteralS000G038082OriginalCells }
theorem q11LiteralS000G038082OriginalGroup_t : q11LiteralS000G038082OriginalGroup.t = q11LiteralS000G038082T := by
  have hBridge1 : q11LiteralS000G038082OriginalGroup.t = N3.frac (29537716) 1000000000 := by simp only [q11LiteralS000G038082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS000G038082T = N3.frac (7384429) 250000000 := by simp only [q11LiteralS000G038082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (29537716 : Int) * 250000000 = (7384429 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS000G038082OriginalGroup.t = q11LiteralS000G038082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS000G038082OriginalGroup_cells : q11LiteralS000G038082OriginalGroup.cells = q11LiteralS000G038082OriginalCells := rfl
theorem q11LiteralS000G038082C_exact : ContourKit.weierstrassCos q11LiteralS000G038082T = q11LiteralS000G038082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62554529791656041 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (7384429 : Int) * (7384429 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (7384429 : Int) * (7384429 : Int)) * 62554529791656041 = (62445470208343959 : Int) * (250000000 * 250000000 + (7384429 : Int) * (7384429 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G038082T, q11LiteralS000G038082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 7384429) (d := 250000000) (e := 62445470208343959) (f := 62554529791656041) hd hf hq hCross)
theorem q11LiteralS000G038082S_exact : ContourKit.weierstrassSin q11LiteralS000G038082T = q11LiteralS000G038082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62554529791656041 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (7384429 : Int) * (7384429 : Int)) := by decide +kernel
  have hCross : (2 * (7384429 : Int) * 250000000) * 62554529791656041 = (3692214500000000 : Int) * (250000000 * 250000000 + (7384429 : Int) * (7384429 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G038082T, q11LiteralS000G038082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 7384429) (d := 250000000) (e := 3692214500000000) (f := 62554529791656041) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
