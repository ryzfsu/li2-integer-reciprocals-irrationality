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
def q11LiteralS001G014082T : Rat := ((2091267 : Rat) / 50000000)
def q11LiteralS001G014082C : Rat := ((2495626602334711 : Rat) / 2504373397665289)
def q11LiteralS001G014082S : Rat := ((209126700000000 : Rat) / 2504373397665289)
def q11LiteralS001G014082OriginalCells : List Cell := [
      { lo := (27 / 1024 : ℚ), hi := (55 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G014082OriginalGroup : Grp :=
  { t := ((41825340 / 1000000000 : ℚ)), cells := q11LiteralS001G014082OriginalCells }
theorem q11LiteralS001G014082OriginalGroup_t : q11LiteralS001G014082OriginalGroup.t = q11LiteralS001G014082T := by
  have hBridge1 : q11LiteralS001G014082OriginalGroup.t = N3.frac (41825340) 1000000000 := by simp only [q11LiteralS001G014082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G014082T = N3.frac (2091267) 50000000 := by simp only [q11LiteralS001G014082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (50000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (41825340 : Int) * 50000000 = (2091267 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G014082OriginalGroup.t = q11LiteralS001G014082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G014082OriginalGroup_cells : q11LiteralS001G014082OriginalGroup.cells = q11LiteralS001G014082OriginalCells := rfl
theorem q11LiteralS001G014082C_exact : ContourKit.weierstrassCos q11LiteralS001G014082T = q11LiteralS001G014082C := by
  have hd : (0 : Int) < 50000000 := by decide +kernel
  have hf : (0 : Int) < 2504373397665289 := by decide +kernel
  have hq : (0 : Int) < (50000000 * 50000000 + (2091267 : Int) * (2091267 : Int)) := by decide +kernel
  have hCross : (50000000 * 50000000 - (2091267 : Int) * (2091267 : Int)) * 2504373397665289 = (2495626602334711 : Int) * (50000000 * 50000000 + (2091267 : Int) * (2091267 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G014082T, q11LiteralS001G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 2091267) (d := 50000000) (e := 2495626602334711) (f := 2504373397665289) hd hf hq hCross)
theorem q11LiteralS001G014082S_exact : ContourKit.weierstrassSin q11LiteralS001G014082T = q11LiteralS001G014082S := by
  have hd : (0 : Int) < 50000000 := by decide +kernel
  have hf : (0 : Int) < 2504373397665289 := by decide +kernel
  have hq : (0 : Int) < (50000000 * 50000000 + (2091267 : Int) * (2091267 : Int)) := by decide +kernel
  have hCross : (2 * (2091267 : Int) * 50000000) * 2504373397665289 = (209126700000000 : Int) * (50000000 * 50000000 + (2091267 : Int) * (2091267 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G014082T, q11LiteralS001G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 2091267) (d := 50000000) (e := 209126700000000) (f := 2504373397665289) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
