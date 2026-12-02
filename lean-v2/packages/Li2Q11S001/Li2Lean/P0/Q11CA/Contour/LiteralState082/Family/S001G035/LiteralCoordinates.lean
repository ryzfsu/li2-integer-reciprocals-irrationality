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
def q11LiteralS001G035082T : Rat := ((57972589 : Rat) / 1000000000)
def q11LiteralS001G035082C : Rat := ((996639178924637079 : Rat) / 1003360821075362921)
def q11LiteralS001G035082S : Rat := ((115945178000000000 : Rat) / 1003360821075362921)
def q11LiteralS001G035082OriginalCells : List Cell := [
      { lo := (75 / 2048 : ℚ), hi := (19 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G035082OriginalGroup : Grp :=
  { t := ((57972589 / 1000000000 : ℚ)), cells := q11LiteralS001G035082OriginalCells }
theorem q11LiteralS001G035082OriginalGroup_t : q11LiteralS001G035082OriginalGroup.t = q11LiteralS001G035082T := by
  have hBridge1 : q11LiteralS001G035082OriginalGroup.t = N3.frac (57972589) 1000000000 := by simp only [q11LiteralS001G035082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G035082T = N3.frac (57972589) 1000000000 := by simp only [q11LiteralS001G035082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (57972589 : Int) * 1000000000 = (57972589 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS001G035082OriginalGroup.t = q11LiteralS001G035082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS001G035082OriginalGroup_cells : q11LiteralS001G035082OriginalGroup.cells = q11LiteralS001G035082OriginalCells := rfl
theorem q11LiteralS001G035082C_exact : ContourKit.weierstrassCos q11LiteralS001G035082T = q11LiteralS001G035082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1003360821075362921 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (57972589 : Int) * (57972589 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (57972589 : Int) * (57972589 : Int)) * 1003360821075362921 = (996639178924637079 : Int) * (1000000000 * 1000000000 + (57972589 : Int) * (57972589 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G035082T, q11LiteralS001G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 57972589) (d := 1000000000) (e := 996639178924637079) (f := 1003360821075362921) hd hf hq hCross)
theorem q11LiteralS001G035082S_exact : ContourKit.weierstrassSin q11LiteralS001G035082T = q11LiteralS001G035082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1003360821075362921 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (57972589 : Int) * (57972589 : Int)) := by decide +kernel
  have hCross : (2 * (57972589 : Int) * 1000000000) * 1003360821075362921 = (115945178000000000 : Int) * (1000000000 * 1000000000 + (57972589 : Int) * (57972589 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G035082T, q11LiteralS001G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 57972589) (d := 1000000000) (e := 115945178000000000) (f := 1003360821075362921) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
