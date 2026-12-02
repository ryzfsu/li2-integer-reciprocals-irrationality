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
def q11LiteralS002G006082T : Rat := ((33221091 : Rat) / 500000000)
def q11LiteralS002G006082C : Rat := ((248896359112769719 : Rat) / 251103640887230281)
def q11LiteralS002G006082S : Rat := ((33221091000000000 : Rat) / 251103640887230281)
def q11LiteralS002G006082OriginalCells : List Cell := [
      { lo := (43 / 1024 : ℚ), hi := (87 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G006082OriginalGroup : Grp :=
  { t := ((66442182 / 1000000000 : ℚ)), cells := q11LiteralS002G006082OriginalCells }
theorem q11LiteralS002G006082OriginalGroup_t : q11LiteralS002G006082OriginalGroup.t = q11LiteralS002G006082T := by
  have hBridge1 : q11LiteralS002G006082OriginalGroup.t = N3.frac (66442182) 1000000000 := by simp only [q11LiteralS002G006082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G006082T = N3.frac (33221091) 500000000 := by simp only [q11LiteralS002G006082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (66442182 : Int) * 500000000 = (33221091 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G006082OriginalGroup.t = q11LiteralS002G006082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G006082OriginalGroup_cells : q11LiteralS002G006082OriginalGroup.cells = q11LiteralS002G006082OriginalCells := rfl
theorem q11LiteralS002G006082C_exact : ContourKit.weierstrassCos q11LiteralS002G006082T = q11LiteralS002G006082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 251103640887230281 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (33221091 : Int) * (33221091 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (33221091 : Int) * (33221091 : Int)) * 251103640887230281 = (248896359112769719 : Int) * (500000000 * 500000000 + (33221091 : Int) * (33221091 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G006082T, q11LiteralS002G006082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 33221091) (d := 500000000) (e := 248896359112769719) (f := 251103640887230281) hd hf hq hCross)
theorem q11LiteralS002G006082S_exact : ContourKit.weierstrassSin q11LiteralS002G006082T = q11LiteralS002G006082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 251103640887230281 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (33221091 : Int) * (33221091 : Int)) := by decide +kernel
  have hCross : (2 * (33221091 : Int) * 500000000) * 251103640887230281 = (33221091000000000 : Int) * (500000000 * 500000000 + (33221091 : Int) * (33221091 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G006082T, q11LiteralS002G006082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 33221091) (d := 500000000) (e := 33221091000000000) (f := 251103640887230281) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
