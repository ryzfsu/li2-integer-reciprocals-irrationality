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
def q11LiteralS002G034082T : Rat := ((22011717 : Rat) / 250000000)
def q11LiteralS002G034082C : Rat := ((62015484314711911 : Rat) / 62984515685288089)
def q11LiteralS002G034082S : Rat := ((11005858500000000 : Rat) / 62984515685288089)
def q11LiteralS002G034082OriginalCells : List Cell := [
      { lo := (57 / 1024 : ℚ), hi := (115 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G034082OriginalGroup : Grp :=
  { t := ((88046868 / 1000000000 : ℚ)), cells := q11LiteralS002G034082OriginalCells }
theorem q11LiteralS002G034082OriginalGroup_t : q11LiteralS002G034082OriginalGroup.t = q11LiteralS002G034082T := by
  have hBridge1 : q11LiteralS002G034082OriginalGroup.t = N3.frac (88046868) 1000000000 := by simp only [q11LiteralS002G034082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G034082T = N3.frac (22011717) 250000000 := by simp only [q11LiteralS002G034082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (88046868 : Int) * 250000000 = (22011717 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G034082OriginalGroup.t = q11LiteralS002G034082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G034082OriginalGroup_cells : q11LiteralS002G034082OriginalGroup.cells = q11LiteralS002G034082OriginalCells := rfl
theorem q11LiteralS002G034082C_exact : ContourKit.weierstrassCos q11LiteralS002G034082T = q11LiteralS002G034082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62984515685288089 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (22011717 : Int) * (22011717 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (22011717 : Int) * (22011717 : Int)) * 62984515685288089 = (62015484314711911 : Int) * (250000000 * 250000000 + (22011717 : Int) * (22011717 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G034082T, q11LiteralS002G034082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 22011717) (d := 250000000) (e := 62015484314711911) (f := 62984515685288089) hd hf hq hCross)
theorem q11LiteralS002G034082S_exact : ContourKit.weierstrassSin q11LiteralS002G034082T = q11LiteralS002G034082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62984515685288089 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (22011717 : Int) * (22011717 : Int)) := by decide +kernel
  have hCross : (2 * (22011717 : Int) * 250000000) * 62984515685288089 = (11005858500000000 : Int) * (250000000 * 250000000 + (22011717 : Int) * (22011717 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G034082T, q11LiteralS002G034082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 22011717) (d := 250000000) (e := 11005858500000000) (f := 62984515685288089) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
