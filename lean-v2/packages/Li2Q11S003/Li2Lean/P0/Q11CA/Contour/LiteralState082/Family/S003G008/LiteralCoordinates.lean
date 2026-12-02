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
def q11LiteralS003G008082T : Rat := ((200081 : Rat) / 2000000)
def q11LiteralS003G008082C : Rat := ((3959967593439 : Rat) / 4040032406561)
def q11LiteralS003G008082S : Rat := ((800324000000 : Rat) / 4040032406561)
def q11LiteralS003G008082OriginalCells : List Cell := [
      { lo := (1 / 16 : ℚ), hi := (33 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G008082OriginalGroup : Grp :=
  { t := ((100040500 / 1000000000 : ℚ)), cells := q11LiteralS003G008082OriginalCells }
theorem q11LiteralS003G008082OriginalGroup_t : q11LiteralS003G008082OriginalGroup.t = q11LiteralS003G008082T := by
  have hBridge1 : q11LiteralS003G008082OriginalGroup.t = N3.frac (100040500) 1000000000 := by simp only [q11LiteralS003G008082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G008082T = N3.frac (200081) 2000000 := by simp only [q11LiteralS003G008082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (2000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (100040500 : Int) * 2000000 = (200081 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G008082OriginalGroup.t = q11LiteralS003G008082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G008082OriginalGroup_cells : q11LiteralS003G008082OriginalGroup.cells = q11LiteralS003G008082OriginalCells := rfl
theorem q11LiteralS003G008082C_exact : ContourKit.weierstrassCos q11LiteralS003G008082T = q11LiteralS003G008082C := by
  have hd : (0 : Int) < 2000000 := by decide +kernel
  have hf : (0 : Int) < 4040032406561 := by decide +kernel
  have hq : (0 : Int) < (2000000 * 2000000 + (200081 : Int) * (200081 : Int)) := by decide +kernel
  have hCross : (2000000 * 2000000 - (200081 : Int) * (200081 : Int)) * 4040032406561 = (3959967593439 : Int) * (2000000 * 2000000 + (200081 : Int) * (200081 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G008082T, q11LiteralS003G008082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 200081) (d := 2000000) (e := 3959967593439) (f := 4040032406561) hd hf hq hCross)
theorem q11LiteralS003G008082S_exact : ContourKit.weierstrassSin q11LiteralS003G008082T = q11LiteralS003G008082S := by
  have hd : (0 : Int) < 2000000 := by decide +kernel
  have hf : (0 : Int) < 4040032406561 := by decide +kernel
  have hq : (0 : Int) < (2000000 * 2000000 + (200081 : Int) * (200081 : Int)) := by decide +kernel
  have hCross : (2 * (200081 : Int) * 2000000) * 4040032406561 = (800324000000 : Int) * (2000000 * 2000000 + (200081 : Int) * (200081 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G008082T, q11LiteralS003G008082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 200081) (d := 2000000) (e := 800324000000) (f := 4040032406561) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
