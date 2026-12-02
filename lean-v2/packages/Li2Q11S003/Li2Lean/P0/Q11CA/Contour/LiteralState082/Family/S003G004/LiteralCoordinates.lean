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
def q11LiteralS003G004082T : Rat := ((47890803 : Rat) / 500000000)
def q11LiteralS003G004082C : Rat := ((247706470988015191 : Rat) / 252293529011984809)
def q11LiteralS003G004082S : Rat := ((47890803000000000 : Rat) / 252293529011984809)
def q11LiteralS003G004082OriginalCells : List Cell := [
      { lo := (31 / 512 : ℚ), hi := (125 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G004082OriginalGroup : Grp :=
  { t := ((95781606 / 1000000000 : ℚ)), cells := q11LiteralS003G004082OriginalCells }
theorem q11LiteralS003G004082OriginalGroup_t : q11LiteralS003G004082OriginalGroup.t = q11LiteralS003G004082T := by
  have hBridge1 : q11LiteralS003G004082OriginalGroup.t = N3.frac (95781606) 1000000000 := by simp only [q11LiteralS003G004082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G004082T = N3.frac (47890803) 500000000 := by simp only [q11LiteralS003G004082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (95781606 : Int) * 500000000 = (47890803 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G004082OriginalGroup.t = q11LiteralS003G004082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G004082OriginalGroup_cells : q11LiteralS003G004082OriginalGroup.cells = q11LiteralS003G004082OriginalCells := rfl
theorem q11LiteralS003G004082C_exact : ContourKit.weierstrassCos q11LiteralS003G004082T = q11LiteralS003G004082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 252293529011984809 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (47890803 : Int) * (47890803 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (47890803 : Int) * (47890803 : Int)) * 252293529011984809 = (247706470988015191 : Int) * (500000000 * 500000000 + (47890803 : Int) * (47890803 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G004082T, q11LiteralS003G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 47890803) (d := 500000000) (e := 247706470988015191) (f := 252293529011984809) hd hf hq hCross)
theorem q11LiteralS003G004082S_exact : ContourKit.weierstrassSin q11LiteralS003G004082T = q11LiteralS003G004082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 252293529011984809 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (47890803 : Int) * (47890803 : Int)) := by decide +kernel
  have hCross : (2 * (47890803 : Int) * 500000000) * 252293529011984809 = (47890803000000000 : Int) * (500000000 * 500000000 + (47890803 : Int) * (47890803 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G004082T, q11LiteralS003G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 47890803) (d := 500000000) (e := 47890803000000000) (f := 252293529011984809) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
