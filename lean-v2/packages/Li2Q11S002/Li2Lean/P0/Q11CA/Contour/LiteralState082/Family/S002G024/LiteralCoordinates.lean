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
def q11LiteralS002G024082T : Rat := ((8032257 : Rat) / 100000000)
def q11LiteralS002G024082C : Rat := ((9935482847485951 : Rat) / 10064517152514049)
def q11LiteralS002G024082S : Rat := ((1606451400000000 : Rat) / 10064517152514049)
def q11LiteralS002G024082OriginalCells : List Cell := [
      { lo := (13 / 256 : ℚ), hi := (105 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G024082OriginalGroup : Grp :=
  { t := ((80322570 / 1000000000 : ℚ)), cells := q11LiteralS002G024082OriginalCells }
theorem q11LiteralS002G024082OriginalGroup_t : q11LiteralS002G024082OriginalGroup.t = q11LiteralS002G024082T := by
  have hBridge1 : q11LiteralS002G024082OriginalGroup.t = N3.frac (80322570) 1000000000 := by simp only [q11LiteralS002G024082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G024082T = N3.frac (8032257) 100000000 := by simp only [q11LiteralS002G024082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (80322570 : Int) * 100000000 = (8032257 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G024082OriginalGroup.t = q11LiteralS002G024082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G024082OriginalGroup_cells : q11LiteralS002G024082OriginalGroup.cells = q11LiteralS002G024082OriginalCells := rfl
theorem q11LiteralS002G024082C_exact : ContourKit.weierstrassCos q11LiteralS002G024082T = q11LiteralS002G024082C := by
  have hd : (0 : Int) < 100000000 := by decide +kernel
  have hf : (0 : Int) < 10064517152514049 := by decide +kernel
  have hq : (0 : Int) < (100000000 * 100000000 + (8032257 : Int) * (8032257 : Int)) := by decide +kernel
  have hCross : (100000000 * 100000000 - (8032257 : Int) * (8032257 : Int)) * 10064517152514049 = (9935482847485951 : Int) * (100000000 * 100000000 + (8032257 : Int) * (8032257 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G024082T, q11LiteralS002G024082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 8032257) (d := 100000000) (e := 9935482847485951) (f := 10064517152514049) hd hf hq hCross)
theorem q11LiteralS002G024082S_exact : ContourKit.weierstrassSin q11LiteralS002G024082T = q11LiteralS002G024082S := by
  have hd : (0 : Int) < 100000000 := by decide +kernel
  have hf : (0 : Int) < 10064517152514049 := by decide +kernel
  have hq : (0 : Int) < (100000000 * 100000000 + (8032257 : Int) * (8032257 : Int)) := by decide +kernel
  have hCross : (2 * (8032257 : Int) * 100000000) * 10064517152514049 = (1606451400000000 : Int) * (100000000 * 100000000 + (8032257 : Int) * (8032257 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G024082T, q11LiteralS002G024082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 8032257) (d := 100000000) (e := 1606451400000000) (f := 10064517152514049) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
