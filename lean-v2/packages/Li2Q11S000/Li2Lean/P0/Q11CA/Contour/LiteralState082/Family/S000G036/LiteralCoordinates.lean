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
def q11LiteralS000G036082T : Rat := ((5600493 : Rat) / 200000000)
def q11LiteralS000G036082C : Rat := ((39968634478156951 : Rat) / 40031365521843049)
def q11LiteralS000G036082S : Rat := ((2240197200000000 : Rat) / 40031365521843049)
def q11LiteralS000G036082OriginalCells : List Cell := [
      { lo := (9 / 512 : ℚ), hi := (37 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS000G036082OriginalGroup : Grp :=
  { t := ((28002465 / 1000000000 : ℚ)), cells := q11LiteralS000G036082OriginalCells }
theorem q11LiteralS000G036082OriginalGroup_t : q11LiteralS000G036082OriginalGroup.t = q11LiteralS000G036082T := by
  have hBridge1 : q11LiteralS000G036082OriginalGroup.t = N3.frac (28002465) 1000000000 := by simp only [q11LiteralS000G036082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS000G036082T = N3.frac (5600493) 200000000 := by simp only [q11LiteralS000G036082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (28002465 : Int) * 200000000 = (5600493 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS000G036082OriginalGroup.t = q11LiteralS000G036082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS000G036082OriginalGroup_cells : q11LiteralS000G036082OriginalGroup.cells = q11LiteralS000G036082OriginalCells := rfl
theorem q11LiteralS000G036082C_exact : ContourKit.weierstrassCos q11LiteralS000G036082T = q11LiteralS000G036082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40031365521843049 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (5600493 : Int) * (5600493 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (5600493 : Int) * (5600493 : Int)) * 40031365521843049 = (39968634478156951 : Int) * (200000000 * 200000000 + (5600493 : Int) * (5600493 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G036082T, q11LiteralS000G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 5600493) (d := 200000000) (e := 39968634478156951) (f := 40031365521843049) hd hf hq hCross)
theorem q11LiteralS000G036082S_exact : ContourKit.weierstrassSin q11LiteralS000G036082T = q11LiteralS000G036082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40031365521843049 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (5600493 : Int) * (5600493 : Int)) := by decide +kernel
  have hCross : (2 * (5600493 : Int) * 200000000) * 40031365521843049 = (2240197200000000 : Int) * (200000000 * 200000000 + (5600493 : Int) * (5600493 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G036082T, q11LiteralS000G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 5600493) (d := 200000000) (e := 2240197200000000) (f := 40031365521843049) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
