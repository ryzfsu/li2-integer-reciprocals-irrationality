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
def q11LiteralS000G026082T : Rat := ((4065609 : Rat) / 200000000)
def q11LiteralS000G026082C : Rat := ((39983470823459119 : Rat) / 40016529176540881)
def q11LiteralS000G026082S : Rat := ((1626243600000000 : Rat) / 40016529176540881)
def q11LiteralS000G026082OriginalCells : List Cell := [
      { lo := (13 / 1024 : ℚ), hi := (27 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS000G026082OriginalGroup : Grp :=
  { t := ((20328045 / 1000000000 : ℚ)), cells := q11LiteralS000G026082OriginalCells }
theorem q11LiteralS000G026082OriginalGroup_t : q11LiteralS000G026082OriginalGroup.t = q11LiteralS000G026082T := by
  have hBridge1 : q11LiteralS000G026082OriginalGroup.t = N3.frac (20328045) 1000000000 := by simp only [q11LiteralS000G026082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS000G026082T = N3.frac (4065609) 200000000 := by simp only [q11LiteralS000G026082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (20328045 : Int) * 200000000 = (4065609 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS000G026082OriginalGroup.t = q11LiteralS000G026082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS000G026082OriginalGroup_cells : q11LiteralS000G026082OriginalGroup.cells = q11LiteralS000G026082OriginalCells := rfl
theorem q11LiteralS000G026082C_exact : ContourKit.weierstrassCos q11LiteralS000G026082T = q11LiteralS000G026082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40016529176540881 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (4065609 : Int) * (4065609 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (4065609 : Int) * (4065609 : Int)) * 40016529176540881 = (39983470823459119 : Int) * (200000000 * 200000000 + (4065609 : Int) * (4065609 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G026082T, q11LiteralS000G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 4065609) (d := 200000000) (e := 39983470823459119) (f := 40016529176540881) hd hf hq hCross)
theorem q11LiteralS000G026082S_exact : ContourKit.weierstrassSin q11LiteralS000G026082T = q11LiteralS000G026082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40016529176540881 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (4065609 : Int) * (4065609 : Int)) := by decide +kernel
  have hCross : (2 * (4065609 : Int) * 200000000) * 40016529176540881 = (1626243600000000 : Int) * (200000000 * 200000000 + (4065609 : Int) * (4065609 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G026082T, q11LiteralS000G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 4065609) (d := 200000000) (e := 1626243600000000) (f := 40016529176540881) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
