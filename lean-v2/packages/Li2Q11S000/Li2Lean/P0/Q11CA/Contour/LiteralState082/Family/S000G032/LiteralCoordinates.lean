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
def q11LiteralS000G032082T : Rat := ((48696 : Rat) / 1953125)
def q11LiteralS000G032082C : Rat := ((3812325965209 : Rat) / 3817068566041)
def q11LiteralS000G032082S : Rat := ((190218750000 : Rat) / 3817068566041)
def q11LiteralS000G032082OriginalCells : List Cell := [
      { lo := (1 / 64 : ℚ), hi := (33 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS000G032082OriginalGroup : Grp :=
  { t := ((24932352 / 1000000000 : ℚ)), cells := q11LiteralS000G032082OriginalCells }
theorem q11LiteralS000G032082OriginalGroup_t : q11LiteralS000G032082OriginalGroup.t = q11LiteralS000G032082T := by
  have hBridge1 : q11LiteralS000G032082OriginalGroup.t = N3.frac (24932352) 1000000000 := by simp only [q11LiteralS000G032082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS000G032082T = N3.frac (48696) 1953125 := by simp only [q11LiteralS000G032082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (1953125 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (24932352 : Int) * 1953125 = (48696 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS000G032082OriginalGroup.t = q11LiteralS000G032082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS000G032082OriginalGroup_cells : q11LiteralS000G032082OriginalGroup.cells = q11LiteralS000G032082OriginalCells := rfl
theorem q11LiteralS000G032082C_exact : ContourKit.weierstrassCos q11LiteralS000G032082T = q11LiteralS000G032082C := by
  have hd : (0 : Int) < 1953125 := by decide +kernel
  have hf : (0 : Int) < 3817068566041 := by decide +kernel
  have hq : (0 : Int) < (1953125 * 1953125 + (48696 : Int) * (48696 : Int)) := by decide +kernel
  have hCross : (1953125 * 1953125 - (48696 : Int) * (48696 : Int)) * 3817068566041 = (3812325965209 : Int) * (1953125 * 1953125 + (48696 : Int) * (48696 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G032082T, q11LiteralS000G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 48696) (d := 1953125) (e := 3812325965209) (f := 3817068566041) hd hf hq hCross)
theorem q11LiteralS000G032082S_exact : ContourKit.weierstrassSin q11LiteralS000G032082T = q11LiteralS000G032082S := by
  have hd : (0 : Int) < 1953125 := by decide +kernel
  have hf : (0 : Int) < 3817068566041 := by decide +kernel
  have hq : (0 : Int) < (1953125 * 1953125 + (48696 : Int) * (48696 : Int)) := by decide +kernel
  have hCross : (2 * (48696 : Int) * 1953125) * 3817068566041 = (190218750000 : Int) * (1953125 * 1953125 + (48696 : Int) * (48696 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G032082T, q11LiteralS000G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 48696) (d := 1953125) (e := 190218750000) (f := 3817068566041) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
