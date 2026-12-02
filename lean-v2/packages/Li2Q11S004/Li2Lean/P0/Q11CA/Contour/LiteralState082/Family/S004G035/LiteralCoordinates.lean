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
def q11LiteralS004G035082T : Rat := ((7388339 : Rat) / 12500000)
def q11LiteralS004G035082C : Rat := ((101662446821079 : Rat) / 210837553178921)
def q11LiteralS004G035082S : Rat := ((184708475000000 : Rat) / 210837553178921)
def q11LiteralS004G035082OriginalCells : List Cell := [
      { lo := (43 / 128 : ℚ), hi := (11 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G035082OriginalGroup : Grp :=
  { t := ((591067120 / 1000000000 : ℚ)), cells := q11LiteralS004G035082OriginalCells }
theorem q11LiteralS004G035082OriginalGroup_t : q11LiteralS004G035082OriginalGroup.t = q11LiteralS004G035082T := by
  have hBridge1 : q11LiteralS004G035082OriginalGroup.t = N3.frac (591067120) 1000000000 := by simp only [q11LiteralS004G035082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G035082T = N3.frac (7388339) 12500000 := by simp only [q11LiteralS004G035082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (12500000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (591067120 : Int) * 12500000 = (7388339 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G035082OriginalGroup.t = q11LiteralS004G035082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G035082OriginalGroup_cells : q11LiteralS004G035082OriginalGroup.cells = q11LiteralS004G035082OriginalCells := rfl
theorem q11LiteralS004G035082C_exact : ContourKit.weierstrassCos q11LiteralS004G035082T = q11LiteralS004G035082C := by
  have hd : (0 : Int) < 12500000 := by decide +kernel
  have hf : (0 : Int) < 210837553178921 := by decide +kernel
  have hq : (0 : Int) < (12500000 * 12500000 + (7388339 : Int) * (7388339 : Int)) := by decide +kernel
  have hCross : (12500000 * 12500000 - (7388339 : Int) * (7388339 : Int)) * 210837553178921 = (101662446821079 : Int) * (12500000 * 12500000 + (7388339 : Int) * (7388339 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G035082T, q11LiteralS004G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 7388339) (d := 12500000) (e := 101662446821079) (f := 210837553178921) hd hf hq hCross)
theorem q11LiteralS004G035082S_exact : ContourKit.weierstrassSin q11LiteralS004G035082T = q11LiteralS004G035082S := by
  have hd : (0 : Int) < 12500000 := by decide +kernel
  have hf : (0 : Int) < 210837553178921 := by decide +kernel
  have hq : (0 : Int) < (12500000 * 12500000 + (7388339 : Int) * (7388339 : Int)) := by decide +kernel
  have hCross : (2 * (7388339 : Int) * 12500000) * 210837553178921 = (184708475000000 : Int) * (12500000 * 12500000 + (7388339 : Int) * (7388339 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G035082T, q11LiteralS004G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 7388339) (d := 12500000) (e := 184708475000000) (f := 210837553178921) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
