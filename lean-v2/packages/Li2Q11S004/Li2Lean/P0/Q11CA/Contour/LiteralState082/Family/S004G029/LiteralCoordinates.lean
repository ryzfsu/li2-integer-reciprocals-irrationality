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
def q11LiteralS004G029082T : Rat := ((123922677 : Rat) / 250000000)
def q11LiteralS004G029082C : Rat := ((47143170125153671 : Rat) / 77856829874846329)
def q11LiteralS004G029082S : Rat := ((61961338500000000 : Rat) / 77856829874846329)
def q11LiteralS004G029082OriginalCells : List Cell := [
      { lo := (37 / 128 : ℚ), hi := (19 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G029082OriginalGroup : Grp :=
  { t := ((495690708 / 1000000000 : ℚ)), cells := q11LiteralS004G029082OriginalCells }
theorem q11LiteralS004G029082OriginalGroup_t : q11LiteralS004G029082OriginalGroup.t = q11LiteralS004G029082T := by
  have hBridge1 : q11LiteralS004G029082OriginalGroup.t = N3.frac (495690708) 1000000000 := by simp only [q11LiteralS004G029082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G029082T = N3.frac (123922677) 250000000 := by simp only [q11LiteralS004G029082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (495690708 : Int) * 250000000 = (123922677 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G029082OriginalGroup.t = q11LiteralS004G029082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G029082OriginalGroup_cells : q11LiteralS004G029082OriginalGroup.cells = q11LiteralS004G029082OriginalCells := rfl
theorem q11LiteralS004G029082C_exact : ContourKit.weierstrassCos q11LiteralS004G029082T = q11LiteralS004G029082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 77856829874846329 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (123922677 : Int) * (123922677 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (123922677 : Int) * (123922677 : Int)) * 77856829874846329 = (47143170125153671 : Int) * (250000000 * 250000000 + (123922677 : Int) * (123922677 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G029082T, q11LiteralS004G029082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 123922677) (d := 250000000) (e := 47143170125153671) (f := 77856829874846329) hd hf hq hCross)
theorem q11LiteralS004G029082S_exact : ContourKit.weierstrassSin q11LiteralS004G029082T = q11LiteralS004G029082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 77856829874846329 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (123922677 : Int) * (123922677 : Int)) := by decide +kernel
  have hCross : (2 * (123922677 : Int) * 250000000) * 77856829874846329 = (61961338500000000 : Int) * (250000000 * 250000000 + (123922677 : Int) * (123922677 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G029082T, q11LiteralS004G029082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 123922677) (d := 250000000) (e := 61961338500000000) (f := 77856829874846329) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
