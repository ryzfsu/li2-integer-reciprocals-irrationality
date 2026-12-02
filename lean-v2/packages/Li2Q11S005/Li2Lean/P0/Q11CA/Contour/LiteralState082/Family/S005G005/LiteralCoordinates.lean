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
def q11LiteralS005G005082T : Rat := ((176847843 : Rat) / 200000000)
def q11LiteralS005G005082C : Rat := ((8724840426247351 : Rat) / 71275159573752649)
def q11LiteralS005G005082S : Rat := ((70739137200000000 : Rat) / 71275159573752649)
def q11LiteralS005G005082OriginalCells : List Cell := [
      { lo := (29 / 64 : ℚ), hi := (59 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (59 / 128 : ℚ), hi := (15 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G005082OriginalGroup : Grp :=
  { t := ((884239215 / 1000000000 : ℚ)), cells := q11LiteralS005G005082OriginalCells }
theorem q11LiteralS005G005082OriginalGroup_t : q11LiteralS005G005082OriginalGroup.t = q11LiteralS005G005082T := by
  have hBridge1 : q11LiteralS005G005082OriginalGroup.t = N3.frac (884239215) 1000000000 := by simp only [q11LiteralS005G005082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G005082T = N3.frac (176847843) 200000000 := by simp only [q11LiteralS005G005082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (884239215 : Int) * 200000000 = (176847843 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G005082OriginalGroup.t = q11LiteralS005G005082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS005G005082OriginalGroup_cells : q11LiteralS005G005082OriginalGroup.cells = q11LiteralS005G005082OriginalCells := rfl
theorem q11LiteralS005G005082C_exact : ContourKit.weierstrassCos q11LiteralS005G005082T = q11LiteralS005G005082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 71275159573752649 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (176847843 : Int) * (176847843 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (176847843 : Int) * (176847843 : Int)) * 71275159573752649 = (8724840426247351 : Int) * (200000000 * 200000000 + (176847843 : Int) * (176847843 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G005082T, q11LiteralS005G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 176847843) (d := 200000000) (e := 8724840426247351) (f := 71275159573752649) hd hf hq hCross)
theorem q11LiteralS005G005082S_exact : ContourKit.weierstrassSin q11LiteralS005G005082T = q11LiteralS005G005082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 71275159573752649 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (176847843 : Int) * (176847843 : Int)) := by decide +kernel
  have hCross : (2 * (176847843 : Int) * 200000000) * 71275159573752649 = (70739137200000000 : Int) * (200000000 * 200000000 + (176847843 : Int) * (176847843 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G005082T, q11LiteralS005G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 176847843) (d := 200000000) (e := 70739137200000000) (f := 71275159573752649) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
