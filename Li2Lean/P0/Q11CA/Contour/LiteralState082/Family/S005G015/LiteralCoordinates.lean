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
def q11LiteralS005G015082T : Rat := ((7287811 : Rat) / 5000000)
def q11LiteralS005G015082C : Rat := ((-28112189171721 : Rat) / 78112189171721)
def q11LiteralS005G015082S : Rat := ((72878110000000 : Rat) / 78112189171721)
def q11LiteralS005G015082OriginalCells : List Cell := [
      { lo := (39 / 64 : ℚ), hi := (79 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (79 / 128 : ℚ), hi := (5 / 8 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G015082OriginalGroup : Grp :=
  { t := ((1457562200 / 1000000000 : ℚ)), cells := q11LiteralS005G015082OriginalCells }
theorem q11LiteralS005G015082OriginalGroup_t : q11LiteralS005G015082OriginalGroup.t = q11LiteralS005G015082T := by
  have hBridge1 : q11LiteralS005G015082OriginalGroup.t = N3.frac (1457562200) 1000000000 := by simp only [q11LiteralS005G015082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G015082T = N3.frac (7287811) 5000000 := by simp only [q11LiteralS005G015082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (1457562200 : Int) * 5000000 = (7287811 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G015082OriginalGroup.t = q11LiteralS005G015082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS005G015082OriginalGroup_cells : q11LiteralS005G015082OriginalGroup.cells = q11LiteralS005G015082OriginalCells := rfl
theorem q11LiteralS005G015082C_exact : ContourKit.weierstrassCos q11LiteralS005G015082T = q11LiteralS005G015082C := by
  have hd : (0 : Int) < 5000000 := by decide +kernel
  have hf : (0 : Int) < 78112189171721 := by decide +kernel
  have hq : (0 : Int) < (5000000 * 5000000 + (7287811 : Int) * (7287811 : Int)) := by decide +kernel
  have hCross : (5000000 * 5000000 - (7287811 : Int) * (7287811 : Int)) * 78112189171721 = (-28112189171721 : Int) * (5000000 * 5000000 + (7287811 : Int) * (7287811 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G015082T, q11LiteralS005G015082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 7287811) (d := 5000000) (e := -28112189171721) (f := 78112189171721) hd hf hq hCross)
theorem q11LiteralS005G015082S_exact : ContourKit.weierstrassSin q11LiteralS005G015082T = q11LiteralS005G015082S := by
  have hd : (0 : Int) < 5000000 := by decide +kernel
  have hf : (0 : Int) < 78112189171721 := by decide +kernel
  have hq : (0 : Int) < (5000000 * 5000000 + (7287811 : Int) * (7287811 : Int)) := by decide +kernel
  have hCross : (2 * (7287811 : Int) * 5000000) * 78112189171721 = (72878110000000 : Int) * (5000000 * 5000000 + (7287811 : Int) * (7287811 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G015082T, q11LiteralS005G015082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 7287811) (d := 5000000) (e := 72878110000000) (f := 78112189171721) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
