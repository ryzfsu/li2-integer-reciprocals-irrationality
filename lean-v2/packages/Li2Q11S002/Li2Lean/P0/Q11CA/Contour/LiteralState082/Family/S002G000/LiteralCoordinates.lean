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
def q11LiteralS002G000082T : Rat := ((7727663 : Rat) / 125000000)
def q11LiteralS002G000082C : Rat := ((15565283224558431 : Rat) / 15684716775441569)
def q11LiteralS002G000082S : Rat := ((1931915750000000 : Rat) / 15684716775441569)
def q11LiteralS002G000082OriginalCells : List Cell := [
      { lo := (5 / 128 : ℚ), hi := (81 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G000082OriginalGroup : Grp :=
  { t := ((61821304 / 1000000000 : ℚ)), cells := q11LiteralS002G000082OriginalCells }
theorem q11LiteralS002G000082OriginalGroup_t : q11LiteralS002G000082OriginalGroup.t = q11LiteralS002G000082T := by
  have hBridge1 : q11LiteralS002G000082OriginalGroup.t = N3.frac (61821304) 1000000000 := by simp only [q11LiteralS002G000082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G000082T = N3.frac (7727663) 125000000 := by simp only [q11LiteralS002G000082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (61821304 : Int) * 125000000 = (7727663 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G000082OriginalGroup.t = q11LiteralS002G000082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G000082OriginalGroup_cells : q11LiteralS002G000082OriginalGroup.cells = q11LiteralS002G000082OriginalCells := rfl
theorem q11LiteralS002G000082C_exact : ContourKit.weierstrassCos q11LiteralS002G000082T = q11LiteralS002G000082C := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15684716775441569 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (7727663 : Int) * (7727663 : Int)) := by decide +kernel
  have hCross : (125000000 * 125000000 - (7727663 : Int) * (7727663 : Int)) * 15684716775441569 = (15565283224558431 : Int) * (125000000 * 125000000 + (7727663 : Int) * (7727663 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G000082T, q11LiteralS002G000082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 7727663) (d := 125000000) (e := 15565283224558431) (f := 15684716775441569) hd hf hq hCross)
theorem q11LiteralS002G000082S_exact : ContourKit.weierstrassSin q11LiteralS002G000082T = q11LiteralS002G000082S := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15684716775441569 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (7727663 : Int) * (7727663 : Int)) := by decide +kernel
  have hCross : (2 * (7727663 : Int) * 125000000) * 15684716775441569 = (1931915750000000 : Int) * (125000000 * 125000000 + (7727663 : Int) * (7727663 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G000082T, q11LiteralS002G000082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 7727663) (d := 125000000) (e := 1931915750000000) (f := 15684716775441569) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
