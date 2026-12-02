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
def q11LiteralS000G002082T : Rat := ((958739 : Rat) / 500000000)
def q11LiteralS000G002082C : Rat := ((249999080819529879 : Rat) / 250000919180470121)
def q11LiteralS000G002082S : Rat := ((958739000000000 : Rat) / 250000919180470121)
def q11LiteralS000G002082OriginalCells : List Cell := [
      { lo := (1 / 1024 : ℚ), hi := (3 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS000G002082OriginalGroup : Grp :=
  { t := ((1917478 / 1000000000 : ℚ)), cells := q11LiteralS000G002082OriginalCells }
theorem q11LiteralS000G002082OriginalGroup_t : q11LiteralS000G002082OriginalGroup.t = q11LiteralS000G002082T := by
  have hBridge1 : q11LiteralS000G002082OriginalGroup.t = N3.frac (1917478) 1000000000 := by simp only [q11LiteralS000G002082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS000G002082T = N3.frac (958739) 500000000 := by simp only [q11LiteralS000G002082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (1917478 : Int) * 500000000 = (958739 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS000G002082OriginalGroup.t = q11LiteralS000G002082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS000G002082OriginalGroup_cells : q11LiteralS000G002082OriginalGroup.cells = q11LiteralS000G002082OriginalCells := rfl
theorem q11LiteralS000G002082C_exact : ContourKit.weierstrassCos q11LiteralS000G002082T = q11LiteralS000G002082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 250000919180470121 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (958739 : Int) * (958739 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (958739 : Int) * (958739 : Int)) * 250000919180470121 = (249999080819529879 : Int) * (500000000 * 500000000 + (958739 : Int) * (958739 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G002082T, q11LiteralS000G002082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 958739) (d := 500000000) (e := 249999080819529879) (f := 250000919180470121) hd hf hq hCross)
theorem q11LiteralS000G002082S_exact : ContourKit.weierstrassSin q11LiteralS000G002082T = q11LiteralS000G002082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 250000919180470121 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (958739 : Int) * (958739 : Int)) := by decide +kernel
  have hCross : (2 * (958739 : Int) * 500000000) * 250000919180470121 = (958739000000000 : Int) * (500000000 * 500000000 + (958739 : Int) * (958739 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G002082T, q11LiteralS000G002082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 958739) (d := 500000000) (e := 958739000000000) (f := 250000919180470121) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
