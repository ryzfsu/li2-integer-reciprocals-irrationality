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
def q11LiteralS002G028082T : Rat := ((10426387 : Rat) / 125000000)
def q11LiteralS002G028082C : Rat := ((15516290454126231 : Rat) / 15733709545873769)
def q11LiteralS002G028082S : Rat := ((2606596750000000 : Rat) / 15733709545873769)
def q11LiteralS002G028082OriginalCells : List Cell := [
      { lo := (27 / 512 : ℚ), hi := (109 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G028082OriginalGroup : Grp :=
  { t := ((83411096 / 1000000000 : ℚ)), cells := q11LiteralS002G028082OriginalCells }
theorem q11LiteralS002G028082OriginalGroup_t : q11LiteralS002G028082OriginalGroup.t = q11LiteralS002G028082T := by
  have hBridge1 : q11LiteralS002G028082OriginalGroup.t = N3.frac (83411096) 1000000000 := by simp only [q11LiteralS002G028082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G028082T = N3.frac (10426387) 125000000 := by simp only [q11LiteralS002G028082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (83411096 : Int) * 125000000 = (10426387 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G028082OriginalGroup.t = q11LiteralS002G028082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G028082OriginalGroup_cells : q11LiteralS002G028082OriginalGroup.cells = q11LiteralS002G028082OriginalCells := rfl
theorem q11LiteralS002G028082C_exact : ContourKit.weierstrassCos q11LiteralS002G028082T = q11LiteralS002G028082C := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15733709545873769 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (10426387 : Int) * (10426387 : Int)) := by decide +kernel
  have hCross : (125000000 * 125000000 - (10426387 : Int) * (10426387 : Int)) * 15733709545873769 = (15516290454126231 : Int) * (125000000 * 125000000 + (10426387 : Int) * (10426387 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G028082T, q11LiteralS002G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 10426387) (d := 125000000) (e := 15516290454126231) (f := 15733709545873769) hd hf hq hCross)
theorem q11LiteralS002G028082S_exact : ContourKit.weierstrassSin q11LiteralS002G028082T = q11LiteralS002G028082S := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15733709545873769 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (10426387 : Int) * (10426387 : Int)) := by decide +kernel
  have hCross : (2 * (10426387 : Int) * 125000000) * 15733709545873769 = (2606596750000000 : Int) * (125000000 * 125000000 + (10426387 : Int) * (10426387 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G028082T, q11LiteralS002G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 10426387) (d := 125000000) (e := 2606596750000000) (f := 15733709545873769) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
