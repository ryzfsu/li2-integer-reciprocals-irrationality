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
def q11LiteralS002G023082T : Rat := ((79550679 : Rat) / 1000000000)
def q11LiteralS002G023082C : Rat := ((993671689470638959 : Rat) / 1006328310529361041)
def q11LiteralS002G023082S : Rat := ((159101358000000000 : Rat) / 1006328310529361041)
def q11LiteralS002G023082OriginalCells : List Cell := [
      { lo := (103 / 2048 : ℚ), hi := (13 / 256 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G023082OriginalGroup : Grp :=
  { t := ((79550679 / 1000000000 : ℚ)), cells := q11LiteralS002G023082OriginalCells }
theorem q11LiteralS002G023082OriginalGroup_t : q11LiteralS002G023082OriginalGroup.t = q11LiteralS002G023082T := by
  have hBridge1 : q11LiteralS002G023082OriginalGroup.t = N3.frac (79550679) 1000000000 := by simp only [q11LiteralS002G023082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G023082T = N3.frac (79550679) 1000000000 := by simp only [q11LiteralS002G023082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (79550679 : Int) * 1000000000 = (79550679 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS002G023082OriginalGroup.t = q11LiteralS002G023082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS002G023082OriginalGroup_cells : q11LiteralS002G023082OriginalGroup.cells = q11LiteralS002G023082OriginalCells := rfl
theorem q11LiteralS002G023082C_exact : ContourKit.weierstrassCos q11LiteralS002G023082T = q11LiteralS002G023082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1006328310529361041 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (79550679 : Int) * (79550679 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (79550679 : Int) * (79550679 : Int)) * 1006328310529361041 = (993671689470638959 : Int) * (1000000000 * 1000000000 + (79550679 : Int) * (79550679 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G023082T, q11LiteralS002G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 79550679) (d := 1000000000) (e := 993671689470638959) (f := 1006328310529361041) hd hf hq hCross)
theorem q11LiteralS002G023082S_exact : ContourKit.weierstrassSin q11LiteralS002G023082T = q11LiteralS002G023082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1006328310529361041 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (79550679 : Int) * (79550679 : Int)) := by decide +kernel
  have hCross : (2 * (79550679 : Int) * 1000000000) * 1006328310529361041 = (159101358000000000 : Int) * (1000000000 * 1000000000 + (79550679 : Int) * (79550679 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G023082T, q11LiteralS002G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 79550679) (d := 1000000000) (e := 159101358000000000) (f := 1006328310529361041) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
