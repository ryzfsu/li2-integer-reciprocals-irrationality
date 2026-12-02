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
def q11LiteralS002G031082T : Rat := ((3429141 : Rat) / 40000000)
def q11LiteralS002G031082C : Rat := ((1588240992002119 : Rat) / 1611759007997881)
def q11LiteralS002G031082S : Rat := ((274331280000000 : Rat) / 1611759007997881)
def q11LiteralS002G031082OriginalCells : List Cell := [
      { lo := (111 / 2048 : ℚ), hi := (7 / 128 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G031082OriginalGroup : Grp :=
  { t := ((85728525 / 1000000000 : ℚ)), cells := q11LiteralS002G031082OriginalCells }
theorem q11LiteralS002G031082OriginalGroup_t : q11LiteralS002G031082OriginalGroup.t = q11LiteralS002G031082T := by
  have hBridge1 : q11LiteralS002G031082OriginalGroup.t = N3.frac (85728525) 1000000000 := by simp only [q11LiteralS002G031082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G031082T = N3.frac (3429141) 40000000 := by simp only [q11LiteralS002G031082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (40000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (85728525 : Int) * 40000000 = (3429141 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G031082OriginalGroup.t = q11LiteralS002G031082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G031082OriginalGroup_cells : q11LiteralS002G031082OriginalGroup.cells = q11LiteralS002G031082OriginalCells := rfl
theorem q11LiteralS002G031082C_exact : ContourKit.weierstrassCos q11LiteralS002G031082T = q11LiteralS002G031082C := by
  have hd : (0 : Int) < 40000000 := by decide +kernel
  have hf : (0 : Int) < 1611759007997881 := by decide +kernel
  have hq : (0 : Int) < (40000000 * 40000000 + (3429141 : Int) * (3429141 : Int)) := by decide +kernel
  have hCross : (40000000 * 40000000 - (3429141 : Int) * (3429141 : Int)) * 1611759007997881 = (1588240992002119 : Int) * (40000000 * 40000000 + (3429141 : Int) * (3429141 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G031082T, q11LiteralS002G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 3429141) (d := 40000000) (e := 1588240992002119) (f := 1611759007997881) hd hf hq hCross)
theorem q11LiteralS002G031082S_exact : ContourKit.weierstrassSin q11LiteralS002G031082T = q11LiteralS002G031082S := by
  have hd : (0 : Int) < 40000000 := by decide +kernel
  have hf : (0 : Int) < 1611759007997881 := by decide +kernel
  have hq : (0 : Int) < (40000000 * 40000000 + (3429141 : Int) * (3429141 : Int)) := by decide +kernel
  have hCross : (2 * (3429141 : Int) * 40000000) * 1611759007997881 = (274331280000000 : Int) * (40000000 * 40000000 + (3429141 : Int) * (3429141 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G031082T, q11LiteralS002G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 3429141) (d := 40000000) (e := 274331280000000) (f := 1611759007997881) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
