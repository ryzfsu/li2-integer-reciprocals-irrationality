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
def q11LiteralS001G019082T : Rat := ((11416909 : Rat) / 250000000)
def q11LiteralS001G019082C : Rat := ((62369654188885719 : Rat) / 62630345811114281)
def q11LiteralS001G019082S : Rat := ((5708454500000000 : Rat) / 62630345811114281)
def q11LiteralS001G019082OriginalCells : List Cell := [
      { lo := (59 / 2048 : ℚ), hi := (15 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G019082OriginalGroup : Grp :=
  { t := ((45667636 / 1000000000 : ℚ)), cells := q11LiteralS001G019082OriginalCells }
theorem q11LiteralS001G019082OriginalGroup_t : q11LiteralS001G019082OriginalGroup.t = q11LiteralS001G019082T := by
  have hBridge1 : q11LiteralS001G019082OriginalGroup.t = N3.frac (45667636) 1000000000 := by simp only [q11LiteralS001G019082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G019082T = N3.frac (11416909) 250000000 := by simp only [q11LiteralS001G019082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (45667636 : Int) * 250000000 = (11416909 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G019082OriginalGroup.t = q11LiteralS001G019082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G019082OriginalGroup_cells : q11LiteralS001G019082OriginalGroup.cells = q11LiteralS001G019082OriginalCells := rfl
theorem q11LiteralS001G019082C_exact : ContourKit.weierstrassCos q11LiteralS001G019082T = q11LiteralS001G019082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62630345811114281 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (11416909 : Int) * (11416909 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (11416909 : Int) * (11416909 : Int)) * 62630345811114281 = (62369654188885719 : Int) * (250000000 * 250000000 + (11416909 : Int) * (11416909 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G019082T, q11LiteralS001G019082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 11416909) (d := 250000000) (e := 62369654188885719) (f := 62630345811114281) hd hf hq hCross)
theorem q11LiteralS001G019082S_exact : ContourKit.weierstrassSin q11LiteralS001G019082T = q11LiteralS001G019082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62630345811114281 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (11416909 : Int) * (11416909 : Int)) := by decide +kernel
  have hCross : (2 * (11416909 : Int) * 250000000) * 62630345811114281 = (5708454500000000 : Int) * (250000000 * 250000000 + (11416909 : Int) * (11416909 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G019082T, q11LiteralS001G019082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 11416909) (d := 250000000) (e := 5708454500000000) (f := 62630345811114281) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
