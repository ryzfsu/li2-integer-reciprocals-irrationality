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
def q11LiteralS004G017082T : Rat := ((92055633 : Rat) / 250000000)
def q11LiteralS004G017082C : Rat := ((54025760432969311 : Rat) / 70974239567030689)
def q11LiteralS004G017082S : Rat := ((46027816500000000 : Rat) / 70974239567030689)
def q11LiteralS004G017082OriginalCells : List Cell := [
      { lo := (57 / 256 : ℚ), hi := (115 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (115 / 512 : ℚ), hi := (29 / 128 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G017082OriginalGroup : Grp :=
  { t := ((368222532 / 1000000000 : ℚ)), cells := q11LiteralS004G017082OriginalCells }
theorem q11LiteralS004G017082OriginalGroup_t : q11LiteralS004G017082OriginalGroup.t = q11LiteralS004G017082T := by
  have hBridge1 : q11LiteralS004G017082OriginalGroup.t = N3.frac (368222532) 1000000000 := by simp only [q11LiteralS004G017082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G017082T = N3.frac (92055633) 250000000 := by simp only [q11LiteralS004G017082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (368222532 : Int) * 250000000 = (92055633 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G017082OriginalGroup.t = q11LiteralS004G017082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G017082OriginalGroup_cells : q11LiteralS004G017082OriginalGroup.cells = q11LiteralS004G017082OriginalCells := rfl
theorem q11LiteralS004G017082C_exact : ContourKit.weierstrassCos q11LiteralS004G017082T = q11LiteralS004G017082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 70974239567030689 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (92055633 : Int) * (92055633 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (92055633 : Int) * (92055633 : Int)) * 70974239567030689 = (54025760432969311 : Int) * (250000000 * 250000000 + (92055633 : Int) * (92055633 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G017082T, q11LiteralS004G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 92055633) (d := 250000000) (e := 54025760432969311) (f := 70974239567030689) hd hf hq hCross)
theorem q11LiteralS004G017082S_exact : ContourKit.weierstrassSin q11LiteralS004G017082T = q11LiteralS004G017082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 70974239567030689 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (92055633 : Int) * (92055633 : Int)) := by decide +kernel
  have hCross : (2 * (92055633 : Int) * 250000000) * 70974239567030689 = (46027816500000000 : Int) * (250000000 * 250000000 + (92055633 : Int) * (92055633 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G017082T, q11LiteralS004G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 92055633) (d := 250000000) (e := 46027816500000000) (f := 70974239567030689) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
