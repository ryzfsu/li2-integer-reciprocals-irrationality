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
def q11LiteralS002G012082T : Rat := ((35532943 : Rat) / 500000000)
def q11LiteralS002G012082C : Rat := ((248737409961758751 : Rat) / 251262590038241249)
def q11LiteralS002G012082S : Rat := ((35532943000000000 : Rat) / 251262590038241249)
def q11LiteralS002G012082OriginalCells : List Cell := [
      { lo := (23 / 512 : ℚ), hi := (93 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G012082OriginalGroup : Grp :=
  { t := ((71065886 / 1000000000 : ℚ)), cells := q11LiteralS002G012082OriginalCells }
theorem q11LiteralS002G012082OriginalGroup_t : q11LiteralS002G012082OriginalGroup.t = q11LiteralS002G012082T := by
  have hBridge1 : q11LiteralS002G012082OriginalGroup.t = N3.frac (71065886) 1000000000 := by simp only [q11LiteralS002G012082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G012082T = N3.frac (35532943) 500000000 := by simp only [q11LiteralS002G012082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (71065886 : Int) * 500000000 = (35532943 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G012082OriginalGroup.t = q11LiteralS002G012082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G012082OriginalGroup_cells : q11LiteralS002G012082OriginalGroup.cells = q11LiteralS002G012082OriginalCells := rfl
theorem q11LiteralS002G012082C_exact : ContourKit.weierstrassCos q11LiteralS002G012082T = q11LiteralS002G012082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 251262590038241249 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (35532943 : Int) * (35532943 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (35532943 : Int) * (35532943 : Int)) * 251262590038241249 = (248737409961758751 : Int) * (500000000 * 500000000 + (35532943 : Int) * (35532943 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G012082T, q11LiteralS002G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 35532943) (d := 500000000) (e := 248737409961758751) (f := 251262590038241249) hd hf hq hCross)
theorem q11LiteralS002G012082S_exact : ContourKit.weierstrassSin q11LiteralS002G012082T = q11LiteralS002G012082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 251262590038241249 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (35532943 : Int) * (35532943 : Int)) := by decide +kernel
  have hCross : (2 * (35532943 : Int) * 500000000) * 251262590038241249 = (35532943000000000 : Int) * (500000000 * 500000000 + (35532943 : Int) * (35532943 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G012082T, q11LiteralS002G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 35532943) (d := 500000000) (e := 35532943000000000) (f := 251262590038241249) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
