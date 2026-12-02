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
def q11LiteralS001G036082T : Rat := ((3671387 : Rat) / 62500000)
def q11LiteralS001G036082C : Rat := ((3892770917496231 : Rat) / 3919729082503769)
def q11LiteralS001G036082S : Rat := ((458923375000000 : Rat) / 3919729082503769)
def q11LiteralS001G036082OriginalCells : List Cell := [
      { lo := (19 / 512 : ℚ), hi := (77 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G036082OriginalGroup : Grp :=
  { t := ((58742192 / 1000000000 : ℚ)), cells := q11LiteralS001G036082OriginalCells }
theorem q11LiteralS001G036082OriginalGroup_t : q11LiteralS001G036082OriginalGroup.t = q11LiteralS001G036082T := by
  have hBridge1 : q11LiteralS001G036082OriginalGroup.t = N3.frac (58742192) 1000000000 := by simp only [q11LiteralS001G036082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G036082T = N3.frac (3671387) 62500000 := by simp only [q11LiteralS001G036082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (62500000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (58742192 : Int) * 62500000 = (3671387 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G036082OriginalGroup.t = q11LiteralS001G036082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G036082OriginalGroup_cells : q11LiteralS001G036082OriginalGroup.cells = q11LiteralS001G036082OriginalCells := rfl
theorem q11LiteralS001G036082C_exact : ContourKit.weierstrassCos q11LiteralS001G036082T = q11LiteralS001G036082C := by
  have hd : (0 : Int) < 62500000 := by decide +kernel
  have hf : (0 : Int) < 3919729082503769 := by decide +kernel
  have hq : (0 : Int) < (62500000 * 62500000 + (3671387 : Int) * (3671387 : Int)) := by decide +kernel
  have hCross : (62500000 * 62500000 - (3671387 : Int) * (3671387 : Int)) * 3919729082503769 = (3892770917496231 : Int) * (62500000 * 62500000 + (3671387 : Int) * (3671387 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G036082T, q11LiteralS001G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 3671387) (d := 62500000) (e := 3892770917496231) (f := 3919729082503769) hd hf hq hCross)
theorem q11LiteralS001G036082S_exact : ContourKit.weierstrassSin q11LiteralS001G036082T = q11LiteralS001G036082S := by
  have hd : (0 : Int) < 62500000 := by decide +kernel
  have hf : (0 : Int) < 3919729082503769 := by decide +kernel
  have hq : (0 : Int) < (62500000 * 62500000 + (3671387 : Int) * (3671387 : Int)) := by decide +kernel
  have hCross : (2 * (3671387 : Int) * 62500000) * 3919729082503769 = (458923375000000 : Int) * (62500000 * 62500000 + (3671387 : Int) * (3671387 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G036082T, q11LiteralS001G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 3671387) (d := 62500000) (e := 458923375000000) (f := 3919729082503769) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
