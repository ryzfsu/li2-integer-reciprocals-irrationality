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
def q11LiteralS004G036082T : Rat := ((1187008 : Rat) / 1953125)
def q11LiteralS004G036082C : Rat := ((2405709273561 : Rat) / 5223685257689)
def q11LiteralS004G036082S : Rat := ((4636750000000 : Rat) / 5223685257689)
def q11LiteralS004G036082OriginalCells : List Cell := [
      { lo := (11 / 32 : ℚ), hi := (45 / 128 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G036082OriginalGroup : Grp :=
  { t := ((607748096 / 1000000000 : ℚ)), cells := q11LiteralS004G036082OriginalCells }
theorem q11LiteralS004G036082OriginalGroup_t : q11LiteralS004G036082OriginalGroup.t = q11LiteralS004G036082T := by
  have hBridge1 : q11LiteralS004G036082OriginalGroup.t = N3.frac (607748096) 1000000000 := by simp only [q11LiteralS004G036082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G036082T = N3.frac (1187008) 1953125 := by simp only [q11LiteralS004G036082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (1953125 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (607748096 : Int) * 1953125 = (1187008 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G036082OriginalGroup.t = q11LiteralS004G036082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G036082OriginalGroup_cells : q11LiteralS004G036082OriginalGroup.cells = q11LiteralS004G036082OriginalCells := rfl
theorem q11LiteralS004G036082C_exact : ContourKit.weierstrassCos q11LiteralS004G036082T = q11LiteralS004G036082C := by
  have hd : (0 : Int) < 1953125 := by decide +kernel
  have hf : (0 : Int) < 5223685257689 := by decide +kernel
  have hq : (0 : Int) < (1953125 * 1953125 + (1187008 : Int) * (1187008 : Int)) := by decide +kernel
  have hCross : (1953125 * 1953125 - (1187008 : Int) * (1187008 : Int)) * 5223685257689 = (2405709273561 : Int) * (1953125 * 1953125 + (1187008 : Int) * (1187008 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G036082T, q11LiteralS004G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 1187008) (d := 1953125) (e := 2405709273561) (f := 5223685257689) hd hf hq hCross)
theorem q11LiteralS004G036082S_exact : ContourKit.weierstrassSin q11LiteralS004G036082T = q11LiteralS004G036082S := by
  have hd : (0 : Int) < 1953125 := by decide +kernel
  have hf : (0 : Int) < 5223685257689 := by decide +kernel
  have hq : (0 : Int) < (1953125 * 1953125 + (1187008 : Int) * (1187008 : Int)) := by decide +kernel
  have hCross : (2 * (1187008 : Int) * 1953125) * 5223685257689 = (4636750000000 : Int) * (1953125 * 1953125 + (1187008 : Int) * (1187008 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G036082T, q11LiteralS004G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 1187008) (d := 1953125) (e := 4636750000000) (f := 5223685257689) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
