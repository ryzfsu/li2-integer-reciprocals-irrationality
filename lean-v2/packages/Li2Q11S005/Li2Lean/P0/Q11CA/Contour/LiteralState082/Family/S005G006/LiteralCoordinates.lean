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
def q11LiteralS005G006082T : Rat := ((928952473 : Rat) / 1000000000)
def q11LiteralS005G006082C : Rat := ((137047302907184271 : Rat) / 1862952697092815729)
def q11LiteralS005G006082S : Rat := ((1857904946000000000 : Rat) / 1862952697092815729)
def q11LiteralS005G006082OriginalCells : List Cell := [
      { lo := (15 / 32 : ℚ), hi := (61 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (61 / 128 : ℚ), hi := (31 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G006082OriginalGroup : Grp :=
  { t := ((928952473 / 1000000000 : ℚ)), cells := q11LiteralS005G006082OriginalCells }
theorem q11LiteralS005G006082OriginalGroup_t : q11LiteralS005G006082OriginalGroup.t = q11LiteralS005G006082T := by
  have hBridge1 : q11LiteralS005G006082OriginalGroup.t = N3.frac (928952473) 1000000000 := by simp only [q11LiteralS005G006082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G006082T = N3.frac (928952473) 1000000000 := by simp only [q11LiteralS005G006082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (928952473 : Int) * 1000000000 = (928952473 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS005G006082OriginalGroup.t = q11LiteralS005G006082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS005G006082OriginalGroup_cells : q11LiteralS005G006082OriginalGroup.cells = q11LiteralS005G006082OriginalCells := rfl
theorem q11LiteralS005G006082C_exact : ContourKit.weierstrassCos q11LiteralS005G006082T = q11LiteralS005G006082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1862952697092815729 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (928952473 : Int) * (928952473 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (928952473 : Int) * (928952473 : Int)) * 1862952697092815729 = (137047302907184271 : Int) * (1000000000 * 1000000000 + (928952473 : Int) * (928952473 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G006082T, q11LiteralS005G006082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 928952473) (d := 1000000000) (e := 137047302907184271) (f := 1862952697092815729) hd hf hq hCross)
theorem q11LiteralS005G006082S_exact : ContourKit.weierstrassSin q11LiteralS005G006082T = q11LiteralS005G006082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1862952697092815729 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (928952473 : Int) * (928952473 : Int)) := by decide +kernel
  have hCross : (2 * (928952473 : Int) * 1000000000) * 1862952697092815729 = (1857904946000000000 : Int) * (1000000000 * 1000000000 + (928952473 : Int) * (928952473 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G006082T, q11LiteralS005G006082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 928952473) (d := 1000000000) (e := 1857904946000000000) (f := 1862952697092815729) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
