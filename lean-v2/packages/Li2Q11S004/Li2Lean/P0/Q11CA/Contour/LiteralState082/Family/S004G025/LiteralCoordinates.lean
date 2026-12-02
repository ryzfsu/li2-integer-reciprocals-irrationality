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
def q11LiteralS004G025082T : Rat := ((435947779 : Rat) / 1000000000)
def q11LiteralS004G025082C : Rat := ((809949533984967159 : Rat) / 1190050466015032841)
def q11LiteralS004G025082S : Rat := ((871895558000000000 : Rat) / 1190050466015032841)
def q11LiteralS004G025082OriginalCells : List Cell := [
      { lo := (33 / 128 : ℚ), hi := (17 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G025082OriginalGroup : Grp :=
  { t := ((435947779 / 1000000000 : ℚ)), cells := q11LiteralS004G025082OriginalCells }
theorem q11LiteralS004G025082OriginalGroup_t : q11LiteralS004G025082OriginalGroup.t = q11LiteralS004G025082T := by
  have hBridge1 : q11LiteralS004G025082OriginalGroup.t = N3.frac (435947779) 1000000000 := by simp only [q11LiteralS004G025082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G025082T = N3.frac (435947779) 1000000000 := by simp only [q11LiteralS004G025082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (435947779 : Int) * 1000000000 = (435947779 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS004G025082OriginalGroup.t = q11LiteralS004G025082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS004G025082OriginalGroup_cells : q11LiteralS004G025082OriginalGroup.cells = q11LiteralS004G025082OriginalCells := rfl
theorem q11LiteralS004G025082C_exact : ContourKit.weierstrassCos q11LiteralS004G025082T = q11LiteralS004G025082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1190050466015032841 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (435947779 : Int) * (435947779 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (435947779 : Int) * (435947779 : Int)) * 1190050466015032841 = (809949533984967159 : Int) * (1000000000 * 1000000000 + (435947779 : Int) * (435947779 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G025082T, q11LiteralS004G025082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 435947779) (d := 1000000000) (e := 809949533984967159) (f := 1190050466015032841) hd hf hq hCross)
theorem q11LiteralS004G025082S_exact : ContourKit.weierstrassSin q11LiteralS004G025082T = q11LiteralS004G025082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1190050466015032841 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (435947779 : Int) * (435947779 : Int)) := by decide +kernel
  have hCross : (2 * (435947779 : Int) * 1000000000) * 1190050466015032841 = (871895558000000000 : Int) * (1000000000 * 1000000000 + (435947779 : Int) * (435947779 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G025082T, q11LiteralS004G025082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 435947779) (d := 1000000000) (e := 871895558000000000) (f := 1190050466015032841) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
