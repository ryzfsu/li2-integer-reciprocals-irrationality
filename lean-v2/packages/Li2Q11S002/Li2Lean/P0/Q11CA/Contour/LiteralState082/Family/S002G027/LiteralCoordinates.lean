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
def q11LiteralS002G027082T : Rat := ((82638819 : Rat) / 1000000000)
def q11LiteralS002G027082C : Rat := ((993170825594285239 : Rat) / 1006829174405714761)
def q11LiteralS002G027082S : Rat := ((165277638000000000 : Rat) / 1006829174405714761)
def q11LiteralS002G027082OriginalCells : List Cell := [
      { lo := (107 / 2048 : ℚ), hi := (27 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G027082OriginalGroup : Grp :=
  { t := ((82638819 / 1000000000 : ℚ)), cells := q11LiteralS002G027082OriginalCells }
theorem q11LiteralS002G027082OriginalGroup_t : q11LiteralS002G027082OriginalGroup.t = q11LiteralS002G027082T := by
  have hBridge1 : q11LiteralS002G027082OriginalGroup.t = N3.frac (82638819) 1000000000 := by simp only [q11LiteralS002G027082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G027082T = N3.frac (82638819) 1000000000 := by simp only [q11LiteralS002G027082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (82638819 : Int) * 1000000000 = (82638819 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS002G027082OriginalGroup.t = q11LiteralS002G027082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS002G027082OriginalGroup_cells : q11LiteralS002G027082OriginalGroup.cells = q11LiteralS002G027082OriginalCells := rfl
theorem q11LiteralS002G027082C_exact : ContourKit.weierstrassCos q11LiteralS002G027082T = q11LiteralS002G027082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1006829174405714761 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (82638819 : Int) * (82638819 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (82638819 : Int) * (82638819 : Int)) * 1006829174405714761 = (993170825594285239 : Int) * (1000000000 * 1000000000 + (82638819 : Int) * (82638819 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G027082T, q11LiteralS002G027082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 82638819) (d := 1000000000) (e := 993170825594285239) (f := 1006829174405714761) hd hf hq hCross)
theorem q11LiteralS002G027082S_exact : ContourKit.weierstrassSin q11LiteralS002G027082T = q11LiteralS002G027082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1006829174405714761 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (82638819 : Int) * (82638819 : Int)) := by decide +kernel
  have hCross : (2 * (82638819 : Int) * 1000000000) * 1006829174405714761 = (165277638000000000 : Int) * (1000000000 * 1000000000 + (82638819 : Int) * (82638819 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G027082T, q11LiteralS002G027082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 82638819) (d := 1000000000) (e := 165277638000000000) (f := 1006829174405714761) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
