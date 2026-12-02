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
def q11LiteralS001G027082T : Rat := ((12954539 : Rat) / 250000000)
def q11LiteralS001G027082C : Rat := ((62332179919297479 : Rat) / 62667820080702521)
def q11LiteralS001G027082S : Rat := ((6477269500000000 : Rat) / 62667820080702521)
def q11LiteralS001G027082OriginalCells : List Cell := [
      { lo := (67 / 2048 : ℚ), hi := (17 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G027082OriginalGroup : Grp :=
  { t := ((51818156 / 1000000000 : ℚ)), cells := q11LiteralS001G027082OriginalCells }
theorem q11LiteralS001G027082OriginalGroup_t : q11LiteralS001G027082OriginalGroup.t = q11LiteralS001G027082T := by
  have hBridge1 : q11LiteralS001G027082OriginalGroup.t = N3.frac (51818156) 1000000000 := by simp only [q11LiteralS001G027082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G027082T = N3.frac (12954539) 250000000 := by simp only [q11LiteralS001G027082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (51818156 : Int) * 250000000 = (12954539 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G027082OriginalGroup.t = q11LiteralS001G027082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G027082OriginalGroup_cells : q11LiteralS001G027082OriginalGroup.cells = q11LiteralS001G027082OriginalCells := rfl
theorem q11LiteralS001G027082C_exact : ContourKit.weierstrassCos q11LiteralS001G027082T = q11LiteralS001G027082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62667820080702521 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (12954539 : Int) * (12954539 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (12954539 : Int) * (12954539 : Int)) * 62667820080702521 = (62332179919297479 : Int) * (250000000 * 250000000 + (12954539 : Int) * (12954539 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G027082T, q11LiteralS001G027082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 12954539) (d := 250000000) (e := 62332179919297479) (f := 62667820080702521) hd hf hq hCross)
theorem q11LiteralS001G027082S_exact : ContourKit.weierstrassSin q11LiteralS001G027082T = q11LiteralS001G027082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62667820080702521 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (12954539 : Int) * (12954539 : Int)) := by decide +kernel
  have hCross : (2 * (12954539 : Int) * 250000000) * 62667820080702521 = (6477269500000000 : Int) * (250000000 * 250000000 + (12954539 : Int) * (12954539 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G027082T, q11LiteralS001G027082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 12954539) (d := 250000000) (e := 6477269500000000) (f := 62667820080702521) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
