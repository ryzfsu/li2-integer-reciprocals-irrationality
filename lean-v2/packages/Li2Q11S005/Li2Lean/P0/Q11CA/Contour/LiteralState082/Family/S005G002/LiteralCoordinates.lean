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
def q11LiteralS005G002082T : Rat := ((190212039 : Rat) / 250000000)
def q11LiteralS005G002082C : Rat := ((26319380219462479 : Rat) / 98680619780537521)
def q11LiteralS005G002082S : Rat := ((95106019500000000 : Rat) / 98680619780537521)
def q11LiteralS005G002082OriginalCells : List Cell := [
      { lo := (13 / 32 : ℚ), hi := (53 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (53 / 128 : ℚ), hi := (27 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G002082OriginalGroup : Grp :=
  { t := ((760848156 / 1000000000 : ℚ)), cells := q11LiteralS005G002082OriginalCells }
theorem q11LiteralS005G002082OriginalGroup_t : q11LiteralS005G002082OriginalGroup.t = q11LiteralS005G002082T := by
  have hBridge1 : q11LiteralS005G002082OriginalGroup.t = N3.frac (760848156) 1000000000 := by simp only [q11LiteralS005G002082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G002082T = N3.frac (190212039) 250000000 := by simp only [q11LiteralS005G002082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (760848156 : Int) * 250000000 = (190212039 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G002082OriginalGroup.t = q11LiteralS005G002082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS005G002082OriginalGroup_cells : q11LiteralS005G002082OriginalGroup.cells = q11LiteralS005G002082OriginalCells := rfl
theorem q11LiteralS005G002082C_exact : ContourKit.weierstrassCos q11LiteralS005G002082T = q11LiteralS005G002082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 98680619780537521 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (190212039 : Int) * (190212039 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (190212039 : Int) * (190212039 : Int)) * 98680619780537521 = (26319380219462479 : Int) * (250000000 * 250000000 + (190212039 : Int) * (190212039 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G002082T, q11LiteralS005G002082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 190212039) (d := 250000000) (e := 26319380219462479) (f := 98680619780537521) hd hf hq hCross)
theorem q11LiteralS005G002082S_exact : ContourKit.weierstrassSin q11LiteralS005G002082T = q11LiteralS005G002082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 98680619780537521 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (190212039 : Int) * (190212039 : Int)) := by decide +kernel
  have hCross : (2 * (190212039 : Int) * 250000000) * 98680619780537521 = (95106019500000000 : Int) * (250000000 * 250000000 + (190212039 : Int) * (190212039 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G002082T, q11LiteralS005G002082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 190212039) (d := 250000000) (e := 95106019500000000) (f := 98680619780537521) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
