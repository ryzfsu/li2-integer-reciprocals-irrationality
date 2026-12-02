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
def q11LiteralS002G018082T : Rat := ((9461577 : Rat) / 125000000)
def q11LiteralS002G018082C : Rat := ((15535478560673071 : Rat) / 15714521439326929)
def q11LiteralS002G018082S : Rat := ((2365394250000000 : Rat) / 15714521439326929)
def q11LiteralS002G018082OriginalCells : List Cell := [
      { lo := (49 / 1024 : ℚ), hi := (99 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G018082OriginalGroup : Grp :=
  { t := ((75692616 / 1000000000 : ℚ)), cells := q11LiteralS002G018082OriginalCells }
theorem q11LiteralS002G018082OriginalGroup_t : q11LiteralS002G018082OriginalGroup.t = q11LiteralS002G018082T := by
  have hBridge1 : q11LiteralS002G018082OriginalGroup.t = N3.frac (75692616) 1000000000 := by simp only [q11LiteralS002G018082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G018082T = N3.frac (9461577) 125000000 := by simp only [q11LiteralS002G018082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (75692616 : Int) * 125000000 = (9461577 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G018082OriginalGroup.t = q11LiteralS002G018082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G018082OriginalGroup_cells : q11LiteralS002G018082OriginalGroup.cells = q11LiteralS002G018082OriginalCells := rfl
theorem q11LiteralS002G018082C_exact : ContourKit.weierstrassCos q11LiteralS002G018082T = q11LiteralS002G018082C := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15714521439326929 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (9461577 : Int) * (9461577 : Int)) := by decide +kernel
  have hCross : (125000000 * 125000000 - (9461577 : Int) * (9461577 : Int)) * 15714521439326929 = (15535478560673071 : Int) * (125000000 * 125000000 + (9461577 : Int) * (9461577 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G018082T, q11LiteralS002G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 9461577) (d := 125000000) (e := 15535478560673071) (f := 15714521439326929) hd hf hq hCross)
theorem q11LiteralS002G018082S_exact : ContourKit.weierstrassSin q11LiteralS002G018082T = q11LiteralS002G018082S := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15714521439326929 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (9461577 : Int) * (9461577 : Int)) := by decide +kernel
  have hCross : (2 * (9461577 : Int) * 125000000) * 15714521439326929 = (2365394250000000 : Int) * (125000000 * 125000000 + (9461577 : Int) * (9461577 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G018082T, q11LiteralS002G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 9461577) (d := 125000000) (e := 2365394250000000) (f := 15714521439326929) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
