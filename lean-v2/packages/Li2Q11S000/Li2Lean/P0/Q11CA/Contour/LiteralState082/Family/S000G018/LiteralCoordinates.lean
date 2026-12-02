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
def q11LiteralS000G018082T : Rat := ((567611 : Rat) / 40000000)
def q11LiteralS000G018082C : Rat := ((1599677817752679 : Rat) / 1600322182247321)
def q11LiteralS000G018082S : Rat := ((45408880000000 : Rat) / 1600322182247321)
def q11LiteralS000G018082OriginalCells : List Cell := [
      { lo := (9 / 1024 : ℚ), hi := (19 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS000G018082OriginalGroup : Grp :=
  { t := ((14190275 / 1000000000 : ℚ)), cells := q11LiteralS000G018082OriginalCells }
theorem q11LiteralS000G018082OriginalGroup_t : q11LiteralS000G018082OriginalGroup.t = q11LiteralS000G018082T := by
  have hBridge1 : q11LiteralS000G018082OriginalGroup.t = N3.frac (14190275) 1000000000 := by simp only [q11LiteralS000G018082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS000G018082T = N3.frac (567611) 40000000 := by simp only [q11LiteralS000G018082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (40000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (14190275 : Int) * 40000000 = (567611 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS000G018082OriginalGroup.t = q11LiteralS000G018082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS000G018082OriginalGroup_cells : q11LiteralS000G018082OriginalGroup.cells = q11LiteralS000G018082OriginalCells := rfl
theorem q11LiteralS000G018082C_exact : ContourKit.weierstrassCos q11LiteralS000G018082T = q11LiteralS000G018082C := by
  have hd : (0 : Int) < 40000000 := by decide +kernel
  have hf : (0 : Int) < 1600322182247321 := by decide +kernel
  have hq : (0 : Int) < (40000000 * 40000000 + (567611 : Int) * (567611 : Int)) := by decide +kernel
  have hCross : (40000000 * 40000000 - (567611 : Int) * (567611 : Int)) * 1600322182247321 = (1599677817752679 : Int) * (40000000 * 40000000 + (567611 : Int) * (567611 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G018082T, q11LiteralS000G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 567611) (d := 40000000) (e := 1599677817752679) (f := 1600322182247321) hd hf hq hCross)
theorem q11LiteralS000G018082S_exact : ContourKit.weierstrassSin q11LiteralS000G018082T = q11LiteralS000G018082S := by
  have hd : (0 : Int) < 40000000 := by decide +kernel
  have hf : (0 : Int) < 1600322182247321 := by decide +kernel
  have hq : (0 : Int) < (40000000 * 40000000 + (567611 : Int) * (567611 : Int)) := by decide +kernel
  have hCross : (2 * (567611 : Int) * 40000000) * 1600322182247321 = (45408880000000 : Int) * (40000000 * 40000000 + (567611 : Int) * (567611 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G018082T, q11LiteralS000G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 567611) (d := 40000000) (e := 45408880000000) (f := 1600322182247321) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
