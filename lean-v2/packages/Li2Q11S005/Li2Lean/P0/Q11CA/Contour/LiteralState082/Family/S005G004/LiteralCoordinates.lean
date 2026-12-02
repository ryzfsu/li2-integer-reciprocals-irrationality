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
def q11LiteralS005G004082T : Rat := ((210356471 : Rat) / 250000000)
def q11LiteralS005G004082C : Rat := ((18250155108426159 : Rat) / 106749844891573841)
def q11LiteralS005G004082S : Rat := ((105178235500000000 : Rat) / 106749844891573841)
def q11LiteralS005G004082OriginalCells : List Cell := [
      { lo := (7 / 16 : ℚ), hi := (57 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (57 / 128 : ℚ), hi := (29 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G004082OriginalGroup : Grp :=
  { t := ((841425884 / 1000000000 : ℚ)), cells := q11LiteralS005G004082OriginalCells }
theorem q11LiteralS005G004082OriginalGroup_t : q11LiteralS005G004082OriginalGroup.t = q11LiteralS005G004082T := by
  have hBridge1 : q11LiteralS005G004082OriginalGroup.t = N3.frac (841425884) 1000000000 := by simp only [q11LiteralS005G004082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G004082T = N3.frac (210356471) 250000000 := by simp only [q11LiteralS005G004082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (841425884 : Int) * 250000000 = (210356471 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G004082OriginalGroup.t = q11LiteralS005G004082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS005G004082OriginalGroup_cells : q11LiteralS005G004082OriginalGroup.cells = q11LiteralS005G004082OriginalCells := rfl
theorem q11LiteralS005G004082C_exact : ContourKit.weierstrassCos q11LiteralS005G004082T = q11LiteralS005G004082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 106749844891573841 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (210356471 : Int) * (210356471 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (210356471 : Int) * (210356471 : Int)) * 106749844891573841 = (18250155108426159 : Int) * (250000000 * 250000000 + (210356471 : Int) * (210356471 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G004082T, q11LiteralS005G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 210356471) (d := 250000000) (e := 18250155108426159) (f := 106749844891573841) hd hf hq hCross)
theorem q11LiteralS005G004082S_exact : ContourKit.weierstrassSin q11LiteralS005G004082T = q11LiteralS005G004082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 106749844891573841 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (210356471 : Int) * (210356471 : Int)) := by decide +kernel
  have hCross : (2 * (210356471 : Int) * 250000000) * 106749844891573841 = (105178235500000000 : Int) * (250000000 * 250000000 + (210356471 : Int) * (210356471 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G004082T, q11LiteralS005G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 210356471) (d := 250000000) (e := 105178235500000000) (f := 106749844891573841) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
