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
def q11LiteralS002G004082T : Rat := ((12980317 : Rat) / 200000000)
def q11LiteralS002G004082C : Rat := ((39831511370579511 : Rat) / 40168488629420489)
def q11LiteralS002G004082S : Rat := ((5192126800000000 : Rat) / 40168488629420489)
def q11LiteralS002G004082OriginalCells : List Cell := [
      { lo := (21 / 512 : ℚ), hi := (85 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G004082OriginalGroup : Grp :=
  { t := ((64901585 / 1000000000 : ℚ)), cells := q11LiteralS002G004082OriginalCells }
theorem q11LiteralS002G004082OriginalGroup_t : q11LiteralS002G004082OriginalGroup.t = q11LiteralS002G004082T := by
  have hBridge1 : q11LiteralS002G004082OriginalGroup.t = N3.frac (64901585) 1000000000 := by simp only [q11LiteralS002G004082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G004082T = N3.frac (12980317) 200000000 := by simp only [q11LiteralS002G004082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (64901585 : Int) * 200000000 = (12980317 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G004082OriginalGroup.t = q11LiteralS002G004082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G004082OriginalGroup_cells : q11LiteralS002G004082OriginalGroup.cells = q11LiteralS002G004082OriginalCells := rfl
theorem q11LiteralS002G004082C_exact : ContourKit.weierstrassCos q11LiteralS002G004082T = q11LiteralS002G004082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40168488629420489 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (12980317 : Int) * (12980317 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (12980317 : Int) * (12980317 : Int)) * 40168488629420489 = (39831511370579511 : Int) * (200000000 * 200000000 + (12980317 : Int) * (12980317 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G004082T, q11LiteralS002G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 12980317) (d := 200000000) (e := 39831511370579511) (f := 40168488629420489) hd hf hq hCross)
theorem q11LiteralS002G004082S_exact : ContourKit.weierstrassSin q11LiteralS002G004082T = q11LiteralS002G004082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40168488629420489 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (12980317 : Int) * (12980317 : Int)) := by decide +kernel
  have hCross : (2 * (12980317 : Int) * 200000000) * 40168488629420489 = (5192126800000000 : Int) * (200000000 * 200000000 + (12980317 : Int) * (12980317 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G004082T, q11LiteralS002G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 12980317) (d := 200000000) (e := 5192126800000000) (f := 40168488629420489) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
