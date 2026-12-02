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
def q11LiteralS004G003082T : Rat := ((54687429 : Rat) / 200000000)
def q11LiteralS004G003082C : Rat := ((37009285109369959 : Rat) / 42990714890630041)
def q11LiteralS004G003082S : Rat := ((21874971600000000 : Rat) / 42990714890630041)
def q11LiteralS004G003082OriginalCells : List Cell := [
      { lo := (43 / 256 : ℚ), hi := (87 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (87 / 512 : ℚ), hi := (11 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G003082OriginalGroup : Grp :=
  { t := ((273437145 / 1000000000 : ℚ)), cells := q11LiteralS004G003082OriginalCells }
theorem q11LiteralS004G003082OriginalGroup_t : q11LiteralS004G003082OriginalGroup.t = q11LiteralS004G003082T := by
  have hBridge1 : q11LiteralS004G003082OriginalGroup.t = N3.frac (273437145) 1000000000 := by simp only [q11LiteralS004G003082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G003082T = N3.frac (54687429) 200000000 := by simp only [q11LiteralS004G003082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (273437145 : Int) * 200000000 = (54687429 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G003082OriginalGroup.t = q11LiteralS004G003082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G003082OriginalGroup_cells : q11LiteralS004G003082OriginalGroup.cells = q11LiteralS004G003082OriginalCells := rfl
theorem q11LiteralS004G003082C_exact : ContourKit.weierstrassCos q11LiteralS004G003082T = q11LiteralS004G003082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 42990714890630041 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (54687429 : Int) * (54687429 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (54687429 : Int) * (54687429 : Int)) * 42990714890630041 = (37009285109369959 : Int) * (200000000 * 200000000 + (54687429 : Int) * (54687429 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G003082T, q11LiteralS004G003082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 54687429) (d := 200000000) (e := 37009285109369959) (f := 42990714890630041) hd hf hq hCross)
theorem q11LiteralS004G003082S_exact : ContourKit.weierstrassSin q11LiteralS004G003082T = q11LiteralS004G003082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 42990714890630041 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (54687429 : Int) * (54687429 : Int)) := by decide +kernel
  have hCross : (2 * (54687429 : Int) * 200000000) * 42990714890630041 = (21874971600000000 : Int) * (200000000 * 200000000 + (54687429 : Int) * (54687429 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G003082T, q11LiteralS004G003082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 54687429) (d := 200000000) (e := 21874971600000000) (f := 42990714890630041) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
