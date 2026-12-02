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
def q11LiteralS001G004082T : Rat := ((8536083 : Rat) / 250000000)
def q11LiteralS001G004082C : Rat := ((62427135287017111 : Rat) / 62572864712982889)
def q11LiteralS001G004082S : Rat := ((4268041500000000 : Rat) / 62572864712982889)
def q11LiteralS001G004082OriginalCells : List Cell := [
      { lo := (11 / 512 : ℚ), hi := (45 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G004082OriginalGroup : Grp :=
  { t := ((34144332 / 1000000000 : ℚ)), cells := q11LiteralS001G004082OriginalCells }
theorem q11LiteralS001G004082OriginalGroup_t : q11LiteralS001G004082OriginalGroup.t = q11LiteralS001G004082T := by
  have hBridge1 : q11LiteralS001G004082OriginalGroup.t = N3.frac (34144332) 1000000000 := by simp only [q11LiteralS001G004082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G004082T = N3.frac (8536083) 250000000 := by simp only [q11LiteralS001G004082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (34144332 : Int) * 250000000 = (8536083 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G004082OriginalGroup.t = q11LiteralS001G004082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G004082OriginalGroup_cells : q11LiteralS001G004082OriginalGroup.cells = q11LiteralS001G004082OriginalCells := rfl
theorem q11LiteralS001G004082C_exact : ContourKit.weierstrassCos q11LiteralS001G004082T = q11LiteralS001G004082C := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62572864712982889 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (8536083 : Int) * (8536083 : Int)) := by decide +kernel
  have hCross : (250000000 * 250000000 - (8536083 : Int) * (8536083 : Int)) * 62572864712982889 = (62427135287017111 : Int) * (250000000 * 250000000 + (8536083 : Int) * (8536083 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G004082T, q11LiteralS001G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 8536083) (d := 250000000) (e := 62427135287017111) (f := 62572864712982889) hd hf hq hCross)
theorem q11LiteralS001G004082S_exact : ContourKit.weierstrassSin q11LiteralS001G004082T = q11LiteralS001G004082S := by
  have hd : (0 : Int) < 250000000 := by decide +kernel
  have hf : (0 : Int) < 62572864712982889 := by decide +kernel
  have hq : (0 : Int) < (250000000 * 250000000 + (8536083 : Int) * (8536083 : Int)) := by decide +kernel
  have hCross : (2 * (8536083 : Int) * 250000000) * 62572864712982889 = (4268041500000000 : Int) * (250000000 * 250000000 + (8536083 : Int) * (8536083 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G004082T, q11LiteralS001G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 8536083) (d := 250000000) (e := 4268041500000000) (f := 62572864712982889) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
