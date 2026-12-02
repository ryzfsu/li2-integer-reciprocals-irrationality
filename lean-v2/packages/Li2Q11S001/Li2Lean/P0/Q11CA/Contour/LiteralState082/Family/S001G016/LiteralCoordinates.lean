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
def q11LiteralS001G016082T : Rat := ((5420263 : Rat) / 125000000)
def q11LiteralS001G016082C : Rat := ((15595620749010831 : Rat) / 15654379250989169)
def q11LiteralS001G016082S : Rat := ((1355065750000000 : Rat) / 15654379250989169)
def q11LiteralS001G016082OriginalCells : List Cell := [
      { lo := (7 / 256 : ℚ), hi := (57 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G016082OriginalGroup : Grp :=
  { t := ((43362104 / 1000000000 : ℚ)), cells := q11LiteralS001G016082OriginalCells }
theorem q11LiteralS001G016082OriginalGroup_t : q11LiteralS001G016082OriginalGroup.t = q11LiteralS001G016082T := by
  have hBridge1 : q11LiteralS001G016082OriginalGroup.t = N3.frac (43362104) 1000000000 := by simp only [q11LiteralS001G016082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G016082T = N3.frac (5420263) 125000000 := by simp only [q11LiteralS001G016082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (43362104 : Int) * 125000000 = (5420263 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G016082OriginalGroup.t = q11LiteralS001G016082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G016082OriginalGroup_cells : q11LiteralS001G016082OriginalGroup.cells = q11LiteralS001G016082OriginalCells := rfl
theorem q11LiteralS001G016082C_exact : ContourKit.weierstrassCos q11LiteralS001G016082T = q11LiteralS001G016082C := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15654379250989169 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (5420263 : Int) * (5420263 : Int)) := by decide +kernel
  have hCross : (125000000 * 125000000 - (5420263 : Int) * (5420263 : Int)) * 15654379250989169 = (15595620749010831 : Int) * (125000000 * 125000000 + (5420263 : Int) * (5420263 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G016082T, q11LiteralS001G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 5420263) (d := 125000000) (e := 15595620749010831) (f := 15654379250989169) hd hf hq hCross)
theorem q11LiteralS001G016082S_exact : ContourKit.weierstrassSin q11LiteralS001G016082T = q11LiteralS001G016082S := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15654379250989169 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (5420263 : Int) * (5420263 : Int)) := by decide +kernel
  have hCross : (2 * (5420263 : Int) * 125000000) * 15654379250989169 = (1355065750000000 : Int) * (125000000 * 125000000 + (5420263 : Int) * (5420263 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G016082T, q11LiteralS001G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 5420263) (d := 125000000) (e := 1355065750000000) (f := 15654379250989169) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
