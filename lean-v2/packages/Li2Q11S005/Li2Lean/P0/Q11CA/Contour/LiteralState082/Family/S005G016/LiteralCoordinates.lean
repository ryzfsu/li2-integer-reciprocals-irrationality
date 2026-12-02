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
def q11LiteralS005G016082T : Rat := ((153711039 : Rat) / 100000000)
def q11LiteralS005G016082C : Rat := ((-13627083510459521 : Rat) / 33627083510459521)
def q11LiteralS005G016082S : Rat := ((30742207800000000 : Rat) / 33627083510459521)
def q11LiteralS005G016082OriginalCells : List Cell := [
      { lo := (5 / 8 : ℚ), hi := (81 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (81 / 128 : ℚ), hi := (41 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G016082OriginalGroup : Grp :=
  { t := ((1537110390 / 1000000000 : ℚ)), cells := q11LiteralS005G016082OriginalCells }
theorem q11LiteralS005G016082OriginalGroup_t : q11LiteralS005G016082OriginalGroup.t = q11LiteralS005G016082T := by
  have hBridge1 : q11LiteralS005G016082OriginalGroup.t = N3.frac (1537110390) 1000000000 := by simp only [q11LiteralS005G016082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G016082T = N3.frac (153711039) 100000000 := by simp only [q11LiteralS005G016082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (100000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (1537110390 : Int) * 100000000 = (153711039 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G016082OriginalGroup.t = q11LiteralS005G016082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS005G016082OriginalGroup_cells : q11LiteralS005G016082OriginalGroup.cells = q11LiteralS005G016082OriginalCells := rfl
theorem q11LiteralS005G016082C_exact : ContourKit.weierstrassCos q11LiteralS005G016082T = q11LiteralS005G016082C := by
  have hd : (0 : Int) < 100000000 := by decide +kernel
  have hf : (0 : Int) < 33627083510459521 := by decide +kernel
  have hq : (0 : Int) < (100000000 * 100000000 + (153711039 : Int) * (153711039 : Int)) := by decide +kernel
  have hCross : (100000000 * 100000000 - (153711039 : Int) * (153711039 : Int)) * 33627083510459521 = (-13627083510459521 : Int) * (100000000 * 100000000 + (153711039 : Int) * (153711039 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G016082T, q11LiteralS005G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 153711039) (d := 100000000) (e := -13627083510459521) (f := 33627083510459521) hd hf hq hCross)
theorem q11LiteralS005G016082S_exact : ContourKit.weierstrassSin q11LiteralS005G016082T = q11LiteralS005G016082S := by
  have hd : (0 : Int) < 100000000 := by decide +kernel
  have hf : (0 : Int) < 33627083510459521 := by decide +kernel
  have hq : (0 : Int) < (100000000 * 100000000 + (153711039 : Int) * (153711039 : Int)) := by decide +kernel
  have hCross : (2 * (153711039 : Int) * 100000000) * 33627083510459521 = (30742207800000000 : Int) * (100000000 * 100000000 + (153711039 : Int) * (153711039 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G016082T, q11LiteralS005G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 153711039) (d := 100000000) (e := 30742207800000000) (f := 33627083510459521) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
