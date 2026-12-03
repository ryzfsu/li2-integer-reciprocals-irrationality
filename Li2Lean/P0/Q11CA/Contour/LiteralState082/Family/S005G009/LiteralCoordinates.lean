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
def q11LiteralS005G009082T : Rat := ((134560167 : Rat) / 125000000)
def q11LiteralS005G009082C : Rat := ((-2481438543067889 : Rat) / 33731438543067889)
def q11LiteralS005G009082S : Rat := ((33640041750000000 : Rat) / 33731438543067889)
def q11LiteralS005G009082OriginalCells : List Cell := [
      { lo := (33 / 64 : ℚ), hi := (67 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (67 / 128 : ℚ), hi := (17 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G009082OriginalGroup : Grp :=
  { t := ((1076481336 / 1000000000 : ℚ)), cells := q11LiteralS005G009082OriginalCells }
theorem q11LiteralS005G009082OriginalGroup_t : q11LiteralS005G009082OriginalGroup.t = q11LiteralS005G009082T := by
  have hBridge1 : q11LiteralS005G009082OriginalGroup.t = N3.frac (1076481336) 1000000000 := by simp only [q11LiteralS005G009082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G009082T = N3.frac (134560167) 125000000 := by simp only [q11LiteralS005G009082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (1076481336 : Int) * 125000000 = (134560167 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G009082OriginalGroup.t = q11LiteralS005G009082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS005G009082OriginalGroup_cells : q11LiteralS005G009082OriginalGroup.cells = q11LiteralS005G009082OriginalCells := rfl
theorem q11LiteralS005G009082C_exact : ContourKit.weierstrassCos q11LiteralS005G009082T = q11LiteralS005G009082C := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 33731438543067889 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (134560167 : Int) * (134560167 : Int)) := by decide +kernel
  have hCross : (125000000 * 125000000 - (134560167 : Int) * (134560167 : Int)) * 33731438543067889 = (-2481438543067889 : Int) * (125000000 * 125000000 + (134560167 : Int) * (134560167 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G009082T, q11LiteralS005G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 134560167) (d := 125000000) (e := -2481438543067889) (f := 33731438543067889) hd hf hq hCross)
theorem q11LiteralS005G009082S_exact : ContourKit.weierstrassSin q11LiteralS005G009082T = q11LiteralS005G009082S := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 33731438543067889 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (134560167 : Int) * (134560167 : Int)) := by decide +kernel
  have hCross : (2 * (134560167 : Int) * 125000000) * 33731438543067889 = (33640041750000000 : Int) * (125000000 * 125000000 + (134560167 : Int) * (134560167 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G009082T, q11LiteralS005G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 134560167) (d := 125000000) (e := 33640041750000000) (f := 33731438543067889) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
