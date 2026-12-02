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
def q11LiteralS003G036082T : Rat := ((28472801 : Rat) / 125000000)
def q11LiteralS003G036082C : Rat := ((14814299603214399 : Rat) / 16435700396785601)
def q11LiteralS003G036082S : Rat := ((7118200250000000 : Rat) / 16435700396785601)
def q11LiteralS003G036082OriginalCells : List Cell := [
      { lo := (9 / 64 : ℚ), hi := (73 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (73 / 512 : ℚ), hi := (37 / 256 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G036082OriginalGroup : Grp :=
  { t := ((227782408 / 1000000000 : ℚ)), cells := q11LiteralS003G036082OriginalCells }
theorem q11LiteralS003G036082OriginalGroup_t : q11LiteralS003G036082OriginalGroup.t = q11LiteralS003G036082T := by
  have hBridge1 : q11LiteralS003G036082OriginalGroup.t = N3.frac (227782408) 1000000000 := by simp only [q11LiteralS003G036082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G036082T = N3.frac (28472801) 125000000 := by simp only [q11LiteralS003G036082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (227782408 : Int) * 125000000 = (28472801 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G036082OriginalGroup.t = q11LiteralS003G036082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G036082OriginalGroup_cells : q11LiteralS003G036082OriginalGroup.cells = q11LiteralS003G036082OriginalCells := rfl
theorem q11LiteralS003G036082C_exact : ContourKit.weierstrassCos q11LiteralS003G036082T = q11LiteralS003G036082C := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 16435700396785601 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (28472801 : Int) * (28472801 : Int)) := by decide +kernel
  have hCross : (125000000 * 125000000 - (28472801 : Int) * (28472801 : Int)) * 16435700396785601 = (14814299603214399 : Int) * (125000000 * 125000000 + (28472801 : Int) * (28472801 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G036082T, q11LiteralS003G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 28472801) (d := 125000000) (e := 14814299603214399) (f := 16435700396785601) hd hf hq hCross)
theorem q11LiteralS003G036082S_exact : ContourKit.weierstrassSin q11LiteralS003G036082T = q11LiteralS003G036082S := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 16435700396785601 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (28472801 : Int) * (28472801 : Int)) := by decide +kernel
  have hCross : (2 * (28472801 : Int) * 125000000) * 16435700396785601 = (7118200250000000 : Int) * (125000000 * 125000000 + (28472801 : Int) * (28472801 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G036082T, q11LiteralS003G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 28472801) (d := 125000000) (e := 7118200250000000) (f := 16435700396785601) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
