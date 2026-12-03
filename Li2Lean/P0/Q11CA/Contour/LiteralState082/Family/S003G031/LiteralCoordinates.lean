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
def q11LiteralS003G031082T : Rat := ((97862477 : Rat) / 500000000)
def q11LiteralS003G031082C : Rat := ((240422935595424471 : Rat) / 259577064404575529)
def q11LiteralS003G031082S : Rat := ((97862477000000000 : Rat) / 259577064404575529)
def q11LiteralS003G031082OriginalCells : List Cell := [
      { lo := (31 / 256 : ℚ), hi := (63 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (63 / 512 : ℚ), hi := (1 / 8 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G031082OriginalGroup : Grp :=
  { t := ((195724954 / 1000000000 : ℚ)), cells := q11LiteralS003G031082OriginalCells }
theorem q11LiteralS003G031082OriginalGroup_t : q11LiteralS003G031082OriginalGroup.t = q11LiteralS003G031082T := by
  have hBridge1 : q11LiteralS003G031082OriginalGroup.t = N3.frac (195724954) 1000000000 := by simp only [q11LiteralS003G031082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G031082T = N3.frac (97862477) 500000000 := by simp only [q11LiteralS003G031082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (195724954 : Int) * 500000000 = (97862477 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G031082OriginalGroup.t = q11LiteralS003G031082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G031082OriginalGroup_cells : q11LiteralS003G031082OriginalGroup.cells = q11LiteralS003G031082OriginalCells := rfl
theorem q11LiteralS003G031082C_exact : ContourKit.weierstrassCos q11LiteralS003G031082T = q11LiteralS003G031082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 259577064404575529 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (97862477 : Int) * (97862477 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (97862477 : Int) * (97862477 : Int)) * 259577064404575529 = (240422935595424471 : Int) * (500000000 * 500000000 + (97862477 : Int) * (97862477 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G031082T, q11LiteralS003G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 97862477) (d := 500000000) (e := 240422935595424471) (f := 259577064404575529) hd hf hq hCross)
theorem q11LiteralS003G031082S_exact : ContourKit.weierstrassSin q11LiteralS003G031082T = q11LiteralS003G031082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 259577064404575529 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (97862477 : Int) * (97862477 : Int)) := by decide +kernel
  have hCross : (2 * (97862477 : Int) * 500000000) * 259577064404575529 = (97862477000000000 : Int) * (500000000 * 500000000 + (97862477 : Int) * (97862477 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G031082T, q11LiteralS003G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 97862477) (d := 500000000) (e := 97862477000000000) (f := 259577064404575529) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
