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
def q11LiteralS003G030082T : Rat := ((1479387 : Rat) / 7812500)
def q11LiteralS003G030082C : Rat := ((58846570354231 : Rat) / 63223742145769)
def q11LiteralS003G030082S : Rat := ((23115421875000 : Rat) / 63223742145769)
def q11LiteralS003G030082OriginalCells : List Cell := [
      { lo := (15 / 128 : ℚ), hi := (61 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (61 / 512 : ℚ), hi := (31 / 256 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G030082OriginalGroup : Grp :=
  { t := ((189361536 / 1000000000 : ℚ)), cells := q11LiteralS003G030082OriginalCells }
theorem q11LiteralS003G030082OriginalGroup_t : q11LiteralS003G030082OriginalGroup.t = q11LiteralS003G030082T := by
  have hBridge1 : q11LiteralS003G030082OriginalGroup.t = N3.frac (189361536) 1000000000 := by simp only [q11LiteralS003G030082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G030082T = N3.frac (1479387) 7812500 := by simp only [q11LiteralS003G030082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (7812500 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (189361536 : Int) * 7812500 = (1479387 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G030082OriginalGroup.t = q11LiteralS003G030082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G030082OriginalGroup_cells : q11LiteralS003G030082OriginalGroup.cells = q11LiteralS003G030082OriginalCells := rfl
theorem q11LiteralS003G030082C_exact : ContourKit.weierstrassCos q11LiteralS003G030082T = q11LiteralS003G030082C := by
  have hd : (0 : Int) < 7812500 := by decide +kernel
  have hf : (0 : Int) < 63223742145769 := by decide +kernel
  have hq : (0 : Int) < (7812500 * 7812500 + (1479387 : Int) * (1479387 : Int)) := by decide +kernel
  have hCross : (7812500 * 7812500 - (1479387 : Int) * (1479387 : Int)) * 63223742145769 = (58846570354231 : Int) * (7812500 * 7812500 + (1479387 : Int) * (1479387 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G030082T, q11LiteralS003G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 1479387) (d := 7812500) (e := 58846570354231) (f := 63223742145769) hd hf hq hCross)
theorem q11LiteralS003G030082S_exact : ContourKit.weierstrassSin q11LiteralS003G030082T = q11LiteralS003G030082S := by
  have hd : (0 : Int) < 7812500 := by decide +kernel
  have hf : (0 : Int) < 63223742145769 := by decide +kernel
  have hq : (0 : Int) < (7812500 * 7812500 + (1479387 : Int) * (1479387 : Int)) := by decide +kernel
  have hCross : (2 * (1479387 : Int) * 7812500) * 63223742145769 = (23115421875000 : Int) * (7812500 * 7812500 + (1479387 : Int) * (1479387 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G030082T, q11LiteralS003G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 1479387) (d := 7812500) (e := 23115421875000) (f := 63223742145769) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
