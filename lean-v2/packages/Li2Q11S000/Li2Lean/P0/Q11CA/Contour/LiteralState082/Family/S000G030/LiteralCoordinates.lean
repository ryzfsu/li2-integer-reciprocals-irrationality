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
def q11LiteralS000G030082T : Rat := ((935899 : Rat) / 40000000)
def q11LiteralS000G030082C : Rat := ((1599124093061799 : Rat) / 1600875906938201)
def q11LiteralS000G030082S : Rat := ((74871920000000 : Rat) / 1600875906938201)
def q11LiteralS000G030082OriginalCells : List Cell := [
      { lo := (15 / 1024 : ℚ), hi := (31 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS000G030082OriginalGroup : Grp :=
  { t := ((23397475 / 1000000000 : ℚ)), cells := q11LiteralS000G030082OriginalCells }
theorem q11LiteralS000G030082OriginalGroup_t : q11LiteralS000G030082OriginalGroup.t = q11LiteralS000G030082T := by
  have hBridge1 : q11LiteralS000G030082OriginalGroup.t = N3.frac (23397475) 1000000000 := by simp only [q11LiteralS000G030082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS000G030082T = N3.frac (935899) 40000000 := by simp only [q11LiteralS000G030082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (40000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (23397475 : Int) * 40000000 = (935899 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS000G030082OriginalGroup.t = q11LiteralS000G030082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS000G030082OriginalGroup_cells : q11LiteralS000G030082OriginalGroup.cells = q11LiteralS000G030082OriginalCells := rfl
theorem q11LiteralS000G030082C_exact : ContourKit.weierstrassCos q11LiteralS000G030082T = q11LiteralS000G030082C := by
  have hd : (0 : Int) < 40000000 := by decide +kernel
  have hf : (0 : Int) < 1600875906938201 := by decide +kernel
  have hq : (0 : Int) < (40000000 * 40000000 + (935899 : Int) * (935899 : Int)) := by decide +kernel
  have hCross : (40000000 * 40000000 - (935899 : Int) * (935899 : Int)) * 1600875906938201 = (1599124093061799 : Int) * (40000000 * 40000000 + (935899 : Int) * (935899 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G030082T, q11LiteralS000G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 935899) (d := 40000000) (e := 1599124093061799) (f := 1600875906938201) hd hf hq hCross)
theorem q11LiteralS000G030082S_exact : ContourKit.weierstrassSin q11LiteralS000G030082T = q11LiteralS000G030082S := by
  have hd : (0 : Int) < 40000000 := by decide +kernel
  have hf : (0 : Int) < 1600875906938201 := by decide +kernel
  have hq : (0 : Int) < (40000000 * 40000000 + (935899 : Int) * (935899 : Int)) := by decide +kernel
  have hCross : (2 * (935899 : Int) * 40000000) * 1600875906938201 = (74871920000000 : Int) * (40000000 * 40000000 + (935899 : Int) * (935899 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G030082T, q11LiteralS000G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 935899) (d := 40000000) (e := 74871920000000) (f := 1600875906938201) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
