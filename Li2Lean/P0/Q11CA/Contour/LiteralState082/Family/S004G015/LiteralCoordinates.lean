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
def q11LiteralS004G015082T : Rat := ((11073399 : Rat) / 31250000)
def q11LiteralS004G015082C : Rat := ((853942334586799 : Rat) / 1099182665413201)
def q11LiteralS004G015082S : Rat := ((692087437500000 : Rat) / 1099182665413201)
def q11LiteralS004G015082OriginalCells : List Cell := [
      { lo := (55 / 256 : ℚ), hi := (111 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (111 / 512 : ℚ), hi := (7 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G015082OriginalGroup : Grp :=
  { t := ((354348768 / 1000000000 : ℚ)), cells := q11LiteralS004G015082OriginalCells }
theorem q11LiteralS004G015082OriginalGroup_t : q11LiteralS004G015082OriginalGroup.t = q11LiteralS004G015082T := by
  have hBridge1 : q11LiteralS004G015082OriginalGroup.t = N3.frac (354348768) 1000000000 := by simp only [q11LiteralS004G015082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G015082T = N3.frac (11073399) 31250000 := by simp only [q11LiteralS004G015082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (31250000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (354348768 : Int) * 31250000 = (11073399 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G015082OriginalGroup.t = q11LiteralS004G015082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G015082OriginalGroup_cells : q11LiteralS004G015082OriginalGroup.cells = q11LiteralS004G015082OriginalCells := rfl
theorem q11LiteralS004G015082C_exact : ContourKit.weierstrassCos q11LiteralS004G015082T = q11LiteralS004G015082C := by
  have hd : (0 : Int) < 31250000 := by decide +kernel
  have hf : (0 : Int) < 1099182665413201 := by decide +kernel
  have hq : (0 : Int) < (31250000 * 31250000 + (11073399 : Int) * (11073399 : Int)) := by decide +kernel
  have hCross : (31250000 * 31250000 - (11073399 : Int) * (11073399 : Int)) * 1099182665413201 = (853942334586799 : Int) * (31250000 * 31250000 + (11073399 : Int) * (11073399 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G015082T, q11LiteralS004G015082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 11073399) (d := 31250000) (e := 853942334586799) (f := 1099182665413201) hd hf hq hCross)
theorem q11LiteralS004G015082S_exact : ContourKit.weierstrassSin q11LiteralS004G015082T = q11LiteralS004G015082S := by
  have hd : (0 : Int) < 31250000 := by decide +kernel
  have hf : (0 : Int) < 1099182665413201 := by decide +kernel
  have hq : (0 : Int) < (31250000 * 31250000 + (11073399 : Int) * (11073399 : Int)) := by decide +kernel
  have hCross : (2 * (11073399 : Int) * 31250000) * 1099182665413201 = (692087437500000 : Int) * (31250000 * 31250000 + (11073399 : Int) * (11073399 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G015082T, q11LiteralS004G015082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 11073399) (d := 31250000) (e := 692087437500000) (f := 1099182665413201) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
