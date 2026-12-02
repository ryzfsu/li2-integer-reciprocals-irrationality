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
def q11LiteralS002G035082T : Rat := ((88819857 : Rat) / 1000000000)
def q11LiteralS002G035082C : Rat := ((992111033002499551 : Rat) / 1007888966997500449)
def q11LiteralS002G035082S : Rat := ((177639714000000000 : Rat) / 1007888966997500449)
def q11LiteralS002G035082OriginalCells : List Cell := [
      { lo := (115 / 2048 : ℚ), hi := (29 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G035082OriginalGroup : Grp :=
  { t := ((88819857 / 1000000000 : ℚ)), cells := q11LiteralS002G035082OriginalCells }
theorem q11LiteralS002G035082OriginalGroup_t : q11LiteralS002G035082OriginalGroup.t = q11LiteralS002G035082T := by
  have hBridge1 : q11LiteralS002G035082OriginalGroup.t = N3.frac (88819857) 1000000000 := by simp only [q11LiteralS002G035082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G035082T = N3.frac (88819857) 1000000000 := by simp only [q11LiteralS002G035082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (88819857 : Int) * 1000000000 = (88819857 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS002G035082OriginalGroup.t = q11LiteralS002G035082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS002G035082OriginalGroup_cells : q11LiteralS002G035082OriginalGroup.cells = q11LiteralS002G035082OriginalCells := rfl
theorem q11LiteralS002G035082C_exact : ContourKit.weierstrassCos q11LiteralS002G035082T = q11LiteralS002G035082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1007888966997500449 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (88819857 : Int) * (88819857 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (88819857 : Int) * (88819857 : Int)) * 1007888966997500449 = (992111033002499551 : Int) * (1000000000 * 1000000000 + (88819857 : Int) * (88819857 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G035082T, q11LiteralS002G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 88819857) (d := 1000000000) (e := 992111033002499551) (f := 1007888966997500449) hd hf hq hCross)
theorem q11LiteralS002G035082S_exact : ContourKit.weierstrassSin q11LiteralS002G035082T = q11LiteralS002G035082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1007888966997500449 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (88819857 : Int) * (88819857 : Int)) := by decide +kernel
  have hCross : (2 * (88819857 : Int) * 1000000000) * 1007888966997500449 = (177639714000000000 : Int) * (1000000000 * 1000000000 + (88819857 : Int) * (88819857 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G035082T, q11LiteralS002G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 88819857) (d := 1000000000) (e := 177639714000000000) (f := 1007888966997500449) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
