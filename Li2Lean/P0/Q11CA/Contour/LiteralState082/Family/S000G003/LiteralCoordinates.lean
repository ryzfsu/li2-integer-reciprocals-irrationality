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
def q11LiteralS000G003082T : Rat := ((2684473 : Rat) / 1000000000)
def q11LiteralS000G003082C : Rat := ((999992793604712271 : Rat) / 1000007206395287729)
def q11LiteralS000G003082S : Rat := ((5368946000000000 : Rat) / 1000007206395287729)
def q11LiteralS000G003082OriginalCells : List Cell := [
      { lo := (3 / 2048 : ℚ), hi := (1 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS000G003082OriginalGroup : Grp :=
  { t := ((2684473 / 1000000000 : ℚ)), cells := q11LiteralS000G003082OriginalCells }
theorem q11LiteralS000G003082OriginalGroup_t : q11LiteralS000G003082OriginalGroup.t = q11LiteralS000G003082T := by
  have hBridge1 : q11LiteralS000G003082OriginalGroup.t = N3.frac (2684473) 1000000000 := by simp only [q11LiteralS000G003082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS000G003082T = N3.frac (2684473) 1000000000 := by simp only [q11LiteralS000G003082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (2684473 : Int) * 1000000000 = (2684473 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS000G003082OriginalGroup.t = q11LiteralS000G003082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS000G003082OriginalGroup_cells : q11LiteralS000G003082OriginalGroup.cells = q11LiteralS000G003082OriginalCells := rfl
theorem q11LiteralS000G003082C_exact : ContourKit.weierstrassCos q11LiteralS000G003082T = q11LiteralS000G003082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1000007206395287729 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (2684473 : Int) * (2684473 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (2684473 : Int) * (2684473 : Int)) * 1000007206395287729 = (999992793604712271 : Int) * (1000000000 * 1000000000 + (2684473 : Int) * (2684473 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G003082T, q11LiteralS000G003082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 2684473) (d := 1000000000) (e := 999992793604712271) (f := 1000007206395287729) hd hf hq hCross)
theorem q11LiteralS000G003082S_exact : ContourKit.weierstrassSin q11LiteralS000G003082T = q11LiteralS000G003082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1000007206395287729 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (2684473 : Int) * (2684473 : Int)) := by decide +kernel
  have hCross : (2 * (2684473 : Int) * 1000000000) * 1000007206395287729 = (5368946000000000 : Int) * (1000000000 * 1000000000 + (2684473 : Int) * (2684473 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G003082T, q11LiteralS000G003082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 2684473) (d := 1000000000) (e := 5368946000000000) (f := 1000007206395287729) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
