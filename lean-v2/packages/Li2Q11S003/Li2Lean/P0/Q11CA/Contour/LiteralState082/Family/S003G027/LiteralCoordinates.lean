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
def q11LiteralS003G027082T : Rat := ((851789 : Rat) / 5000000)
def q11LiteralS003G027082C : Rat := ((24274455499479 : Rat) / 25725544500521)
def q11LiteralS003G027082S : Rat := ((8517890000000 : Rat) / 25725544500521)
def q11LiteralS003G027082OriginalCells : List Cell := [
      { lo := (27 / 256 : ℚ), hi := (55 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (55 / 512 : ℚ), hi := (7 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G027082OriginalGroup : Grp :=
  { t := ((170357800 / 1000000000 : ℚ)), cells := q11LiteralS003G027082OriginalCells }
theorem q11LiteralS003G027082OriginalGroup_t : q11LiteralS003G027082OriginalGroup.t = q11LiteralS003G027082T := by
  have hBridge1 : q11LiteralS003G027082OriginalGroup.t = N3.frac (170357800) 1000000000 := by simp only [q11LiteralS003G027082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G027082T = N3.frac (851789) 5000000 := by simp only [q11LiteralS003G027082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (5000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (170357800 : Int) * 5000000 = (851789 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G027082OriginalGroup.t = q11LiteralS003G027082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G027082OriginalGroup_cells : q11LiteralS003G027082OriginalGroup.cells = q11LiteralS003G027082OriginalCells := rfl
theorem q11LiteralS003G027082C_exact : ContourKit.weierstrassCos q11LiteralS003G027082T = q11LiteralS003G027082C := by
  have hd : (0 : Int) < 5000000 := by decide +kernel
  have hf : (0 : Int) < 25725544500521 := by decide +kernel
  have hq : (0 : Int) < (5000000 * 5000000 + (851789 : Int) * (851789 : Int)) := by decide +kernel
  have hCross : (5000000 * 5000000 - (851789 : Int) * (851789 : Int)) * 25725544500521 = (24274455499479 : Int) * (5000000 * 5000000 + (851789 : Int) * (851789 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G027082T, q11LiteralS003G027082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 851789) (d := 5000000) (e := 24274455499479) (f := 25725544500521) hd hf hq hCross)
theorem q11LiteralS003G027082S_exact : ContourKit.weierstrassSin q11LiteralS003G027082T = q11LiteralS003G027082S := by
  have hd : (0 : Int) < 5000000 := by decide +kernel
  have hf : (0 : Int) < 25725544500521 := by decide +kernel
  have hq : (0 : Int) < (5000000 * 5000000 + (851789 : Int) * (851789 : Int)) := by decide +kernel
  have hCross : (2 * (851789 : Int) * 5000000) * 25725544500521 = (8517890000000 : Int) * (5000000 * 5000000 + (851789 : Int) * (851789 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G027082T, q11LiteralS003G027082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 851789) (d := 5000000) (e := 8517890000000) (f := 25725544500521) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
