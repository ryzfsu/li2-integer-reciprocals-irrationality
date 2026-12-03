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
def q11LiteralS000G014082T : Rat := ((11121819 : Rat) / 1000000000)
def q11LiteralS000G014082C : Rat := ((999876305142131239 : Rat) / 1000123694857868761)
def q11LiteralS000G014082S : Rat := ((22243638000000000 : Rat) / 1000123694857868761)
def q11LiteralS000G014082OriginalCells : List Cell := [
      { lo := (7 / 1024 : ℚ), hi := (15 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS000G014082OriginalGroup : Grp :=
  { t := ((11121819 / 1000000000 : ℚ)), cells := q11LiteralS000G014082OriginalCells }
theorem q11LiteralS000G014082OriginalGroup_t : q11LiteralS000G014082OriginalGroup.t = q11LiteralS000G014082T := by
  have hBridge1 : q11LiteralS000G014082OriginalGroup.t = N3.frac (11121819) 1000000000 := by simp only [q11LiteralS000G014082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS000G014082T = N3.frac (11121819) 1000000000 := by simp only [q11LiteralS000G014082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (11121819 : Int) * 1000000000 = (11121819 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS000G014082OriginalGroup.t = q11LiteralS000G014082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS000G014082OriginalGroup_cells : q11LiteralS000G014082OriginalGroup.cells = q11LiteralS000G014082OriginalCells := rfl
theorem q11LiteralS000G014082C_exact : ContourKit.weierstrassCos q11LiteralS000G014082T = q11LiteralS000G014082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1000123694857868761 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (11121819 : Int) * (11121819 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (11121819 : Int) * (11121819 : Int)) * 1000123694857868761 = (999876305142131239 : Int) * (1000000000 * 1000000000 + (11121819 : Int) * (11121819 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G014082T, q11LiteralS000G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 11121819) (d := 1000000000) (e := 999876305142131239) (f := 1000123694857868761) hd hf hq hCross)
theorem q11LiteralS000G014082S_exact : ContourKit.weierstrassSin q11LiteralS000G014082T = q11LiteralS000G014082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1000123694857868761 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (11121819 : Int) * (11121819 : Int)) := by decide +kernel
  have hCross : (2 * (11121819 : Int) * 1000000000) * 1000123694857868761 = (22243638000000000 : Int) * (1000000000 * 1000000000 + (11121819 : Int) * (11121819 : Int)) := by decide +kernel
  simpa only [q11LiteralS000G014082T, q11LiteralS000G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 11121819) (d := 1000000000) (e := 22243638000000000) (f := 1000123694857868761) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
