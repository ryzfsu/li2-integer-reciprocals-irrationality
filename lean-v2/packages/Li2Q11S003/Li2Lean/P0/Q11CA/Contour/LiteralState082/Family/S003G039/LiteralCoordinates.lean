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
def q11LiteralS003G039082T : Rat := ((247228997 : Rat) / 1000000000)
def q11LiteralS003G039082C : Rat := ((938877823042373991 : Rat) / 1061122176957626009)
def q11LiteralS003G039082S : Rat := ((494457994000000000 : Rat) / 1061122176957626009)
def q11LiteralS003G039082OriginalCells : List Cell := [
      { lo := (39 / 256 : ℚ), hi := (79 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (79 / 512 : ℚ), hi := (5 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G039082OriginalGroup : Grp :=
  { t := ((247228997 / 1000000000 : ℚ)), cells := q11LiteralS003G039082OriginalCells }
theorem q11LiteralS003G039082OriginalGroup_t : q11LiteralS003G039082OriginalGroup.t = q11LiteralS003G039082T := by
  have hBridge1 : q11LiteralS003G039082OriginalGroup.t = N3.frac (247228997) 1000000000 := by simp only [q11LiteralS003G039082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G039082T = N3.frac (247228997) 1000000000 := by simp only [q11LiteralS003G039082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (247228997 : Int) * 1000000000 = (247228997 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS003G039082OriginalGroup.t = q11LiteralS003G039082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS003G039082OriginalGroup_cells : q11LiteralS003G039082OriginalGroup.cells = q11LiteralS003G039082OriginalCells := rfl
theorem q11LiteralS003G039082C_exact : ContourKit.weierstrassCos q11LiteralS003G039082T = q11LiteralS003G039082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1061122176957626009 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (247228997 : Int) * (247228997 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (247228997 : Int) * (247228997 : Int)) * 1061122176957626009 = (938877823042373991 : Int) * (1000000000 * 1000000000 + (247228997 : Int) * (247228997 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G039082T, q11LiteralS003G039082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 247228997) (d := 1000000000) (e := 938877823042373991) (f := 1061122176957626009) hd hf hq hCross)
theorem q11LiteralS003G039082S_exact : ContourKit.weierstrassSin q11LiteralS003G039082T = q11LiteralS003G039082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1061122176957626009 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (247228997 : Int) * (247228997 : Int)) := by decide +kernel
  have hCross : (2 * (247228997 : Int) * 1000000000) * 1061122176957626009 = (494457994000000000 : Int) * (1000000000 * 1000000000 + (247228997 : Int) * (247228997 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G039082T, q11LiteralS003G039082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 247228997) (d := 1000000000) (e := 494457994000000000) (f := 1061122176957626009) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
