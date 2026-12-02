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
def q11LiteralS003G020082T : Rat := ((68689441 : Rat) / 500000000)
def q11LiteralS003G020082C : Rat := ((245281760695107519 : Rat) / 254718239304892481)
def q11LiteralS003G020082S : Rat := ((68689441000000000 : Rat) / 254718239304892481)
def q11LiteralS003G020082OriginalCells : List Cell := [
      { lo := (11 / 128 : ℚ), hi := (45 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G020082OriginalGroup : Grp :=
  { t := ((137378882 / 1000000000 : ℚ)), cells := q11LiteralS003G020082OriginalCells }
theorem q11LiteralS003G020082OriginalGroup_t : q11LiteralS003G020082OriginalGroup.t = q11LiteralS003G020082T := by
  have hBridge1 : q11LiteralS003G020082OriginalGroup.t = N3.frac (137378882) 1000000000 := by simp only [q11LiteralS003G020082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G020082T = N3.frac (68689441) 500000000 := by simp only [q11LiteralS003G020082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (137378882 : Int) * 500000000 = (68689441 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G020082OriginalGroup.t = q11LiteralS003G020082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G020082OriginalGroup_cells : q11LiteralS003G020082OriginalGroup.cells = q11LiteralS003G020082OriginalCells := rfl
theorem q11LiteralS003G020082C_exact : ContourKit.weierstrassCos q11LiteralS003G020082T = q11LiteralS003G020082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 254718239304892481 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (68689441 : Int) * (68689441 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (68689441 : Int) * (68689441 : Int)) * 254718239304892481 = (245281760695107519 : Int) * (500000000 * 500000000 + (68689441 : Int) * (68689441 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G020082T, q11LiteralS003G020082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 68689441) (d := 500000000) (e := 245281760695107519) (f := 254718239304892481) hd hf hq hCross)
theorem q11LiteralS003G020082S_exact : ContourKit.weierstrassSin q11LiteralS003G020082T = q11LiteralS003G020082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 254718239304892481 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (68689441 : Int) * (68689441 : Int)) := by decide +kernel
  have hCross : (2 * (68689441 : Int) * 500000000) * 254718239304892481 = (68689441000000000 : Int) * (500000000 * 500000000 + (68689441 : Int) * (68689441 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G020082T, q11LiteralS003G020082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 68689441) (d := 500000000) (e := 68689441000000000) (f := 254718239304892481) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
