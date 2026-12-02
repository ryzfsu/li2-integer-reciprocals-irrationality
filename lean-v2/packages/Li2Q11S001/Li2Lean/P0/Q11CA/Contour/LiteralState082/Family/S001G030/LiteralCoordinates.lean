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
def q11LiteralS001G030082T : Rat := ((10825117 : Rat) / 200000000)
def q11LiteralS001G030082C : Rat := ((39882816841936311 : Rat) / 40117183158063689)
def q11LiteralS001G030082S : Rat := ((4330046800000000 : Rat) / 40117183158063689)
def q11LiteralS001G030082OriginalCells : List Cell := [
      { lo := (35 / 1024 : ℚ), hi := (71 / 2048 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G030082OriginalGroup : Grp :=
  { t := ((54125585 / 1000000000 : ℚ)), cells := q11LiteralS001G030082OriginalCells }
theorem q11LiteralS001G030082OriginalGroup_t : q11LiteralS001G030082OriginalGroup.t = q11LiteralS001G030082T := by
  have hBridge1 : q11LiteralS001G030082OriginalGroup.t = N3.frac (54125585) 1000000000 := by simp only [q11LiteralS001G030082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G030082T = N3.frac (10825117) 200000000 := by simp only [q11LiteralS001G030082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (54125585 : Int) * 200000000 = (10825117 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G030082OriginalGroup.t = q11LiteralS001G030082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G030082OriginalGroup_cells : q11LiteralS001G030082OriginalGroup.cells = q11LiteralS001G030082OriginalCells := rfl
theorem q11LiteralS001G030082C_exact : ContourKit.weierstrassCos q11LiteralS001G030082T = q11LiteralS001G030082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40117183158063689 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (10825117 : Int) * (10825117 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (10825117 : Int) * (10825117 : Int)) * 40117183158063689 = (39882816841936311 : Int) * (200000000 * 200000000 + (10825117 : Int) * (10825117 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G030082T, q11LiteralS001G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 10825117) (d := 200000000) (e := 39882816841936311) (f := 40117183158063689) hd hf hq hCross)
theorem q11LiteralS001G030082S_exact : ContourKit.weierstrassSin q11LiteralS001G030082T = q11LiteralS001G030082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 40117183158063689 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (10825117 : Int) * (10825117 : Int)) := by decide +kernel
  have hCross : (2 * (10825117 : Int) * 200000000) * 40117183158063689 = (4330046800000000 : Int) * (200000000 * 200000000 + (10825117 : Int) * (10825117 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G030082T, q11LiteralS001G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 10825117) (d := 200000000) (e := 4330046800000000) (f := 40117183158063689) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
