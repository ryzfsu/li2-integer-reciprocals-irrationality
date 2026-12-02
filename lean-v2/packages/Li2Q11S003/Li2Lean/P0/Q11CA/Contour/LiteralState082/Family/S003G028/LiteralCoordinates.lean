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
def q11LiteralS003G028082T : Rat := ((35335697 : Rat) / 200000000)
def q11LiteralS003G028082C : Rat := ((38751388517524191 : Rat) / 41248611482475809)
def q11LiteralS003G028082S : Rat := ((14134278800000000 : Rat) / 41248611482475809)
def q11LiteralS003G028082OriginalCells : List Cell := [
      { lo := (7 / 64 : ℚ), hi := (57 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (57 / 512 : ℚ), hi := (29 / 256 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G028082OriginalGroup : Grp :=
  { t := ((176678485 / 1000000000 : ℚ)), cells := q11LiteralS003G028082OriginalCells }
theorem q11LiteralS003G028082OriginalGroup_t : q11LiteralS003G028082OriginalGroup.t = q11LiteralS003G028082T := by
  have hBridge1 : q11LiteralS003G028082OriginalGroup.t = N3.frac (176678485) 1000000000 := by simp only [q11LiteralS003G028082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G028082T = N3.frac (35335697) 200000000 := by simp only [q11LiteralS003G028082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (176678485 : Int) * 200000000 = (35335697 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G028082OriginalGroup.t = q11LiteralS003G028082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G028082OriginalGroup_cells : q11LiteralS003G028082OriginalGroup.cells = q11LiteralS003G028082OriginalCells := rfl
theorem q11LiteralS003G028082C_exact : ContourKit.weierstrassCos q11LiteralS003G028082T = q11LiteralS003G028082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 41248611482475809 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (35335697 : Int) * (35335697 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (35335697 : Int) * (35335697 : Int)) * 41248611482475809 = (38751388517524191 : Int) * (200000000 * 200000000 + (35335697 : Int) * (35335697 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G028082T, q11LiteralS003G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 35335697) (d := 200000000) (e := 38751388517524191) (f := 41248611482475809) hd hf hq hCross)
theorem q11LiteralS003G028082S_exact : ContourKit.weierstrassSin q11LiteralS003G028082T = q11LiteralS003G028082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 41248611482475809 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (35335697 : Int) * (35335697 : Int)) := by decide +kernel
  have hCross : (2 * (35335697 : Int) * 200000000) * 41248611482475809 = (14134278800000000 : Int) * (200000000 * 200000000 + (35335697 : Int) * (35335697 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G028082T, q11LiteralS003G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 35335697) (d := 200000000) (e := 14134278800000000) (f := 41248611482475809) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
