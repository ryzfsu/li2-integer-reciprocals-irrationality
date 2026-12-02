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
def q11LiteralS004G005082T : Rat := ((57334321 : Rat) / 200000000)
def q11LiteralS004G005082C : Rat := ((36712775635468959 : Rat) / 43287224364531041)
def q11LiteralS004G005082S : Rat := ((22933728400000000 : Rat) / 43287224364531041)
def q11LiteralS004G005082OriginalCells : List Cell := [
      { lo := (45 / 256 : ℚ), hi := (91 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (91 / 512 : ℚ), hi := (23 / 128 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G005082OriginalGroup : Grp :=
  { t := ((286671605 / 1000000000 : ℚ)), cells := q11LiteralS004G005082OriginalCells }
theorem q11LiteralS004G005082OriginalGroup_t : q11LiteralS004G005082OriginalGroup.t = q11LiteralS004G005082T := by
  have hBridge1 : q11LiteralS004G005082OriginalGroup.t = N3.frac (286671605) 1000000000 := by simp only [q11LiteralS004G005082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G005082T = N3.frac (57334321) 200000000 := by simp only [q11LiteralS004G005082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (286671605 : Int) * 200000000 = (57334321 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G005082OriginalGroup.t = q11LiteralS004G005082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G005082OriginalGroup_cells : q11LiteralS004G005082OriginalGroup.cells = q11LiteralS004G005082OriginalCells := rfl
theorem q11LiteralS004G005082C_exact : ContourKit.weierstrassCos q11LiteralS004G005082T = q11LiteralS004G005082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 43287224364531041 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (57334321 : Int) * (57334321 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (57334321 : Int) * (57334321 : Int)) * 43287224364531041 = (36712775635468959 : Int) * (200000000 * 200000000 + (57334321 : Int) * (57334321 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G005082T, q11LiteralS004G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 57334321) (d := 200000000) (e := 36712775635468959) (f := 43287224364531041) hd hf hq hCross)
theorem q11LiteralS004G005082S_exact : ContourKit.weierstrassSin q11LiteralS004G005082T = q11LiteralS004G005082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 43287224364531041 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (57334321 : Int) * (57334321 : Int)) := by decide +kernel
  have hCross : (2 * (57334321 : Int) * 200000000) * 43287224364531041 = (22933728400000000 : Int) * (200000000 * 200000000 + (57334321 : Int) * (57334321 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G005082T, q11LiteralS004G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 57334321) (d := 200000000) (e := 22933728400000000) (f := 43287224364531041) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
