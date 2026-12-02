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
def q11LiteralS001G005082T : Rat := ((34912237 : Rat) / 1000000000)
def q11LiteralS001G005082C : Rat := ((998781135707655831 : Rat) / 1001218864292344169)
def q11LiteralS001G005082S : Rat := ((69824474000000000 : Rat) / 1001218864292344169)
def q11LiteralS001G005082OriginalCells : List Cell := [
      { lo := (45 / 2048 : ℚ), hi := (23 / 1024 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G005082OriginalGroup : Grp :=
  { t := ((34912237 / 1000000000 : ℚ)), cells := q11LiteralS001G005082OriginalCells }
theorem q11LiteralS001G005082OriginalGroup_t : q11LiteralS001G005082OriginalGroup.t = q11LiteralS001G005082T := by
  have hBridge1 : q11LiteralS001G005082OriginalGroup.t = N3.frac (34912237) 1000000000 := by simp only [q11LiteralS001G005082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G005082T = N3.frac (34912237) 1000000000 := by simp only [q11LiteralS001G005082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (34912237 : Int) * 1000000000 = (34912237 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS001G005082OriginalGroup.t = q11LiteralS001G005082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS001G005082OriginalGroup_cells : q11LiteralS001G005082OriginalGroup.cells = q11LiteralS001G005082OriginalCells := rfl
theorem q11LiteralS001G005082C_exact : ContourKit.weierstrassCos q11LiteralS001G005082T = q11LiteralS001G005082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1001218864292344169 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (34912237 : Int) * (34912237 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (34912237 : Int) * (34912237 : Int)) * 1001218864292344169 = (998781135707655831 : Int) * (1000000000 * 1000000000 + (34912237 : Int) * (34912237 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G005082T, q11LiteralS001G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 34912237) (d := 1000000000) (e := 998781135707655831) (f := 1001218864292344169) hd hf hq hCross)
theorem q11LiteralS001G005082S_exact : ContourKit.weierstrassSin q11LiteralS001G005082T = q11LiteralS001G005082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1001218864292344169 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (34912237 : Int) * (34912237 : Int)) := by decide +kernel
  have hCross : (2 * (34912237 : Int) * 1000000000) * 1001218864292344169 = (69824474000000000 : Int) * (1000000000 * 1000000000 + (34912237 : Int) * (34912237 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G005082T, q11LiteralS001G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 34912237) (d := 1000000000) (e := 69824474000000000) (f := 1001218864292344169) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
