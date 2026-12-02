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
def q11LiteralS001G017082T : Rat := ((22065281 : Rat) / 500000000)
def q11LiteralS001G017082C : Rat := ((249513123374391039 : Rat) / 250486876625608961)
def q11LiteralS001G017082S : Rat := ((22065281000000000 : Rat) / 250486876625608961)
def q11LiteralS001G017082OriginalCells : List Cell := [
      { lo := (57 / 2048 : ℚ), hi := (29 / 1024 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G017082OriginalGroup : Grp :=
  { t := ((44130562 / 1000000000 : ℚ)), cells := q11LiteralS001G017082OriginalCells }
theorem q11LiteralS001G017082OriginalGroup_t : q11LiteralS001G017082OriginalGroup.t = q11LiteralS001G017082T := by
  have hBridge1 : q11LiteralS001G017082OriginalGroup.t = N3.frac (44130562) 1000000000 := by simp only [q11LiteralS001G017082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G017082T = N3.frac (22065281) 500000000 := by simp only [q11LiteralS001G017082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (44130562 : Int) * 500000000 = (22065281 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G017082OriginalGroup.t = q11LiteralS001G017082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G017082OriginalGroup_cells : q11LiteralS001G017082OriginalGroup.cells = q11LiteralS001G017082OriginalCells := rfl
theorem q11LiteralS001G017082C_exact : ContourKit.weierstrassCos q11LiteralS001G017082T = q11LiteralS001G017082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 250486876625608961 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (22065281 : Int) * (22065281 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (22065281 : Int) * (22065281 : Int)) * 250486876625608961 = (249513123374391039 : Int) * (500000000 * 500000000 + (22065281 : Int) * (22065281 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G017082T, q11LiteralS001G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 22065281) (d := 500000000) (e := 249513123374391039) (f := 250486876625608961) hd hf hq hCross)
theorem q11LiteralS001G017082S_exact : ContourKit.weierstrassSin q11LiteralS001G017082T = q11LiteralS001G017082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 250486876625608961 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (22065281 : Int) * (22065281 : Int)) := by decide +kernel
  have hCross : (2 * (22065281 : Int) * 500000000) * 250486876625608961 = (22065281000000000 : Int) * (500000000 * 500000000 + (22065281 : Int) * (22065281 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G017082T, q11LiteralS001G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 22065281) (d := 500000000) (e := 22065281000000000) (f := 250486876625608961) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
