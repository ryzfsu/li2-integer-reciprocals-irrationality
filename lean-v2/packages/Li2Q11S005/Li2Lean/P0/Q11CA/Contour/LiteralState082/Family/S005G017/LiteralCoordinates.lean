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
def q11LiteralS005G017082T : Rat := ((811448663 : Rat) / 500000000)
def q11LiteralS005G017082C : Rat := ((-408448932684487569 : Rat) / 908448932684487569)
def q11LiteralS005G017082S : Rat := ((811448663000000000 : Rat) / 908448932684487569)
def q11LiteralS005G017082OriginalCells : List Cell := [
      { lo := (41 / 64 : ℚ), hi := (83 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (83 / 128 : ℚ), hi := (21 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G017082OriginalGroup : Grp :=
  { t := ((1622897326 / 1000000000 : ℚ)), cells := q11LiteralS005G017082OriginalCells }
theorem q11LiteralS005G017082OriginalGroup_t : q11LiteralS005G017082OriginalGroup.t = q11LiteralS005G017082T := by
  have hBridge1 : q11LiteralS005G017082OriginalGroup.t = N3.frac (1622897326) 1000000000 := by simp only [q11LiteralS005G017082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G017082T = N3.frac (811448663) 500000000 := by simp only [q11LiteralS005G017082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (1622897326 : Int) * 500000000 = (811448663 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G017082OriginalGroup.t = q11LiteralS005G017082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS005G017082OriginalGroup_cells : q11LiteralS005G017082OriginalGroup.cells = q11LiteralS005G017082OriginalCells := rfl
theorem q11LiteralS005G017082C_exact : ContourKit.weierstrassCos q11LiteralS005G017082T = q11LiteralS005G017082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 908448932684487569 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (811448663 : Int) * (811448663 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (811448663 : Int) * (811448663 : Int)) * 908448932684487569 = (-408448932684487569 : Int) * (500000000 * 500000000 + (811448663 : Int) * (811448663 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G017082T, q11LiteralS005G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 811448663) (d := 500000000) (e := -408448932684487569) (f := 908448932684487569) hd hf hq hCross)
theorem q11LiteralS005G017082S_exact : ContourKit.weierstrassSin q11LiteralS005G017082T = q11LiteralS005G017082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 908448932684487569 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (811448663 : Int) * (811448663 : Int)) := by decide +kernel
  have hCross : (2 * (811448663 : Int) * 500000000) * 908448932684487569 = (811448663000000000 : Int) * (500000000 * 500000000 + (811448663 : Int) * (811448663 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G017082T, q11LiteralS005G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 811448663) (d := 500000000) (e := 811448663000000000) (f := 908448932684487569) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
