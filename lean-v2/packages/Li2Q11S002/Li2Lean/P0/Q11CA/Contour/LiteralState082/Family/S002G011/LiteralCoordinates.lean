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
def q11LiteralS002G011082T : Rat := ((8786883 : Rat) / 125000000)
def q11LiteralS002G011082C : Rat := ((15547790687144311 : Rat) / 15702209312855689)
def q11LiteralS002G011082S : Rat := ((2196720750000000 : Rat) / 15702209312855689)
def q11LiteralS002G011082OriginalCells : List Cell := [
      { lo := (91 / 2048 : ℚ), hi := (23 / 512 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS002G011082OriginalGroup : Grp :=
  { t := ((70295064 / 1000000000 : ℚ)), cells := q11LiteralS002G011082OriginalCells }
theorem q11LiteralS002G011082OriginalGroup_t : q11LiteralS002G011082OriginalGroup.t = q11LiteralS002G011082T := by
  have hBridge1 : q11LiteralS002G011082OriginalGroup.t = N3.frac (70295064) 1000000000 := by simp only [q11LiteralS002G011082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS002G011082T = N3.frac (8786883) 125000000 := by simp only [q11LiteralS002G011082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (70295064 : Int) * 125000000 = (8786883 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS002G011082OriginalGroup.t = q11LiteralS002G011082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS002G011082OriginalGroup_cells : q11LiteralS002G011082OriginalGroup.cells = q11LiteralS002G011082OriginalCells := rfl
theorem q11LiteralS002G011082C_exact : ContourKit.weierstrassCos q11LiteralS002G011082T = q11LiteralS002G011082C := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15702209312855689 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (8786883 : Int) * (8786883 : Int)) := by decide +kernel
  have hCross : (125000000 * 125000000 - (8786883 : Int) * (8786883 : Int)) * 15702209312855689 = (15547790687144311 : Int) * (125000000 * 125000000 + (8786883 : Int) * (8786883 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G011082T, q11LiteralS002G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 8786883) (d := 125000000) (e := 15547790687144311) (f := 15702209312855689) hd hf hq hCross)
theorem q11LiteralS002G011082S_exact : ContourKit.weierstrassSin q11LiteralS002G011082T = q11LiteralS002G011082S := by
  have hd : (0 : Int) < 125000000 := by decide +kernel
  have hf : (0 : Int) < 15702209312855689 := by decide +kernel
  have hq : (0 : Int) < (125000000 * 125000000 + (8786883 : Int) * (8786883 : Int)) := by decide +kernel
  have hCross : (2 * (8786883 : Int) * 125000000) * 15702209312855689 = (2196720750000000 : Int) * (125000000 * 125000000 + (8786883 : Int) * (8786883 : Int)) := by decide +kernel
  simpa only [q11LiteralS002G011082T, q11LiteralS002G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 8786883) (d := 125000000) (e := 2196720750000000) (f := 15702209312855689) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
