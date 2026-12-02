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
def q11LiteralS004G021082T : Rat := ((198176969 : Rat) / 500000000)
def q11LiteralS004G021082C : Rat := ((210725888957973039 : Rat) / 289274111042026961)
def q11LiteralS004G021082S : Rat := ((198176969000000000 : Rat) / 289274111042026961)
def q11LiteralS004G021082OriginalCells : List Cell := [
      { lo := (61 / 256 : ℚ), hi := (123 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (123 / 512 : ℚ), hi := (31 / 128 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G021082OriginalGroup : Grp :=
  { t := ((396353938 / 1000000000 : ℚ)), cells := q11LiteralS004G021082OriginalCells }
theorem q11LiteralS004G021082OriginalGroup_t : q11LiteralS004G021082OriginalGroup.t = q11LiteralS004G021082T := by
  have hBridge1 : q11LiteralS004G021082OriginalGroup.t = N3.frac (396353938) 1000000000 := by simp only [q11LiteralS004G021082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G021082T = N3.frac (198176969) 500000000 := by simp only [q11LiteralS004G021082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (396353938 : Int) * 500000000 = (198176969 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G021082OriginalGroup.t = q11LiteralS004G021082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G021082OriginalGroup_cells : q11LiteralS004G021082OriginalGroup.cells = q11LiteralS004G021082OriginalCells := rfl
theorem q11LiteralS004G021082C_exact : ContourKit.weierstrassCos q11LiteralS004G021082T = q11LiteralS004G021082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 289274111042026961 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (198176969 : Int) * (198176969 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (198176969 : Int) * (198176969 : Int)) * 289274111042026961 = (210725888957973039 : Int) * (500000000 * 500000000 + (198176969 : Int) * (198176969 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G021082T, q11LiteralS004G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 198176969) (d := 500000000) (e := 210725888957973039) (f := 289274111042026961) hd hf hq hCross)
theorem q11LiteralS004G021082S_exact : ContourKit.weierstrassSin q11LiteralS004G021082T = q11LiteralS004G021082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 289274111042026961 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (198176969 : Int) * (198176969 : Int)) := by decide +kernel
  have hCross : (2 * (198176969 : Int) * 500000000) * 289274111042026961 = (198176969000000000 : Int) * (500000000 * 500000000 + (198176969 : Int) * (198176969 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G021082T, q11LiteralS004G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 198176969) (d := 500000000) (e := 198176969000000000) (f := 289274111042026961) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
