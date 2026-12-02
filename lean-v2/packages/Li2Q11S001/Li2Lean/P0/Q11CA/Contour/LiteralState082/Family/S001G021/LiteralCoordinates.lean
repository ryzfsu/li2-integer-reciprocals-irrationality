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
def q11LiteralS001G021082T : Rat := ((1888197 : Rat) / 40000000)
def q11LiteralS001G021082C : Rat := ((1596434712089191 : Rat) / 1603565287910809)
def q11LiteralS001G021082S : Rat := ((151055760000000 : Rat) / 1603565287910809)
def q11LiteralS001G021082OriginalCells : List Cell := [
      { lo := (61 / 2048 : ℚ), hi := (31 / 1024 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS001G021082OriginalGroup : Grp :=
  { t := ((47204925 / 1000000000 : ℚ)), cells := q11LiteralS001G021082OriginalCells }
theorem q11LiteralS001G021082OriginalGroup_t : q11LiteralS001G021082OriginalGroup.t = q11LiteralS001G021082T := by
  have hBridge1 : q11LiteralS001G021082OriginalGroup.t = N3.frac (47204925) 1000000000 := by simp only [q11LiteralS001G021082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS001G021082T = N3.frac (1888197) 40000000 := by simp only [q11LiteralS001G021082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (40000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (47204925 : Int) * 40000000 = (1888197 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS001G021082OriginalGroup.t = q11LiteralS001G021082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS001G021082OriginalGroup_cells : q11LiteralS001G021082OriginalGroup.cells = q11LiteralS001G021082OriginalCells := rfl
theorem q11LiteralS001G021082C_exact : ContourKit.weierstrassCos q11LiteralS001G021082T = q11LiteralS001G021082C := by
  have hd : (0 : Int) < 40000000 := by decide +kernel
  have hf : (0 : Int) < 1603565287910809 := by decide +kernel
  have hq : (0 : Int) < (40000000 * 40000000 + (1888197 : Int) * (1888197 : Int)) := by decide +kernel
  have hCross : (40000000 * 40000000 - (1888197 : Int) * (1888197 : Int)) * 1603565287910809 = (1596434712089191 : Int) * (40000000 * 40000000 + (1888197 : Int) * (1888197 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G021082T, q11LiteralS001G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 1888197) (d := 40000000) (e := 1596434712089191) (f := 1603565287910809) hd hf hq hCross)
theorem q11LiteralS001G021082S_exact : ContourKit.weierstrassSin q11LiteralS001G021082T = q11LiteralS001G021082S := by
  have hd : (0 : Int) < 40000000 := by decide +kernel
  have hf : (0 : Int) < 1603565287910809 := by decide +kernel
  have hq : (0 : Int) < (40000000 * 40000000 + (1888197 : Int) * (1888197 : Int)) := by decide +kernel
  have hCross : (2 * (1888197 : Int) * 40000000) * 1603565287910809 = (151055760000000 : Int) * (40000000 * 40000000 + (1888197 : Int) * (1888197 : Int)) := by decide +kernel
  simpa only [q11LiteralS001G021082T, q11LiteralS001G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 1888197) (d := 40000000) (e := 151055760000000) (f := 1603565287910809) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
