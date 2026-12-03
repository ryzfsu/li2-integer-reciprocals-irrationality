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
def q11LiteralS004G018082T : Rat := ((187603139 : Rat) / 500000000)
def q11LiteralS004G018082C : Rat := ((214805062237346679 : Rat) / 285194937762653321)
def q11LiteralS004G018082S : Rat := ((187603139000000000 : Rat) / 285194937762653321)
def q11LiteralS004G018082OriginalCells : List Cell := [
      { lo := (29 / 128 : ℚ), hi := (117 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (117 / 512 : ℚ), hi := (59 / 256 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G018082OriginalGroup : Grp :=
  { t := ((375206278 / 1000000000 : ℚ)), cells := q11LiteralS004G018082OriginalCells }
theorem q11LiteralS004G018082OriginalGroup_t : q11LiteralS004G018082OriginalGroup.t = q11LiteralS004G018082T := by
  have hBridge1 : q11LiteralS004G018082OriginalGroup.t = N3.frac (375206278) 1000000000 := by simp only [q11LiteralS004G018082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G018082T = N3.frac (187603139) 500000000 := by simp only [q11LiteralS004G018082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (375206278 : Int) * 500000000 = (187603139 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G018082OriginalGroup.t = q11LiteralS004G018082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G018082OriginalGroup_cells : q11LiteralS004G018082OriginalGroup.cells = q11LiteralS004G018082OriginalCells := rfl
theorem q11LiteralS004G018082C_exact : ContourKit.weierstrassCos q11LiteralS004G018082T = q11LiteralS004G018082C := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 285194937762653321 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (187603139 : Int) * (187603139 : Int)) := by decide +kernel
  have hCross : (500000000 * 500000000 - (187603139 : Int) * (187603139 : Int)) * 285194937762653321 = (214805062237346679 : Int) * (500000000 * 500000000 + (187603139 : Int) * (187603139 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G018082T, q11LiteralS004G018082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 187603139) (d := 500000000) (e := 214805062237346679) (f := 285194937762653321) hd hf hq hCross)
theorem q11LiteralS004G018082S_exact : ContourKit.weierstrassSin q11LiteralS004G018082T = q11LiteralS004G018082S := by
  have hd : (0 : Int) < 500000000 := by decide +kernel
  have hf : (0 : Int) < 285194937762653321 := by decide +kernel
  have hq : (0 : Int) < (500000000 * 500000000 + (187603139 : Int) * (187603139 : Int)) := by decide +kernel
  have hCross : (2 * (187603139 : Int) * 500000000) * 285194937762653321 = (187603139000000000 : Int) * (500000000 * 500000000 + (187603139 : Int) * (187603139 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G018082T, q11LiteralS004G018082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 187603139) (d := 500000000) (e := 187603139000000000) (f := 285194937762653321) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
