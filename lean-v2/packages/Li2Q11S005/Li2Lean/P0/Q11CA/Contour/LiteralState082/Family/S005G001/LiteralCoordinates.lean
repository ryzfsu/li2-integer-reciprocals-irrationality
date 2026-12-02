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
def q11LiteralS005G001082T : Rat := ((722799253 : Rat) / 1000000000)
def q11LiteralS005G001082C : Rat := ((477561239862641991 : Rat) / 1522438760137358009)
def q11LiteralS005G001082S : Rat := ((1445598506000000000 : Rat) / 1522438760137358009)
def q11LiteralS005G001082OriginalCells : List Cell := [
      { lo := (25 / 64 : ℚ), hi := (51 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (51 / 128 : ℚ), hi := (13 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G001082OriginalGroup : Grp :=
  { t := ((722799253 / 1000000000 : ℚ)), cells := q11LiteralS005G001082OriginalCells }
theorem q11LiteralS005G001082OriginalGroup_t : q11LiteralS005G001082OriginalGroup.t = q11LiteralS005G001082T := by
  have hBridge1 : q11LiteralS005G001082OriginalGroup.t = N3.frac (722799253) 1000000000 := by simp only [q11LiteralS005G001082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS005G001082T = N3.frac (722799253) 1000000000 := by simp only [q11LiteralS005G001082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (722799253 : Int) * 1000000000 = (722799253 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS005G001082OriginalGroup.t = q11LiteralS005G001082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS005G001082OriginalGroup_cells : q11LiteralS005G001082OriginalGroup.cells = q11LiteralS005G001082OriginalCells := rfl
theorem q11LiteralS005G001082C_exact : ContourKit.weierstrassCos q11LiteralS005G001082T = q11LiteralS005G001082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1522438760137358009 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (722799253 : Int) * (722799253 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (722799253 : Int) * (722799253 : Int)) * 1522438760137358009 = (477561239862641991 : Int) * (1000000000 * 1000000000 + (722799253 : Int) * (722799253 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G001082T, q11LiteralS005G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 722799253) (d := 1000000000) (e := 477561239862641991) (f := 1522438760137358009) hd hf hq hCross)
theorem q11LiteralS005G001082S_exact : ContourKit.weierstrassSin q11LiteralS005G001082T = q11LiteralS005G001082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1522438760137358009 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (722799253 : Int) * (722799253 : Int)) := by decide +kernel
  have hCross : (2 * (722799253 : Int) * 1000000000) * 1522438760137358009 = (1445598506000000000 : Int) * (1000000000 * 1000000000 + (722799253 : Int) * (722799253 : Int)) := by decide +kernel
  simpa only [q11LiteralS005G001082T, q11LiteralS005G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 722799253) (d := 1000000000) (e := 1445598506000000000) (f := 1522438760137358009) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
