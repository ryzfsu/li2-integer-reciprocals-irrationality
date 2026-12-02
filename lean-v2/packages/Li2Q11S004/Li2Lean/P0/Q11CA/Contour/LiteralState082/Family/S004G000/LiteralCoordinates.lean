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
def q11LiteralS004G000082T : Rat := ((50749987 : Rat) / 200000000)
def q11LiteralS004G000082C : Rat := ((37424438819499831 : Rat) / 42575561180500169)
def q11LiteralS004G000082S : Rat := ((20299994800000000 : Rat) / 42575561180500169)
def q11LiteralS004G000082OriginalCells : List Cell := [
      { lo := (5 / 32 : ℚ), hi := (81 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (81 / 512 : ℚ), hi := (41 / 256 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS004G000082OriginalGroup : Grp :=
  { t := ((253749935 / 1000000000 : ℚ)), cells := q11LiteralS004G000082OriginalCells }
theorem q11LiteralS004G000082OriginalGroup_t : q11LiteralS004G000082OriginalGroup.t = q11LiteralS004G000082T := by
  have hBridge1 : q11LiteralS004G000082OriginalGroup.t = N3.frac (253749935) 1000000000 := by simp only [q11LiteralS004G000082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS004G000082T = N3.frac (50749987) 200000000 := by simp only [q11LiteralS004G000082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (200000000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (253749935 : Int) * 200000000 = (50749987 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS004G000082OriginalGroup.t = q11LiteralS004G000082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS004G000082OriginalGroup_cells : q11LiteralS004G000082OriginalGroup.cells = q11LiteralS004G000082OriginalCells := rfl
theorem q11LiteralS004G000082C_exact : ContourKit.weierstrassCos q11LiteralS004G000082T = q11LiteralS004G000082C := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 42575561180500169 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (50749987 : Int) * (50749987 : Int)) := by decide +kernel
  have hCross : (200000000 * 200000000 - (50749987 : Int) * (50749987 : Int)) * 42575561180500169 = (37424438819499831 : Int) * (200000000 * 200000000 + (50749987 : Int) * (50749987 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G000082T, q11LiteralS004G000082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 50749987) (d := 200000000) (e := 37424438819499831) (f := 42575561180500169) hd hf hq hCross)
theorem q11LiteralS004G000082S_exact : ContourKit.weierstrassSin q11LiteralS004G000082T = q11LiteralS004G000082S := by
  have hd : (0 : Int) < 200000000 := by decide +kernel
  have hf : (0 : Int) < 42575561180500169 := by decide +kernel
  have hq : (0 : Int) < (200000000 * 200000000 + (50749987 : Int) * (50749987 : Int)) := by decide +kernel
  have hCross : (2 * (50749987 : Int) * 200000000) * 42575561180500169 = (20299994800000000 : Int) * (200000000 * 200000000 + (50749987 : Int) * (50749987 : Int)) := by decide +kernel
  simpa only [q11LiteralS004G000082T, q11LiteralS004G000082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 50749987) (d := 200000000) (e := 20299994800000000) (f := 42575561180500169) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
