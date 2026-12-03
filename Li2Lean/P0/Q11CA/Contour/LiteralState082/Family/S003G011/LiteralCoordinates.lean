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
def q11LiteralS003G011082T : Rat := ((6834083 : Rat) / 62500000)
def q11LiteralS003G011082C : Rat := ((3859545309549111 : Rat) / 3952954690450889)
def q11LiteralS003G011082S : Rat := ((854260375000000 : Rat) / 3952954690450889)
def q11LiteralS003G011082OriginalCells : List Cell := [
      { lo := (35 / 512 : ℚ), hi := (9 / 128 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G011082OriginalGroup : Grp :=
  { t := ((109345328 / 1000000000 : ℚ)), cells := q11LiteralS003G011082OriginalCells }
theorem q11LiteralS003G011082OriginalGroup_t : q11LiteralS003G011082OriginalGroup.t = q11LiteralS003G011082T := by
  have hBridge1 : q11LiteralS003G011082OriginalGroup.t = N3.frac (109345328) 1000000000 := by simp only [q11LiteralS003G011082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G011082T = N3.frac (6834083) 62500000 := by simp only [q11LiteralS003G011082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (62500000 : Int) ≠ 0 := by decide +kernel
  have hInteger5 : (109345328 : Int) * 62500000 = (6834083 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS003G011082OriginalGroup.t = q11LiteralS003G011082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger4 hInteger5
  exact hBridge6
theorem q11LiteralS003G011082OriginalGroup_cells : q11LiteralS003G011082OriginalGroup.cells = q11LiteralS003G011082OriginalCells := rfl
theorem q11LiteralS003G011082C_exact : ContourKit.weierstrassCos q11LiteralS003G011082T = q11LiteralS003G011082C := by
  have hd : (0 : Int) < 62500000 := by decide +kernel
  have hf : (0 : Int) < 3952954690450889 := by decide +kernel
  have hq : (0 : Int) < (62500000 * 62500000 + (6834083 : Int) * (6834083 : Int)) := by decide +kernel
  have hCross : (62500000 * 62500000 - (6834083 : Int) * (6834083 : Int)) * 3952954690450889 = (3859545309549111 : Int) * (62500000 * 62500000 + (6834083 : Int) * (6834083 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G011082T, q11LiteralS003G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 6834083) (d := 62500000) (e := 3859545309549111) (f := 3952954690450889) hd hf hq hCross)
theorem q11LiteralS003G011082S_exact : ContourKit.weierstrassSin q11LiteralS003G011082T = q11LiteralS003G011082S := by
  have hd : (0 : Int) < 62500000 := by decide +kernel
  have hf : (0 : Int) < 3952954690450889 := by decide +kernel
  have hq : (0 : Int) < (62500000 * 62500000 + (6834083 : Int) * (6834083 : Int)) := by decide +kernel
  have hCross : (2 * (6834083 : Int) * 62500000) * 3952954690450889 = (854260375000000 : Int) * (62500000 * 62500000 + (6834083 : Int) * (6834083 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G011082T, q11LiteralS003G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 6834083) (d := 62500000) (e := 854260375000000) (f := 3952954690450889) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
