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
def q11LiteralS003G037082T : Rat := ((234245807 : Rat) / 1000000000)
def q11LiteralS003G037082C : Rat := ((945128901902918751 : Rat) / 1054871098097081249)
def q11LiteralS003G037082S : Rat := ((468491614000000000 : Rat) / 1054871098097081249)
def q11LiteralS003G037082OriginalCells : List Cell := [
      { lo := (37 / 256 : ℚ), hi := (75 / 512 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (75 / 512 : ℚ), hi := (19 / 128 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS003G037082OriginalGroup : Grp :=
  { t := ((234245807 / 1000000000 : ℚ)), cells := q11LiteralS003G037082OriginalCells }
theorem q11LiteralS003G037082OriginalGroup_t : q11LiteralS003G037082OriginalGroup.t = q11LiteralS003G037082T := by
  have hBridge1 : q11LiteralS003G037082OriginalGroup.t = N3.frac (234245807) 1000000000 := by simp only [q11LiteralS003G037082OriginalGroup, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11LiteralS003G037082T = N3.frac (234245807) 1000000000 := by simp only [q11LiteralS003G037082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInteger3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInteger4 : (234245807 : Int) * 1000000000 = (234245807 : Int) * 1000000000 := by decide +kernel
  have hBridge5 : q11LiteralS003G037082OriginalGroup.t = q11LiteralS003G037082T := by simpa only [hBridge1, hBridge2] using N3.eq hInteger3 hInteger3 hInteger4
  exact hBridge5
theorem q11LiteralS003G037082OriginalGroup_cells : q11LiteralS003G037082OriginalGroup.cells = q11LiteralS003G037082OriginalCells := rfl
theorem q11LiteralS003G037082C_exact : ContourKit.weierstrassCos q11LiteralS003G037082T = q11LiteralS003G037082C := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1054871098097081249 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (234245807 : Int) * (234245807 : Int)) := by decide +kernel
  have hCross : (1000000000 * 1000000000 - (234245807 : Int) * (234245807 : Int)) * 1054871098097081249 = (945128901902918751 : Int) * (1000000000 * 1000000000 + (234245807 : Int) * (234245807 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G037082T, q11LiteralS003G037082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.cos_eq_frac (a := 234245807) (d := 1000000000) (e := 945128901902918751) (f := 1054871098097081249) hd hf hq hCross)
theorem q11LiteralS003G037082S_exact : ContourKit.weierstrassSin q11LiteralS003G037082T = q11LiteralS003G037082S := by
  have hd : (0 : Int) < 1000000000 := by decide +kernel
  have hf : (0 : Int) < 1054871098097081249 := by decide +kernel
  have hq : (0 : Int) < (1000000000 * 1000000000 + (234245807 : Int) * (234245807 : Int)) := by decide +kernel
  have hCross : (2 * (234245807 : Int) * 1000000000) * 1054871098097081249 = (468491614000000000 : Int) * (1000000000 * 1000000000 + (234245807 : Int) * (234245807 : Int)) := by decide +kernel
  simpa only [q11LiteralS003G037082T, q11LiteralS003G037082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, neg_div] using
    (N3.sin_eq_frac (a := 234245807) (d := 1000000000) (e := 468491614000000000) (f := 1054871098097081249) hd hf hq hCross)

end Li2Lean.P0.Q11Data
end
