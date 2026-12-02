/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.FourierState081
public import Li2Lean.P0.Q11CA.Contour.Q11BTab
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11LiteralS005G031082T : Rat := ((295226833 : Rat) / 62500000)
def q11LiteralS005G031082C : Rat := ((-83252632923209889 : Rat) / 91065132923209889)
def q11LiteralS005G031082S : Rat := ((36903354125000000 : Rat) / 91065132923209889)
def q11LiteralS005G031082OriginalCells : List Cell := [
      { lo := (55 / 64 : ℚ), hi := (111 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (111 / 128 : ℚ), hi := (7 / 8 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G031082OriginalGroup : Grp :=
  { t := ((4723629328 / 1000000000 : ℚ)), cells := q11LiteralS005G031082OriginalCells }
theorem q11LiteralS005G031082OriginalGroup_t : q11LiteralS005G031082OriginalGroup.t = q11LiteralS005G031082T := by
  have hBridge1 : q11LiteralS005G031082OriginalGroup.t = N3.frac (4723629328) (1000000000) := by simp only [q11LiteralS005G031082OriginalGroup, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G031082T = N3.frac (295226833) (62500000) := by simp only [q11LiteralS005G031082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62500000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4723629328 : Int) * 62500000 = (295226833 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G031082OriginalGroup.t = q11LiteralS005G031082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11LiteralS005G031082OriginalGroup_cells : q11LiteralS005G031082OriginalGroup.cells = q11LiteralS005G031082OriginalCells := rfl
theorem q11LiteralS005G031082C_exact : ContourKit.weierstrassCos q11LiteralS005G031082T = q11LiteralS005G031082C := by
  have hN3T : q11LiteralS005G031082T = Li2Lean.P0.Q11Data.N3.frac (295226833) (62500000) := by
    unfold q11LiteralS005G031082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G031082C = Li2Lean.P0.Q11Data.N3.frac (-83252632923209889) (91065132923209889) := by
    unfold q11LiteralS005G031082C Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (62500000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (3906250000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (295226833 : Int) * (295226833) * (3906250000000000) = (87158882923209889) * (62500000) * (62500000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (295226833) (62500000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (87158882923209889) (3906250000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (3906250000000000) + (87158882923209889) * 1) * (3906250000000000) = (91065132923209889) * 1 * (3906250000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (87158882923209889) (3906250000000000) = Li2Lean.P0.Q11Data.N3.frac (91065132923209889) (3906250000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : ((1 : Int) * (3906250000000000) - (87158882923209889) * 1) * (3906250000000000) = (-83252632923209889) * 1 * (3906250000000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (1) (1) - Li2Lean.P0.Q11Data.N3.frac (87158882923209889) (3906250000000000) = Li2Lean.P0.Q11Data.N3.frac (-83252632923209889) (3906250000000000) := Li2Lean.P0.Q11Data.N3.sub hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf05
  have hN3Leaf06 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (-83252632923209889 : Int) * (3906250000000000) * (91065132923209889) = (-83252632923209889) * (3906250000000000) * (91065132923209889) := by decide +kernel
  unfold ContourKit.weierstrassCos
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf01 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07
theorem q11LiteralS005G031082S_exact : ContourKit.weierstrassSin q11LiteralS005G031082T = q11LiteralS005G031082S := by
  have hN3T : q11LiteralS005G031082T = Li2Lean.P0.Q11Data.N3.frac (295226833) (62500000) := by
    unfold q11LiteralS005G031082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G031082S = Li2Lean.P0.Q11Data.N3.frac (36903354125000000) (91065132923209889) := by
    unfold q11LiteralS005G031082S Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (62500000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (3906250000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (295226833 : Int) * (295226833) * (3906250000000000) = (87158882923209889) * (62500000) * (62500000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (295226833) (62500000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (87158882923209889) (3906250000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (3906250000000000) + (87158882923209889) * 1) * (3906250000000000) = (91065132923209889) * 1 * (3906250000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (87158882923209889) (3906250000000000) = Li2Lean.P0.Q11Data.N3.frac (91065132923209889) (3906250000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : (2 : Int) * (295226833) * (62500000) = (590453666) * 1 * (62500000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (2) (1) * Li2Lean.P0.Q11Data.N3.frac (295226833) (62500000) = Li2Lean.P0.Q11Data.N3.frac (590453666) (62500000) := Li2Lean.P0.Q11Data.N3.mul hN3Leaf03 hN3Leaf00 hN3Leaf00 hN3Leaf05
  have hN3Leaf06 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (590453666 : Int) * (3906250000000000) * (91065132923209889) = (36903354125000000) * (62500000) * (91065132923209889) := by decide +kernel
  unfold ContourKit.weierstrassSin
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [show (2 : Rat) = Li2Lean.P0.Q11Data.N3.frac (2) (1) from Li2Lean.P0.Q11Data.N3.ofInt 2]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf00 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07

end Li2Lean.P0.Q11Data
end
