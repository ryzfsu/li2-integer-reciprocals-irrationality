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
def q11LiteralS005G030082T : Rat := ((2105401017 : Rat) / 500000000)
def q11LiteralS005G030082C : Rat := ((-4182713442384634289 : Rat) / 4682713442384634289)
def q11LiteralS005G030082S : Rat := ((2105401017000000000 : Rat) / 4682713442384634289)
def q11LiteralS005G030082OriginalCells : List Cell := [
      { lo := (27 / 32 : ℚ), hi := (109 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (109 / 128 : ℚ), hi := (55 / 64 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G030082OriginalGroup : Grp :=
  { t := ((4210802034 / 1000000000 : ℚ)), cells := q11LiteralS005G030082OriginalCells }
theorem q11LiteralS005G030082OriginalGroup_t : q11LiteralS005G030082OriginalGroup.t = q11LiteralS005G030082T := by
  have hBridge1 : q11LiteralS005G030082OriginalGroup.t = N3.frac (4210802034) (1000000000) := by simp only [q11LiteralS005G030082OriginalGroup, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G030082T = N3.frac (2105401017) (500000000) := by simp only [q11LiteralS005G030082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4210802034 : Int) * 500000000 = (2105401017 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G030082OriginalGroup.t = q11LiteralS005G030082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11LiteralS005G030082OriginalGroup_cells : q11LiteralS005G030082OriginalGroup.cells = q11LiteralS005G030082OriginalCells := rfl
theorem q11LiteralS005G030082C_exact : ContourKit.weierstrassCos q11LiteralS005G030082T = q11LiteralS005G030082C := by
  have hN3T : q11LiteralS005G030082T = Li2Lean.P0.Q11Data.N3.frac (2105401017) (500000000) := by
    unfold q11LiteralS005G030082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G030082C = Li2Lean.P0.Q11Data.N3.frac (-4182713442384634289) (4682713442384634289) := by
    unfold q11LiteralS005G030082C Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (250000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (2105401017 : Int) * (2105401017) * (250000000000000000) = (4432713442384634289) * (500000000) * (500000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (2105401017) (500000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (4432713442384634289) (250000000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (250000000000000000) + (4432713442384634289) * 1) * (250000000000000000) = (4682713442384634289) * 1 * (250000000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (4432713442384634289) (250000000000000000) = Li2Lean.P0.Q11Data.N3.frac (4682713442384634289) (250000000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : ((1 : Int) * (250000000000000000) - (4432713442384634289) * 1) * (250000000000000000) = (-4182713442384634289) * 1 * (250000000000000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (1) (1) - Li2Lean.P0.Q11Data.N3.frac (4432713442384634289) (250000000000000000) = Li2Lean.P0.Q11Data.N3.frac (-4182713442384634289) (250000000000000000) := Li2Lean.P0.Q11Data.N3.sub hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf05
  have hN3Leaf06 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (-4182713442384634289 : Int) * (250000000000000000) * (4682713442384634289) = (-4182713442384634289) * (250000000000000000) * (4682713442384634289) := by decide +kernel
  unfold ContourKit.weierstrassCos
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf01 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07
theorem q11LiteralS005G030082S_exact : ContourKit.weierstrassSin q11LiteralS005G030082T = q11LiteralS005G030082S := by
  have hN3T : q11LiteralS005G030082T = Li2Lean.P0.Q11Data.N3.frac (2105401017) (500000000) := by
    unfold q11LiteralS005G030082T Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Result : q11LiteralS005G030082S = Li2Lean.P0.Q11Data.N3.frac (2105401017000000000) (4682713442384634289) := by
    unfold q11LiteralS005G030082S Li2Lean.P0.Q11Data.N3.frac
    push_cast <;> rfl
  have hN3Leaf00 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf01 : (250000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf02 : (2105401017 : Int) * (2105401017) * (250000000000000000) = (4432713442384634289) * (500000000) * (500000000) := by decide +kernel
  have hN3Square : Li2Lean.P0.Q11Data.N3.frac (2105401017) (500000000) ^ 2 = Li2Lean.P0.Q11Data.N3.frac (4432713442384634289) (250000000000000000) := Li2Lean.P0.Q11Data.N3.square hN3Leaf00 hN3Leaf01 hN3Leaf02
  have hN3Leaf03 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf04 : ((1 : Int) * (250000000000000000) + (4432713442384634289) * 1) * (250000000000000000) = (4682713442384634289) * 1 * (250000000000000000) := by decide +kernel
  have hN3Den : Li2Lean.P0.Q11Data.N3.frac (1) (1) + Li2Lean.P0.Q11Data.N3.frac (4432713442384634289) (250000000000000000) = Li2Lean.P0.Q11Data.N3.frac (4682713442384634289) (250000000000000000) := Li2Lean.P0.Q11Data.N3.add hN3Leaf03 hN3Leaf01 hN3Leaf01 hN3Leaf04
  have hN3Leaf05 : (2 : Int) * (2105401017) * (500000000) = (4210802034) * 1 * (500000000) := by decide +kernel
  have hN3Num : Li2Lean.P0.Q11Data.N3.frac (2) (1) * Li2Lean.P0.Q11Data.N3.frac (2105401017) (500000000) = Li2Lean.P0.Q11Data.N3.frac (4210802034) (500000000) := Li2Lean.P0.Q11Data.N3.mul hN3Leaf03 hN3Leaf00 hN3Leaf00 hN3Leaf05
  have hN3Leaf06 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hN3Leaf07 : (4210802034 : Int) * (250000000000000000) * (4682713442384634289) = (2105401017000000000) * (500000000) * (4682713442384634289) := by decide +kernel
  unfold ContourKit.weierstrassSin
  rw [hN3T, hN3Result, hN3Square]
  rw [show (1 : Rat) = Li2Lean.P0.Q11Data.N3.frac (1) (1) from Li2Lean.P0.Q11Data.N3.ofInt 1]
  rw [show (2 : Rat) = Li2Lean.P0.Q11Data.N3.frac (2) (1) from Li2Lean.P0.Q11Data.N3.ofInt 2]
  rw [hN3Num, hN3Den]
  exact Li2Lean.P0.Q11Data.N3.div hN3Leaf00 hN3Leaf06 hN3Leaf01 hN3Leaf06 hN3Leaf07

end Li2Lean.P0.Q11Data
end
