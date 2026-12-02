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
def q11LiteralS005G021082T : Rat := ((2048885533 : Rat) / 1000000000)
def q11LiteralS005G021082C : Rat := ((-3197931927336694089 : Rat) / 5197931927336694089)
def q11LiteralS005G021082S : Rat := ((4097771066000000000 : Rat) / 5197931927336694089)
def q11LiteralS005G021082OriginalCells : List Cell := [
      { lo := (45 / 64 : ℚ), hi := (91 / 128 : ℚ), lower := -(3359 / 500 : ℚ) },
      { lo := (91 / 128 : ℚ), hi := (23 / 32 : ℚ), lower := -(3359 / 500 : ℚ) }
    ]
def q11LiteralS005G021082OriginalGroup : Grp :=
  { t := ((2048885533 / 1000000000 : ℚ)), cells := q11LiteralS005G021082OriginalCells }
theorem q11LiteralS005G021082OriginalGroup_t : q11LiteralS005G021082OriginalGroup.t = q11LiteralS005G021082T := by
  have hBridge1 : q11LiteralS005G021082OriginalGroup.t = N3.frac (2048885533) (1000000000) := by simp only [q11LiteralS005G021082OriginalGroup, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G021082T = N3.frac (2048885533) (1000000000) := by simp only [q11LiteralS005G021082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2048885533 : Int) * 1000000000 = (2048885533 : Int) * 1000000000 := by decide +kernel
  have hBridge6 : q11LiteralS005G021082OriginalGroup.t = q11LiteralS005G021082T := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11LiteralS005G021082OriginalGroup_cells : q11LiteralS005G021082OriginalGroup.cells = q11LiteralS005G021082OriginalCells := rfl
theorem q11LiteralS005G021082C_exact : ContourKit.weierstrassCos q11LiteralS005G021082T = q11LiteralS005G021082C := by
  have hBridge1 : q11LiteralS005G021082T = N3.frac (2048885533) (1000000000) := by simp only [q11LiteralS005G021082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2048885533 : Int) * (2048885533 : Int) * (1000000000000000000 : Int) = (4197931927336694089 : Int) * 1000000000 * 1000000000 := by decide +kernel
  have hBridge7 : (q11LiteralS005G021082T * q11LiteralS005G021082T) = N3.frac (4197931927336694089) (1000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11LiteralS005G021082T ^ 2) = (q11LiteralS005G021082T * q11LiteralS005G021082T) := pow_two q11LiteralS005G021082T
  have hBridge9 : (q11LiteralS005G021082T ^ 2) = N3.frac (4197931927336694089) (1000000000000000000) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : ((1 : Int) * 1000000000000000000 - (4197931927336694089 : Int) * 1) * (1000000000000000000 : Int) = (-3197931927336694089 : Int) * 1 * 1000000000000000000 := by decide +kernel
  have hBridge14 : ((1 : Rat) - (q11LiteralS005G021082T ^ 2)) = N3.frac (-3197931927336694089) (1000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge9).trans (N3.sub hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : ((1 : Int) * 1000000000000000000 + (4197931927336694089 : Int) * 1) * (1000000000000000000 : Int) = (5197931927336694089 : Int) * 1 * 1000000000000000000 := by decide +kernel
  have hBridge19 : ((1 : Rat) + (q11LiteralS005G021082T ^ 2)) = N3.frac (5197931927336694089) (1000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hInt20 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (-3197931927336694089 : Int) * 1000000000000000000 * (5197931927336694089 : Int) = (-3197931927336694089 : Int) * 1000000000000000000 * (5197931927336694089 : Int) := by decide +kernel
  have hBridge25 : (((1 : Rat) - (q11LiteralS005G021082T ^ 2)) / ((1 : Rat) + (q11LiteralS005G021082T ^ 2))) = N3.frac (-3197931927336694089) (5197931927336694089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge19).trans (N3.div hInt20 hInt23 hInt21 hInt22 hInt24)
  have hBridge26 : q11LiteralS005G021082C = N3.frac (-3197931927336694089) (5197931927336694089) := by simp only [q11LiteralS005G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt27 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-3197931927336694089 : Int) * 5197931927336694089 = (-3197931927336694089 : Int) * 5197931927336694089 := by decide +kernel
  have hBridge30 : (((1 : Rat) - (q11LiteralS005G021082T ^ 2)) / ((1 : Rat) + (q11LiteralS005G021082T ^ 2))) = q11LiteralS005G021082C := by simpa only [hBridge25, hBridge26] using N3.eq hInt27 hInt28 hInt29
  simpa only [ContourKit.weierstrassCos] using hBridge30
theorem q11LiteralS005G021082S_exact : ContourKit.weierstrassSin q11LiteralS005G021082T = q11LiteralS005G021082S := by
  have hBridge1 : q11LiteralS005G021082T = N3.frac (2048885533) (1000000000) := by simp only [q11LiteralS005G021082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2048885533 : Int) * (2048885533 : Int) * (1000000000000000000 : Int) = (4197931927336694089 : Int) * 1000000000 * 1000000000 := by decide +kernel
  have hBridge7 : (q11LiteralS005G021082T * q11LiteralS005G021082T) = N3.frac (4197931927336694089) (1000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11LiteralS005G021082T ^ 2) = (q11LiteralS005G021082T * q11LiteralS005G021082T) := pow_two q11LiteralS005G021082T
  have hBridge9 : (q11LiteralS005G021082T ^ 2) = N3.frac (4197931927336694089) (1000000000000000000) := hBridge8.trans hBridge7
  have hBridge10 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2 : Int) * (2048885533 : Int) * (500000000 : Int) = (2048885533 : Int) * 1 * 1000000000 := by decide +kernel
  have hBridge15 : ((2 : Rat) * q11LiteralS005G021082T) = N3.frac (2048885533) (500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge10 hBridge1).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 1000000000000000000 + (4197931927336694089 : Int) * 1) * (1000000000000000000 : Int) = (5197931927336694089 : Int) * 1 * 1000000000000000000 := by decide +kernel
  have hBridge20 : ((1 : Rat) + (q11LiteralS005G021082T ^ 2)) = N3.frac (5197931927336694089) (1000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge9).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hInt21 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2048885533 : Int) * 1000000000000000000 * (5197931927336694089 : Int) = (4097771066000000000 : Int) * 500000000 * (5197931927336694089 : Int) := by decide +kernel
  have hBridge26 : (((2 : Rat) * q11LiteralS005G021082T) / ((1 : Rat) + (q11LiteralS005G021082T ^ 2))) = N3.frac (4097771066000000000) (5197931927336694089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge20).trans (N3.div hInt21 hInt24 hInt22 hInt23 hInt25)
  have hBridge27 : q11LiteralS005G021082S = N3.frac (4097771066000000000) (5197931927336694089) := by simp only [q11LiteralS005G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt28 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4097771066000000000 : Int) * 5197931927336694089 = (4097771066000000000 : Int) * 5197931927336694089 := by decide +kernel
  have hBridge31 : (((2 : Rat) * q11LiteralS005G021082T) / ((1 : Rat) + (q11LiteralS005G021082T ^ 2))) = q11LiteralS005G021082S := by simpa only [hBridge26, hBridge27] using N3.eq hInt28 hInt29 hInt30
  simpa only [ContourKit.weierstrassSin] using hBridge31

end Li2Lean.P0.Q11Data
end
