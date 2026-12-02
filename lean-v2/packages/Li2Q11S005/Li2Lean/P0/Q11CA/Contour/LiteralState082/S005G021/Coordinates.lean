/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G021.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G021082X : Rat := ((8879353122570142739161 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082Y : Rat := ((4691947870570000000 : Rat) / 5197931927336694089)
def q11EdgeS005G021082Xp : Rat := ((-5238180753667800000 : Rat) / 5197931927336694089)
def q11EdgeS005G021082Yp : Rat := ((-732326411360102946381 : Rat) / 1039586385467338817800)
theorem q11EdgeS005G021082X_exact : ellXq q11LiteralS005G021082C = q11EdgeS005G021082X := by
  have hBridge1 : q11LiteralS005G021082C = N3.frac (-3197931927336694089) (5197931927336694089) := by simp only [q11LiteralS005G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (51979319273366940890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-3197931927336694089 : Int) * (51979319273366940890000 : Int) = (-40879163827144960539687 : Int) * 10000 * 5197931927336694089 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G021082C) = N3.frac (-40879163827144960539687) (51979319273366940890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (51979319273366940890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 51979319273366940890000 + (-40879163827144960539687 : Int) * 10000) * (25989659636683470445000 : Int) = (8879353122570142739161 : Int) * 10000 * 51979319273366940890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G021082C)) = N3.frac (8879353122570142739161) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G021082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G021082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G021082C = N3.frac (8879353122570142739161) (25989659636683470445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8879353122570142739161 : Int) * 25989659636683470445000 = (8879353122570142739161 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G021082C = q11EdgeS005G021082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G021082Y_exact : ellYq q11LiteralS005G021082S = q11EdgeS005G021082Y := by
  have hBridge1 : q11LiteralS005G021082S = N3.frac (4097771066000000000) (5197931927336694089) := by simp only [q11LiteralS005G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (4097771066000000000 : Int) * (5197931927336694089 : Int) = (4691947870570000000 : Int) * 200 * 5197931927336694089 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G021082S) = N3.frac (4691947870570000000) (5197931927336694089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G021082S = (((229 : Rat) / 200) * q11LiteralS005G021082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G021082S = N3.frac (4691947870570000000) (5197931927336694089) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4691947870570000000 : Int) * 5197931927336694089 = (4691947870570000000 : Int) * 5197931927336694089 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G021082S = q11EdgeS005G021082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G021082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G021082S = q11EdgeS005G021082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G021082S = N3.frac (4097771066000000000) (5197931927336694089) := by simp only [q11LiteralS005G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (4097771066000000000 : Int) * (5197931927336694089 : Int) = (-5238180753667800000 : Int) * 10000 * 5197931927336694089 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G021082S) = N3.frac (-5238180753667800000) (5197931927336694089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G021082Xp = N3.frac (-5238180753667800000) (5197931927336694089) := by simp only [q11EdgeS005G021082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5238180753667800000 : Int) * 5197931927336694089 = (-5238180753667800000 : Int) * 5197931927336694089 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G021082S) = q11EdgeS005G021082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G021082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G021082C = q11EdgeS005G021082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G021082C = N3.frac (-3197931927336694089) (5197931927336694089) := by simp only [q11LiteralS005G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-3197931927336694089 : Int) * (1039586385467338817800 : Int) = (-732326411360102946381 : Int) * 200 * 5197931927336694089 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G021082C) = N3.frac (-732326411360102946381) (1039586385467338817800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082Yp = N3.frac (-732326411360102946381) (1039586385467338817800) := by simp only [q11EdgeS005G021082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1039586385467338817800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-732326411360102946381 : Int) * 1039586385467338817800 = (-732326411360102946381 : Int) * 1039586385467338817800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G021082C) = q11EdgeS005G021082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
