/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G027.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G027082X : Rat := ((751979112137431145969 : Rat) / 312639066994466405000)
def q11EdgeS000G027082Y : Rat := ((3019273972500000 : Rat) / 62527813398893281)
def q11EdgeS000G027082Xp : Rat := ((-3370775475150000 : Rat) / 62527813398893281)
def q11EdgeS000G027082Yp : Rat := ((14306130731653438651 : Rat) / 12505562679778656200)
theorem q11EdgeS000G027082X_exact : ellXq q11LiteralS000G027082C = q11EdgeS000G027082X := by
  have hBridge1 : q11LiteralS000G027082C = N3.frac (62472186601106719) (62527813398893281) := by simp only [q11LiteralS000G027082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (625278133988932810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (62472186601106719 : Int) * (625278133988932810000 : Int) = (798581961321947188977 : Int) * 10000 * 62527813398893281 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G027082C) = N3.frac (798581961321947188977) (625278133988932810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (625278133988932810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (312639066994466405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 625278133988932810000 + (798581961321947188977 : Int) * 10000) * (312639066994466405000 : Int) = (751979112137431145969 : Int) * 10000 * 625278133988932810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G027082C)) = N3.frac (751979112137431145969) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G027082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G027082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G027082C = N3.frac (751979112137431145969) (312639066994466405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := by simp only [q11EdgeS000G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (312639066994466405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (312639066994466405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751979112137431145969 : Int) * 312639066994466405000 = (751979112137431145969 : Int) * 312639066994466405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G027082C = q11EdgeS000G027082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G027082Y_exact : ellYq q11LiteralS000G027082S = q11EdgeS000G027082Y := by
  have hBridge1 : q11LiteralS000G027082S = N3.frac (2636920500000000) (62527813398893281) := by simp only [q11LiteralS000G027082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2636920500000000 : Int) * (62527813398893281 : Int) = (3019273972500000 : Int) * 200 * 62527813398893281 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G027082S) = N3.frac (3019273972500000) (62527813398893281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G027082S = (((229 : Rat) / 200) * q11LiteralS000G027082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G027082S = N3.frac (3019273972500000) (62527813398893281) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := by simp only [q11EdgeS000G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3019273972500000 : Int) * 62527813398893281 = (3019273972500000 : Int) * 62527813398893281 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G027082S = q11EdgeS000G027082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G027082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G027082S = q11EdgeS000G027082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G027082S = N3.frac (2636920500000000) (62527813398893281) := by simp only [q11LiteralS000G027082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2636920500000000 : Int) * (62527813398893281 : Int) = (-3370775475150000 : Int) * 10000 * 62527813398893281 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G027082S) = N3.frac (-3370775475150000) (62527813398893281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G027082Xp = N3.frac (-3370775475150000) (62527813398893281) := by simp only [q11EdgeS000G027082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3370775475150000 : Int) * 62527813398893281 = (-3370775475150000 : Int) * 62527813398893281 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G027082S) = q11EdgeS000G027082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G027082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G027082C = q11EdgeS000G027082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G027082C = N3.frac (62472186601106719) (62527813398893281) := by simp only [q11LiteralS000G027082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62527813398893281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12505562679778656200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (62472186601106719 : Int) * (12505562679778656200 : Int) = (14306130731653438651 : Int) * 200 * 62527813398893281 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G027082C) = N3.frac (14306130731653438651) (12505562679778656200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082Yp = N3.frac (14306130731653438651) (12505562679778656200) := by simp only [q11EdgeS000G027082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12505562679778656200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12505562679778656200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14306130731653438651 : Int) * 12505562679778656200 = (14306130731653438651 : Int) * 12505562679778656200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G027082C) = q11EdgeS000G027082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
