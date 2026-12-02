/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G025.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G025082X : Rat := ((12027061178291555287001 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082Y : Rat := ((810945570000000 : Rat) / 4395529812991381)
def q11EdgeS002G025082Xp : Rat := ((-207326344426200000 : Rat) / 1006576327175026249)
def q11EdgeS002G025082Yp : Rat := ((993423672824973751 : Rat) / 879105962598276200)
theorem q11EdgeS002G025082X_exact : ellXq q11LiteralS002G025082C = q11EdgeS002G025082X := by
  have hBridge1 : q11LiteralS002G025082C = N3.frac (993423672824973751) (1006576327175026249) := by simp only [q11LiteralS002G025082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006576327175026249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10065763271750262490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (993423672824973751 : Int) * (10065763271750262490000 : Int) = (12698934809721639459033 : Int) * 10000 * 1006576327175026249 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G025082C) = N3.frac (12698934809721639459033) (10065763271750262490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10065763271750262490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5032881635875131245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10065763271750262490000 + (12698934809721639459033 : Int) * 10000) * (5032881635875131245000 : Int) = (12027061178291555287001 : Int) * 10000 * 10065763271750262490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G025082C)) = N3.frac (12027061178291555287001) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G025082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G025082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G025082C = N3.frac (12027061178291555287001) (5032881635875131245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := by simp only [q11EdgeS002G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5032881635875131245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5032881635875131245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12027061178291555287001 : Int) * 5032881635875131245000 = (12027061178291555287001 : Int) * 5032881635875131245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G025082C = q11EdgeS002G025082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G025082Y_exact : ellYq q11LiteralS002G025082S = q11EdgeS002G025082Y := by
  have hBridge1 : q11LiteralS002G025082S = N3.frac (162189114000000000) (1006576327175026249) := by simp only [q11LiteralS002G025082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1006576327175026249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4395529812991381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (162189114000000000 : Int) * (4395529812991381 : Int) = (810945570000000 : Int) * 200 * 1006576327175026249 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G025082S) = N3.frac (810945570000000) (4395529812991381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G025082S = (((229 : Rat) / 200) * q11LiteralS002G025082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G025082S = N3.frac (810945570000000) (4395529812991381) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := by simp only [q11EdgeS002G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (4395529812991381 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4395529812991381 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (810945570000000 : Int) * 4395529812991381 = (810945570000000 : Int) * 4395529812991381 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G025082S = q11EdgeS002G025082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G025082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G025082S = q11EdgeS002G025082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G025082S = N3.frac (162189114000000000) (1006576327175026249) := by simp only [q11LiteralS002G025082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006576327175026249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1006576327175026249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (162189114000000000 : Int) * (1006576327175026249 : Int) = (-207326344426200000 : Int) * 10000 * 1006576327175026249 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G025082S) = N3.frac (-207326344426200000) (1006576327175026249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G025082Xp = N3.frac (-207326344426200000) (1006576327175026249) := by simp only [q11EdgeS002G025082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1006576327175026249 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1006576327175026249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-207326344426200000 : Int) * 1006576327175026249 = (-207326344426200000 : Int) * 1006576327175026249 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G025082S) = q11EdgeS002G025082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G025082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G025082C = q11EdgeS002G025082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G025082C = N3.frac (993423672824973751) (1006576327175026249) := by simp only [q11LiteralS002G025082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1006576327175026249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (879105962598276200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (993423672824973751 : Int) * (879105962598276200 : Int) = (993423672824973751 : Int) * 200 * 1006576327175026249 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G025082C) = N3.frac (993423672824973751) (879105962598276200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082Yp = N3.frac (993423672824973751) (879105962598276200) := by simp only [q11EdgeS002G025082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (879105962598276200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (879105962598276200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (993423672824973751 : Int) * 879105962598276200 = (993423672824973751 : Int) * 879105962598276200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G025082C) = q11EdgeS002G025082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
