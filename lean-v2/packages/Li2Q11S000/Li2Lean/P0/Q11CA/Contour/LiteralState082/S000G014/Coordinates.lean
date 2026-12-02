/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G014.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G014082X : Rat := ((12031907105161740560489 : Rat) / 5000618474289343805000)
def q11EdgeS000G014082Y : Rat := ((25468965510000000 : Rat) / 1000123694857868761)
def q11EdgeS000G014082Xp : Rat := ((-28434042455400000 : Rat) / 1000123694857868761)
def q11EdgeS000G014082Yp : Rat := ((228971673877548053731 : Rat) / 200024738971573752200)
theorem q11EdgeS000G014082X_exact : ellXq q11LiteralS000G014082C = q11EdgeS000G014082X := by
  have hBridge1 : q11LiteralS000G014082C = N3.frac (999876305142131239) (1000123694857868761) := by simp only [q11LiteralS000G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10001236948578687610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (999876305142131239 : Int) * (10001236948578687610000 : Int) = (12781418808631863628137 : Int) * 10000 * 1000123694857868761 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G014082C) = N3.frac (12781418808631863628137) (10001236948578687610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10001236948578687610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5000618474289343805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10001236948578687610000 + (12781418808631863628137 : Int) * 10000) * (5000618474289343805000 : Int) = (12031907105161740560489 : Int) * 10000 * 10001236948578687610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G014082C)) = N3.frac (12031907105161740560489) (5000618474289343805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G014082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G014082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G014082C = N3.frac (12031907105161740560489) (5000618474289343805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := by simp only [q11EdgeS000G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5000618474289343805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5000618474289343805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12031907105161740560489 : Int) * 5000618474289343805000 = (12031907105161740560489 : Int) * 5000618474289343805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G014082C = q11EdgeS000G014082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G014082Y_exact : ellYq q11LiteralS000G014082S = q11EdgeS000G014082Y := by
  have hBridge1 : q11LiteralS000G014082S = N3.frac (22243638000000000) (1000123694857868761) := by simp only [q11LiteralS000G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (22243638000000000 : Int) * (1000123694857868761 : Int) = (25468965510000000 : Int) * 200 * 1000123694857868761 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G014082S) = N3.frac (25468965510000000) (1000123694857868761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G014082S = (((229 : Rat) / 200) * q11LiteralS000G014082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G014082S = N3.frac (25468965510000000) (1000123694857868761) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := by simp only [q11EdgeS000G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25468965510000000 : Int) * 1000123694857868761 = (25468965510000000 : Int) * 1000123694857868761 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G014082S = q11EdgeS000G014082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G014082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G014082S = q11EdgeS000G014082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G014082S = N3.frac (22243638000000000) (1000123694857868761) := by simp only [q11LiteralS000G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (22243638000000000 : Int) * (1000123694857868761 : Int) = (-28434042455400000 : Int) * 10000 * 1000123694857868761 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G014082S) = N3.frac (-28434042455400000) (1000123694857868761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G014082Xp = N3.frac (-28434042455400000) (1000123694857868761) := by simp only [q11EdgeS000G014082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-28434042455400000 : Int) * 1000123694857868761 = (-28434042455400000 : Int) * 1000123694857868761 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G014082S) = q11EdgeS000G014082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G014082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G014082C = q11EdgeS000G014082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G014082C = N3.frac (999876305142131239) (1000123694857868761) := by simp only [q11LiteralS000G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200024738971573752200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (999876305142131239 : Int) * (200024738971573752200 : Int) = (228971673877548053731 : Int) * 200 * 1000123694857868761 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G014082C) = N3.frac (228971673877548053731) (200024738971573752200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082Yp = N3.frac (228971673877548053731) (200024738971573752200) := by simp only [q11EdgeS000G014082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200024738971573752200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200024738971573752200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228971673877548053731 : Int) * 200024738971573752200 = (228971673877548053731 : Int) * 200024738971573752200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G014082C) = q11EdgeS000G014082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
