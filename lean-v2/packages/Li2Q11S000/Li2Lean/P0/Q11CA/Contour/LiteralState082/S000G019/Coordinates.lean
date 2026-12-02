/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G019.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G019082X : Rat := ((751989498924129139801 : Rat) / 312569913953867245000)
def q11EdgeS000G019082Y : Rat := ((2140781882500000 : Rat) / 62513982790773449)
def q11EdgeS000G019082Xp : Rat := ((-2390010026550000 : Rat) / 62513982790773449)
def q11EdgeS000G019082Yp : Rat := ((14309297940912880179 : Rat) / 12502796558154689800)
theorem q11EdgeS000G019082X_exact : ellXq q11LiteralS000G019082C = q11EdgeS000G019082X := by
  have hBridge1 : q11LiteralS000G019082C = N3.frac (62486017209226551) (62513982790773449) := by simp only [q11LiteralS000G019082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (625139827907734490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (62486017209226551 : Int) * (625139827907734490000 : Int) = (798758757985543001433 : Int) * 10000 * 62513982790773449 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G019082C) = N3.frac (798758757985543001433) (625139827907734490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (625139827907734490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (312569913953867245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 625139827907734490000 + (798758757985543001433 : Int) * 10000) * (312569913953867245000 : Int) = (751989498924129139801 : Int) * 10000 * 625139827907734490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G019082C)) = N3.frac (751989498924129139801) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G019082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G019082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G019082C = N3.frac (751989498924129139801) (312569913953867245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := by simp only [q11EdgeS000G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (312569913953867245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (312569913953867245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751989498924129139801 : Int) * 312569913953867245000 = (751989498924129139801 : Int) * 312569913953867245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G019082C = q11EdgeS000G019082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G019082Y_exact : ellYq q11LiteralS000G019082S = q11EdgeS000G019082Y := by
  have hBridge1 : q11LiteralS000G019082S = N3.frac (1869678500000000) (62513982790773449) := by simp only [q11LiteralS000G019082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1869678500000000 : Int) * (62513982790773449 : Int) = (2140781882500000 : Int) * 200 * 62513982790773449 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G019082S) = N3.frac (2140781882500000) (62513982790773449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G019082S = (((229 : Rat) / 200) * q11LiteralS000G019082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G019082S = N3.frac (2140781882500000) (62513982790773449) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := by simp only [q11EdgeS000G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2140781882500000 : Int) * 62513982790773449 = (2140781882500000 : Int) * 62513982790773449 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G019082S = q11EdgeS000G019082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G019082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G019082S = q11EdgeS000G019082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G019082S = N3.frac (1869678500000000) (62513982790773449) := by simp only [q11LiteralS000G019082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1869678500000000 : Int) * (62513982790773449 : Int) = (-2390010026550000 : Int) * 10000 * 62513982790773449 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G019082S) = N3.frac (-2390010026550000) (62513982790773449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G019082Xp = N3.frac (-2390010026550000) (62513982790773449) := by simp only [q11EdgeS000G019082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2390010026550000 : Int) * 62513982790773449 = (-2390010026550000 : Int) * 62513982790773449 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G019082S) = q11EdgeS000G019082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G019082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G019082C = q11EdgeS000G019082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G019082C = N3.frac (62486017209226551) (62513982790773449) := by simp only [q11LiteralS000G019082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62513982790773449 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12502796558154689800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (62486017209226551 : Int) * (12502796558154689800 : Int) = (14309297940912880179 : Int) * 200 * 62513982790773449 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G019082C) = N3.frac (14309297940912880179) (12502796558154689800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082Yp = N3.frac (14309297940912880179) (12502796558154689800) := by simp only [q11EdgeS000G019082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12502796558154689800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12502796558154689800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14309297940912880179 : Int) * 12502796558154689800 = (14309297940912880179 : Int) * 12502796558154689800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G019082C) = q11EdgeS000G019082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
