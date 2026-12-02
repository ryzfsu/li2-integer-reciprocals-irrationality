/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G026.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G026082X : Rat := ((481267586588417798369 : Rat) / 200082645882704405000)
def q11EdgeS000G026082Y : Rat := ((1862048922000000 : Rat) / 40016529176540881)
def q11EdgeS000G026082Xp : Rat := ((-2078827193880000 : Rat) / 40016529176540881)
def q11EdgeS000G026082Yp : Rat := ((9156214818572138251 : Rat) / 8003305835308176200)
theorem q11EdgeS000G026082X_exact : ellXq q11LiteralS000G026082C = q11EdgeS000G026082X := by
  have hBridge1 : q11LiteralS000G026082C = N3.frac (39983470823459119) (40016529176540881) := by simp only [q11LiteralS000G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (400165291765408810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (39983470823459119 : Int) * (400165291765408810000 : Int) = (511108707536277918177 : Int) * 10000 * 40016529176540881 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G026082C) = N3.frac (511108707536277918177) (400165291765408810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (400165291765408810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (200082645882704405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 400165291765408810000 + (511108707536277918177 : Int) * 10000) * (200082645882704405000 : Int) = (481267586588417798369 : Int) * 10000 * 400165291765408810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G026082C)) = N3.frac (481267586588417798369) (200082645882704405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G026082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G026082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G026082C = N3.frac (481267586588417798369) (200082645882704405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := by simp only [q11EdgeS000G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (200082645882704405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200082645882704405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (481267586588417798369 : Int) * 200082645882704405000 = (481267586588417798369 : Int) * 200082645882704405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G026082C = q11EdgeS000G026082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G026082Y_exact : ellYq q11LiteralS000G026082S = q11EdgeS000G026082Y := by
  have hBridge1 : q11LiteralS000G026082S = N3.frac (1626243600000000) (40016529176540881) := by simp only [q11LiteralS000G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1626243600000000 : Int) * (40016529176540881 : Int) = (1862048922000000 : Int) * 200 * 40016529176540881 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G026082S) = N3.frac (1862048922000000) (40016529176540881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G026082S = (((229 : Rat) / 200) * q11LiteralS000G026082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G026082S = N3.frac (1862048922000000) (40016529176540881) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := by simp only [q11EdgeS000G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1862048922000000 : Int) * 40016529176540881 = (1862048922000000 : Int) * 40016529176540881 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G026082S = q11EdgeS000G026082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G026082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G026082S = q11EdgeS000G026082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G026082S = N3.frac (1626243600000000) (40016529176540881) := by simp only [q11LiteralS000G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1626243600000000 : Int) * (40016529176540881 : Int) = (-2078827193880000 : Int) * 10000 * 40016529176540881 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G026082S) = N3.frac (-2078827193880000) (40016529176540881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G026082Xp = N3.frac (-2078827193880000) (40016529176540881) := by simp only [q11EdgeS000G026082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2078827193880000 : Int) * 40016529176540881 = (-2078827193880000 : Int) * 40016529176540881 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G026082S) = q11EdgeS000G026082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G026082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G026082C = q11EdgeS000G026082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G026082C = N3.frac (39983470823459119) (40016529176540881) := by simp only [q11LiteralS000G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40016529176540881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8003305835308176200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (39983470823459119 : Int) * (8003305835308176200 : Int) = (9156214818572138251 : Int) * 200 * 40016529176540881 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G026082C) = N3.frac (9156214818572138251) (8003305835308176200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G026082Yp = N3.frac (9156214818572138251) (8003305835308176200) := by simp only [q11EdgeS000G026082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8003305835308176200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8003305835308176200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9156214818572138251 : Int) * 8003305835308176200 = (9156214818572138251 : Int) * 8003305835308176200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G026082C) = q11EdgeS000G026082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
