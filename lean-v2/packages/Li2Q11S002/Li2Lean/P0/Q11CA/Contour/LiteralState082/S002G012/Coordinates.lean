/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G012.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G012082X : Rat := ((3007051794881280822001 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082Y : Rat := ((40685219735000000 : Rat) / 251262590038241249)
def q11EdgeS002G012082Xp : Rat := ((-45421761036900000 : Rat) / 251262590038241249)
def q11EdgeS002G012082Yp : Rat := ((56960866881242753979 : Rat) / 50252518007648249800)
theorem q11EdgeS002G012082X_exact : ellXq q11LiteralS002G012082C = q11EdgeS002G012082X := by
  have hBridge1 : q11LiteralS002G012082C = N3.frac (248737409961758751) (251262590038241249) := by simp only [q11LiteralS002G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2512625900382412490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (248737409961758751 : Int) * (2512625900382412490000 : Int) = (3179610311541162114033 : Int) * 10000 * 251262590038241249 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G012082C) = N3.frac (3179610311541162114033) (2512625900382412490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2512625900382412490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1256312950191206245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2512625900382412490000 + (3179610311541162114033 : Int) * 10000) * (1256312950191206245000 : Int) = (3007051794881280822001 : Int) * 10000 * 2512625900382412490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G012082C)) = N3.frac (3007051794881280822001) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G012082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G012082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G012082C = N3.frac (3007051794881280822001) (1256312950191206245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := by simp only [q11EdgeS002G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1256312950191206245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1256312950191206245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007051794881280822001 : Int) * 1256312950191206245000 = (3007051794881280822001 : Int) * 1256312950191206245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G012082C = q11EdgeS002G012082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G012082Y_exact : ellYq q11LiteralS002G012082S = q11EdgeS002G012082Y := by
  have hBridge1 : q11LiteralS002G012082S = N3.frac (35532943000000000) (251262590038241249) := by simp only [q11LiteralS002G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (35532943000000000 : Int) * (251262590038241249 : Int) = (40685219735000000 : Int) * 200 * 251262590038241249 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G012082S) = N3.frac (40685219735000000) (251262590038241249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G012082S = (((229 : Rat) / 200) * q11LiteralS002G012082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G012082S = N3.frac (40685219735000000) (251262590038241249) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := by simp only [q11EdgeS002G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40685219735000000 : Int) * 251262590038241249 = (40685219735000000 : Int) * 251262590038241249 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G012082S = q11EdgeS002G012082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G012082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G012082S = q11EdgeS002G012082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G012082S = N3.frac (35532943000000000) (251262590038241249) := by simp only [q11LiteralS002G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (35532943000000000 : Int) * (251262590038241249 : Int) = (-45421761036900000 : Int) * 10000 * 251262590038241249 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G012082S) = N3.frac (-45421761036900000) (251262590038241249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G012082Xp = N3.frac (-45421761036900000) (251262590038241249) := by simp only [q11EdgeS002G012082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-45421761036900000 : Int) * 251262590038241249 = (-45421761036900000 : Int) * 251262590038241249 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G012082S) = q11EdgeS002G012082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G012082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G012082C = q11EdgeS002G012082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G012082C = N3.frac (248737409961758751) (251262590038241249) := by simp only [q11LiteralS002G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (251262590038241249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50252518007648249800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (248737409961758751 : Int) * (50252518007648249800 : Int) = (56960866881242753979 : Int) * 200 * 251262590038241249 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G012082C) = N3.frac (56960866881242753979) (50252518007648249800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082Yp = N3.frac (56960866881242753979) (50252518007648249800) := by simp only [q11EdgeS002G012082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50252518007648249800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50252518007648249800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56960866881242753979 : Int) * 50252518007648249800 = (56960866881242753979 : Int) * 50252518007648249800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G012082C) = q11EdgeS002G012082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
