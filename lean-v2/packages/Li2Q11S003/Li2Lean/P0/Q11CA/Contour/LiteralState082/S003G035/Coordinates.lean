/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G035.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G035082X : Rat := ((11995208442300822172649 : Rat) / 5244950450726883005000)
def q11EdgeS003G035082Y : Rat := ((506861846790000000 : Rat) / 1048990090145376601)
def q11EdgeS003G035082Xp : Rat := ((-565870304586600000 : Rat) / 1048990090145376601)
def q11EdgeS003G035082Yp : Rat := ((217781269356708758371 : Rat) / 209798018029075320200)
theorem q11EdgeS003G035082X_exact : ellXq q11LiteralS003G035082C = q11EdgeS003G035082X := by
  have hBridge1 : q11LiteralS003G035082C = N3.frac (951009909854623399) (1048990090145376601) := by simp only [q11LiteralS003G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10489900901453766010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (951009909854623399 : Int) * (10489900901453766010000 : Int) = (12156759677671650909417 : Int) * 10000 * 1048990090145376601 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G035082C) = N3.frac (12156759677671650909417) (10489900901453766010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10489900901453766010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5244950450726883005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10489900901453766010000 + (12156759677671650909417 : Int) * 10000) * (5244950450726883005000 : Int) = (11995208442300822172649 : Int) * 10000 * 10489900901453766010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G035082C)) = N3.frac (11995208442300822172649) (5244950450726883005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G035082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G035082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G035082C = N3.frac (11995208442300822172649) (5244950450726883005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G035082X = N3.frac (11995208442300822172649) (5244950450726883005000) := by simp only [q11EdgeS003G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5244950450726883005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5244950450726883005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11995208442300822172649 : Int) * 5244950450726883005000 = (11995208442300822172649 : Int) * 5244950450726883005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G035082C = q11EdgeS003G035082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G035082Y_exact : ellYq q11LiteralS003G035082S = q11EdgeS003G035082Y := by
  have hBridge1 : q11LiteralS003G035082S = N3.frac (442674102000000000) (1048990090145376601) := by simp only [q11LiteralS003G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (442674102000000000 : Int) * (1048990090145376601 : Int) = (506861846790000000 : Int) * 200 * 1048990090145376601 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G035082S) = N3.frac (506861846790000000) (1048990090145376601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G035082S = (((229 : Rat) / 200) * q11LiteralS003G035082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G035082S = N3.frac (506861846790000000) (1048990090145376601) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G035082Y = N3.frac (506861846790000000) (1048990090145376601) := by simp only [q11EdgeS003G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (506861846790000000 : Int) * 1048990090145376601 = (506861846790000000 : Int) * 1048990090145376601 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G035082S = q11EdgeS003G035082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G035082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G035082S = q11EdgeS003G035082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G035082S = N3.frac (442674102000000000) (1048990090145376601) := by simp only [q11LiteralS003G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (442674102000000000 : Int) * (1048990090145376601 : Int) = (-565870304586600000 : Int) * 10000 * 1048990090145376601 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G035082S) = N3.frac (-565870304586600000) (1048990090145376601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G035082Xp = N3.frac (-565870304586600000) (1048990090145376601) := by simp only [q11EdgeS003G035082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-565870304586600000 : Int) * 1048990090145376601 = (-565870304586600000 : Int) * 1048990090145376601 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G035082S) = q11EdgeS003G035082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G035082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G035082C = q11EdgeS003G035082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G035082C = N3.frac (951009909854623399) (1048990090145376601) := by simp only [q11LiteralS003G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1048990090145376601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (209798018029075320200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (951009909854623399 : Int) * (209798018029075320200 : Int) = (217781269356708758371 : Int) * 200 * 1048990090145376601 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G035082C) = N3.frac (217781269356708758371) (209798018029075320200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G035082Yp = N3.frac (217781269356708758371) (209798018029075320200) := by simp only [q11EdgeS003G035082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (209798018029075320200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (209798018029075320200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (217781269356708758371 : Int) * 209798018029075320200 = (217781269356708758371 : Int) * 209798018029075320200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G035082C) = q11EdgeS003G035082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
