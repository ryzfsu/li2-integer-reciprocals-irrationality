/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G038.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G038082X : Rat := ((468903489011562273481 : Rat) / 282400206314498845000)
def q11EdgeS004G038082Y : Rat := ((58795572754000000 : Rat) / 56480041262899769)
def q11EdgeS004G038082Xp : Rat := ((-65640507119160000 : Rat) / 56480041262899769)
def q11EdgeS004G038082Yp : Rat := ((5386070550795952899 : Rat) / 11296008252579953800)
theorem q11EdgeS004G038082X_exact : ellXq q11LiteralS004G038082C = q11EdgeS004G038082X := by
  have hBridge1 : q11LiteralS004G038082C = N3.frac (23519958737100231) (56480041262899769) := by simp only [q11LiteralS004G038082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (564800412628997690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (23519958737100231 : Int) * (564800412628997690000 : Int) = (300655632536352252873 : Int) * 10000 * 56480041262899769 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G038082C) = N3.frac (300655632536352252873) (564800412628997690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (564800412628997690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (282400206314498845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 564800412628997690000 + (300655632536352252873 : Int) * 10000) * (282400206314498845000 : Int) = (468903489011562273481 : Int) * 10000 * 564800412628997690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G038082C)) = N3.frac (468903489011562273481) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G038082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G038082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G038082C = N3.frac (468903489011562273481) (282400206314498845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := by simp only [q11EdgeS004G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (282400206314498845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (282400206314498845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (468903489011562273481 : Int) * 282400206314498845000 = (468903489011562273481 : Int) * 282400206314498845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G038082C = q11EdgeS004G038082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G038082Y_exact : ellYq q11LiteralS004G038082S = q11EdgeS004G038082Y := by
  have hBridge1 : q11LiteralS004G038082S = N3.frac (51349845200000000) (56480041262899769) := by simp only [q11LiteralS004G038082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (51349845200000000 : Int) * (56480041262899769 : Int) = (58795572754000000 : Int) * 200 * 56480041262899769 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G038082S) = N3.frac (58795572754000000) (56480041262899769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G038082S = (((229 : Rat) / 200) * q11LiteralS004G038082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G038082S = N3.frac (58795572754000000) (56480041262899769) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := by simp only [q11EdgeS004G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58795572754000000 : Int) * 56480041262899769 = (58795572754000000 : Int) * 56480041262899769 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G038082S = q11EdgeS004G038082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G038082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G038082S = q11EdgeS004G038082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G038082S = N3.frac (51349845200000000) (56480041262899769) := by simp only [q11LiteralS004G038082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (51349845200000000 : Int) * (56480041262899769 : Int) = (-65640507119160000 : Int) * 10000 * 56480041262899769 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G038082S) = N3.frac (-65640507119160000) (56480041262899769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G038082Xp = N3.frac (-65640507119160000) (56480041262899769) := by simp only [q11EdgeS004G038082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-65640507119160000 : Int) * 56480041262899769 = (-65640507119160000 : Int) * 56480041262899769 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G038082S) = q11EdgeS004G038082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G038082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G038082C = q11EdgeS004G038082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G038082C = N3.frac (23519958737100231) (56480041262899769) := by simp only [q11LiteralS004G038082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56480041262899769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11296008252579953800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (23519958737100231 : Int) * (11296008252579953800 : Int) = (5386070550795952899 : Int) * 200 * 56480041262899769 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G038082C) = N3.frac (5386070550795952899) (11296008252579953800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082Yp = N3.frac (5386070550795952899) (11296008252579953800) := by simp only [q11EdgeS004G038082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11296008252579953800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11296008252579953800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5386070550795952899 : Int) * 11296008252579953800 = (5386070550795952899 : Int) * 11296008252579953800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G038082C) = q11EdgeS004G038082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
