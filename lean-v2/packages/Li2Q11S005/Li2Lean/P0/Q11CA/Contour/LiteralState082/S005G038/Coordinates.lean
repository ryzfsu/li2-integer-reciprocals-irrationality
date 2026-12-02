/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G038.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G038082X : Rat := ((-135388489290472022387639 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082Y : Rat := ((15543472706285000000 : Rat) / 184532941798231720889)
def q11EdgeS005G038082Xp : Rat := ((-17353031581173900000 : Rat) / 184532941798231720889)
def q11EdgeS005G038082Yp : Rat := ((-42143543671795064083581 : Rat) / 36906588359646344177800)
theorem q11EdgeS005G038082X_exact : ellXq q11LiteralS005G038082C = q11EdgeS005G038082X := by
  have hBridge1 : q11LiteralS005G038082C = N3.frac (-184032941798231720889) (184532941798231720889) := by simp only [q11LiteralS005G038082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1845329417982317208890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-184032941798231720889 : Int) * (1845329417982317208890000 : Int) = (-2352493095006796088124087 : Int) * 10000 * 184532941798231720889 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G038082C) = N3.frac (-2352493095006796088124087) (1845329417982317208890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1845329417982317208890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 1845329417982317208890000 + (-2352493095006796088124087 : Int) * 10000) * (922664708991158604445000 : Int) = (-135388489290472022387639 : Int) * 10000 * 1845329417982317208890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G038082C)) = N3.frac (-135388489290472022387639) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G038082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G038082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G038082C = N3.frac (-135388489290472022387639) (922664708991158604445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-135388489290472022387639 : Int) * 922664708991158604445000 = (-135388489290472022387639 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G038082C = q11EdgeS005G038082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G038082Y_exact : ellYq q11LiteralS005G038082S = q11EdgeS005G038082Y := by
  have hBridge1 : q11LiteralS005G038082S = N3.frac (13575085333000000000) (184532941798231720889) := by simp only [q11LiteralS005G038082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (13575085333000000000 : Int) * (184532941798231720889 : Int) = (15543472706285000000 : Int) * 200 * 184532941798231720889 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G038082S) = N3.frac (15543472706285000000) (184532941798231720889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G038082S = (((229 : Rat) / 200) * q11LiteralS005G038082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G038082S = N3.frac (15543472706285000000) (184532941798231720889) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * 184532941798231720889 = (15543472706285000000 : Int) * 184532941798231720889 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G038082S = q11EdgeS005G038082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G038082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G038082S = q11EdgeS005G038082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G038082S = N3.frac (13575085333000000000) (184532941798231720889) := by simp only [q11LiteralS005G038082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (13575085333000000000 : Int) * (184532941798231720889 : Int) = (-17353031581173900000 : Int) * 10000 * 184532941798231720889 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G038082S) = N3.frac (-17353031581173900000) (184532941798231720889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G038082Xp = N3.frac (-17353031581173900000) (184532941798231720889) := by simp only [q11EdgeS005G038082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-17353031581173900000 : Int) * 184532941798231720889 = (-17353031581173900000 : Int) * 184532941798231720889 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G038082S) = q11EdgeS005G038082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G038082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G038082C = q11EdgeS005G038082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G038082C = N3.frac (-184032941798231720889) (184532941798231720889) := by simp only [q11LiteralS005G038082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-184032941798231720889 : Int) * (36906588359646344177800 : Int) = (-42143543671795064083581 : Int) * 200 * 184532941798231720889 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G038082C) = N3.frac (-42143543671795064083581) (36906588359646344177800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082Yp = N3.frac (-42143543671795064083581) (36906588359646344177800) := by simp only [q11EdgeS005G038082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36906588359646344177800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-42143543671795064083581 : Int) * 36906588359646344177800 = (-42143543671795064083581 : Int) * 36906588359646344177800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G038082C) = q11EdgeS005G038082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
