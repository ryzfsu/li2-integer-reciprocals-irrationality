/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G001.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G001082X : Rat := ((481249544244984184009 : Rat) / 200202768009426205000)
def q11EdgeS001G001082Y : Rat := ((2916622318000000 : Rat) / 40040553601885241)
def q11EdgeS001G001082Xp : Rat := ((-3256173195720000 : Rat) / 40040553601885241)
def q11EdgeS001G001082Yp : Rat := ((9150713225168279811 : Rat) / 8008110720377048200)
theorem q11EdgeS001G001082X_exact : ellXq q11LiteralS001G001082C = q11EdgeS001G001082X := by
  have hBridge1 : q11LiteralS001G001082C = N3.frac (39959446398114759) (40040553601885241) := by simp only [q11LiteralS001G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (400405536018852410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (39959446398114759 : Int) * (400405536018852410000 : Int) = (510801603307100964297 : Int) * 10000 * 40040553601885241 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G001082C) = N3.frac (510801603307100964297) (400405536018852410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (400405536018852410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (200202768009426205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 400405536018852410000 + (510801603307100964297 : Int) * 10000) * (200202768009426205000 : Int) = (481249544244984184009 : Int) * 10000 * 400405536018852410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G001082C)) = N3.frac (481249544244984184009) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G001082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G001082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G001082C = N3.frac (481249544244984184009) (200202768009426205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := by simp only [q11EdgeS001G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (200202768009426205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200202768009426205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (481249544244984184009 : Int) * 200202768009426205000 = (481249544244984184009 : Int) * 200202768009426205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G001082C = q11EdgeS001G001082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G001082Y_exact : ellYq q11LiteralS001G001082S = q11EdgeS001G001082Y := by
  have hBridge1 : q11LiteralS001G001082S = N3.frac (2547268400000000) (40040553601885241) := by simp only [q11LiteralS001G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2547268400000000 : Int) * (40040553601885241 : Int) = (2916622318000000 : Int) * 200 * 40040553601885241 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G001082S) = N3.frac (2916622318000000) (40040553601885241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G001082S = (((229 : Rat) / 200) * q11LiteralS001G001082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G001082S = N3.frac (2916622318000000) (40040553601885241) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := by simp only [q11EdgeS001G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2916622318000000 : Int) * 40040553601885241 = (2916622318000000 : Int) * 40040553601885241 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G001082S = q11EdgeS001G001082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G001082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G001082S = q11EdgeS001G001082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G001082S = N3.frac (2547268400000000) (40040553601885241) := by simp only [q11LiteralS001G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2547268400000000 : Int) * (40040553601885241 : Int) = (-3256173195720000 : Int) * 10000 * 40040553601885241 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G001082S) = N3.frac (-3256173195720000) (40040553601885241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G001082Xp = N3.frac (-3256173195720000) (40040553601885241) := by simp only [q11EdgeS001G001082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3256173195720000 : Int) * 40040553601885241 = (-3256173195720000 : Int) * 40040553601885241 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G001082S) = q11EdgeS001G001082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G001082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G001082C = q11EdgeS001G001082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G001082C = N3.frac (39959446398114759) (40040553601885241) := by simp only [q11LiteralS001G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40040553601885241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8008110720377048200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (39959446398114759 : Int) * (8008110720377048200 : Int) = (9150713225168279811 : Int) * 200 * 40040553601885241 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G001082C) = N3.frac (9150713225168279811) (8008110720377048200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082Yp = N3.frac (9150713225168279811) (8008110720377048200) := by simp only [q11EdgeS001G001082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8008110720377048200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8008110720377048200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9150713225168279811 : Int) * 8008110720377048200 = (9150713225168279811 : Int) * 8008110720377048200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G001082C) = q11EdgeS001G001082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
