/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G013.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G013082X : Rat := ((167729522561488249681 : Rat) / 213081574157867845000)
def q11EdgeS005G013082Y : Rat := ((47028108966250000 : Rat) / 42616314831573569)
def q11EdgeS005G013082Xp : Rat := ((-52503084446775000 : Rat) / 42616314831573569)
def q11EdgeS005G013082Yp : Rat := ((-2602886096430347301 : Rat) / 8523262966314713800)
theorem q11EdgeS005G013082X_exact : ellXq q11LiteralS005G013082C = q11EdgeS005G013082X := by
  have hBridge1 : q11LiteralS005G013082C = N3.frac (-11366314831573569) (42616314831573569) := by simp only [q11LiteralS005G013082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (426163148315735690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-11366314831573569 : Int) * (426163148315735690000 : Int) = (-145295602492004932527 : Int) * 10000 * 42616314831573569 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G013082C) = N3.frac (-145295602492004932527) (426163148315735690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (426163148315735690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 426163148315735690000 + (-145295602492004932527 : Int) * 10000) * (213081574157867845000 : Int) = (167729522561488249681 : Int) * 10000 * 426163148315735690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G013082C)) = N3.frac (167729522561488249681) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G013082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G013082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G013082C = N3.frac (167729522561488249681) (213081574157867845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (167729522561488249681 : Int) * 213081574157867845000 = (167729522561488249681 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G013082C = q11EdgeS005G013082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G013082Y_exact : ellYq q11LiteralS005G013082S = q11EdgeS005G013082Y := by
  have hBridge1 : q11LiteralS005G013082S = N3.frac (41072584250000000) (42616314831573569) := by simp only [q11LiteralS005G013082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (41072584250000000 : Int) * (42616314831573569 : Int) = (47028108966250000 : Int) * 200 * 42616314831573569 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G013082S) = N3.frac (47028108966250000) (42616314831573569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G013082S = (((229 : Rat) / 200) * q11LiteralS005G013082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G013082S = N3.frac (47028108966250000) (42616314831573569) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47028108966250000 : Int) * 42616314831573569 = (47028108966250000 : Int) * 42616314831573569 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G013082S = q11EdgeS005G013082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G013082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G013082S = q11EdgeS005G013082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G013082S = N3.frac (41072584250000000) (42616314831573569) := by simp only [q11LiteralS005G013082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (41072584250000000 : Int) * (42616314831573569 : Int) = (-52503084446775000 : Int) * 10000 * 42616314831573569 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G013082S) = N3.frac (-52503084446775000) (42616314831573569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G013082Xp = N3.frac (-52503084446775000) (42616314831573569) := by simp only [q11EdgeS005G013082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-52503084446775000 : Int) * 42616314831573569 = (-52503084446775000 : Int) * 42616314831573569 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G013082S) = q11EdgeS005G013082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G013082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G013082C = q11EdgeS005G013082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G013082C = N3.frac (-11366314831573569) (42616314831573569) := by simp only [q11LiteralS005G013082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-11366314831573569 : Int) * (8523262966314713800 : Int) = (-2602886096430347301 : Int) * 200 * 42616314831573569 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G013082C) = N3.frac (-2602886096430347301) (8523262966314713800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082Yp = N3.frac (-2602886096430347301) (8523262966314713800) := by simp only [q11EdgeS005G013082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8523262966314713800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2602886096430347301 : Int) * 8523262966314713800 = (-2602886096430347301 : Int) * 8523262966314713800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G013082C) = q11EdgeS005G013082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
