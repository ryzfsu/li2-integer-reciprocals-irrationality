/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G024.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G024082X : Rat := ((7336094791952489209369 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082Y : Rat := ((5726314210390000000 : Rat) / 7252869784350879881)
def q11EdgeS005G024082Xp : Rat := ((-6392967209730600000 : Rat) / 7252869784350879881)
def q11EdgeS005G024082Yp : Rat := ((-1202907180616351492749 : Rat) / 1450573956870175976200)
theorem q11EdgeS005G024082X_exact : ellXq q11LiteralS005G024082C = q11EdgeS005G024082X := by
  have hBridge1 : q11LiteralS005G024082C = N3.frac (-5252869784350879881) (7252869784350879881) := by simp only [q11LiteralS005G024082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (72528697843508798810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-5252869784350879881 : Int) * (72528697843508798810000 : Int) = (-67147434453357297518823 : Int) * 10000 * 7252869784350879881 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G024082C) = N3.frac (-67147434453357297518823) (72528697843508798810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (72528697843508798810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 72528697843508798810000 + (-67147434453357297518823 : Int) * 10000) * (36264348921754399405000 : Int) = (7336094791952489209369 : Int) * 10000 * 72528697843508798810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G024082C)) = N3.frac (7336094791952489209369) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G024082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G024082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G024082C = N3.frac (7336094791952489209369) (36264348921754399405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7336094791952489209369 : Int) * 36264348921754399405000 = (7336094791952489209369 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G024082C = q11EdgeS005G024082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G024082Y_exact : ellYq q11LiteralS005G024082S = q11EdgeS005G024082Y := by
  have hBridge1 : q11LiteralS005G024082S = N3.frac (5001147782000000000) (7252869784350879881) := by simp only [q11LiteralS005G024082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (5001147782000000000 : Int) * (7252869784350879881 : Int) = (5726314210390000000 : Int) * 200 * 7252869784350879881 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G024082S) = N3.frac (5726314210390000000) (7252869784350879881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G024082S = (((229 : Rat) / 200) * q11LiteralS005G024082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G024082S = N3.frac (5726314210390000000) (7252869784350879881) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5726314210390000000 : Int) * 7252869784350879881 = (5726314210390000000 : Int) * 7252869784350879881 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G024082S = q11EdgeS005G024082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G024082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G024082S = q11EdgeS005G024082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G024082S = N3.frac (5001147782000000000) (7252869784350879881) := by simp only [q11LiteralS005G024082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (5001147782000000000 : Int) * (7252869784350879881 : Int) = (-6392967209730600000 : Int) * 10000 * 7252869784350879881 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G024082S) = N3.frac (-6392967209730600000) (7252869784350879881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G024082Xp = N3.frac (-6392967209730600000) (7252869784350879881) := by simp only [q11EdgeS005G024082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-6392967209730600000 : Int) * 7252869784350879881 = (-6392967209730600000 : Int) * 7252869784350879881 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G024082S) = q11EdgeS005G024082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G024082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G024082C = q11EdgeS005G024082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G024082C = N3.frac (-5252869784350879881) (7252869784350879881) := by simp only [q11LiteralS005G024082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-5252869784350879881 : Int) * (1450573956870175976200 : Int) = (-1202907180616351492749 : Int) * 200 * 7252869784350879881 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G024082C) = N3.frac (-1202907180616351492749) (1450573956870175976200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082Yp = N3.frac (-1202907180616351492749) (1450573956870175976200) := by simp only [q11EdgeS005G024082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1450573956870175976200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1202907180616351492749 : Int) * 1450573956870175976200 = (-1202907180616351492749 : Int) * 1450573956870175976200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G024082C) = q11EdgeS005G024082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
