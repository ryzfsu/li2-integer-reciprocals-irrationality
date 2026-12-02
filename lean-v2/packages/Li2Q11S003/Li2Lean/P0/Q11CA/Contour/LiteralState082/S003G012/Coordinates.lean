/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G012.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G012082X : Rat := ((12022503430337116356721 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082Y : Rat := ((257512842670000000 : Rat) / 1012645232573746529)
def q11EdgeS003G012082Xp : Rat := ((-287492285401800000 : Rat) / 1012645232573746529)
def q11EdgeS003G012082Yp : Rat := ((226104241740612044859 : Rat) / 202529046514749305800)
theorem q11EdgeS003G012082X_exact : ellXq q11LiteralS003G012082C = q11EdgeS003G012082X := by
  have hBridge1 : q11LiteralS003G012082C = N3.frac (987354767426253471) (1012645232573746529) := by simp only [q11LiteralS003G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10126452325737465290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (987354767426253471 : Int) * (10126452325737465290000 : Int) = (12621355992009798119793 : Int) * 10000 * 1012645232573746529 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G012082C) = N3.frac (12621355992009798119793) (10126452325737465290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10126452325737465290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5063226162868732645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10126452325737465290000 + (12621355992009798119793 : Int) * 10000) * (5063226162868732645000 : Int) = (12022503430337116356721 : Int) * 10000 * 10126452325737465290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G012082C)) = N3.frac (12022503430337116356721) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G012082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G012082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G012082C = N3.frac (12022503430337116356721) (5063226162868732645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := by simp only [q11EdgeS003G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5063226162868732645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5063226162868732645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12022503430337116356721 : Int) * 5063226162868732645000 = (12022503430337116356721 : Int) * 5063226162868732645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G012082C = q11EdgeS003G012082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G012082Y_exact : ellYq q11LiteralS003G012082S = q11EdgeS003G012082Y := by
  have hBridge1 : q11LiteralS003G012082S = N3.frac (224902046000000000) (1012645232573746529) := by simp only [q11LiteralS003G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (224902046000000000 : Int) * (1012645232573746529 : Int) = (257512842670000000 : Int) * 200 * 1012645232573746529 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G012082S) = N3.frac (257512842670000000) (1012645232573746529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G012082S = (((229 : Rat) / 200) * q11LiteralS003G012082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G012082S = N3.frac (257512842670000000) (1012645232573746529) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := by simp only [q11EdgeS003G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (257512842670000000 : Int) * 1012645232573746529 = (257512842670000000 : Int) * 1012645232573746529 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G012082S = q11EdgeS003G012082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G012082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G012082S = q11EdgeS003G012082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G012082S = N3.frac (224902046000000000) (1012645232573746529) := by simp only [q11LiteralS003G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (224902046000000000 : Int) * (1012645232573746529 : Int) = (-287492285401800000 : Int) * 10000 * 1012645232573746529 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G012082S) = N3.frac (-287492285401800000) (1012645232573746529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G012082Xp = N3.frac (-287492285401800000) (1012645232573746529) := by simp only [q11EdgeS003G012082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-287492285401800000 : Int) * 1012645232573746529 = (-287492285401800000 : Int) * 1012645232573746529 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G012082S) = q11EdgeS003G012082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G012082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G012082C = q11EdgeS003G012082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G012082C = N3.frac (987354767426253471) (1012645232573746529) := by simp only [q11LiteralS003G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (202529046514749305800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (987354767426253471 : Int) * (202529046514749305800 : Int) = (226104241740612044859 : Int) * 200 * 1012645232573746529 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G012082C) = N3.frac (226104241740612044859) (202529046514749305800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082Yp = N3.frac (226104241740612044859) (202529046514749305800) := by simp only [q11EdgeS003G012082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (202529046514749305800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (202529046514749305800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (226104241740612044859 : Int) * 202529046514749305800 = (226104241740612044859 : Int) * 202529046514749305800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G012082C) = q11EdgeS003G012082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
