/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G023.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G023082X : Rat := ((744085779782452344001 : Rat) / 365191213166096245000)
def q11EdgeS004G023082Y : Rat := ((58770527367500000 : Rat) / 73038242633219249)
def q11EdgeS004G023082Xp : Rat := ((-65612545968450000 : Rat) / 73038242633219249)
def q11EdgeS004G023082Yp : Rat := ((11899242436992791979 : Rat) / 14607648526643849800)
theorem q11EdgeS004G023082X_exact : ellXq q11LiteralS004G023082C = q11EdgeS004G023082X := by
  have hBridge1 : q11LiteralS004G023082C = N3.frac (51961757366780751) (73038242633219249) := by simp only [q11LiteralS004G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (730382426332192490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (51961757366780751 : Int) * (730382426332192490000 : Int) = (664227144419558340033 : Int) * 10000 * 73038242633219249 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G023082C) = N3.frac (664227144419558340033) (730382426332192490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (730382426332192490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (365191213166096245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 730382426332192490000 + (664227144419558340033 : Int) * 10000) * (365191213166096245000 : Int) = (744085779782452344001 : Int) * 10000 * 730382426332192490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G023082C)) = N3.frac (744085779782452344001) (365191213166096245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G023082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G023082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G023082C = N3.frac (744085779782452344001) (365191213166096245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := by simp only [q11EdgeS004G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (365191213166096245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (365191213166096245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (744085779782452344001 : Int) * 365191213166096245000 = (744085779782452344001 : Int) * 365191213166096245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G023082C = q11EdgeS004G023082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G023082Y_exact : ellYq q11LiteralS004G023082S = q11EdgeS004G023082Y := by
  have hBridge1 : q11LiteralS004G023082S = N3.frac (51327971500000000) (73038242633219249) := by simp only [q11LiteralS004G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (51327971500000000 : Int) * (73038242633219249 : Int) = (58770527367500000 : Int) * 200 * 73038242633219249 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G023082S) = N3.frac (58770527367500000) (73038242633219249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G023082S = (((229 : Rat) / 200) * q11LiteralS004G023082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G023082S = N3.frac (58770527367500000) (73038242633219249) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := by simp only [q11EdgeS004G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (58770527367500000 : Int) * 73038242633219249 = (58770527367500000 : Int) * 73038242633219249 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G023082S = q11EdgeS004G023082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G023082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G023082S = q11EdgeS004G023082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G023082S = N3.frac (51327971500000000) (73038242633219249) := by simp only [q11LiteralS004G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (51327971500000000 : Int) * (73038242633219249 : Int) = (-65612545968450000 : Int) * 10000 * 73038242633219249 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G023082S) = N3.frac (-65612545968450000) (73038242633219249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G023082Xp = N3.frac (-65612545968450000) (73038242633219249) := by simp only [q11EdgeS004G023082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-65612545968450000 : Int) * 73038242633219249 = (-65612545968450000 : Int) * 73038242633219249 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G023082S) = q11EdgeS004G023082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G023082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G023082C = q11EdgeS004G023082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G023082C = N3.frac (51961757366780751) (73038242633219249) := by simp only [q11LiteralS004G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (73038242633219249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14607648526643849800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (51961757366780751 : Int) * (14607648526643849800 : Int) = (11899242436992791979 : Int) * 200 * 73038242633219249 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G023082C) = N3.frac (11899242436992791979) (14607648526643849800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082Yp = N3.frac (11899242436992791979) (14607648526643849800) := by simp only [q11EdgeS004G023082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (14607648526643849800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14607648526643849800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11899242436992791979 : Int) * 14607648526643849800 = (11899242436992791979 : Int) * 14607648526643849800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G023082C) = q11EdgeS004G023082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
