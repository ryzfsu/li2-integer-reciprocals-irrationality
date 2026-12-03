/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G012.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G012082X : Rat := ((3007982741364239890681 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082Y : Rat := ((5488943365000000 : Rat) / 250022980873182569)
def q11EdgeS000G012082Xp : Rat := ((-6127961837100000 : Rat) / 250022980873182569)
def q11EdgeS000G012082Yp : Rat := ((57244737380041191699 : Rat) / 50004596174636513800)
theorem q11EdgeS000G012082X_exact : ellXq q11LiteralS000G012082C = q11EdgeS000G012082X := by
  have hBridge1 : q11LiteralS000G012082C = N3.frac (249977019126817431) (250022980873182569) := by simp only [q11LiteralS000G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2500229808731825690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (249977019126817431 : Int) * (2500229808731825690000 : Int) = (3195456235498107220473 : Int) * 10000 * 250022980873182569 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G012082C) = N3.frac (3195456235498107220473) (2500229808731825690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500229808731825690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1250114904365912845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2500229808731825690000 + (3195456235498107220473 : Int) * 10000) * (1250114904365912845000 : Int) = (3007982741364239890681 : Int) * 10000 * 2500229808731825690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G012082C)) = N3.frac (3007982741364239890681) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G012082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G012082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G012082C = N3.frac (3007982741364239890681) (1250114904365912845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := by simp only [q11EdgeS000G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1250114904365912845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1250114904365912845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007982741364239890681 : Int) * 1250114904365912845000 = (3007982741364239890681 : Int) * 1250114904365912845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G012082C = q11EdgeS000G012082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G012082Y_exact : ellYq q11LiteralS000G012082S = q11EdgeS000G012082Y := by
  have hBridge1 : q11LiteralS000G012082S = N3.frac (4793837000000000) (250022980873182569) := by simp only [q11LiteralS000G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (4793837000000000 : Int) * (250022980873182569 : Int) = (5488943365000000 : Int) * 200 * 250022980873182569 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G012082S) = N3.frac (5488943365000000) (250022980873182569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G012082S = (((229 : Rat) / 200) * q11LiteralS000G012082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G012082S = N3.frac (5488943365000000) (250022980873182569) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := by simp only [q11EdgeS000G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5488943365000000 : Int) * 250022980873182569 = (5488943365000000 : Int) * 250022980873182569 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G012082S = q11EdgeS000G012082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G012082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G012082S = q11EdgeS000G012082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G012082S = N3.frac (4793837000000000) (250022980873182569) := by simp only [q11LiteralS000G012082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (4793837000000000 : Int) * (250022980873182569 : Int) = (-6127961837100000 : Int) * 10000 * 250022980873182569 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G012082S) = N3.frac (-6127961837100000) (250022980873182569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G012082Xp = N3.frac (-6127961837100000) (250022980873182569) := by simp only [q11EdgeS000G012082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-6127961837100000 : Int) * 250022980873182569 = (-6127961837100000 : Int) * 250022980873182569 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G012082S) = q11EdgeS000G012082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G012082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G012082C = q11EdgeS000G012082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G012082C = N3.frac (249977019126817431) (250022980873182569) := by simp only [q11LiteralS000G012082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250022980873182569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50004596174636513800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (249977019126817431 : Int) * (50004596174636513800 : Int) = (57244737380041191699 : Int) * 200 * 250022980873182569 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G012082C) = N3.frac (57244737380041191699) (50004596174636513800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082Yp = N3.frac (57244737380041191699) (50004596174636513800) := by simp only [q11EdgeS000G012082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50004596174636513800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50004596174636513800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57244737380041191699 : Int) * 50004596174636513800 = (57244737380041191699 : Int) * 50004596174636513800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G012082C) = q11EdgeS000G012082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
